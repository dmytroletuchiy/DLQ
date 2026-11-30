//! A read-only reader of SQLite 3 database files: the schema, table
//! b-trees, overflow pages and the record format. Enough to load the tables
//! of `ext` predicates without a database library (and in the browser).
//! WITHOUT ROWID tables and UTF-16 databases are not supported.

use crate::data::ExtTable;
use crate::value::Value;

type R<T> = Result<T, String>;

/// Reads every ordinary table of the database.
pub fn read_tables(bytes: &[u8], source: &str) -> R<Vec<ExtTable>> {
    let db = Db::open(bytes)?;
    let mut tables = Vec::new();
    for (_, rec) in db.rows(1)? {
        let field = |i: usize| rec.get(i).cloned().flatten();
        let (Some(Value::Str(kind)), Some(Value::Str(name)), Some(Value::Int(root)), Some(Value::Str(sql))) = (field(0), field(1), field(3), field(4)) else {
            continue;
        };
        if &*kind != "table" || name.starts_with("sqlite_") {
            continue;
        }
        let mut notes = Vec::new();
        if sql.to_ascii_uppercase().contains("WITHOUT ROWID") {
            notes.push("WITHOUT ROWID tables are not supported; the table is skipped".to_string());
            tables.push(ExtTable { name: name.to_string(), source: source.to_string(), columns: None, rows: Vec::new(), notes });
            continue;
        }
        let cols = parse_columns(&sql);
        let root = u32::try_from(root).map_err(|_| format!("table {name}: bad root page"))?;
        let mut rows = Vec::new();
        let mut skipped = 0;
        for (rowid, rec) in db.rows(root)? {
            let row: Option<Vec<Value>> = cols
                .iter()
                .enumerate()
                .map(|(i, (_, alias))| if *alias { Some(Value::Int(rowid)) } else { rec.get(i).cloned().flatten() })
                .collect();
            match row {
                Some(r) => rows.push(r),
                None => skipped += 1,
            }
        }
        if skipped > 0 {
            notes.push(format!("{skipped} row(s) with NULL or BLOB values skipped"));
        }
        let columns = Some(cols.into_iter().map(|(c, _)| c).collect());
        tables.push(ExtTable { name: name.to_string(), source: source.to_string(), columns, rows, notes });
    }
    Ok(tables)
}

struct Db<'a> {
    bytes: &'a [u8],
    page_size: usize,
    usable: usize,
}

fn slice(b: &[u8], start: usize, len: usize) -> R<&[u8]> {
    start.checked_add(len).and_then(|end| b.get(start..end)).ok_or_else(|| "the file is truncated or corrupt".to_string())
}

fn u16_at(b: &[u8], at: usize) -> R<usize> {
    let s = slice(b, at, 2)?;
    Ok(usize::from(u16::from_be_bytes([s[0], s[1]])))
}

fn u32_at(b: &[u8], at: usize) -> R<u32> {
    let s = slice(b, at, 4)?;
    Ok(u32::from_be_bytes([s[0], s[1], s[2], s[3]]))
}

/// A SQLite varint: 1..9 bytes, big-endian, 7 bits per byte (8 in the 9th).
fn varint(b: &[u8], at: usize) -> R<(u64, usize)> {
    let mut v: u64 = 0;
    for i in 0..9 {
        let byte = *b.get(at + i).ok_or("the file is truncated or corrupt")?;
        if i == 8 {
            return Ok(((v << 8) | u64::from(byte), 9));
        }
        v = (v << 7) | u64::from(byte & 0x7f);
        if byte & 0x80 == 0 {
            return Ok((v, i + 1));
        }
    }
    unreachable!()
}

impl<'a> Db<'a> {
    fn open(bytes: &'a [u8]) -> R<Self> {
        if bytes.len() < 100 || &bytes[..16] != b"SQLite format 3\0" {
            return Err("not a SQLite 3 database".into());
        }
        let raw = u16_at(bytes, 16)?;
        let page_size = if raw == 1 { 65536 } else { raw };
        if page_size < 512 || !page_size.is_power_of_two() {
            return Err("bad page size".into());
        }
        let encoding = u32_at(bytes, 56)?;
        if encoding > 1 {
            return Err("only UTF-8 databases are supported".into());
        }
        let usable = page_size - usize::from(bytes[20]);
        Ok(Db { bytes, page_size, usable })
    }

    fn page(&self, n: u32) -> R<&'a [u8]> {
        if n == 0 {
            return Err("page 0 referenced (corrupt file)".into());
        }
        slice(self.bytes, (n as usize - 1) * self.page_size, self.page_size)
    }

    /// All (rowid, record) pairs of the table b-tree rooted at `root`.
    fn rows(&self, root: u32) -> R<Vec<(i64, Vec<Option<Value>>)>> {
        let mut out = Vec::new();
        self.walk(root, &mut out, 0)?;
        Ok(out)
    }

    fn walk(&self, n: u32, out: &mut Vec<(i64, Vec<Option<Value>>)>, depth: usize) -> R<()> {
        if depth > 40 {
            return Err("b-tree too deep (corrupt file?)".into());
        }
        let page = self.page(n)?;
        let hdr = if n == 1 { 100 } else { 0 };
        let kind = *page.get(hdr).ok_or("corrupt page")?;
        let ncells = u16_at(page, hdr + 3)?;
        match kind {
            0x0D => {
                for i in 0..ncells {
                    let ptr = u16_at(page, hdr + 8 + 2 * i)?;
                    let (len, k1) = varint(page, ptr)?;
                    let (rowid, k2) = varint(page, ptr + k1)?;
                    let payload = self.payload(page, ptr + k1 + k2, usize::try_from(len).map_err(|_| "corrupt cell")?)?;
                    out.push((rowid as i64, record(&payload)?));
                }
                Ok(())
            }
            0x05 => {
                for i in 0..ncells {
                    let ptr = u16_at(page, hdr + 12 + 2 * i)?;
                    self.walk(u32_at(page, ptr)?, out, depth + 1)?;
                }
                self.walk(u32_at(page, hdr + 8)?, out, depth + 1)
            }
            _ => Err(format!("page {n} is not a table b-tree page")),
        }
    }

    /// A cell's payload, following its overflow chain when it does not fit the page.
    fn payload(&self, page: &[u8], start: usize, p: usize) -> R<Vec<u8>> {
        let u = self.usable;
        let x = u - 35;
        if p <= x {
            return Ok(slice(page, start, p)?.to_vec());
        }
        let m = ((u - 12) * 32 / 255) - 23;
        let k = m + ((p - m) % (u - 4));
        let local = if k <= x { k } else { m };
        let mut data = slice(page, start, local)?.to_vec();
        let mut next = u32_at(page, start + local)?;
        let mut hops = 0;
        while data.len() < p {
            hops += 1;
            if next == 0 || hops > 1_000_000 {
                return Err("broken overflow chain".into());
            }
            let op = self.page(next)?;
            next = u32_at(op, 0)?;
            let take = (p - data.len()).min(u - 4);
            data.extend_from_slice(slice(op, 4, take)?);
        }
        Ok(data)
    }
}

/// Decodes a record; NULL and BLOB values are `None`.
fn record(p: &[u8]) -> R<Vec<Option<Value>>> {
    let (hsize, mut pos) = varint(p, 0)?;
    let hsize = usize::try_from(hsize).map_err(|_| "corrupt record")?;
    let mut types = Vec::new();
    while pos < hsize {
        let (t, k) = varint(p, pos)?;
        types.push(t);
        pos += k;
    }
    let mut at = hsize;
    let mut out = Vec::with_capacity(types.len());
    for t in types {
        let int = |n: usize, at: usize| -> R<i64> {
            let s = slice(p, at, n)?;
            let mut v: i64 = if s[0] & 0x80 != 0 { -1 } else { 0 };
            for b in s {
                v = (v << 8) | i64::from(*b);
            }
            Ok(v)
        };
        let (value, size) = match t {
            0 => (None, 0),
            1 => (Some(Value::Int(int(1, at)?)), 1),
            2 => (Some(Value::Int(int(2, at)?)), 2),
            3 => (Some(Value::Int(int(3, at)?)), 3),
            4 => (Some(Value::Int(int(4, at)?)), 4),
            5 => (Some(Value::Int(int(6, at)?)), 6),
            6 => (Some(Value::Int(int(8, at)?)), 8),
            7 => {
                let s = slice(p, at, 8)?;
                (Some(Value::real(f64::from_be_bytes(s.try_into().expect("8 bytes")))), 8)
            }
            8 => (Some(Value::Int(0)), 0),
            9 => (Some(Value::Int(1)), 0),
            t if t >= 12 && t % 2 == 0 => (None, ((t - 12) / 2) as usize),
            t if t >= 13 => {
                let n = ((t - 13) / 2) as usize;
                (Some(Value::str(&String::from_utf8_lossy(slice(p, at, n)?))), n)
            }
            _ => return Err("corrupt record (reserved serial type)".into()),
        };
        out.push(value);
        at += size;
    }
    Ok(out)
}

/// Column names of a CREATE TABLE statement, with a flag for the rowid alias
/// (an INTEGER PRIMARY KEY column, stored as NULL in the record).
fn parse_columns(sql: &str) -> Vec<(String, bool)> {
    let Some(open) = sql.find('(') else { return Vec::new() };
    let mut parts = Vec::new();
    let (mut depth, mut quote, mut start) = (0, None::<char>, open + 1);
    for (i, c) in sql.char_indices().skip_while(|(i, _)| *i <= open) {
        match (quote, c) {
            (Some(q), c) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '"' | '\'' | '`') => quote = Some(c),
            (None, '[') => quote = Some(']'),
            (None, '(') => depth += 1,
            (None, ')') if depth == 0 => {
                parts.push(&sql[start..i]);
                break;
            }
            (None, ')') => depth -= 1,
            (None, ',') if depth == 0 => {
                parts.push(&sql[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    let mut cols: Vec<(String, bool, String)> = Vec::new();
    let mut pk: Option<String> = None;
    for part in parts {
        let def = part.trim();
        let upper = def.to_ascii_uppercase();
        let first_word = upper.split_whitespace().next().unwrap_or("");
        if ["CONSTRAINT", "PRIMARY", "UNIQUE", "CHECK", "FOREIGN"].contains(&first_word) {
            if upper.starts_with("PRIMARY KEY") {
                let inner = def.find('(').and_then(|a| def.rfind(')').map(|b| &def[a + 1..b])).unwrap_or("");
                if !inner.contains(',') {
                    pk = Some(unquote(inner.split_whitespace().next().unwrap_or("")).to_string());
                }
            }
            continue;
        }
        let (name, rest) = split_name(def);
        let ty = rest.split_whitespace().next().unwrap_or("").to_ascii_uppercase();
        let alias = ty == "INTEGER" && rest.to_ascii_uppercase().contains("PRIMARY KEY") && !rest.to_ascii_uppercase().contains("DESC");
        cols.push((name, alias, ty));
    }
    if let Some(pk) = pk {
        for c in &mut cols {
            if c.0.eq_ignore_ascii_case(&pk) && c.2 == "INTEGER" {
                c.1 = true;
            }
        }
    }
    cols.into_iter().map(|(n, a, _)| (n, a)).collect()
}

fn split_name(def: &str) -> (String, &str) {
    let close = match def.chars().next() {
        Some('"') => Some('"'),
        Some('`') => Some('`'),
        Some('[') => Some(']'),
        Some('\'') => Some('\''),
        _ => None,
    };
    match close.and_then(|c| def[1..].find(c).map(|i| i + 1)) {
        Some(end) => (def[1..end].to_string(), &def[end + 1..]),
        None => {
            let end = def.find(char::is_whitespace).unwrap_or(def.len());
            (def[..end].to_string(), &def[end..])
        }
    }
}

fn unquote(s: &str) -> &str {
    s.trim_matches(|c| matches!(c, '"' | '`' | '[' | ']' | '\''))
}
