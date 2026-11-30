//! External data: tables for `ext` predicates (CSV text or SQLite files),
//! and export of a model as an SQL script or CSV.
//!
//! Everything here works on bytes and strings only, so it runs in the browser
//! too; the command-line runner does the file I/O.

use std::fmt::Write;

use crate::eval::RelationView;
use crate::value::Value;

/// A table of facts for one `ext` predicate.
#[derive(Clone, Debug)]
pub struct ExtTable {
    /// Matched against predicate names.
    pub name: String,
    /// Where it came from, for messages (a file name).
    pub source: String,
    /// Column names when the source has them (SQLite); CSV may carry a header row instead.
    pub columns: Option<Vec<String>>,
    pub rows: Vec<Vec<Value>>,
    /// Problems found while reading (e.g. rows with NULLs, which DLQ has no value for).
    pub notes: Vec<String>,
}

impl ExtTable {
    /// Reads CSV (or `;`/tab separated) text; every cell is a string until
    /// it is converted to its column's declared type when loaded.
    pub fn from_csv(name: &str, source: &str, text: &str) -> Result<ExtTable, String> {
        let rows = parse_csv(text)?;
        let rows = rows.into_iter().map(|r| r.into_iter().map(|c| Value::str(&c)).collect()).collect();
        Ok(ExtTable { name: name.to_string(), source: source.to_string(), columns: None, rows, notes: Vec::new() })
    }
}

/// Splits CSV text into rows of cells (RFC 4180 quoting). The separator is
/// the most frequent of `,` `;` and tab on the first line.
pub fn parse_csv(text: &str) -> Result<Vec<Vec<String>>, String> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let first = text.lines().next().unwrap_or("");
    let sep = [',', ';', '\t'].into_iter().max_by_key(|c| first.matches(*c).count()).filter(|c| first.contains(*c)).unwrap_or(',');
    let mut rows = Vec::new();
    let mut row: Vec<String> = Vec::new();
    let mut cell = String::new();
    let mut quoted = false;
    let mut chars = text.chars().peekable();
    let mut line = 1;
    let mut at_start = true;
    while let Some(c) = chars.next() {
        if quoted {
            match c {
                '"' if chars.peek() == Some(&'"') => {
                    cell.push('"');
                    chars.next();
                }
                '"' => quoted = false,
                '\n' => {
                    line += 1;
                    cell.push(c);
                }
                _ => cell.push(c),
            }
            continue;
        }
        match c {
            '"' if cell.is_empty() => quoted = true,
            c if c == sep => row.push(std::mem::take(&mut cell)),
            '\r' => {}
            '\n' => {
                line += 1;
                row.push(std::mem::take(&mut cell));
                if !(row.len() == 1 && row[0].is_empty()) {
                    rows.push(std::mem::take(&mut row));
                } else {
                    row.clear();
                }
            }
            _ => cell.push(c),
        }
        at_start = false;
    }
    if quoted {
        return Err(format!("unterminated quoted cell (line {line})"));
    }
    if !at_start && (!cell.is_empty() || !row.is_empty()) {
        row.push(cell);
        rows.push(row);
    }
    Ok(rows)
}

fn sql_type(ty: &str, rel: &RelationView, col: usize) -> String {
    match ty {
        "counter" | "int" => "INTEGER".into(),
        "real" => "DOUBLE PRECISION".into(),
        "date" => "DATE".into(),
        t => {
            let declared = t.strip_prefix("string[").and_then(|s| s.strip_suffix(']')).and_then(|n| n.parse::<usize>().ok());
            let longest = rel.rows.iter().map(|r| r[col].to_string().chars().count()).max().unwrap_or(0);
            format!("VARCHAR({})", declared.unwrap_or(255).max(longest).max(1))
        }
    }
}

fn sql_ident(name: &str) -> String {
    let plain = name.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if plain { name.to_string() } else { format!("\"{}\"", name.replace('"', "\"\"")) }
}

fn sql_value(v: &Value) -> String {
    match v {
        Value::Int(i) => i.to_string(),
        Value::Real(f) if f.is_finite() => format!("{f:?}"),
        Value::Real(_) => "NULL".into(),
        Value::Str(s) => format!("'{}'", s.replace('\'', "''")),
    }
}

/// An SQL script (CREATE TABLE + INSERT) for the derived relations. Each
/// table gets a `dlq_level` column with the step that derived the fact.
pub fn to_sql(relations: &[RelationView]) -> String {
    let mut s = String::from("-- DLQ model\n");
    for r in relations.iter().filter(|r| !r.ext) {
        let cols: Vec<String> = r.columns.iter().zip(&r.types).enumerate().map(|(i, (c, t))| format!("{} {}", sql_ident(c), sql_type(t, r, i))).collect();
        let _ = writeln!(s, "\nCREATE TABLE {} ({}, dlq_level INTEGER);", sql_ident(&r.name), cols.join(", "));
        for (row, step) in r.rows.iter().zip(&r.steps) {
            let vals: Vec<String> = row.iter().map(sql_value).collect();
            let _ = writeln!(s, "INSERT INTO {} VALUES ({}, {step});", sql_ident(&r.name), vals.join(", "));
        }
    }
    s
}

/// One relation as CSV with a header row.
pub fn to_csv(r: &RelationView) -> String {
    fn cell(t: &str) -> String {
        if t.contains([',', '"', '\n', '\r']) { format!("\"{}\"", t.replace('"', "\"\"")) } else { t.to_string() }
    }
    let mut s = r.columns.iter().map(|c| cell(c)).collect::<Vec<_>>().join(",");
    s.push('\n');
    for row in &r.rows {
        s.push_str(&row.iter().map(|v| cell(&v.to_string())).collect::<Vec<_>>().join(","));
        s.push('\n');
    }
    s
}
