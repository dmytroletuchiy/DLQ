//! WebAssembly entry points for the browser IDE.
//!
//! A small C ABI instead of a bindings generator: the page copies bytes into
//! a buffer from `dlq_alloc`, calls a function, and reads the JSON it returns
//! (the returned length, at `dlq_out_ptr`).

use std::cell::RefCell;

use dlq_core::{ExtTable, Options, RunMode, data, graph, json, run, sqlite};

thread_local! {
    static OUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static DATA: RefCell<Vec<ExtTable>> = const { RefCell::new(Vec::new()) };
}

fn put(text: String) -> usize {
    let bytes = text.into_bytes();
    let n = bytes.len();
    OUT.with(|o| *o.borrow_mut() = bytes);
    n
}

/// Allocates `len` bytes for the caller to fill.
#[unsafe(no_mangle)]
pub extern "C" fn dlq_alloc(len: usize) -> *mut u8 {
    let mut v = Vec::<u8>::with_capacity(len.max(1));
    let p = v.as_mut_ptr();
    std::mem::forget(v);
    p
}

/// Frees a buffer from `dlq_alloc`.
///
/// # Safety
/// `ptr` must come from `dlq_alloc(len)` with the same `len`, freed once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dlq_free(ptr: *mut u8, len: usize) {
    drop(unsafe { Vec::from_raw_parts(ptr, 0, len.max(1)) });
}

/// Runs the program in `ptr[..len]`. `mode`: 0 compute, 1 check only,
/// 2 search, 3 stable search; plus 4 to include the SQL export, plus 8 to
/// only analyse (in the chosen mode), plus 16 to include the program graphs,
/// plus 32 to include the search's trace (the order it went in).
/// Returns the length of the JSON outcome, readable at `dlq_out_ptr()`.
///
/// # Safety
/// `ptr[..len]` must be readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dlq_run(ptr: *const u8, len: usize, mode: u32, max_steps: u32) -> usize {
    let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
    let src = String::from_utf8_lossy(bytes);
    let defaults = Options::default();
    let opts = Options {
        analyze_only: mode & 3 == 1 || mode & 8 != 0,
        mode: match mode & 3 {
            2 => RunMode::Search,
            3 => RunMode::SearchStable,
            _ => RunMode::Compute,
        },
        max_steps: if max_steps > 0 { max_steps } else { defaults.max_steps },
        data: DATA.with(|d| d.borrow().clone()),
        graphs: mode & 16 != 0,
        trace: mode & 32 != 0,
        ..defaults
    };
    let outcome = run(&src, &opts);
    let sql = (mode & 4 != 0 && outcome.ran).then(|| {
        let derived = match outcome.models.first() {
            Some(m) => m.relations.clone(),
            None => outcome.relations.iter().filter(|r| !r.ext).cloned().collect(),
        };
        data::to_sql(&derived)
    });
    put(json::to_json(&src, &outcome, sql.as_deref()))
}

/// Adds a data file (`name` is the file name; `.csv`/`.tsv` text or a SQLite
/// database). Returns the length of a JSON report at `dlq_out_ptr()`.
///
/// # Safety
/// `name_ptr[..name_len]` and `ptr[..len]` must be readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dlq_data_add(name_ptr: *const u8, name_len: usize, ptr: *const u8, len: usize) -> usize {
    let name = String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(name_ptr, name_len) }).into_owned();
    let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
    let lower = name.to_ascii_lowercase();
    let stem = name.rsplit_once('.').map_or(name.as_str(), |(s, _)| s).to_string();
    let result = if bytes.starts_with(b"SQLite format 3\0") {
        sqlite::read_tables(bytes, &name)
    } else if lower.ends_with(".csv") || lower.ends_with(".tsv") || lower.ends_with(".txt") {
        ExtTable::from_csv(&stem, &name, &String::from_utf8_lossy(bytes)).map(|t| vec![t])
    } else {
        Err("unknown data format (expected .csv, .tsv or a SQLite database)".to_string())
    };
    let text = match result {
        Ok(tables) => {
            let list: Vec<String> = tables.iter().map(|t| format!("{{\"name\":\"{}\",\"rows\":{}}}", t.name.replace(['"', '\\'], "_"), t.rows.len())).collect();
            DATA.with(|d| d.borrow_mut().extend(tables));
            format!("{{\"ok\":true,\"tables\":[{}]}}", list.join(","))
        }
        Err(e) => format!("{{\"ok\":false,\"message\":\"{}: {}\"}}", name.replace(['"', '\\'], "_"), e.replace(['"', '\\'], "'")),
    };
    put(text)
}

/// Lays out a graph given in the line format of `graph::parse_text` (the
/// IDE's derivation trees). Returns the length of a JSON rendering
/// (`{kind, title, svg, dot, nodes}` or `{error}`) at `dlq_out_ptr()`.
///
/// # Safety
/// `ptr[..len]` must be readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dlq_render(ptr: *const u8, len: usize) -> usize {
    let text = String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(ptr, len) });
    match graph::parse_text(&text) {
        Ok(g) => {
            let mut s = String::new();
            json::graph(&mut s, &graph::render(&g, None));
            put(s)
        }
        Err(e) => put(format!("{{\"error\":\"{}\"}}", e.replace(['"', '\\'], "'"))),
    }
}

/// The default graph colours, to make a downloaded SVG self-contained
/// (`layout::standalone`). Returns the SVG's length at `dlq_out_ptr()`.
///
/// # Safety
/// `ptr[..len]` must be readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dlq_standalone_svg(ptr: *const u8, len: usize) -> usize {
    let svg = String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(ptr, len) });
    put(dlq_core::layout::standalone(&svg))
}

/// The outline of the program in `ptr[..len]` (predicates, facts with their
/// positions, sections) for the Data tab. Returns the JSON's length at `dlq_out_ptr()`.
///
/// # Safety
/// `ptr[..len]` must be readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dlq_outline(ptr: *const u8, len: usize) -> usize {
    let src = String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(ptr, len) });
    put(dlq_core::outline::outline(&src))
}

/// The loaded data tables (at most 1000 rows each) as JSON at `dlq_out_ptr()`.
#[unsafe(no_mangle)]
pub extern "C" fn dlq_data_list() -> usize {
    let json = DATA.with(|d| dlq_core::outline::tables_json(&d.borrow(), 1000));
    put(json)
}

/// Forgets all data files.
#[unsafe(no_mangle)]
pub extern "C" fn dlq_data_clear() {
    DATA.with(|d| d.borrow_mut().clear());
}

#[unsafe(no_mangle)]
pub extern "C" fn dlq_out_ptr() -> *const u8 {
    OUT.with(|o| o.borrow().as_ptr())
}
