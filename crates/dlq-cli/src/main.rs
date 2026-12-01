//! `dlq <file.dlq> [options]` — see `dlq --help`.

use std::path::Path;
use std::process::ExitCode;
use std::time::Instant;

use dlq_core::data::{self, ExtTable};
use dlq_core::diag::{LineIndex, Severity};
use dlq_core::value::Value;
use dlq_core::{AnswerView, Options, RelationView, RunMode, graph, json, layout, run, sqlite};

const USAGE: &str = "usage: dlq <file.dlq> [options]
  --check            parse and analyse only
  --search           model search: every derivation order (models up to renumbering)
  --stable           model search, keeping only outcomes where every ~{..} still holds at the end
  --data PATH        facts for ext predicates: a .csv file (named after its predicate),
                     a SQLite database (.db/.sqlite/.sqlite3), or a folder of them; repeatable
  --export-sql FILE  write the derived relations as an SQL script (CREATE TABLE + INSERT)
  --export-csv DIR   write each derived relation as DIR/<name>.csv
  --graphs DIR       write the program graphs and the derivation graph as .dot and .svg
  --all              print every relation even when the program has a goal
  --json             print the outcome as JSON
  --trace            with --json and a search: include the order the search went in
  --max-steps N      steps per stratum (default 10000)
  --max-facts N      facts (default 1000000)
  --max-models N     models the search collects (default 50)
  --max-states N     states the search expands (default 200000)
  --max-depth N      facts one derivation order of the search may derive (default 1000)";

struct Cli {
    opts: Options,
    file: String,
    as_json: bool,
    all: bool,
    export_sql: Option<String>,
    export_csv: Option<String>,
    graphs: Option<String>,
}

fn parse_args() -> Result<Option<Cli>, String> {
    let mut opts = Options::default();
    let (mut file, mut as_json, mut all, mut export_sql, mut export_csv, mut graphs) = (None, false, false, None, None, None);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut value = || args.next().ok_or_else(|| format!("{a} needs a value"));
        match a.as_str() {
            "--check" => opts.analyze_only = true,
            "--search" => opts.mode = RunMode::Search,
            "--stable" => opts.mode = RunMode::SearchStable,
            "--json" => as_json = true,
            "--trace" => opts.trace = true,
            "--all" => all = true,
            "--data" => opts.data.extend(load_data(Path::new(&value()?))?),
            "--export-sql" => export_sql = Some(value()?),
            "--export-csv" => export_csv = Some(value()?),
            "--graphs" => {
                graphs = Some(value()?);
                opts.graphs = true;
            }
            "--max-steps" | "--max-facts" | "--max-models" | "--max-states" | "--max-depth" => {
                let n: usize = value()?.parse().map_err(|_| format!("{a} needs a number"))?;
                match a.as_str() {
                    "--max-steps" => opts.max_steps = n.min(u32::MAX as usize) as u32,
                    "--max-facts" => opts.max_facts = n,
                    "--max-models" => opts.max_models = n.max(1),
                    "--max-depth" => opts.max_depth = n.max(1),
                    _ => opts.max_states = n,
                }
            }
            "-h" | "--help" => return Ok(None),
            _ if file.is_none() && !a.starts_with('-') => file = Some(a),
            _ => return Err(format!("unexpected argument '{a}'")),
        }
    }
    let file = file.ok_or("no program file given")?;
    Ok(Some(Cli { opts, file, as_json, all, export_sql, export_csv, graphs }))
}

/// Reads a data file or every data file of a folder.
fn load_data(path: &Path) -> Result<Vec<ExtTable>, String> {
    if path.is_dir() {
        let mut entries: Vec<_> = std::fs::read_dir(path).map_err(|e| format!("{}: {e}", path.display()))?.filter_map(|e| e.ok().map(|e| e.path())).collect();
        entries.sort();
        let mut tables = Vec::new();
        for p in entries.iter().filter(|p| p.is_file() && kind(p).is_some()) {
            tables.extend(load_data(p)?);
        }
        return Ok(tables);
    }
    let source = path.file_name().map_or_else(|| path.display().to_string(), |n| n.to_string_lossy().into_owned());
    match kind(path) {
        Some(DataKind::Csv) => {
            let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
            let name = path.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
            Ok(vec![ExtTable::from_csv(&name, &source, &text).map_err(|e| format!("{source}: {e}"))?])
        }
        Some(DataKind::Sqlite) => {
            let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
            sqlite::read_tables(&bytes, &source).map_err(|e| format!("{source}: {e}"))
        }
        None => Err(format!("{source}: unknown data format (expected .csv, .tsv, .db, .sqlite or .sqlite3)")),
    }
}

enum DataKind {
    Csv,
    Sqlite,
}

fn kind(path: &Path) -> Option<DataKind> {
    match path.extension()?.to_string_lossy().to_ascii_lowercase().as_str() {
        "csv" | "tsv" | "txt" => Some(DataKind::Csv),
        "db" | "sqlite" | "sqlite3" | "db3" => Some(DataKind::Sqlite),
        _ => None,
    }
}

fn main() -> ExitCode {
    let cli = match parse_args() {
        Ok(Some(c)) => c,
        Ok(None) => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            eprintln!("{e}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let src = match std::fs::read_to_string(&cli.file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("cannot read {}: {e}", cli.file);
            return ExitCode::from(2);
        }
    };

    let t = Instant::now();
    let out = run(&src, &cli.opts);
    let elapsed = t.elapsed();

    let derived: Vec<RelationView> = match out.models.first() {
        Some(m) => m.relations.clone(),
        None => out.relations.iter().filter(|r| !r.ext).cloned().collect(),
    };
    if out.ran {
        if let Some(path) = &cli.export_sql {
            if let Err(e) = std::fs::write(path, data::to_sql(&derived)) {
                eprintln!("cannot write {path}: {e}");
            }
        }
        if let Some(dir) = &cli.export_csv {
            let _ = std::fs::create_dir_all(dir);
            for r in &derived {
                let path = Path::new(dir).join(format!("{}.csv", r.name));
                if let Err(e) = std::fs::write(&path, data::to_csv(r)) {
                    eprintln!("cannot write {}: {e}", path.display());
                }
            }
        }
    }

    if let Some(dir) = &cli.graphs {
        write_graphs(dir, &out, &derived);
    }

    if cli.as_json {
        println!("{}", json::to_json(&src, &out, None));
    } else {
        print_text(&cli, &src, &out, elapsed.as_secs_f64() * 1000.0);
    }

    if out.diagnostics.iter().any(|d| d.severity == Severity::Error) {
        ExitCode::from(2)
    } else if !out.violations.is_empty() || out.stopped.is_some() {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

/// Writes each program graph, and the derivation graph of the (first) model,
/// as `<kind>.dot` and `<kind>.svg`.
fn write_graphs(dir: &str, out: &dlq_core::Outcome, derived: &[RelationView]) {
    let _ = std::fs::create_dir_all(dir);
    let mut all: Vec<graph::Rendered> = out.graphs.clone();
    if out.ran {
        let rels: Vec<RelationView> = derived.iter().cloned().chain(out.relations.iter().filter(|r| r.ext).cloned()).collect();
        all.push(graph::render(&graph::derivation_graph(&rels, 400), None));
    }
    for g in &all {
        let base = Path::new(dir).join(g.kind.replace(':', "-"));
        for (ext, text) in [("dot", g.dot.clone()), ("svg", layout::standalone(&g.svg))] {
            let path = base.with_extension(ext);
            if let Err(e) = std::fs::write(&path, text) {
                eprintln!("cannot write {}: {e}", path.display());
            }
        }
    }
    eprintln!("{} graph(s) written to {dir}", all.len());
}

fn print_text(cli: &Cli, src: &str, out: &dlq_core::Outcome, ms: f64) {
    let lines = LineIndex::new(src);
    for d in &out.diagnostics {
        let (l, c) = lines.line_col(d.span.start);
        eprintln!("{}:{l}:{c}: {}: {}", cli.file, d.severity.as_str(), d.message);
    }
    if !out.ran {
        return;
    }
    let strata: Vec<String> = out.strata.iter().map(|s| s.join(", ")).collect();
    println!("strata: {}", strata.join(" -> "));
    println!();
    let has_goal = !out.answers.is_empty() || out.models.iter().any(|m| !m.answers.is_empty());
    let show = |rels: &[RelationView], answers: &[AnswerView]| {
        for a in answers {
            print_table(&a.goal, &a.columns, &a.rows, None);
        }
        if !has_goal || cli.all {
            for r in rels.iter().filter(|r| !r.ext) {
                print_table(&r.name, &r.columns, &r.rows, Some(&r.steps));
            }
        }
    };
    if let Some(st) = &out.search {
        for (i, m) in out.models.iter().enumerate() {
            println!("=== model {} of {}{}", i + 1, out.models.len(), cost_text(&m.cost));
            show(&m.relations, &m.answers);
        }
        println!(
            "search: {} model(s), {} state(s), {} leaf(s); rejected by restrictions {}, by persistence {}{}{}",
            out.models.len(),
            st.states,
            st.leaves,
            st.rejected_by_restrictions,
            st.rejected_by_persistence,
            if st.costlier > 0 { format!("; {} costlier model(s) dropped", st.costlier) } else { String::new() },
            if st.complete { "" } else { " (incomplete)" }
        );
    } else {
        show(&out.relations, &out.answers);
        println!("{} steps, {} facts{}", out.steps, out.facts, cost_text(&out.cost));
    }
    if let Some(m) = &out.stopped {
        println!("{m}");
    }
    for v in &out.violations {
        println!("restriction violated: {v}");
    }
    println!("{ms:.1} ms");
}

/// `, cost 0 at level 2, 6 at level 1`, or nothing without weak constraints.
fn cost_text(cost: &[(i64, i64)]) -> String {
    if cost.is_empty() {
        return String::new();
    }
    let parts: Vec<String> = cost.iter().map(|(l, w)| format!("{w} at level {l}")).collect();
    format!(", cost {}", parts.join(", "))
}

fn print_table(title: &str, columns: &[String], rows: &[Vec<Value>], steps: Option<&Vec<u32>>) {
    println!("{title} ({} rows)", rows.len());
    if rows.is_empty() {
        println!();
        return;
    }
    let head = steps.map(|_| "step".to_string()).into_iter().chain(columns.iter().cloned()).collect();
    let mut table: Vec<Vec<String>> = vec![head];
    for (i, row) in rows.iter().enumerate() {
        let cells = row.iter().map(|v| match v {
            Value::Str(s) => format!("'{s}'"),
            other => other.to_string(),
        });
        table.push(steps.map(|s| s[i].to_string()).into_iter().chain(cells).collect());
    }
    let widths: Vec<usize> = (0..table[0].len()).map(|c| table.iter().map(|row| row[c].chars().count()).max().unwrap_or(0)).collect();
    for (i, row) in table.iter().enumerate() {
        let line: Vec<String> = row.iter().zip(&widths).map(|(cell, w)| format!("{cell:<w$}")).collect();
        println!("  {}", line.join("  ").trim_end());
        if i == 0 {
            let rule: Vec<String> = widths.iter().map(|w| "-".repeat(*w)).collect();
            println!("  {}", rule.join("  "));
        }
    }
    println!();
}
