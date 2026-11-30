//! The outline of a program for editors: its predicates with their columns,
//! its facts with their positions, and its sections. The IDE's Data tab
//! shows the facts as tables and writes edits back into the text.

use std::fmt::Write;

use crate::ast::{Expr, Program};
use crate::data::ExtTable;
use crate::diag::{LineIndex, Span};
use crate::value::Value;
use crate::{lexer, parser};

/// The outline as JSON:
/// `{preds: [{name, ext, fields: [{name, type}], line, col}],
///   facts: [{pred, cells: [{text, value}], start: [line, col], end: [line, col]}],
///   sections: [{name, start: [line, col], end: [line, col]}]}`.
/// A cell's `value` is the constant it denotes, or null for an expression
/// (whose source `text` is kept as written).
pub fn outline(src: &str) -> String {
    let mut diags = Vec::new();
    let tokens = lexer::lex(src, &mut diags);
    let prog = parser::parse(&tokens, &mut diags);
    to_json(src, &prog)
}

fn to_json(src: &str, prog: &Program) -> String {
    let lines = LineIndex::new(src);
    let at = |offset: usize| {
        let (l, c) = lines.line_col(offset);
        format!("[{l},{c}]")
    };
    let mut s = String::from("{\"preds\":[");
    for (i, d) in prog.decls.iter().enumerate() {
        comma(&mut s, i);
        s.push_str("{\"name\":");
        string(&mut s, &d.name);
        let (l, c) = lines.line_col(d.span.start);
        let _ = write!(s, ",\"ext\":{},\"line\":{l},\"col\":{c},\"fields\":[", d.ext);
        for (j, f) in d.fields.iter().enumerate() {
            comma(&mut s, j);
            s.push_str("{\"name\":");
            string(&mut s, &f.name);
            s.push_str(",\"type\":");
            string(&mut s, &f.ty.name());
            s.push('}');
        }
        s.push_str("]}");
    }
    s.push_str("],\"facts\":[");
    for (i, (a, span)) in prog.facts.iter().zip(&prog.fact_spans).enumerate() {
        comma(&mut s, i);
        s.push_str("{\"pred\":");
        string(&mut s, &a.name);
        s.push_str(",\"cells\":[");
        for (j, e) in a.args.iter().enumerate() {
            comma(&mut s, j);
            s.push_str("{\"text\":");
            string(&mut s, src.get(e.span().start..e.span().end).unwrap_or(""));
            s.push_str(",\"value\":");
            match constant(e) {
                Some(v) => value(&mut s, &v),
                None => s.push_str("null"),
            }
            s.push('}');
        }
        let _ = write!(s, "],\"start\":{},\"end\":{}}}", at(span.start), at(span.end));
    }
    s.push_str("],\"sections\":[");
    for (i, sec) in prog.sections.iter().enumerate() {
        comma(&mut s, i);
        s.push_str("{\"name\":");
        string(&mut s, &sec.name);
        let _ = write!(s, ",\"start\":{},\"end\":{}}}", at(sec.keyword.start), at(Span::new(sec.end, sec.end).start));
    }
    s.push_str("]}");
    s
}

/// The value of a literal argument (a number, a string, a negative number).
fn constant(e: &Expr) -> Option<Value> {
    match e {
        Expr::Int(i, _) => Some(Value::Int(*i)),
        Expr::Real(f, _) => Some(Value::real(*f)),
        Expr::Str(t, _) => Some(Value::str(t)),
        Expr::Neg(x, _) => match constant(x)? {
            Value::Int(i) => i.checked_neg().map(Value::Int),
            Value::Real(f) => Some(Value::real(-f)),
            Value::Str(_) => None,
        },
        _ => None,
    }
}

/// Loaded data tables as JSON: `[{name, source, columns, rows, total, notes}]`
/// (at most `limit` rows each).
pub fn tables_json(tables: &[ExtTable], limit: usize) -> String {
    let mut s = String::from("[");
    for (i, t) in tables.iter().enumerate() {
        comma(&mut s, i);
        s.push_str("{\"name\":");
        string(&mut s, &t.name);
        s.push_str(",\"source\":");
        string(&mut s, &t.source);
        s.push_str(",\"columns\":");
        match &t.columns {
            Some(cols) => {
                s.push('[');
                for (j, c) in cols.iter().enumerate() {
                    comma(&mut s, j);
                    string(&mut s, c);
                }
                s.push(']');
            }
            None => s.push_str("null"),
        }
        let _ = write!(s, ",\"total\":{},\"rows\":[", t.rows.len());
        for (j, row) in t.rows.iter().take(limit).enumerate() {
            comma(&mut s, j);
            s.push('[');
            for (k, v) in row.iter().enumerate() {
                comma(&mut s, k);
                value(&mut s, v);
            }
            s.push(']');
        }
        s.push_str("],\"notes\":[");
        for (j, n) in t.notes.iter().enumerate() {
            comma(&mut s, j);
            string(&mut s, n);
        }
        s.push_str("]}");
    }
    s.push(']');
    s
}

fn comma(s: &mut String, i: usize) {
    if i > 0 {
        s.push(',');
    }
}

fn value(s: &mut String, v: &Value) {
    match v {
        Value::Int(i) => {
            let _ = write!(s, "{i}");
        }
        Value::Real(f) if f.is_finite() => {
            let _ = write!(s, "{f:?}");
        }
        Value::Real(_) => s.push_str("null"),
        Value::Str(t) => string(s, t),
    }
}

fn string(s: &mut String, text: &str) {
    s.push('"');
    for ch in text.chars() {
        match ch {
            '"' => s.push_str("\\\""),
            '\\' => s.push_str("\\\\"),
            '\n' => s.push_str("\\n"),
            '\r' => s.push_str("\\r"),
            '\t' => s.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(s, "\\u{:04x}", c as u32);
            }
            c => s.push(c),
        }
    }
    s.push('"');
}
