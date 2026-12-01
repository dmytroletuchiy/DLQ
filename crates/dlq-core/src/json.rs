//! JSON form of an [`Outcome`] (for the browser IDE and `dlq --json`).

use std::fmt::Write;

use crate::diag::LineIndex;
use crate::eval::{AnswerView, Outcome, RelationView, SearchTrace, TraceEvent};
use crate::graph::Rendered;
use crate::value::Value;

/// `sql`: an SQL script to include (the export), if any.
pub fn to_json(src: &str, o: &Outcome, sql: Option<&str>) -> String {
    let lines = LineIndex::new(src);
    let mut s = String::with_capacity(4096);
    let _ = write!(s, "{{\"ok\":{},\"ran\":{},\"steps\":{},\"facts\":{},\"stopped\":", !o.has_errors(), o.ran, o.steps, o.facts);
    opt_string(&mut s, o.stopped.as_deref());

    s.push_str(",\"diagnostics\":[");
    for (i, d) in o.diagnostics.iter().enumerate() {
        comma(&mut s, i);
        let (l1, c1) = lines.line_col(d.span.start);
        let (l2, c2) = lines.line_col(d.span.end);
        let _ = write!(s, "{{\"severity\":\"{}\",\"line\":{l1},\"col\":{c1},\"endLine\":{l2},\"endCol\":{c2},\"message\":", d.severity.as_str());
        string(&mut s, &d.message);
        s.push('}');
    }

    s.push_str("],\"strata\":[");
    for (i, st) in o.strata.iter().enumerate() {
        comma(&mut s, i);
        string_array(&mut s, st);
    }
    s.push_str("],\"violations\":");
    string_array(&mut s, &o.violations);
    s.push_str(",\"relations\":");
    relations(&mut s, &o.relations);
    s.push_str(",\"answers\":");
    answers(&mut s, &o.answers);

    s.push_str(",\"models\":[");
    for (i, m) in o.models.iter().enumerate() {
        comma(&mut s, i);
        s.push_str("{\"relations\":");
        relations(&mut s, &m.relations);
        s.push_str(",\"answers\":");
        answers(&mut s, &m.answers);
        s.push_str(",\"cost\":");
        cost(&mut s, &m.cost);
        s.push('}');
    }
    s.push_str("],\"cost\":");
    cost(&mut s, &o.cost);
    s.push_str(",\"search\":");
    match &o.search {
        Some(st) => {
            let _ = write!(
                s,
                "{{\"states\":{},\"leaves\":{},\"rejectedByRestrictions\":{},\"rejectedByPersistence\":{},\"costlier\":{},\"complete\":{}}}",
                st.states, st.leaves, st.rejected_by_restrictions, st.rejected_by_persistence, st.costlier, st.complete
            );
        }
        None => s.push_str("null"),
    }
    s.push_str(",\"trace\":");
    match &o.trace {
        Some(t) => trace(&mut s, t),
        None => s.push_str("null"),
    }
    s.push_str(",\"rules\":[");
    for (i, r) in o.rules.iter().enumerate() {
        comma(&mut s, i);
        let (l, c) = lines.line_col(r.span.start);
        let (el, ec) = lines.line_col(r.span.end);
        s.push_str("{\"label\":");
        string(&mut s, &r.label);
        let _ = write!(s, ",\"line\":{l},\"col\":{c},\"endLine\":{el},\"endCol\":{ec},\"text\":");
        string(&mut s, &r.text);
        s.push('}');
    }
    s.push_str("],\"graphs\":[");
    for (i, g) in o.graphs.iter().enumerate() {
        comma(&mut s, i);
        graph(&mut s, g);
    }
    s.push_str("],\"sql\":");
    opt_string(&mut s, sql);
    s.push('}');
    s
}

/// A rendered graph: `{kind, title, svg, dot, nodes: [{id, line, col, endLine, endCol}]}`.
pub fn graph(s: &mut String, g: &Rendered) {
    s.push_str("{\"kind\":");
    string(s, &g.kind);
    s.push_str(",\"title\":");
    string(s, &g.title);
    s.push_str(",\"svg\":");
    string(s, &g.svg);
    s.push_str(",\"dot\":");
    string(s, &g.dot);
    s.push_str(",\"nodes\":[");
    for (i, (id, at)) in g.nodes.iter().enumerate() {
        comma(s, i);
        s.push_str("{\"id\":");
        string(s, id);
        match at {
            Some(((l, c), (el, ec))) => {
                let _ = write!(s, ",\"line\":{l},\"col\":{c},\"endLine\":{el},\"endCol\":{ec}}}");
            }
            None => s.push('}'),
        }
    }
    s.push_str("]}");
}

/// The search's film: `{truncated, events: [{op, depth, ..}]}`, an event being
/// `fire` (pred, row), `seen`, `model` (index, new, cost), `restriction` (message)
/// or `persistence` (rule).
fn trace(s: &mut String, t: &SearchTrace) {
    let _ = write!(s, "{{\"truncated\":{},\"events\":[", t.truncated);
    for (i, e) in t.events.iter().enumerate() {
        comma(s, i);
        match e {
            TraceEvent::Fire { depth, pred, row } => {
                let _ = write!(s, "{{\"op\":\"fire\",\"depth\":{depth},\"pred\":");
                string(s, pred);
                s.push_str(",\"row\":[");
                for (k, v) in row.iter().enumerate() {
                    comma(s, k);
                    value(s, v);
                }
                s.push_str("]}");
            }
            TraceEvent::Seen { depth } => {
                let _ = write!(s, "{{\"op\":\"seen\",\"depth\":{depth}}}");
            }
            TraceEvent::Model { depth, index, new, cost: c } => {
                let _ = write!(s, "{{\"op\":\"model\",\"depth\":{depth},\"index\":{index},\"new\":{new},\"cost\":");
                cost(s, c);
                s.push('}');
            }
            TraceEvent::Restriction { depth, message } => {
                let _ = write!(s, "{{\"op\":\"restriction\",\"depth\":{depth},\"message\":");
                string(s, message);
                s.push('}');
            }
            TraceEvent::Persistence { depth, rule } => {
                let _ = write!(s, "{{\"op\":\"persistence\",\"depth\":{depth},\"rule\":{rule}}}");
            }
        }
    }
    s.push_str("]}");
}

/// The weak constraints' cost: `[{level, weight}]`, the highest level first.
fn cost(s: &mut String, c: &[(i64, i64)]) {
    s.push('[');
    for (i, (level, weight)) in c.iter().enumerate() {
        comma(s, i);
        let _ = write!(s, "{{\"level\":{level},\"weight\":{weight}}}");
    }
    s.push(']');
}

fn comma(s: &mut String, i: usize) {
    if i > 0 {
        s.push(',');
    }
}

fn relations(s: &mut String, rels: &[RelationView]) {
    s.push('[');
    for (i, r) in rels.iter().enumerate() {
        comma(s, i);
        s.push_str("{\"name\":");
        string(s, &r.name);
        let _ = write!(s, ",\"ext\":{},\"columns\":", r.ext);
        string_array(s, &r.columns);
        s.push_str(",\"types\":");
        string_array(s, &r.types);
        s.push_str(",\"steps\":[");
        for (j, st) in r.steps.iter().enumerate() {
            comma(s, j);
            let _ = write!(s, "{st}");
        }
        s.push_str("],\"rows\":");
        rows(s, &r.rows);
        // how each row was derived: null, or [rule, relation, row, relation, row, ...]
        s.push_str(",\"from\":[");
        for (j, f) in r.from.iter().enumerate() {
            comma(s, j);
            match f {
                None => s.push_str("null"),
                Some((rule, src)) => {
                    let _ = write!(s, "[{rule}");
                    for (q, id) in src {
                        s.push(',');
                        string(s, q);
                        let _ = write!(s, ",{id}");
                    }
                    s.push(']');
                }
            }
        }
        s.push_str("]}");
    }
    s.push(']');
}

fn answers(s: &mut String, list: &[AnswerView]) {
    s.push('[');
    for (i, a) in list.iter().enumerate() {
        comma(s, i);
        s.push_str("{\"goal\":");
        string(s, &a.goal);
        s.push_str(",\"columns\":");
        string_array(s, &a.columns);
        s.push_str(",\"rows\":");
        rows(s, &a.rows);
        s.push('}');
    }
    s.push(']');
}

fn rows(s: &mut String, rows: &[Vec<Value>]) {
    s.push('[');
    for (j, row) in rows.iter().enumerate() {
        comma(s, j);
        s.push('[');
        for (k, v) in row.iter().enumerate() {
            comma(s, k);
            value(s, v);
        }
        s.push(']');
    }
    s.push(']');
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

fn string_array(s: &mut String, items: &[String]) {
    s.push('[');
    for (i, it) in items.iter().enumerate() {
        comma(s, i);
        string(s, it);
    }
    s.push(']');
}

fn opt_string(s: &mut String, v: Option<&str>) {
    match v {
        Some(t) => string(s, t),
        None => s.push_str("null"),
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
