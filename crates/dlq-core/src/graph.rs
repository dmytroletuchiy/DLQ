//! Graph models of a DLQ program (dissertation, chapter 3) and of the
//! derivations in a model, with output as SVG (our own layout, see
//! [`crate::layout`]) and as DOT for Graphviz.
//!
//! * `pdg` — predicate dependencies (Fig. 3.1 and the dlqW client): an
//!   attributive is a node of its own, named as in the dissertation
//!   (`a`, `p` partial, `n` negated, rule number and Dewey position);
//! * `goa` — relations and rules (Fig. 3.2), with each rule's evaluation plan;
//! * `gza` — argument dependencies (Fig. 3.6), function-term cycles in bold;
//! * `vars:Rn` — the variable dependencies of rule n (Fig. 3.5);
//! * `derivation` — which facts derived which.

use std::collections::HashMap;
use std::fmt::Write;

use crate::ast::*;
use crate::compile::{Cmp, Compiled, argument_graph, head_has_agg};
use crate::diag::{LineIndex, Span};
use crate::eval::RelationView;
use crate::layout;
use crate::value::Value;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    Ellipse,
    Box,
    Round,
}

/// `Down`: edges point down the page; `Up`: up (data flowing upward, as in Fig. 3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Down,
    Up,
}

#[derive(Clone, Debug)]
pub struct Node {
    pub id: String,
    /// May span several lines (`\n`).
    pub label: String,
    pub shape: Shape,
    /// Style classes, space separated (e.g. `ext`, `attr partial`).
    pub class: String,
    /// Tooltip.
    pub title: String,
    pub span: Option<Span>,
    /// Stratum (colour group).
    pub group: Option<usize>,
}

#[derive(Clone, Debug)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    pub label: String,
    pub class: String,
}

#[derive(Clone, Debug)]
pub struct Graph {
    pub kind: String,
    pub title: String,
    pub direction: Direction,
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
    /// Names of the colour groups.
    pub groups: Vec<String>,
    index: HashMap<String, usize>,
}

impl Graph {
    pub fn new(kind: &str, title: &str, direction: Direction) -> Self {
        Graph { kind: kind.into(), title: title.into(), direction, nodes: Vec::new(), edges: Vec::new(), groups: Vec::new(), index: HashMap::new() }
    }

    /// Adds a node, or returns the existing one with this id.
    #[allow(clippy::too_many_arguments)]
    pub fn node(&mut self, id: &str, label: &str, shape: Shape, class: &str, title: &str, span: Option<Span>, group: Option<usize>) -> usize {
        if let Some(&i) = self.index.get(id) {
            return i;
        }
        self.index.insert(id.to_string(), self.nodes.len());
        self.nodes.push(Node { id: id.into(), label: label.into(), shape, class: class.into(), title: title.into(), span, group });
        self.nodes.len() - 1
    }

    pub fn find(&self, id: &str) -> Option<usize> {
        self.index.get(id).copied()
    }

    /// Adds an edge unless an identical one exists.
    pub fn edge(&mut self, from: usize, to: usize, label: &str, class: &str) {
        if !self.edges.iter().any(|e| e.from == from && e.to == to && e.label == label && e.class == class) {
            self.edges.push(Edge { from, to, label: label.into(), class: class.into() });
        }
    }
}

/// A graph ready to show: SVG (own layout), DOT, and where each node is defined.
#[derive(Clone, Debug)]
pub struct Rendered {
    pub kind: String,
    pub title: String,
    pub svg: String,
    pub dot: String,
    /// (node id, line and column where its definition starts and ends).
    pub nodes: Vec<(String, Option<((usize, usize), (usize, usize))>)>,
}

pub fn render(g: &Graph, lines: Option<&LineIndex>) -> Rendered {
    let lay = layout::layout(g);
    Rendered {
        kind: g.kind.clone(),
        title: g.title.clone(),
        svg: layout::svg(g, &lay, lines, false),
        dot: dot(g),
        nodes: g.nodes.iter().map(|n| (n.id.clone(), n.span.and_then(|s| lines.map(|l| (l.line_col(s.start), l.line_col(s.end)))))).collect(),
    }
}

/// Source text of a span on one line, shortened to `max` characters.
pub fn snippet(src: &str, span: Span, max: usize) -> String {
    let text: String = src.get(span.start..span.end).unwrap_or("").split_whitespace().collect::<Vec<_>>().join(" ");
    if text.chars().count() > max { format!("{}…", text.chars().take(max).collect::<String>()) } else { text }
}

/// All program graphs. `sizes`: facts per predicate after a run.
pub fn program_graphs(prog: &Program, c: &Compiled, sizes: Option<&[usize]>, src: &str) -> Vec<Graph> {
    let mut out = vec![predicate_graph(prog, c, sizes, src), relation_rule_graph(prog, c, sizes, src), argument_dependency_graph(prog, c)];
    out.extend(prog.rules.iter().enumerate().map(|(i, r)| variable_graph(r, i, c)));
    out
}

struct Ctx<'a> {
    ids: HashMap<String, usize>,
    stratum: Vec<Option<usize>>,
    c: &'a Compiled,
    src: &'a str,
}

impl<'a> Ctx<'a> {
    fn new(c: &'a Compiled, src: &'a str) -> Self {
        let ids = c.preds.iter().enumerate().map(|(i, p)| (p.name.clone(), i)).collect();
        let mut stratum = vec![None; c.preds.len()];
        for (k, s) in c.strata.iter().enumerate() {
            for &p in &s.preds {
                stratum[p] = Some(k);
            }
        }
        Ctx { ids, stratum, c, src }
    }

    fn groups(&self) -> Vec<String> {
        self.c.strata.iter().enumerate().map(|(k, s)| format!("stratum {}: {}", k + 1, s.preds.iter().map(|&p| self.c.preds[p].name.as_str()).collect::<Vec<_>>().join(", "))).collect()
    }

    fn pred_node(&self, g: &mut Graph, p: usize, shape: Shape, sizes: Option<&[usize]>) -> usize {
        let info = &self.c.preds[p];
        let label = match sizes {
            Some(s) => format!("{}\n{}", info.name, s[p]),
            None => info.name.clone(),
        };
        let class = if info.ext { "ext" } else { "idb" };
        let title = format!("{}{}", snippet(self.src, info.span, 300), sizes.map_or(String::new(), |s| format!(" — {} fact(s)", s[p])));
        g.node(&info.name, &label, shape, class, &title, Some(info.span), self.stratum[p])
    }

    /// Does a conjunction read a predicate of stratum `k`?
    fn reads(&self, lits: &[Literal], k: Option<usize>) -> bool {
        k.is_some()
            && lits.iter().any(|l| match l {
                Literal::Atom(a) => self.ids.get(&a.name).is_some_and(|&p| self.stratum[p] == k),
                Literal::Attr(at) => self.reads(&at.body, k),
            })
    }
}

fn attr_class(ctx: &Ctx, at: &Attr, head: usize) -> &'static str {
    if at.partial {
        "partial"
    } else if ctx.reads(&at.body, ctx.stratum[head]) {
        "cyclic"
    } else {
        "full"
    }
}

fn predicate_graph(prog: &Program, c: &Compiled, sizes: Option<&[usize]>, src: &str) -> Graph {
    let ctx = Ctx::new(c, src);
    let mut g = Graph::new("pdg", "Predicate dependencies", Direction::Down);
    g.groups = ctx.groups();
    for p in 0..c.preds.len() {
        ctx.pred_node(&mut g, p, Shape::Ellipse, sizes);
    }
    for (ri, r) in prog.rules.iter().enumerate() {
        let Some(&h) = ctx.ids.get(&r.head.name) else { continue };
        let agg = head_has_agg(&r.head);
        pdg_walk(&ctx, &mut g, h, h, &r.body, &(ri + 1).to_string(), agg);
    }
    g
}

fn pdg_walk(ctx: &Ctx, g: &mut Graph, head: usize, parent: usize, lits: &[Literal], number: &str, agg: bool) {
    let mut j = 0;
    for l in lits {
        match l {
            Literal::Atom(a) if Cmp::lookup(&a.name).is_some() => {}
            Literal::Atom(a) => {
                if let Some(&p) = ctx.ids.get(&a.name) {
                    if agg { g.edge(parent, p, "aggregate", "agg") } else { g.edge(parent, p, "", "pos") }
                }
            }
            Literal::Attr(at) => {
                let num = format!("{number}_{j}");
                j += 1;
                let name = format!("{}{}a_{num}", if at.negated { "n" } else { "" }, if at.partial { "p" } else { "" });
                let class = attr_class(ctx, at, head);
                let n = g.node(&name, &name, Shape::Round, &format!("attr {class}"), &snippet(ctx.src, at.span, 300), Some(at.span), ctx.stratum[head]);
                g.edge(parent, n, if at.negated { "not" } else { "" }, class);
                pdg_walk(ctx, g, head, n, &at.body, &num, false);
            }
        }
    }
}

fn relation_rule_graph(prog: &Program, c: &Compiled, sizes: Option<&[usize]>, src: &str) -> Graph {
    let ctx = Ctx::new(c, src);
    let mut g = Graph::new("goa", "Relations and rules", Direction::Up);
    g.groups = ctx.groups();
    for (ri, (r, cr)) in prog.rules.iter().zip(&c.rules).enumerate() {
        let plan = if cr.agg {
            "aggregate".to_string()
        } else if cr.deltas.is_empty() {
            "once".to_string()
        } else {
            format!("Δ × {}", cr.deltas.len())
        };
        let label = format!("R{}", ri + 1);
        let title = format!("{} — {}", snippet(src, cr.span, 300), match plan.as_str() {
            "once" => "fires at the first step of its stratum only".to_string(),
            "aggregate" => "groups all solutions once".to_string(),
            _ => format!("{} semi-naive pass(es) per step", cr.deltas.len()),
        });
        let rn = g.node(&label, &format!("{label}\n{plan}"), Shape::Round, "rule", &title, Some(cr.span), ctx.stratum[cr.pred]);
        let head = ctx.pred_node(&mut g, cr.pred, Shape::Box, sizes);
        g.edge(rn, head, "", "pos");
        goa_inputs(&ctx, &mut g, &r.body, rn, cr.pred, None, sizes);
    }
    for p in 0..c.preds.len() {
        ctx.pred_node(&mut g, p, Shape::Box, sizes);
    }
    g
}

fn goa_inputs(ctx: &Ctx, g: &mut Graph, lits: &[Literal], rule: usize, head: usize, outer: Option<&Attr>, sizes: Option<&[usize]>) {
    for l in lits {
        match l {
            Literal::Atom(a) if Cmp::lookup(&a.name).is_some() => {}
            Literal::Atom(a) => {
                let Some(&p) = ctx.ids.get(&a.name) else { continue };
                let n = ctx.pred_node(g, p, Shape::Box, sizes);
                match outer {
                    None => g.edge(n, rule, "", "pos"),
                    Some(at) => {
                        let label = match (at.negated, at.partial) {
                            (true, true) => "not yet",
                            (true, false) => "not",
                            (false, true) => "already",
                            (false, false) => "exists",
                        };
                        g.edge(n, rule, label, attr_class(ctx, at, head));
                    }
                }
            }
            Literal::Attr(at) => goa_inputs(ctx, g, &at.body, rule, head, Some(outer.unwrap_or(at)), sizes),
        }
    }
}

fn argument_dependency_graph(prog: &Program, c: &Compiled) -> Graph {
    let ids: HashMap<String, usize> = c.preds.iter().enumerate().map(|(i, p)| (p.name.clone(), i)).collect();
    let mut g = Graph::new("gza", "Argument dependencies", Direction::Down);
    let arcs = argument_graph(prog, &c.preds, &ids);
    let node = |g: &mut Graph, (p, col): (usize, usize), f: bool| {
        let info = &c.preds[p];
        let field = &info.fields[col];
        let id = format!("{}.{}", info.name, col + 1);
        let i = g.node(&id, &format!("⟨{}, {}⟩\n{}", info.name, col + 1, field.name), Shape::Round, "arg", &format!("argument {} ({}) of {}", col + 1, field.name, info.name), Some(field.span), None);
        if f && !g.nodes[i].class.contains(" fterm") {
            g.nodes[i].class.push_str(" fterm");
        }
        i
    };
    for a in &arcs {
        let from = node(&mut g, a.from, a.f && a.cyclic);
        let to = node(&mut g, a.to, false);
        let class = match (a.f, a.cyclic) {
            (true, true) => "fterm",
            (true, false) => "f",
            _ => "pos",
        };
        g.edge(from, to, if a.f { "f" } else { "" }, class);
    }
    g
}

fn variable_graph(r: &Rule, ri: usize, c: &Compiled) -> Graph {
    let label = format!("R{}", ri + 1);
    let mut g = Graph::new(&format!("vars:{label}"), &format!("Variable dependencies of {label}"), Direction::Down);
    let head_pred = c.preds.iter().find(|p| p.name == r.head.name);
    let mut body_vars = Vec::new();
    fn collect(lits: &[Literal], out: &mut Vec<String>) {
        for l in lits {
            match l {
                Literal::Atom(a) => a.args.iter().for_each(|e| e.vars(out)),
                Literal::Attr(at) => collect(&at.body, out),
            }
        }
    }
    collect(&r.body, &mut body_vars);
    // occurrences: (variable, node)
    let mut head_occ: Vec<(String, usize)> = Vec::new();
    for (col, e) in r.head.args.iter().enumerate() {
        let mut vs = Vec::new();
        e.vars(&mut vs);
        let fterm = !matches!(e, Expr::Var { .. });
        for v in vs.into_iter().filter(|v| !v.starts_with("_#")) {
            let fresh = head_pred.and_then(|p| p.fields.get(col)).is_some_and(|f| f.ty == Type::Counter) && !body_vars.contains(&v);
            let class = format!("head{}{}", if fterm { " fterm" } else { "" }, if fresh { " fresh" } else { "" });
            let title = if fresh { format!("{v}: a new counter value (an independent vertex)") } else { format!("{v} in argument {} of the head", col + 1) };
            let n = g.node(&format!("h{col}:{v}"), &format!("{v}\nhead {}({})", r.head.name, col + 1), Shape::Ellipse, &class, &title, Some(e.span()), None);
            head_occ.push((v, n));
        }
    }
    let mut body_occ: Vec<(String, usize)> = Vec::new();
    let mut order = 0;
    fn walk(lits: &[Literal], g: &mut Graph, occ: &mut Vec<(String, usize)>, order: &mut usize, depth: usize) {
        for l in lits {
            match l {
                Literal::Atom(a) => {
                    for (col, e) in a.args.iter().enumerate() {
                        let mut vs = Vec::new();
                        e.vars(&mut vs);
                        let fterm = !matches!(e, Expr::Var { .. });
                        for v in vs.into_iter().filter(|v| !v.starts_with("_#")) {
                            let class = format!("body{}{}", if fterm { " fterm" } else { "" }, if depth > 0 { " inattr" } else { "" });
                            let title = format!("{v} in argument {} of {}{}", col + 1, a.name, if depth > 0 { " (inside an attributive)" } else { "" });
                            let n = g.node(&format!("b{order}:{col}:{v}"), &format!("{v}\n{}({})", a.name, col + 1), Shape::Round, &class, &title, Some(e.span()), None);
                            occ.push((v, n));
                        }
                    }
                    *order += 1;
                }
                Literal::Attr(at) => walk(&at.body, g, occ, order, depth + 1),
            }
        }
    }
    walk(&r.body, &mut g, &mut body_occ, &mut order, 0);
    // Dependencies (Fig. 3.5): a head occurrence depends on the body occurrences
    // of its variable, which are chained in order of appearance (so the head
    // links to the first, and reaches the rest through the chain).
    for (v, h) in &head_occ {
        if let Some((_, b)) = body_occ.iter().find(|(w, _)| w == v) {
            g.edge(*h, *b, "", "pos");
        }
    }
    for (i, (v, a)) in body_occ.iter().enumerate() {
        if let Some((_, b)) = body_occ[i + 1..].iter().find(|(w, _)| w == v) {
            g.edge(*a, *b, "", "pos");
        }
    }
    g
}

/// A fact as text: `path(6, 1, 'a', 'b', 10)`.
pub fn fact_text(name: &str, row: &[Value]) -> String {
    let args: Vec<String> = row
        .iter()
        .map(|v| match v {
            Value::Str(s) => format!("'{s}'"),
            other => other.to_string(),
        })
        .collect();
    format!("{name}({})", args.join(", "))
}

/// Which facts derived which, over every derived fact (at most `limit` facts).
pub fn derivation_graph(rels: &[RelationView], limit: usize) -> Graph {
    let mut g = Graph::new("derivation", "Derivations", Direction::Up);
    let by_name: HashMap<&str, &RelationView> = rels.iter().map(|r| (r.name.as_str(), r)).collect();
    let fact = |g: &mut Graph, r: &RelationView, i: usize| {
        let class = if r.ext { "ext" } else if r.from[i].as_ref().is_some_and(|(_, src)| src.is_empty()) { "idb agg" } else { "idb" };
        g.node(&format!("{}#{i}", r.name), &fact_text(&r.name, &r.rows[i]), Shape::Box, class, &format!("step {}", r.steps[i]), None, None)
    };
    'all: for r in rels.iter().filter(|r| !r.ext) {
        for i in 0..r.rows.len() {
            if g.nodes.len() >= limit {
                break 'all;
            }
            let n = fact(&mut g, r, i);
            if let Some((rule, src)) = &r.from[i] {
                for (q, id) in src {
                    if let Some(qr) = by_name.get(q.as_str()).filter(|qr| *id < qr.rows.len()) {
                        let m = fact(&mut g, qr, *id);
                        g.edge(m, n, &format!("R{}", rule + 1), "pos");
                    }
                }
            }
        }
    }
    g
}

fn dot_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n")
}

/// The graph in Graphviz's DOT language.
pub fn dot(g: &Graph) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "digraph \"{}\" {{", dot_escape(&g.title));
    let _ = writeln!(s, "  rankdir={};", if g.direction == Direction::Down { "TB" } else { "BT" });
    s.push_str("  graph [fontname=\"Helvetica\", fontsize=11, nodesep=0.3, ranksep=0.5];\n");
    s.push_str("  node [fontname=\"Helvetica\", fontsize=11, style=filled, fillcolor=\"#ffffff\"];\n");
    s.push_str("  edge [fontname=\"Helvetica\", fontsize=10];\n");
    let node_line = |n: &Node| -> String {
        let shape = match n.shape {
            Shape::Ellipse => "shape=ellipse",
            Shape::Box => "shape=box",
            Shape::Round => "shape=box, style=\"rounded,filled\"",
        };
        let classes: Vec<&str> = n.class.split_whitespace().collect();
        let fill = if classes.contains(&"ext") {
            "#eeeeee"
        } else if classes.contains(&"rule") {
            "#f3f0ff"
        } else if classes.contains(&"attr") {
            "#fffaf0"
        } else {
            "#ffffff"
        };
        let pen = if classes.contains(&"fterm") { ", penwidth=2.5" } else { "" };
        format!("\"{}\" [label=\"{}\", {shape}, fillcolor=\"{fill}\", tooltip=\"{}\"{pen}];", dot_escape(&n.id), dot_escape(&n.label), dot_escape(&n.title))
    };
    for (k, name) in g.groups.iter().enumerate() {
        let members: Vec<&Node> = g.nodes.iter().filter(|n| n.group == Some(k)).collect();
        if members.is_empty() {
            continue;
        }
        let _ = writeln!(s, "  subgraph cluster_{k} {{\n    label=\"{}\"; style=\"rounded,dashed\"; color=\"#9a9a9a\"; fontcolor=\"#6b6b6b\";", dot_escape(name));
        for n in members {
            let _ = writeln!(s, "    {}", node_line(n));
        }
        s.push_str("  }\n");
    }
    for n in g.nodes.iter().filter(|n| n.group.is_none_or(|k| k >= g.groups.len())) {
        let _ = writeln!(s, "  {}", node_line(n));
    }
    for e in &g.edges {
        let style = match e.class.as_str() {
            "partial" => ", color=\"#0f766e\", fontcolor=\"#0f766e\", style=dashed",
            "full" => ", color=\"#c2410c\", fontcolor=\"#c2410c\"",
            "cyclic" => ", color=\"#c62828\", fontcolor=\"#c62828\", penwidth=2",
            "agg" => ", color=\"#7b3fb5\", fontcolor=\"#7b3fb5\"",
            "fterm" => ", penwidth=3",
            "f" => ", style=dashed",
            _ => "",
        };
        let label = if e.label.is_empty() { String::new() } else { format!("label=\"{}\"", dot_escape(&e.label)) };
        let sep = if label.is_empty() { style.trim_start_matches(", ") } else { style };
        let _ = writeln!(s, "  \"{}\" -> \"{}\" [{label}{sep}];", dot_escape(&g.nodes[e.from].id), dot_escape(&g.nodes[e.to].id));
    }
    s.push_str("}\n");
    s
}

/// Reads a graph in the line format the IDE sends (tab separated):
/// `G kind title U|D`, `N id label e|b|r class title`, `E from to label class`;
/// `\n` in a label is a line break.
pub fn parse_text(text: &str) -> Result<Graph, String> {
    let unesc = |s: &str| s.replace("\\n", "\n");
    let mut g = Graph::new("graph", "", Direction::Down);
    for (i, line) in text.lines().enumerate() {
        let f: Vec<&str> = line.split('\t').collect();
        let get = |k: usize| f.get(k).copied().unwrap_or("");
        match get(0) {
            "G" => {
                g.kind = get(1).into();
                g.title = get(2).into();
                g.direction = if get(3) == "U" { Direction::Up } else { Direction::Down };
            }
            "N" => {
                let shape = match get(3) {
                    "e" => Shape::Ellipse,
                    "r" => Shape::Round,
                    _ => Shape::Box,
                };
                g.node(get(1), &unesc(get(2)), shape, get(4), &unesc(get(5)), None, None);
            }
            "E" => {
                let (Some(a), Some(b)) = (g.find(get(1)), g.find(get(2))) else {
                    return Err(format!("line {}: an edge between unknown nodes", i + 1));
                };
                g.edge(a, b, &unesc(get(3)), get(4));
            }
            "" => {}
            other => return Err(format!("line {}: unknown record '{other}'", i + 1)),
        }
    }
    Ok(g)
}
