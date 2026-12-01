//! Name resolution, safety checks, stratification and query plans.
//!
//! Stratification: a positive atom or a partial attributive `{..}` adds an
//! ordinary dependency; a full attributive `[..]` (either sign) and the body
//! of a rule with an aggregate head add strict ones. Each strongly connected
//! component of the predicate graph is one stratum, evaluated in dependency
//! order. A strict dependency inside a cycle is an error when computing; in
//! search mode it is allowed and the attributive becomes *cyclic*: read as
//! "not yet" while deriving and required to hold in the final model.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet, VecDeque};

use crate::ast::*;
use crate::diag::{Diagnostic, Span, has_errors};
use crate::value::{Value, coerce, compare};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmp {
    Lt,
    Gt,
    Le,
    Ge,
    Eq,
    Ne,
}

impl Cmp {
    pub fn lookup(name: &str) -> Option<Cmp> {
        Some(match name {
            "lt" => Cmp::Lt,
            "gt" => Cmp::Gt,
            "le" => Cmp::Le,
            "ge" => Cmp::Ge,
            "eq" => Cmp::Eq,
            "ne" => Cmp::Ne,
            _ => return None,
        })
    }

    pub fn test(self, o: Ordering) -> bool {
        match self {
            Cmp::Lt => o == Ordering::Less,
            Cmp::Gt => o == Ordering::Greater,
            Cmp::Le => o != Ordering::Greater,
            Cmp::Ge => o != Ordering::Less,
            Cmp::Eq => o == Ordering::Equal,
            Cmp::Ne => o != Ordering::Equal,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Func {
    Abs,
    Min,
    Max,
    Mod,
    ToInt,
    ToReal,
    ToStr,
    Len,
    Concat,
}

impl Func {
    /// The function and its arity (`None`: any number of arguments).
    fn lookup(name: &str) -> Option<(Func, Option<usize>)> {
        Some(match name.to_ascii_lowercase().as_str() {
            "abs" => (Func::Abs, Some(1)),
            "min" => (Func::Min, Some(2)),
            "max" => (Func::Max, Some(2)),
            "mod" => (Func::Mod, Some(2)),
            "int" => (Func::ToInt, Some(1)),
            "real" => (Func::ToReal, Some(1)),
            "str" => (Func::ToStr, Some(1)),
            "len" => (Func::Len, Some(1)),
            "concat" => (Func::Concat, None),
            _ => return None,
        })
    }
}

/// Aggregate (grouping) functions; they may stand only as head arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AggKind {
    Count,
    Sum,
    Min,
    Max,
    Avg,
}

impl AggKind {
    pub fn lookup(name: &str, nargs: usize) -> Option<AggKind> {
        Some(match (name.to_ascii_lowercase().as_str(), nargs) {
            ("count", 0 | 1) => AggKind::Count,
            ("sum", 1) => AggKind::Sum,
            ("min", 1) => AggKind::Min,
            ("max", 1) => AggKind::Max,
            ("avg", 1) => AggKind::Avg,
            _ => return None,
        })
    }
}

/// A compiled expression over the variable slots of a rule.
#[derive(Clone, Debug)]
pub enum CExpr {
    Slot(usize),
    Const(Value),
    Neg(Box<CExpr>),
    Bin(BinOp, Box<CExpr>, Box<CExpr>),
    Call(Func, Vec<CExpr>),
}

/// What a scan does with one column of the scanned relation.
#[derive(Clone, Debug)]
pub enum ArgOp {
    /// Bound before the scan: part of the index key.
    Key(CExpr),
    /// First occurrence of a variable: bind it.
    Bind(usize),
    /// Repeated occurrence within the same atom: compare.
    Check(usize),
    Ignore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttrKind {
    /// `[..]` over lower strata.
    Full,
    /// `{..}`: the partial model.
    Partial,
    /// `[..]` inside a recursive cycle (search mode only).
    Cyclic,
}

#[derive(Clone, Debug)]
pub enum Step {
    /// `atom` is the ordinal of a top-level body atom (for delta modes).
    Scan { atom: Option<usize>, pred: usize, mask: u64, args: Vec<ArgOp> },
    Filter { cmp: Cmp, l: CExpr, r: CExpr },
    Bind { slot: usize, expr: CExpr },
    /// An attributive. `attr` is set for a top-level positive partial one over
    /// the rule's own stratum (its index among the body literals): such an
    /// attributive can become true later and has a delta pass of its own.
    Exists { negated: bool, kind: AttrKind, attr: Option<usize>, plan: Plan },
}

#[derive(Clone, Debug, Default)]
pub struct Plan {
    pub steps: Vec<Step>,
}

#[derive(Clone, Debug)]
pub enum HeadArg {
    /// A counter column filled with the next number.
    Fresh,
    Expr(CExpr),
    /// `count()` has no argument.
    Agg(AggKind, Option<CExpr>),
}

/// What makes a combination new in a semi-naive pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Delta {
    /// This top-level atom reads the previous step's facts.
    Atom(usize),
    /// This positive partial attributive has just become true.
    Attr(usize),
}

#[derive(Clone, Debug)]
pub struct CRule {
    pub pred: usize,
    pub head: Vec<HeadArg>,
    pub nslots: usize,
    /// Evaluates the rule over everything (first step of its stratum).
    pub full: Plan,
    pub deltas: Vec<(Delta, Plan)>,
    /// Per top-level atom: is its predicate in the head's stratum?
    pub same: Vec<bool>,
    /// Per top-level atom: its predicate (to record which facts derived a fact).
    pub atom_preds: Vec<usize>,
    /// The head has an aggregate: fires once, grouping all solutions.
    pub agg: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CRestriction {
    pub message: Option<CExpr>,
    pub nslots: usize,
    pub plan: Plan,
    pub span: Span,
}

/// A compiled weak constraint.
#[derive(Clone, Debug)]
pub struct CWeak {
    pub weight: CExpr,
    pub level: Option<CExpr>,
    /// The slots of the body's named variables: a way the body holds is one
    /// violation per distinct binding of them.
    pub keys: Vec<usize>,
    pub nslots: usize,
    pub plan: Plan,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CGoal {
    /// Named variables of the goal, in order of appearance.
    pub columns: Vec<String>,
    pub outputs: Vec<usize>,
    pub nslots: usize,
    pub plan: Plan,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct PredInfo {
    pub name: String,
    pub fields: Vec<Field>,
    pub ext: bool,
    pub span: Span,
}

impl PredInfo {
    /// Predicates with a counter column keep every derivation (no duplicate removal).
    pub fn bag(&self) -> bool {
        self.fields.iter().any(|f| f.ty == Type::Counter)
    }
}

#[derive(Clone, Debug)]
pub struct Stratum {
    pub preds: Vec<usize>,
    pub rules: Vec<usize>,
    /// The order of derivation matters here (a negated partial or cyclic
    /// attributive over the stratum itself): search branches on it.
    pub choice: bool,
}

#[derive(Clone, Debug)]
pub struct Compiled {
    pub preds: Vec<PredInfo>,
    pub facts: Vec<(usize, Vec<Value>)>,
    pub rules: Vec<CRule>,
    pub restrictions: Vec<CRestriction>,
    pub weaks: Vec<CWeak>,
    pub goals: Vec<CGoal>,
    /// Only the strata the goals (and restrictions) need, in order.
    pub strata: Vec<Stratum>,
    /// Indexes the plans look up: (predicate, mask of key columns).
    pub indexes: Vec<(usize, u64)>,
    /// Per predicate and column: false for counters and columns copied from
    /// them (compared "up to renumbering" by the search).
    pub canon: Vec<Vec<bool>>,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct CompileOptions {
    pub search: bool,
}

struct Edge {
    from: usize,
    to: usize,
    strict: bool,
    span: Span,
}

/// Compiles a parsed program; returns `None` when any error was reported
/// (including errors reported before, e.g. by the parser).
pub fn compile(prog: &Program, opts: CompileOptions, diags: &mut Vec<Diagnostic>) -> Option<Compiled> {
    let (preds, ids) = declare(prog, diags);
    let cx = Names { preds: &preds, ids: &ids };

    let facts: Vec<_> = prog.facts.iter().filter_map(|a| cx.fact(a, diags)).collect();

    let mut edges = Vec::new();
    let heads: Vec<Option<usize>> = prog
        .rules
        .iter()
        .map(|r| {
            let head = cx.head(&r.head, diags);
            cx.check_body(&r.body, head_has_agg(&r.head), head, &mut edges, diags);
            head
        })
        .collect();
    let mut needed_roots = Vec::new();
    for r in &prog.restrictions {
        let mut probe = Vec::new();
        cx.check_body(&r.body, false, None, &mut probe, diags);
        collect_preds(&r.body, &ids, &mut needed_roots);
    }
    for w in &prog.weaks {
        let mut probe = Vec::new();
        cx.check_body(&w.body, false, None, &mut probe, diags);
        collect_preds(&w.body, &ids, &mut needed_roots);
    }
    for g in &prog.goals {
        if let Some(p) = cx.pred(g, diags) {
            needed_roots.push(p);
        }
    }

    let mut defined: Vec<bool> = preds.iter().map(|p| p.ext).collect();
    facts.iter().for_each(|(p, _)| defined[*p] = true);
    // By name, so a head with a wrong arity does not also make its predicate "empty".
    prog.rules.iter().filter_map(|r| ids.get(&r.head.name)).for_each(|p| defined[*p] = true);
    for (p, info) in preds.iter().enumerate() {
        if !defined[p] {
            let msg = format!("'{}' has no facts and no rules, so it is always empty (declare it ext if its facts come from outside)", info.name);
            diags.push(Diagnostic::warning(info.span, msg));
        }
    }

    let comp = components(preds.len(), edges.iter().map(|e| (e.from, e.to)));
    for e in edges.iter().filter(|e| e.strict && comp[e.from] == comp[e.to]) {
        let (from, to) = (&preds[e.from].name, &preds[e.to].name);
        if opts.search {
            let msg = format!("'{from}' depends on '{to}' through a full attributive or aggregate inside a recursive cycle: the search reads it as \"not yet\" while deriving and requires it to hold in the final model");
            diags.push(Diagnostic::note(e.span, msg));
        } else {
            let msg = format!(
                "'{from}' depends on '{to}' through a full attributive [..] or an aggregate inside a recursive cycle, so the program cannot be stratified; \
                 run it in search mode, or use a partial attributive {{..}} if the step-wise meaning is intended"
            );
            diags.push(Diagnostic::error(e.span, msg));
        }
    }
    if has_errors(diags) {
        return None;
    }

    let mut indexes = Vec::new();
    let mut rules = Vec::new();
    for (r, head) in prog.rules.iter().zip(&heads) {
        let head = head.expect("heads are resolved when there are no errors");
        let mut rc = RuleCompiler::new(&cx, &mut indexes, &comp, Some(comp[head]));
        if let Some(cr) = rc.rule(r, head, diags) {
            rules.push(cr);
        }
    }
    let mut restrictions = Vec::new();
    for r in &prog.restrictions {
        let mut rc = RuleCompiler::new(&cx, &mut indexes, &comp, None);
        if let Some(cr) = rc.restriction(r, diags) {
            restrictions.push(cr);
        }
    }
    let mut weaks = Vec::new();
    for w in &prog.weaks {
        let mut rc = RuleCompiler::new(&cx, &mut indexes, &comp, None);
        if let Some(cw) = rc.weak(w, diags) {
            weaks.push(cw);
        }
    }
    let mut goals = Vec::new();
    for g in &prog.goals {
        let mut rc = RuleCompiler::new(&cx, &mut indexes, &comp, None);
        if let Some(cg) = rc.goal(g, diags) {
            goals.push(cg);
        }
    }
    if has_errors(diags) {
        return None;
    }

    termination_notes(prog, &cx, &comp, &edges, diags);

    let needed = needed_preds(preds.len(), &edges, &needed_roots, !prog.goals.is_empty());
    let ncomp = comp.iter().copied().max().map_or(0, |m| m + 1);
    let mut by_comp: Vec<Vec<usize>> = vec![Vec::new(); ncomp];
    for (ri, r) in rules.iter().enumerate() {
        if needed[r.pred] {
            by_comp[comp[r.pred]].push(ri);
        }
    }
    let strata = by_comp
        .into_iter()
        .filter(|rs| !rs.is_empty())
        .map(|rs| {
            let mut ps: Vec<usize> = rs.iter().map(|&ri| rules[ri].pred).collect();
            ps.sort_unstable();
            ps.dedup();
            let c0 = comp[ps[0]];
            let choice = rs.iter().any(|&ri| order_matters(&rules[ri].full, &comp, c0));
            Stratum { preds: ps, rules: rs, choice }
        })
        .collect();

    let canon = canonical_columns(prog, &preds, &ids);
    Some(Compiled { preds, facts, rules, restrictions, weaks, goals, strata, indexes, canon })
}

fn declare(prog: &Program, diags: &mut Vec<Diagnostic>) -> (Vec<PredInfo>, HashMap<String, usize>) {
    let mut preds: Vec<PredInfo> = Vec::new();
    let mut ids: HashMap<String, usize> = HashMap::new();
    for d in &prog.decls {
        if Cmp::lookup(&d.name).is_some() {
            diags.push(Diagnostic::error(d.span, format!("'{}' is a built-in predicate and cannot be declared", d.name)));
            continue;
        }
        if ids.contains_key(&d.name) {
            diags.push(Diagnostic::error(d.span, format!("predicate '{}' is declared twice", d.name)));
            continue;
        }
        if d.fields.len() > 64 {
            diags.push(Diagnostic::error(d.span, "a predicate may have at most 64 columns"));
            continue;
        }
        let mut seen = HashSet::new();
        for f in &d.fields {
            if !seen.insert(f.name.as_str()) {
                diags.push(Diagnostic::warning(f.span, format!("field '{}' appears twice in '{}'", f.name, d.name)));
            }
        }
        ids.insert(d.name.clone(), preds.len());
        preds.push(PredInfo { name: d.name.clone(), fields: d.fields.clone(), ext: d.ext, span: d.span });
    }
    (preds, ids)
}

pub(crate) fn head_has_agg(head: &Atom) -> bool {
    head.args.iter().any(|e| matches!(e, Expr::Call(name, args, _) if AggKind::lookup(name, args.len()).is_some()))
}

fn collect_preds(lits: &[Literal], ids: &HashMap<String, usize>, out: &mut Vec<usize>) {
    for l in lits {
        match l {
            Literal::Atom(a) => out.extend(ids.get(&a.name)),
            Literal::Attr(at) => collect_preds(&at.body, ids, out),
        }
    }
}

/// Predicates the goals and restrictions depend on (all, if there is no goal).
fn needed_preds(n: usize, edges: &[Edge], roots: &[usize], has_goal: bool) -> Vec<bool> {
    if !has_goal {
        return vec![true; n];
    }
    let mut adj = vec![Vec::new(); n];
    for e in edges {
        adj[e.from].push(e.to);
    }
    let mut seen = vec![false; n];
    let mut queue: VecDeque<usize> = roots.iter().copied().collect();
    while let Some(p) = queue.pop_front() {
        if !std::mem::replace(&mut seen[p], true) {
            queue.extend(adj[p].iter().copied());
        }
    }
    seen
}

/// Does a negated partial or cyclic attributive read the stratum `c` itself?
fn order_matters(plan: &Plan, comp: &[usize], c: usize) -> bool {
    plan.steps.iter().any(|s| match s {
        Step::Exists { negated, kind, plan: inner, .. } => {
            (*negated && *kind != AttrKind::Full && reads_comp(inner, comp, c)) || order_matters(inner, comp, c)
        }
        _ => false,
    })
}

fn reads_comp(plan: &Plan, comp: &[usize], c: usize) -> bool {
    plan.steps.iter().any(|s| match s {
        Step::Scan { pred, .. } => comp[*pred] == c,
        Step::Exists { plan, .. } => reads_comp(plan, comp, c),
        _ => false,
    })
}

/// Strongly connected components (Tarjan). Components are numbered in the
/// order they are completed, which puts every dependency before its dependents.
fn components(n: usize, edges: impl Iterator<Item = (usize, usize)>) -> Vec<usize> {
    struct T {
        adj: Vec<Vec<usize>>,
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        comp: Vec<usize>,
        ncomp: usize,
    }
    fn visit(v: usize, t: &mut T) {
        t.index[v] = Some(t.next);
        t.low[v] = t.next;
        t.next += 1;
        t.stack.push(v);
        t.on[v] = true;
        for k in 0..t.adj[v].len() {
            let w = t.adj[v][k];
            match t.index[w] {
                None => {
                    visit(w, t);
                    t.low[v] = t.low[v].min(t.low[w]);
                }
                Some(iw) if t.on[w] => t.low[v] = t.low[v].min(iw),
                Some(_) => {}
            }
        }
        if Some(t.low[v]) == t.index[v] {
            loop {
                let w = t.stack.pop().expect("tarjan stack");
                t.on[w] = false;
                t.comp[w] = t.ncomp;
                if w == v {
                    break;
                }
            }
            t.ncomp += 1;
        }
    }
    let mut adj = vec![Vec::new(); n];
    for (a, b) in edges {
        adj[a].push(b);
    }
    let mut t = T { adj, index: vec![None; n], low: vec![0; n], on: vec![false; n], stack: Vec::new(), next: 0, comp: vec![0; n], ncomp: 0 };
    for v in 0..n {
        if t.index[v].is_none() {
            visit(v, &mut t);
        }
    }
    t.comp
}

/// Safety conditions 7 and 8 of the dissertation, as notes: a function term
/// in a recursive argument (a cycle of the argument dependency graph through
/// an arc marked `f`, Statement 3) and counter-recursive predicates (Theorem 2).
/// Both are sufficient conditions only: the program may still terminate, e.g.
/// because attributives prune the recursion, as in the minimal-path program.
fn termination_notes(prog: &Program, cx: &Names, comp: &[usize], edges: &[Edge], diags: &mut Vec<Diagnostic>) {
    let preds = cx.preds;
    let mut reported = HashSet::new();
    for a in argument_graph(prog, preds, cx.ids) {
        if a.f && a.cyclic && reported.insert(a.from) {
            let (p, c) = a.from;
            let msg = format!(
                "argument '{}' of '{}' is computed by a function term from its own earlier values (safety condition 7): termination is not guaranteed by the form of the program",
                preds[p].fields[c].name, preds[p].name
            );
            diags.push(Diagnostic::note(a.span, msg));
        }
    }
    for (p, info) in preds.iter().enumerate() {
        let recursive = edges.iter().any(|e| e.from == p && comp[e.to] == comp[p]);
        if recursive && info.bag() {
            let msg = format!(
                "'{}' is counter-recursive (Theorem 2): a finite model is not guaranteed; the evaluation stops at the step limit if it does not converge",
                info.name
            );
            diags.push(Diagnostic::note(info.span, msg));
        }
    }
}

/// An arc of the argument dependency graph: argument `from` (predicate,
/// column) of a rule head depends on argument `to` of a body atom.
#[derive(Clone, Debug)]
pub struct ArgArc {
    pub from: (usize, usize),
    pub to: (usize, usize),
    /// Through a function term (the dissertation's `f` mark).
    pub f: bool,
    /// Both ends lie on a common cycle.
    pub cyclic: bool,
    /// The head argument.
    pub span: Span,
}

/// The argument dependency graph (dissertation, Fig. 3.6), traced through
/// `eq` bindings.
pub fn argument_graph(prog: &Program, preds: &[PredInfo], ids: &HashMap<String, usize>) -> Vec<ArgArc> {
    let mut offset = Vec::with_capacity(preds.len());
    let mut n = 0;
    for p in preds {
        offset.push(n);
        n += p.fields.len();
    }
    // (from node, to node, through a function term, head argument span)
    let mut arcs: Vec<(usize, usize, bool, Span)> = Vec::new();
    for r in &prog.rules {
        let Some(&h) = ids.get(&r.head.name) else { continue };
        let mut sources: HashMap<&str, Vec<usize>> = HashMap::new();
        let mut defs: HashMap<&str, &Expr> = HashMap::new();
        for l in &r.body {
            let Literal::Atom(a) = l else { continue };
            if Cmp::lookup(&a.name) == Some(Cmp::Eq) && a.args.len() == 2 {
                for (x, y) in [(&a.args[0], &a.args[1]), (&a.args[1], &a.args[0])] {
                    if let Expr::Var { name, anon: false, .. } = x {
                        defs.entry(name.as_str()).or_insert(y);
                    }
                }
            } else if let Some(&q) = ids.get(&a.name) {
                for (j, e) in a.args.iter().enumerate() {
                    if let Expr::Var { name, anon: false, .. } = e {
                        sources.entry(name.as_str()).or_default().push(offset[q] + j);
                    }
                }
            }
        }
        for (i, e) in r.head.args.iter().enumerate() {
            if preds[h].fields.get(i).is_none_or(|f| f.ty == Type::Counter) || matches!(e, Expr::Call(name, args, _) if AggKind::lookup(name, args.len()).is_some()) {
                continue;
            }
            let mut stack = vec![(e, !matches!(e, Expr::Var { .. }))];
            let mut seen: HashSet<String> = HashSet::new();
            while let Some((x, f)) = stack.pop() {
                let mut vs = Vec::new();
                x.vars(&mut vs);
                for v in vs {
                    if let Some(ns) = sources.get(v.as_str()) {
                        arcs.extend(ns.iter().map(|&to| (offset[h] + i, to, f, e.span())));
                    } else if let Some(d) = defs.get(v.as_str()) {
                        if seen.insert(v.clone()) {
                            stack.push((d, f || !matches!(d, Expr::Var { .. })));
                        }
                    }
                }
            }
        }
    }
    let acomp = components(n, arcs.iter().map(|a| (a.0, a.1)));
    let node = |k: usize| {
        let p = offset.partition_point(|&o| o <= k) - 1;
        (p, k - offset[p])
    };
    let mut out: Vec<ArgArc> = Vec::new();
    for &(from, to, f, span) in &arcs {
        let arc = ArgArc { from: node(from), to: node(to), f, cyclic: acomp[from] == acomp[to], span };
        if !out.iter().any(|a| a.from == arc.from && a.to == arc.to && a.f == arc.f) {
            out.push(arc);
        }
    }
    out
}

/// Columns that are counters, or copied from counter columns by rules.
fn canonical_columns(prog: &Program, preds: &[PredInfo], ids: &HashMap<String, usize>) -> Vec<Vec<bool>> {
    let mut derived: Vec<Vec<bool>> = preds.iter().map(|p| p.fields.iter().map(|f| f.ty == Type::Counter).collect()).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for r in &prog.rules {
            let Some(&h) = ids.get(&r.head.name) else { continue };
            for (i, e) in r.head.args.iter().enumerate() {
                let Expr::Var { name, anon: false, .. } = e else { continue };
                if i >= derived[h].len() || derived[h][i] {
                    continue;
                }
                let from_counter = top_atoms(&r.body).any(|a| {
                    ids.get(&a.name).is_some_and(|&q| {
                        a.args.iter().enumerate().any(|(j, x)| matches!(x, Expr::Var { name: n, .. } if n == name) && derived[q].get(j) == Some(&true))
                    })
                });
                if from_counter {
                    derived[h][i] = true;
                    changed = true;
                }
            }
        }
    }
    derived.into_iter().map(|cols| cols.into_iter().map(|d| !d).collect()).collect()
}

/// Predicate lookup and the checks that need no variable analysis.
struct Names<'a> {
    preds: &'a [PredInfo],
    ids: &'a HashMap<String, usize>,
}

impl Names<'_> {
    fn pred(&self, a: &Atom, diags: &mut Vec<Diagnostic>) -> Option<usize> {
        let Some(&p) = self.ids.get(&a.name) else {
            diags.push(Diagnostic::error(a.span, format!("predicate '{}' is not declared", a.name)));
            return None;
        };
        let arity = self.preds[p].fields.len();
        if a.args.len() != arity {
            let msg = format!("'{}' has {} column(s), but {} argument(s) are given", a.name, arity, a.args.len());
            diags.push(Diagnostic::error(a.span, msg));
            return None;
        }
        Some(p)
    }

    fn head(&self, a: &Atom, diags: &mut Vec<Diagnostic>) -> Option<usize> {
        let p = self.pred(a, diags)?;
        if self.preds[p].ext {
            let msg = format!("'{}' is declared ext (its facts come from outside), so rules cannot define it", a.name);
            diags.push(Diagnostic::error(a.span, msg));
            return None;
        }
        Some(p)
    }

    fn check_body(&self, lits: &[Literal], strict: bool, head: Option<usize>, edges: &mut Vec<Edge>, diags: &mut Vec<Diagnostic>) {
        for l in lits {
            match l {
                Literal::Atom(a) if Cmp::lookup(&a.name).is_some() => {
                    if a.args.len() != 2 {
                        diags.push(Diagnostic::error(a.span, format!("the comparison '{}' takes two arguments", a.name)));
                    }
                }
                Literal::Atom(a) => {
                    if let (Some(p), Some(h)) = (self.pred(a, diags), head) {
                        edges.push(Edge { from: h, to: p, strict, span: a.span });
                    }
                }
                Literal::Attr(at) => self.check_body(&at.body, strict || !at.partial, head, edges, diags),
            }
        }
    }

    fn fact(&self, a: &Atom, diags: &mut Vec<Diagnostic>) -> Option<(usize, Vec<Value>)> {
        let p = self.pred(a, diags)?;
        let mut indexes = Vec::new();
        let mut rc = RuleCompiler::new(self, &mut indexes, &[], None);
        let mut row = Vec::new();
        let mut ok = true;
        for (e, f) in a.args.iter().zip(&self.preds[p].fields) {
            let value = match rc.expr(e, diags) {
                Some(CExpr::Const(v)) => coerce(v, &f.ty).map_err(|m| format!("{m} in column '{}'", f.name)),
                Some(_) => Err("a fact cannot contain variables".to_string()),
                None => {
                    ok = false;
                    continue;
                }
            };
            match value {
                Ok(v) => row.push(v),
                Err(m) => {
                    diags.push(Diagnostic::error(e.span(), m));
                    ok = false;
                }
            }
        }
        ok.then_some((p, row))
    }
}

enum Placed {
    Done(Step),
    Failed,
    NotYet,
}

struct RuleCompiler<'a, 'n> {
    names: &'a Names<'n>,
    indexes: &'a mut Vec<(usize, u64)>,
    comp: &'a [usize],
    /// The stratum of the rule's head (None for restrictions and goals).
    head_comp: Option<usize>,
    slots: HashMap<String, usize>,
}

impl<'a, 'n> RuleCompiler<'a, 'n> {
    fn new(names: &'a Names<'n>, indexes: &'a mut Vec<(usize, u64)>, comp: &'a [usize], head_comp: Option<usize>) -> Self {
        RuleCompiler { names, indexes, comp, head_comp, slots: HashMap::new() }
    }

    fn slot(&mut self, name: &str) -> usize {
        let n = self.slots.len();
        *self.slots.entry(name.to_string()).or_insert(n)
    }

    /// Does a conjunction read a predicate of the head's stratum?
    fn touches_head(&self, lits: &[Literal]) -> bool {
        let Some(h) = self.head_comp else { return false };
        lits.iter().any(|l| match l {
            Literal::Atom(a) => self.names.ids.get(&a.name).is_some_and(|&p| self.comp[p] == h),
            Literal::Attr(at) => self.touches_head(&at.body),
        })
    }

    fn expr(&mut self, e: &Expr, diags: &mut Vec<Diagnostic>) -> Option<CExpr> {
        let c = match e {
            Expr::Var { name, .. } => return Some(CExpr::Slot(self.slot(name))),
            Expr::Int(i, _) => return Some(CExpr::Const(Value::Int(*i))),
            Expr::Real(f, _) => return Some(CExpr::Const(Value::real(*f))),
            Expr::Str(s, _) => return Some(CExpr::Const(Value::str(s))),
            Expr::Neg(x, _) => CExpr::Neg(Box::new(self.expr(x, diags)?)),
            Expr::Bin(op, a, b, _) => {
                let a = self.expr(a, diags);
                let b = self.expr(b, diags);
                CExpr::Bin(*op, Box::new(a?), Box::new(b?))
            }
            Expr::Call(name, args, span) => {
                let Some((f, arity)) = Func::lookup(name).filter(|(_, n)| n.is_none_or(|n| n == args.len())) else {
                    let msg = if AggKind::lookup(name, args.len()).is_some() {
                        format!("the aggregate '{name}' may stand only as an argument of a rule head")
                    } else if let Some((_, Some(n))) = Func::lookup(name) {
                        format!("'{name}' takes {n} argument(s)")
                    } else {
                        format!("unknown function '{name}'; known: abs, min, max, mod, int, real, str, len, concat (aggregates in heads: count, sum, min, max, avg)")
                    };
                    diags.push(Diagnostic::error(*span, msg));
                    return None;
                };
                let _ = arity;
                let mut cargs = Vec::new();
                for a in args {
                    cargs.push(self.expr(a, diags)?);
                }
                CExpr::Call(f, cargs)
            }
        };
        let constant = match &c {
            CExpr::Neg(x) => matches!(**x, CExpr::Const(_)),
            CExpr::Bin(_, a, b) => matches!(**a, CExpr::Const(_)) && matches!(**b, CExpr::Const(_)),
            CExpr::Call(_, args) => args.iter().all(|a| matches!(a, CExpr::Const(_))),
            _ => false,
        };
        if !constant {
            return Some(c);
        }
        match eval(&c, &[]) {
            Ok(v) => Some(CExpr::Const(v)),
            Err(m) => {
                diags.push(Diagnostic::error(e.span(), m));
                None
            }
        }
    }

    fn rule(&mut self, r: &Rule, head: usize, diags: &mut Vec<Diagnostic>) -> Option<CRule> {
        let info = &self.names.preds[head];
        let body_vars = all_vars(&r.body);
        let mut fresh: Vec<&str> = Vec::new();
        let mut is_fresh = vec![false; r.head.args.len()];
        let mut ok = true;
        for (c, e) in r.head.args.iter().enumerate() {
            let Expr::Var { name, anon, span } = e else { continue };
            if info.fields[c].ty == Type::Counter && (*anon || !body_vars.contains(name)) {
                if !*anon && fresh.contains(&name.as_str()) {
                    diags.push(Diagnostic::error(*span, format!("the counter variable {name} appears twice in the head")));
                    ok = false;
                }
                fresh.push(name);
                is_fresh[c] = true;
            } else if *anon {
                diags.push(Diagnostic::error(*span, "'_' cannot stand in the head outside a counter column"));
                ok = false;
            }
        }

        let mut scope = top_vars(&r.body);
        let mut head_vars = Vec::new();
        for (c, e) in r.head.args.iter().enumerate() {
            if !is_fresh[c] {
                e.vars(&mut head_vars);
            }
        }
        for v in &head_vars {
            if fresh.contains(&v.as_str()) {
                let msg = format!("{v} gets a new counter number, so it cannot be used in another column of the head");
                diags.push(Diagnostic::error(r.head.span, msg));
                ok = false;
            }
        }
        scope.extend(head_vars.iter().cloned());

        let head_comp = self.head_comp.expect("rules have a head stratum");
        let same: Vec<bool> = top_atoms(&r.body).map(|a| self.names.ids.get(&a.name).is_some_and(|&p| self.comp[p] == head_comp)).collect();
        let mut bound = HashSet::new();
        let full = self.body(&r.body, &scope, &mut bound, None, true, diags);

        let mut head_args = Vec::new();
        let mut agg = false;
        for (c, e) in r.head.args.iter().enumerate() {
            if is_fresh[c] {
                head_args.push(HeadArg::Fresh);
                continue;
            }
            let mut vs = Vec::new();
            e.vars(&mut vs);
            if let Some(v) = vs.iter().find(|v| !bound.contains(*v)) {
                let msg = format!("variable {} in the head is not bound by a positive atom of the body", var_display(v));
                diags.push(Diagnostic::error(e.span(), msg));
                ok = false;
                continue;
            }
            if let Expr::Call(name, args, _) = e {
                if let Some(kind) = AggKind::lookup(name, args.len()) {
                    agg = true;
                    match args.first().map(|a| self.expr(a, diags)) {
                        None => head_args.push(HeadArg::Agg(kind, None)),
                        Some(Some(ce)) => head_args.push(HeadArg::Agg(kind, Some(ce))),
                        Some(None) => ok = false,
                    }
                    continue;
                }
            }
            match self.expr(e, diags) {
                Some(ce) => head_args.push(HeadArg::Expr(ce)),
                None => ok = false,
            }
        }
        let full = full?;
        if !ok {
            return None;
        }

        let mut deltas = Vec::new();
        for (k, _) in same.iter().enumerate().filter(|(_, s)| **s) {
            let mut scratch = Vec::new();
            let mut b = HashSet::new();
            let plan = self.body(&r.body, &scope, &mut b, Some(k), true, &mut scratch).filter(|_| !has_errors(&scratch));
            deltas.push((Delta::Atom(k), plan.unwrap_or_else(|| full.clone())));
        }
        for (i, l) in r.body.iter().enumerate() {
            if let Literal::Attr(at) = l {
                if at.partial && !at.negated && self.touches_head(&at.body) {
                    deltas.push((Delta::Attr(i), full.clone()));
                }
            }
        }
        let atom_preds = top_atoms(&r.body).map(|a| self.names.ids[&a.name]).collect();
        Some(CRule { pred: head, head: head_args, nslots: self.slots.len(), full, deltas, same, atom_preds, agg, span: r.span })
    }

    fn restriction(&mut self, r: &Restriction, diags: &mut Vec<Diagnostic>) -> Option<CRestriction> {
        let mut scope = top_vars(&r.body);
        let mut msg_vars = Vec::new();
        if let Some(m) = &r.message {
            m.vars(&mut msg_vars);
        }
        scope.extend(msg_vars.iter().cloned());
        let mut bound = HashSet::new();
        let plan = self.body(&r.body, &scope, &mut bound, None, true, diags)?;
        let message = match &r.message {
            None => None,
            Some(m) => {
                if let Some(v) = msg_vars.iter().find(|v| !bound.contains(*v)) {
                    let msg = format!("variable {} in the message is not bound by a positive atom of the body", var_display(v));
                    diags.push(Diagnostic::error(m.span(), msg));
                    return None;
                }
                Some(self.expr(m, diags)?)
            }
        };
        Some(CRestriction { message, nslots: self.slots.len(), plan, span: r.span })
    }

    fn weak(&mut self, w: &Weak, diags: &mut Vec<Diagnostic>) -> Option<CWeak> {
        let mut scope = top_vars(&w.body);
        let mut vars = Vec::new();
        w.weight.vars(&mut vars);
        if let Some(l) = &w.level {
            l.vars(&mut vars);
        }
        scope.extend(vars.iter().cloned());
        let mut bound = HashSet::new();
        let plan = self.body(&w.body, &scope, &mut bound, None, true, diags)?;
        if let Some(v) = vars.iter().find(|v| !bound.contains(*v)) {
            let msg = format!("variable {} in the penalty is not bound by a positive atom of the body", var_display(v));
            diags.push(Diagnostic::error(w.span, msg));
            return None;
        }
        let weight = self.expr(&w.weight, diags)?;
        let level = match &w.level {
            Some(l) => Some(self.expr(l, diags)?),
            None => None,
        };
        let mut named: Vec<String> = top_vars(&w.body).into_iter().filter(|v| !v.starts_with("_#") && bound.contains(v)).collect();
        named.sort();
        let keys = named.iter().map(|v| self.slot(v)).collect();
        Some(CWeak { weight, level, keys, nslots: self.slots.len(), plan, span: w.span })
    }

    fn goal(&mut self, g: &Atom, diags: &mut Vec<Diagnostic>) -> Option<CGoal> {
        let lits = [Literal::Atom(g.clone())];
        let scope = top_vars(&lits);
        let mut bound = HashSet::new();
        let plan = self.body(&lits, &scope, &mut bound, None, true, diags)?;
        let mut columns: Vec<String> = Vec::new();
        for e in &g.args {
            let mut vs = Vec::new();
            e.vars(&mut vs);
            for v in vs {
                if !v.starts_with("_#") && !columns.contains(&v) {
                    columns.push(v);
                }
            }
        }
        let outputs = columns.iter().map(|v| self.slot(v)).collect();
        Some(CGoal { columns, outputs, nslots: self.slots.len(), plan, span: g.span })
    }

    /// Orders a conjunction into a plan. `scope` holds the variables of the
    /// enclosing levels; `bound` those bound so far. `first` asks for that
    /// top-level atom to be scanned first (the delta atom).
    fn body(
        &mut self,
        lits: &[Literal],
        scope: &HashSet<String>,
        bound: &mut HashSet<String>,
        first: Option<usize>,
        top: bool,
        diags: &mut Vec<Diagnostic>,
    ) -> Option<Plan> {
        let mut atoms: Vec<(usize, &Atom)> = top_atoms(lits).enumerate().collect();
        let mut pending: Vec<(usize, &Literal)> = lits.iter().enumerate().filter(|(_, l)| !is_relation_atom(l)).collect();
        if let Some(pos) = first.and_then(|k| atoms.iter().position(|(o, _)| *o == k)) {
            let item = atoms.remove(pos);
            atoms.insert(0, item);
        }
        let mut steps = Vec::new();
        let mut ok = true;
        self.place_pending(&mut pending, scope, bound, top, &mut steps, &mut ok, diags);
        while !atoms.is_empty() {
            let pick = atoms.iter().position(|(_, a)| atom_ready(a, bound)).unwrap_or(0);
            let (ord, a) = atoms.remove(pick);
            match self.scan(a, top.then_some(ord), bound, diags) {
                Some(s) => steps.push(s),
                None => ok = false,
            }
            self.place_pending(&mut pending, scope, bound, top, &mut steps, &mut ok, diags);
        }
        for (_, l) in pending {
            ok = false;
            let mut vs = Vec::new();
            match l {
                Literal::Atom(a) => a.args.iter().for_each(|e| e.vars(&mut vs)),
                Literal::Attr(at) => vs.extend(all_vars(&at.body).into_iter().filter(|v| scope.contains(v))),
            }
            let unbound: Vec<&str> = vs.iter().filter(|v| !bound.contains(*v)).map(|v| var_display(v)).collect();
            let what = if matches!(l, Literal::Attr(_)) { "the attributive" } else { "the comparison" };
            let msg = format!("{what} uses {} not bound by a positive atom", plural_vars(&unbound));
            diags.push(Diagnostic::error(l.span(), msg));
        }
        ok.then_some(Plan { steps })
    }

    #[allow(clippy::too_many_arguments)]
    fn place_pending(
        &mut self,
        pending: &mut Vec<(usize, &Literal)>,
        scope: &HashSet<String>,
        bound: &mut HashSet<String>,
        top: bool,
        steps: &mut Vec<Step>,
        ok: &mut bool,
        diags: &mut Vec<Diagnostic>,
    ) {
        let mut progress = true;
        while progress {
            progress = false;
            let mut i = 0;
            while i < pending.len() {
                let (index, lit) = pending[i];
                match self.try_place(index, lit, scope, bound, top, diags) {
                    Placed::Done(step) => {
                        steps.push(step);
                        pending.remove(i);
                        progress = true;
                    }
                    Placed::Failed => {
                        *ok = false;
                        pending.remove(i);
                        progress = true;
                    }
                    Placed::NotYet => i += 1,
                }
            }
        }
    }

    fn try_place(
        &mut self,
        index: usize,
        l: &Literal,
        scope: &HashSet<String>,
        bound: &mut HashSet<String>,
        top: bool,
        diags: &mut Vec<Diagnostic>,
    ) -> Placed {
        match l {
            Literal::Atom(a) => {
                let cmp = Cmp::lookup(&a.name).expect("only comparisons are pending atoms");
                let (le, re) = (&a.args[0], &a.args[1]);
                let (lb, rb) = (expr_bound(le, bound), expr_bound(re, bound));
                if lb && rb {
                    return match (self.expr(le, diags), self.expr(re, diags)) {
                        (Some(l), Some(r)) => Placed::Done(Step::Filter { cmp, l, r }),
                        _ => Placed::Failed,
                    };
                }
                if cmp != Cmp::Eq {
                    return Placed::NotYet;
                }
                // eq(X, expr) with X unbound binds X.
                let target = match (le, re) {
                    (Expr::Var { name, anon: false, .. }, other) if rb && !bound.contains(name) => Some((name, other)),
                    (other, Expr::Var { name, anon: false, .. }) if lb && !bound.contains(name) => Some((name, other)),
                    _ => None,
                };
                let Some((name, other)) = target else { return Placed::NotYet };
                let Some(expr) = self.expr(other, diags) else { return Placed::Failed };
                bound.insert(name.clone());
                Placed::Done(Step::Bind { slot: self.slot(name), expr })
            }
            Literal::Attr(at) => {
                let needs = all_vars(&at.body);
                if needs.iter().any(|v| scope.contains(v) && !bound.contains(v)) {
                    return Placed::NotYet;
                }
                let touches = self.touches_head(&at.body);
                let kind = if at.partial {
                    AttrKind::Partial
                } else if touches {
                    AttrKind::Cyclic
                } else {
                    AttrKind::Full
                };
                let attr = (top && at.partial && !at.negated && touches).then_some(index);
                let mut inner_scope = scope.clone();
                inner_scope.extend(top_vars(&at.body));
                let mut inner_bound = bound.clone();
                match self.body(&at.body, &inner_scope, &mut inner_bound, None, false, diags) {
                    Some(plan) => Placed::Done(Step::Exists { negated: at.negated, kind, attr, plan }),
                    None => Placed::Failed,
                }
            }
        }
    }

    fn scan(&mut self, a: &Atom, ord: Option<usize>, bound: &mut HashSet<String>, diags: &mut Vec<Diagnostic>) -> Option<Step> {
        let pred = self.names.ids[&a.name];
        let mut mask = 0u64;
        let mut args = Vec::new();
        let mut newly: Vec<String> = Vec::new();
        for (c, e) in a.args.iter().enumerate() {
            match e {
                Expr::Var { anon: true, .. } => args.push(ArgOp::Ignore),
                Expr::Var { name, .. } if bound.contains(name) => {
                    mask |= 1 << c;
                    args.push(ArgOp::Key(CExpr::Slot(self.slot(name))));
                }
                Expr::Var { name, .. } if newly.contains(name) => args.push(ArgOp::Check(self.slot(name))),
                Expr::Var { name, .. } => {
                    newly.push(name.clone());
                    args.push(ArgOp::Bind(self.slot(name)));
                }
                other => {
                    let mut vs = Vec::new();
                    other.vars(&mut vs);
                    if let Some(v) = vs.iter().find(|v| !bound.contains(*v)) {
                        let msg = format!("the expression uses {} before a positive atom binds it", var_display(v));
                        diags.push(Diagnostic::error(other.span(), msg));
                        return None;
                    }
                    let ce = self.expr(other, diags)?;
                    if let CExpr::Const(v) = &ce {
                        let ty = &self.names.preds[pred].fields[c].ty;
                        if coerce(v.clone(), ty).is_err() {
                            let msg = format!("the constant {v} never matches column '{}' of type {}", self.names.preds[pred].fields[c].name, ty.name());
                            diags.push(Diagnostic::warning(other.span(), msg));
                        }
                    }
                    mask |= 1 << c;
                    args.push(ArgOp::Key(ce));
                }
            }
        }
        bound.extend(newly);
        if mask != 0 && !self.indexes.contains(&(pred, mask)) {
            self.indexes.push((pred, mask));
        }
        Some(Step::Scan { atom: ord, pred, mask, args })
    }
}

fn is_relation_atom(l: &Literal) -> bool {
    matches!(l, Literal::Atom(a) if Cmp::lookup(&a.name).is_none())
}

/// Top-level atoms over relations (not comparisons, not inside attributives).
fn top_atoms(lits: &[Literal]) -> impl Iterator<Item = &Atom> {
    lits.iter().filter_map(|l| match l {
        Literal::Atom(a) if Cmp::lookup(&a.name).is_none() => Some(a),
        _ => None,
    })
}

/// Variables of the top-level atoms and comparisons of a conjunction.
fn top_vars(lits: &[Literal]) -> HashSet<String> {
    let mut vs = Vec::new();
    for l in lits {
        if let Literal::Atom(a) = l {
            a.args.iter().for_each(|e| e.vars(&mut vs));
        }
    }
    vs.into_iter().collect()
}

/// Variables anywhere in a conjunction, attributives included.
fn all_vars(lits: &[Literal]) -> HashSet<String> {
    let mut vs = Vec::new();
    fn walk(lits: &[Literal], vs: &mut Vec<String>) {
        for l in lits {
            match l {
                Literal::Atom(a) => a.args.iter().for_each(|e| e.vars(vs)),
                Literal::Attr(at) => walk(&at.body, vs),
            }
        }
    }
    walk(lits, &mut vs);
    vs.into_iter().collect()
}

fn expr_bound(e: &Expr, bound: &HashSet<String>) -> bool {
    let mut vs = Vec::new();
    e.vars(&mut vs);
    vs.iter().all(|v| bound.contains(v))
}

fn atom_ready(a: &Atom, bound: &HashSet<String>) -> bool {
    a.args.iter().all(|e| matches!(e, Expr::Var { .. }) || expr_bound(e, bound))
}

fn plural_vars(vs: &[&str]) -> String {
    match vs {
        [] => "variables".to_string(),
        [v] => format!("variable {v}"),
        _ => format!("variables {}", vs.join(", ")),
    }
}

// ---- expression evaluation (shared by constant folding and the engine) ----

pub fn eval(e: &CExpr, env: &[Option<Value>]) -> Result<Value, String> {
    match e {
        CExpr::Slot(s) => env[*s].clone().ok_or_else(|| "internal error: unbound variable".to_string()),
        CExpr::Const(v) => Ok(v.clone()),
        CExpr::Neg(x) => match eval(x, env)? {
            Value::Int(i) => i.checked_neg().map(Value::Int).ok_or_else(overflow),
            Value::Real(f) => Ok(Value::real(-f)),
            v => Err(format!("cannot negate the string '{v}'")),
        },
        CExpr::Bin(op, a, b) => arith(*op, eval(a, env)?, eval(b, env)?),
        CExpr::Call(f, args) => {
            let vals = args.iter().map(|a| eval(a, env)).collect::<Result<Vec<_>, _>>()?;
            call(*f, vals)
        }
    }
}

fn overflow() -> String {
    "integer overflow".to_string()
}

fn arith(op: BinOp, a: Value, b: Value) -> Result<Value, String> {
    match (op, &a, &b) {
        (BinOp::Add, Value::Str(x), Value::Str(y)) => Ok(Value::str(&format!("{x}{y}"))),
        (BinOp::Add, Value::Int(x), Value::Int(y)) => x.checked_add(*y).map(Value::Int).ok_or_else(overflow),
        (BinOp::Sub, Value::Int(x), Value::Int(y)) => x.checked_sub(*y).map(Value::Int).ok_or_else(overflow),
        (BinOp::Mul, Value::Int(x), Value::Int(y)) => x.checked_mul(*y).map(Value::Int).ok_or_else(overflow),
        (BinOp::Pow, Value::Int(x), Value::Int(y)) if *y >= 0 => {
            u32::try_from(*y).ok().and_then(|e| x.checked_pow(e)).map(Value::Int).ok_or_else(overflow)
        }
        _ => {
            let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) else {
                return Err(format!("cannot apply '{}' to {} and {}", op.symbol(), a.type_name(), b.type_name()));
            };
            let r = match op {
                BinOp::Add => x + y,
                BinOp::Sub => x - y,
                BinOp::Mul => x * y,
                BinOp::Div if y == 0.0 => return Err("division by zero".to_string()),
                BinOp::Div => x / y,
                BinOp::Pow => x.powf(y),
            };
            Ok(Value::real(r))
        }
    }
}

fn call(f: Func, v: Vec<Value>) -> Result<Value, String> {
    match f {
        Func::Abs => match &v[0] {
            Value::Int(i) => i.checked_abs().map(Value::Int).ok_or_else(overflow),
            Value::Real(x) => Ok(Value::real(x.abs())),
            s => Err(format!("abs of the string '{s}'")),
        },
        Func::Min | Func::Max => {
            let o = compare(&v[0], &v[1]).ok_or_else(|| format!("cannot compare {} with {}", v[0].type_name(), v[1].type_name()))?;
            let first = if f == Func::Min { o != Ordering::Greater } else { o != Ordering::Less };
            Ok(if first { v[0].clone() } else { v[1].clone() })
        }
        Func::Mod => match (&v[0], &v[1]) {
            (Value::Int(a), Value::Int(b)) if *b != 0 => a.checked_rem_euclid(*b).map(Value::Int).ok_or_else(overflow),
            (Value::Int(_), Value::Int(_)) => Err("division by zero".to_string()),
            _ => Err("mod takes two ints".to_string()),
        },
        Func::ToInt => match &v[0] {
            Value::Int(_) => Ok(v[0].clone()),
            Value::Real(x) => Ok(Value::Int(x.trunc() as i64)),
            Value::Str(s) => s.trim().parse::<i64>().map(Value::Int).map_err(|_| format!("'{s}' is not an int")),
        },
        Func::ToReal => match &v[0] {
            Value::Str(s) => s.trim().parse::<f64>().map(Value::real).map_err(|_| format!("'{s}' is not a real")),
            x => Ok(Value::real(x.as_f64().unwrap_or(0.0))),
        },
        Func::ToStr => Ok(Value::str(&v[0].to_string())),
        Func::Len => match &v[0] {
            Value::Str(s) => Ok(Value::Int(s.chars().count() as i64)),
            x => Err(format!("len of the {} {x}", x.type_name())),
        },
        Func::Concat => Ok(Value::str(&v.iter().map(Value::to_string).collect::<String>())),
    }
}
