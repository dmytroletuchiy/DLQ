//! The engine shared by the two evaluation modes, and step-wise evaluation.
//!
//! Step-wise evaluation: strata run in dependency order. Within a stratum, step `j`
//! evaluates every rule against the facts of steps `< j` and buffers what it
//! derives; the buffer is stored with stamp `j` when the step ends (Jacobi
//! order), so a partial attributive sees exactly the partial model of the
//! steps before.
//!
//! Minimality principle: after the first step of a stratum a rule fires only
//! for body combinations that are new: one of its atoms reads a fact of the
//! previous step, or one of its positive partial attributives has just become
//! true. Each combination is therefore considered once, which is what keeps
//! counter-numbered predicates from re-deriving the same alternatives.
//!
//! Model search is in [`crate::search`].

use std::cell::RefCell;
use std::collections::HashMap;

use crate::compile::{AggKind, ArgOp, CExpr, CRule, CompileOptions, Compiled, Delta, HeadArg, Plan, Step, Stratum, compile, eval};
use crate::data::ExtTable;
use crate::diag::{Diagnostic, LineIndex, Span, has_errors};
use crate::lexer;
use crate::parser;
use crate::search;
use crate::store::{Mode, Relation};
use crate::value::{Value, coerce, compare, same};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum RunMode {
    /// Step-wise evaluation: one model.
    #[default]
    Compute,
    /// Model search: every fact-at-a-time derivation order.
    Search,
    /// Search, keeping only the outcomes where each `~{..}` a rule relied on
    /// still holds in the final model.
    SearchStable,
}

#[derive(Clone, Debug)]
pub struct Options {
    pub mode: RunMode,
    /// Per stratum (computation) and per deterministic stratum (search).
    pub max_steps: u32,
    pub max_facts: usize,
    pub max_models: usize,
    pub max_states: usize,
    /// Facts one derivation order of the search may derive before the search
    /// gives up on it as not converging.
    pub max_depth: usize,
    /// Parse and analyse only; do not evaluate.
    pub analyze_only: bool,
    /// Tables for `ext` predicates.
    pub data: Vec<ExtTable>,
    /// Build the program graphs (dependency, relation-axiom, argument and variable graphs).
    pub graphs: bool,
    /// Search: record the order the search went in (see [`SearchTrace`]).
    pub trace: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            mode: RunMode::Compute,
            max_steps: 10_000,
            max_facts: 1_000_000,
            max_models: 50,
            max_states: 200_000,
            max_depth: 1_000,
            analyze_only: false,
            data: Vec::new(),
            graphs: false,
            trace: false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct RelationView {
    pub name: String,
    pub ext: bool,
    pub columns: Vec<String>,
    pub types: Vec<String>,
    pub rows: Vec<Vec<Value>>,
    /// The step that derived each row (0: a given fact).
    pub steps: Vec<u32>,
    /// How each row was first derived: the rule (index into the program's
    /// rules) and the facts (relation, row) its body atoms matched; empty for
    /// an aggregate. None for a given fact.
    pub from: Vec<Option<(usize, Vec<(String, usize)>)>>,
}

/// A rule as written, for labels and tooltips (`R1`, `R2`, ...).
#[derive(Clone, Debug)]
pub struct RuleInfo {
    pub label: String,
    pub span: crate::diag::Span,
    pub text: String,
}

/// A fact a rule derived in one step, and the facts it came from.
pub(crate) struct Derived {
    pub rule: usize,
    pub row: Vec<Value>,
    pub from: Vec<(u32, u32)>,
}

/// The (predicate, fact id) pairs a rule's top-level atoms matched.
pub(crate) fn sources(r: &CRule, ids: &[u32]) -> Vec<(u32, u32)> {
    r.atom_preds.iter().zip(ids).map(|(&p, &id)| (p as u32, id)).collect()
}

#[derive(Clone, Debug)]
pub struct AnswerView {
    /// The goal as written.
    pub goal: String,
    pub columns: Vec<String>,
    pub rows: Vec<Vec<Value>>,
}

#[derive(Clone, Debug)]
pub struct ModelView {
    pub relations: Vec<RelationView>,
    pub answers: Vec<AnswerView>,
    /// The weak constraints' cost, (level, weight) per level, the highest level first.
    pub cost: Vec<(i64, i64)>,
}

#[derive(Clone, Debug, Default)]
pub struct SearchStats {
    /// Search states expanded (distinct up to counter renumbering).
    pub states: usize,
    pub leaves: usize,
    pub rejected_by_restrictions: usize,
    pub rejected_by_persistence: usize,
    /// Models dropped because the weak constraints found cheaper ones.
    pub costlier: usize,
    /// False when a limit cut the search short.
    pub complete: bool,
}

/// What the search did, in order: the film of a search (`Options::trace`).
#[derive(Clone, Debug, Default)]
pub struct SearchTrace {
    pub events: Vec<TraceEvent>,
    /// The search went on past the events recorded.
    pub truncated: bool,
}

/// `depth`: the facts fired by choice on the way to this point.
#[derive(Clone, Debug)]
pub enum TraceEvent {
    /// A choice: a rule instance fired and derived this fact.
    Fire { depth: usize, pred: String, row: Vec<Value> },
    /// The state reached was explored before, by another order.
    Seen { depth: usize },
    /// The order ended in a model: `index` numbers the distinct models in
    /// the order the search found them (the index into the models when no
    /// weak constraint drops any); `new` is false for a model another order
    /// found before; `cost` is a new model's cost under the weak constraints.
    Model { depth: usize, index: usize, new: bool, cost: Vec<(i64, i64)> },
    /// The order ended in an outcome the restrictions reject (their messages, joined by `; `).
    Restriction { depth: usize, message: String },
    /// The order ended in an outcome where a `~[..]` this rule relied on no longer holds.
    Persistence { depth: usize, rule: usize },
}

#[derive(Clone, Debug, Default)]
pub struct Outcome {
    pub diagnostics: Vec<Diagnostic>,
    /// Predicate names per evaluated stratum, in order.
    pub strata: Vec<Vec<String>>,
    pub ran: bool,
    pub steps: u32,
    pub facts: usize,
    /// Why the evaluation stopped early, if it did.
    pub stopped: Option<String>,
    pub violations: Vec<String>,
    /// Computation: every relation. Search: the ext relations (the models carry the rest).
    pub relations: Vec<RelationView>,
    pub answers: Vec<AnswerView>,
    pub models: Vec<ModelView>,
    /// The weak constraints' cost of the model (of the first model, in a search).
    pub cost: Vec<(i64, i64)>,
    pub search: Option<SearchStats>,
    pub trace: Option<SearchTrace>,
    /// The program's rules, numbered as in the graphs and in `from`.
    pub rules: Vec<RuleInfo>,
    /// When `Options::graphs`: the program graphs, laid out and as DOT.
    pub graphs: Vec<crate::graph::Rendered>,
}

impl Outcome {
    pub fn has_errors(&self) -> bool {
        has_errors(&self.diagnostics)
    }

    pub fn relation(&self, name: &str) -> Option<&RelationView> {
        self.relations.iter().find(|r| r.name == name)
    }
}

/// Parses, analyses and (unless `analyze_only`) evaluates a program.
pub fn run(src: &str, opts: &Options) -> Outcome {
    let mut diags = Vec::new();
    let tokens = lexer::lex(src, &mut diags);
    let program = parser::parse(&tokens, &mut diags);
    let searching = opts.mode != RunMode::Compute;
    let compiled = compile(&program, CompileOptions { search: searching }, &mut diags);
    let mut out = Outcome::default();
    out.rules = program
        .rules
        .iter()
        .enumerate()
        .map(|(i, r)| RuleInfo { label: format!("R{}", i + 1), span: r.span, text: crate::graph::snippet(src, r.span, 400) })
        .collect();
    if let Some(c) = &compiled {
        out.strata = c.strata.iter().map(|s| s.preds.iter().map(|&p| c.preds[p].name.clone()).collect()).collect();
        if !opts.analyze_only {
            let mut engine = Engine::new(c, opts, src);
            engine.load(&opts.data, &mut diags);
            if searching {
                search::run(&mut engine, opts.mode == RunMode::SearchStable, &mut out);
            } else {
                engine.compute(&mut out);
            }
            diags.extend(engine.errors.into_inner());
        }
        if opts.graphs {
            let rels = out.models.first().map_or(&out.relations, |m| &m.relations);
            let sizes: Option<Vec<usize>> = out.ran.then(|| {
                c.preds.iter().map(|p| rels.iter().chain(&out.relations).find(|r| r.name == p.name).map_or(0, |r| r.rows.len())).collect()
            });
            let lines = LineIndex::new(src);
            out.graphs = crate::graph::program_graphs(&program, c, sizes.as_deref(), src).iter().map(|g| crate::graph::render(g, Some(&lines))).collect();
        }
    }
    diags.sort_by_key(|d| d.span.start);
    out.diagnostics = diags;
    out
}

const MAX_RUNTIME_DIAGNOSTICS: usize = 20;

fn report(errors: &RefCell<Vec<Diagnostic>>, span: Span, msg: String) {
    let mut e = errors.borrow_mut();
    let msg = format!("at run time: {msg}");
    if e.len() < MAX_RUNTIME_DIAGNOSTICS && !e.iter().any(|d| d.span == span && d.message == msg) {
        e.push(Diagnostic::warning(span, msg));
    }
}

/// A store snapshot to backtrack to: per relation (length, next counter).
pub(crate) type Mark = Vec<(usize, i64)>;

pub(crate) struct Engine<'c> {
    pub c: &'c Compiled,
    pub opts: &'c Options,
    pub src: &'c str,
    pub rels: Vec<Relation>,
    pub errors: RefCell<Vec<Diagnostic>>,
}

impl<'c> Engine<'c> {
    pub fn new(c: &'c Compiled, opts: &'c Options, src: &'c str) -> Self {
        let mut rels: Vec<Relation> =
            c.preds.iter().map(|p| Relation::new(p.fields.iter().map(|f| f.ty.clone()).collect(), p.bag())).collect();
        for &(p, mask) in &c.indexes {
            rels[p].add_index(mask);
        }
        for (p, row) in &c.facts {
            rels[*p].insert(row.clone(), 0, None);
        }
        Engine { c, opts, src, rels, errors: RefCell::new(Vec::new()) }
    }

    /// Loads external tables into their `ext` predicates.
    pub fn load(&mut self, tables: &[ExtTable], diags: &mut Vec<Diagnostic>) {
        for t in tables {
            let found = self.c.preds.iter().position(|p| p.name == t.name).or_else(|| self.c.preds.iter().position(|p| p.name.eq_ignore_ascii_case(&t.name)));
            let Some(p) = found else {
                diags.push(Diagnostic::warning(Span::default(), format!("{}: table '{}' matches no declared predicate", t.source, t.name)));
                continue;
            };
            let info = &self.c.preds[p];
            for n in &t.notes {
                diags.push(Diagnostic::warning(info.span, format!("{} ({}): {n}", t.source, t.name)));
            }
            if !info.ext {
                diags.push(Diagnostic::warning(info.span, format!("{}: '{}' is not declared ext, so the table is ignored", t.source, info.name)));
                continue;
            }
            let names: Vec<String> = info.fields.iter().map(|f| f.name.to_ascii_lowercase()).collect();
            let by_name = |cols: &[String]| -> Option<Vec<usize>> {
                let lower: Vec<String> = cols.iter().map(|c| c.trim().to_ascii_lowercase()).collect();
                names.iter().map(|n| lower.iter().position(|c| c == n)).collect()
            };
            let mut rows = t.rows.iter().enumerate().peekable();
            let map: Vec<usize> = match &t.columns {
                Some(cols) => match by_name(cols) {
                    Some(m) => m,
                    None if cols.len() == names.len() => (0..names.len()).collect(),
                    None => {
                        let msg = format!("{}: table '{}' has columns ({}), which do not match '{}' ({})", t.source, t.name, cols.join(", "), info.name, names.join(", "));
                        diags.push(Diagnostic::warning(info.span, msg));
                        continue;
                    }
                },
                None => {
                    let header = rows.peek().and_then(|(_, r)| {
                        let cells: Vec<String> = r.iter().map(Value::to_string).collect();
                        if cells.len() == names.len() { by_name(&cells) } else { None }
                    });
                    if header.is_some() {
                        rows.next();
                    }
                    header.unwrap_or_else(|| (0..names.len()).collect())
                }
            };
            let mut problems = 0;
            for (i, row) in rows {
                let converted: Result<Vec<Value>, String> = map
                    .iter()
                    .zip(&info.fields)
                    .map(|(&c, f)| {
                        let v = row.get(c).cloned().ok_or_else(|| format!("expected {} columns, found {}", names.len(), row.len()))?;
                        load_value(v, &f.ty).map_err(|m| format!("{m} in column '{}'", f.name))
                    })
                    .collect();
                match converted {
                    Ok(r) => {
                        self.rels[p].insert(r, 0, None);
                    }
                    Err(m) => {
                        problems += 1;
                        if problems <= 5 {
                            diags.push(Diagnostic::warning(info.span, format!("{}: row {}: {m}; the row is skipped", t.source, i + 1)));
                        }
                    }
                }
            }
            if problems > 5 {
                diags.push(Diagnostic::warning(info.span, format!("{}: {} more row(s) skipped", t.source, problems - 5)));
            }
        }
    }

    pub fn total(&self) -> usize {
        self.rels.iter().map(Relation::len).sum()
    }

    pub fn mark(&self) -> Mark {
        self.rels.iter().map(|r| (r.len(), r.next_counter)).collect()
    }

    pub fn restore(&mut self, mark: &Mark) {
        for (r, &(len, counter)) in self.rels.iter_mut().zip(mark) {
            r.truncate(len, counter);
        }
    }

    /// Step-wise evaluation over all strata.
    fn compute(&mut self, out: &mut Outcome) {
        let c = self.c;
        let mut step = 0u32;
        for s in &c.strata {
            if let Err(m) = self.run_stratum(s, &mut step) {
                out.stopped = Some(m);
                break;
            }
        }
        out.violations = self.restrictions();
        match self.cost() {
            Ok(cost) => out.cost = cost,
            Err(m) => {
                out.stopped.get_or_insert(m);
            }
        }
        out.answers = self.answers();
        out.ran = true;
        out.steps = step;
        out.facts = self.total();
        out.relations = self.views(true);
    }

    /// Runs one stratum to its fixpoint, numbering its steps after `step`.
    pub fn run_stratum(&mut self, s: &Stratum, step: &mut u32) -> Result<(), String> {
        *step += 1;
        let first = *step;
        loop {
            let buf = self.derive(&s.rules, *step == first, *step);
            if buf.len() >= self.opts.max_facts {
                return Err(format!("stopped at step {step}: a step derived over {} facts", self.opts.max_facts));
            }
            if self.insert(buf, *step) == 0 {
                return Ok(());
            }
            if self.total() > self.opts.max_facts {
                return Err(format!("stopped at step {step}: more than {} facts", self.opts.max_facts));
            }
            if *step - first + 1 >= self.opts.max_steps {
                let names: Vec<&str> = s.preds.iter().map(|&p| self.c.preds[p].name.as_str()).collect();
                return Err(format!("stopped: the stratum {} did not converge within {} steps", names.join(", "), self.opts.max_steps));
            }
            *step += 1;
        }
    }

    /// Fires the rules of one step.
    fn derive(&self, rules: &[usize], first: bool, step: u32) -> Vec<Derived> {
        let mut buf = Vec::new();
        let limit = self.opts.max_facts;
        for &ri in rules {
            let r = &self.c.rules[ri];
            if r.agg {
                if first {
                    buf.extend(self.agg_rows(ri).into_iter().map(|row| Derived { rule: ri, row, from: Vec::new() }));
                }
                continue;
            }
            let passes: Vec<(Option<(Delta, u32)>, &Plan)> =
                if first { vec![(None, &r.full)] } else { r.deltas.iter().map(|(d, p)| (Some((*d, step - 1)), p)).collect() };
            for (delta, plan) in passes {
                self.solutions(r, plan, delta, &mut |env, ids| {
                    if let Some(row) = self.head_row(r, env) {
                        buf.push(Derived { rule: ri, row, from: sources(r, ids) });
                    }
                    buf.len() < limit
                });
            }
        }
        buf
    }

    /// Runs a rule's plan, calling `f` with each solution's variables and the
    /// ids of the facts its top-level atoms matched.
    pub fn solutions(&self, r: &CRule, plan: &Plan, delta: Option<(Delta, u32)>, f: &mut Emit) {
        let ctx = Ctx { same: &r.same, delta, cutoff: None, span: r.span, errors: &self.errors };
        let mut env = vec![None; r.nslots];
        let mut ids = vec![0u32; r.same.len()];
        exec(plan, 0, &self.rels, &ctx, &mut env, &mut ids, f);
    }

    /// The head of a rule for one solution (fresh counter columns hold 0).
    pub fn head_row(&self, r: &CRule, env: &[Option<Value>]) -> Option<Vec<Value>> {
        let mut row = Vec::with_capacity(r.head.len());
        for h in &r.head {
            match h {
                HeadArg::Fresh | HeadArg::Agg(..) => row.push(Value::Int(0)),
                HeadArg::Expr(e) => match eval(e, env) {
                    Ok(v) => row.push(v),
                    Err(m) => {
                        report(&self.errors, r.span, m);
                        return None;
                    }
                },
            }
        }
        Some(row)
    }

    /// Converts a head row to the column types; reports and returns None on a mismatch.
    pub fn coerce_row(&self, r: &CRule, mut row: Vec<Value>) -> Option<Vec<Value>> {
        let info = &self.c.preds[r.pred];
        for (col, h) in r.head.iter().enumerate() {
            if matches!(h, HeadArg::Fresh) {
                continue;
            }
            let v = std::mem::replace(&mut row[col], Value::Int(0));
            match coerce(v, &info.fields[col].ty) {
                Ok(v) => row[col] = v,
                Err(m) => {
                    report(&self.errors, r.span, format!("{m} in column '{}' of '{}'", info.fields[col].name, info.name));
                    return None;
                }
            }
        }
        Some(row)
    }

    /// The rows of an aggregate rule: its solutions grouped by the other head columns.
    pub fn agg_rows(&self, ri: usize) -> Vec<Vec<Value>> {
        let r = &self.c.rules[ri];
        let mut order: Vec<Vec<Value>> = Vec::new();
        let mut groups: HashMap<Vec<Value>, Vec<Acc>> = HashMap::new();
        self.solutions(r, &r.full, None, &mut |env, _| {
            let Some(row) = self.head_row(r, env) else { return true };
            let accs = groups.entry(row.clone()).or_insert_with(|| {
                order.push(row);
                r.head.iter().filter_map(|h| if let HeadArg::Agg(k, _) = h { Some(Acc::new(*k)) } else { None }).collect()
            });
            let mut i = 0;
            for h in &r.head {
                if let HeadArg::Agg(_, arg) = h {
                    let v = match arg.as_ref().map(|e| eval(e, env)) {
                        None => None,
                        Some(Ok(v)) => Some(v),
                        Some(Err(m)) => {
                            report(&self.errors, r.span, m);
                            return true;
                        }
                    };
                    if let Err(m) = accs[i].add(v) {
                        report(&self.errors, r.span, m);
                    }
                    i += 1;
                }
            }
            true
        });
        order
            .into_iter()
            .map(|mut row| {
                let accs = &groups[&row];
                let mut i = 0;
                for (col, h) in r.head.iter().enumerate() {
                    if matches!(h, HeadArg::Agg(..)) {
                        row[col] = accs[i].result();
                        i += 1;
                    }
                }
                row
            })
            .collect()
    }

    /// Stores a step's buffer with its stamp; returns how many facts were new.
    pub fn insert(&mut self, buf: Vec<Derived>, step: u32) -> usize {
        let c = self.c;
        let mut added = 0;
        for Derived { rule: ri, row, from } in buf {
            let r = &c.rules[ri];
            let Some(mut row) = self.coerce_row(r, row) else { continue };
            let rel = &mut self.rels[r.pred];
            for (col, h) in r.head.iter().enumerate() {
                if matches!(h, HeadArg::Fresh) {
                    row[col] = Value::Int(rel.next_counter);
                    rel.next_counter += 1;
                }
            }
            if rel.insert(row, step, Some((ri as u32, from.into_boxed_slice()))) {
                added += 1;
            }
        }
        added
    }

    /// Messages of the violated restrictions.
    pub fn restrictions(&self) -> Vec<String> {
        let lines = LineIndex::new(self.src);
        let mut violations: Vec<String> = Vec::new();
        for r in &self.c.restrictions {
            let ctx = Ctx { same: &[], delta: None, cutoff: None, span: r.span, errors: &self.errors };
            let mut env = vec![None; r.nslots];
            exec(&r.plan, 0, &self.rels, &ctx, &mut env, &mut [], &mut |env, _| {
                let msg = match &r.message {
                    Some(e) => eval(e, env).map_or_else(|m| m, |v| v.to_string()),
                    None => format!("the restriction on line {} is violated", lines.line_col(r.span.start).0),
                };
                if !violations.contains(&msg) {
                    violations.push(msg);
                }
                violations.len() < 100
            });
        }
        violations
    }

    /// The model's cost under the weak constraints: per level, the sum of
    /// the weights of the distinct ways their bodies hold; (level, weight),
    /// the highest level first. Empty when there are no weak constraints.
    pub fn cost(&self) -> Result<Vec<(i64, i64)>, String> {
        let mut seen = std::collections::HashSet::new();
        let mut total: std::collections::BTreeMap<i64, i64> = std::collections::BTreeMap::new();
        let mut error = None;
        for (k, w) in self.c.weaks.iter().enumerate() {
            // a level that does not depend on the body is shown even at no cost
            let fixed = w.level.as_ref().map_or(Ok(Value::Int(1)), |l| eval(l, &vec![None; w.nslots]));
            if let Ok(Value::Int(level)) = fixed {
                total.entry(level).or_insert(0);
            }
            let ctx = Ctx { same: &[], delta: None, cutoff: None, span: w.span, errors: &self.errors };
            let mut env = vec![None; w.nslots];
            exec(&w.plan, 0, &self.rels, &ctx, &mut env, &mut [], &mut |env, _| {
                let int = |e: &CExpr, what: &str| match eval(e, env) {
                    Ok(Value::Int(i)) => Ok(i),
                    Ok(v) => Err(format!("the {what} of a penalty must be an integer, not {v}")),
                    Err(m) => Err(m),
                };
                let weight = int(&w.weight, "weight");
                let level = w.level.as_ref().map_or(Ok(1), |l| int(l, "level"));
                let (weight, level) = match (weight, level) {
                    (Ok(a), Ok(b)) => (a, b),
                    (Err(m), _) | (_, Err(m)) => {
                        error = Some(m);
                        return false;
                    }
                };
                let key: Vec<Value> = w.keys.iter().map(|&s| env[s].clone().unwrap_or(Value::Int(0))).collect();
                if seen.insert((k, weight, level, key)) {
                    *total.entry(level).or_insert(0) += weight;
                }
                true
            });
            if let Some(m) = error {
                return Err(m);
            }
        }
        Ok(total.into_iter().rev().collect())
    }

    pub fn answers(&self) -> Vec<AnswerView> {
        self.c
            .goals
            .iter()
            .map(|g| {
                let ctx = Ctx { same: &[], delta: None, cutoff: None, span: g.span, errors: &self.errors };
                let mut env = vec![None; g.nslots];
                let mut rows: Vec<Vec<Value>> = Vec::new();
                let mut seen = std::collections::HashSet::new();
                exec(&g.plan, 0, &self.rels, &ctx, &mut env, &mut [0], &mut |env, _| {
                    let row: Vec<Value> = g.outputs.iter().map(|&s| env[s].clone().unwrap_or(Value::Int(0))).collect();
                    if seen.insert(row.clone()) {
                        rows.push(row);
                    }
                    true
                });
                let goal = format!("?- {}", self.src.get(g.span.start..g.span.end).unwrap_or(""));
                AnswerView { goal, columns: g.columns.clone(), rows }
            })
            .collect()
    }

    pub fn views(&self, with_ext: bool) -> Vec<RelationView> {
        self.c
            .preds
            .iter()
            .zip(&self.rels)
            .filter(|(p, _)| with_ext || !p.ext)
            .map(|(p, r)| RelationView {
                name: p.name.clone(),
                ext: p.ext,
                columns: p.fields.iter().map(|f| f.name.clone()).collect(),
                types: p.fields.iter().map(|f| f.ty.name()).collect(),
                rows: r.rows.clone(),
                steps: r.stamps.clone(),
                from: r
                    .prov
                    .iter()
                    .map(|p| p.as_ref().map(|(rule, src)| (*rule as usize, src.iter().map(|&(q, id)| (self.c.preds[q as usize].name.clone(), id as usize)).collect())))
                    .collect(),
            })
            .collect()
    }

    /// Does an attributive of the rule, evaluated now with the rule's
    /// variables `env`, find a witness?
    pub fn witness(&self, r: &CRule, plan: &Plan, env: &[Option<Value>]) -> bool {
        let ctx = Ctx { same: &r.same, delta: None, cutoff: None, span: r.span, errors: &self.errors };
        let mut env = env.to_vec();
        exists(plan, &self.rels, &ctx, &mut env, &mut vec![0; r.same.len()], None)
    }
}

/// An aggregate accumulator.
struct Acc {
    kind: AggKind,
    n: i64,
    int_sum: Option<i64>,
    real_sum: f64,
    best: Option<Value>,
}

impl Acc {
    fn new(kind: AggKind) -> Self {
        Acc { kind, n: 0, int_sum: Some(0), real_sum: 0.0, best: None }
    }

    fn add(&mut self, v: Option<Value>) -> Result<(), String> {
        self.n += 1;
        let Some(v) = v else { return Ok(()) };
        match self.kind {
            AggKind::Count => {}
            AggKind::Sum | AggKind::Avg => {
                let x = v.as_f64().ok_or_else(|| format!("cannot sum the string '{v}'"))?;
                self.real_sum += x;
                self.int_sum = match (self.int_sum, &v) {
                    (Some(s), Value::Int(i)) => s.checked_add(*i),
                    _ => None,
                };
            }
            AggKind::Min | AggKind::Max => {
                let better = match &self.best {
                    None => true,
                    Some(b) => {
                        let o = compare(&v, b).ok_or_else(|| format!("cannot compare {} with {}", v.type_name(), b.type_name()))?;
                        if self.kind == AggKind::Min { o.is_lt() } else { o.is_gt() }
                    }
                };
                if better {
                    self.best = Some(v);
                }
            }
        }
        Ok(())
    }

    fn result(&self) -> Value {
        match self.kind {
            AggKind::Count => Value::Int(self.n),
            AggKind::Sum => self.int_sum.map_or(Value::real(self.real_sum), Value::Int),
            AggKind::Avg => Value::real(self.real_sum / self.n.max(1) as f64),
            AggKind::Min | AggKind::Max => self.best.clone().unwrap_or(Value::Int(0)),
        }
    }
}

fn load_value(v: Value, ty: &crate::ast::Type) -> Result<Value, String> {
    use crate::ast::Type;
    match (&v, ty) {
        (Value::Str(s), Type::Int | Type::Counter) => {
            let t = s.trim();
            t.parse::<i64>().map(Value::Int).or_else(|_| coerce(Value::real(t.parse::<f64>().map_err(|_| format!("'{s}' is not an int"))?), ty))
        }
        (Value::Str(s), Type::Real) => s.trim().parse::<f64>().map(Value::real).map_err(|_| format!("'{s}' is not a number")),
        (Value::Int(_) | Value::Real(_), Type::Str(_) | Type::Date) => Ok(Value::str(&v.to_string())),
        _ => coerce(v, ty),
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Ctx<'a> {
    same: &'a [bool],
    delta: Option<(Delta, u32)>,
    /// Inside an "as of the previous step" evaluation: facts before this stamp.
    cutoff: Option<u32>,
    span: Span,
    errors: &'a RefCell<Vec<Diagnostic>>,
}

impl Ctx<'_> {
    /// Semi-naive split. Atom delta: atoms before the delta atom read old
    /// facts, the delta atom the previous step's, atoms after it all.
    /// Attributive delta: every atom of the stratum reads old facts.
    fn mode(&self, atom: Option<usize>) -> Mode {
        match (atom, self.delta) {
            (None, _) => self.cutoff.map_or(Mode::All, Mode::Old),
            (Some(i), Some((Delta::Atom(k), d))) if self.same[i] => match i.cmp(&k) {
                std::cmp::Ordering::Less => Mode::Old(d),
                std::cmp::Ordering::Equal => Mode::Delta(d),
                std::cmp::Ordering::Greater => Mode::All,
            },
            (Some(i), Some((Delta::Attr(_), d))) if self.same[i] => Mode::Old(d),
            _ => Mode::All,
        }
    }

    fn report(&self, msg: String) {
        report(self.errors, self.span, msg);
    }
}

pub(crate) type Emit<'e> = dyn FnMut(&[Option<Value>], &[u32]) -> bool + 'e;

fn exists(plan: &Plan, rels: &[Relation], ctx: &Ctx, env: &mut [Option<Value>], ids: &mut [u32], cutoff: Option<u32>) -> bool {
    let inner = Ctx { cutoff, ..*ctx };
    let mut found = false;
    exec(plan, 0, rels, &inner, env, ids, &mut |_, _| {
        found = true;
        false
    });
    found
}

/// Runs `plan` from step `i`; calls `emit` per solution. Returns false when
/// `emit` asked to stop.
fn exec(plan: &Plan, i: usize, rels: &[Relation], ctx: &Ctx, env: &mut [Option<Value>], ids: &mut [u32], emit: &mut Emit) -> bool {
    let Some(step) = plan.steps.get(i) else { return emit(env, ids) };
    match step {
        Step::Scan { atom, pred, mask, args } => {
            let rel = &rels[*pred];
            let (lo, hi) = rel.bounds(ctx.mode(*atom));
            if *mask == 0 {
                for id in lo..hi {
                    if !visit(plan, i, rels, ctx, env, ids, emit, rel, *atom, args, id) {
                        return false;
                    }
                }
                return true;
            }
            let mut key = Vec::new();
            for (c, a) in args.iter().enumerate() {
                if let ArgOp::Key(e) = a {
                    match eval(e, env).map(|v| coerce(v, &rel.types[c])) {
                        Ok(Ok(v)) => key.push(v),
                        Ok(Err(_)) => return true, // a value of another type never matches
                        Err(m) => {
                            ctx.report(m);
                            return true;
                        }
                    }
                }
            }
            let found = rel.lookup(*mask, &key);
            let from = found.partition_point(|&x| (x as usize) < lo);
            let to = found.partition_point(|&x| (x as usize) < hi);
            for &id in &found[from..to] {
                if !visit(plan, i, rels, ctx, env, ids, emit, rel, *atom, args, id as usize) {
                    return false;
                }
            }
            true
        }
        Step::Filter { cmp, l, r } => {
            let (a, b) = match (eval(l, env), eval(r, env)) {
                (Ok(a), Ok(b)) => (a, b),
                (Err(m), _) | (_, Err(m)) => {
                    ctx.report(m);
                    return true;
                }
            };
            match compare(&a, &b) {
                Some(o) if cmp.test(o) => exec(plan, i + 1, rels, ctx, env, ids, emit),
                Some(_) => true,
                None => {
                    ctx.report(format!("cannot compare {} '{a}' with {} '{b}'", a.type_name(), b.type_name()));
                    true
                }
            }
        }
        Step::Bind { slot, expr } => match eval(expr, env) {
            Ok(v) => {
                env[*slot] = Some(v);
                let more = exec(plan, i + 1, rels, ctx, env, ids, emit);
                env[*slot] = None;
                more
            }
            Err(m) => {
                ctx.report(m);
                true
            }
        },
        Step::Exists { negated, attr, plan: inner, .. } => {
            let holds = match (attr, ctx.delta) {
                // The attributive's own delta pass: true now, but not before this step.
                (Some(a), Some((Delta::Attr(k), d))) if *a == k => {
                    exists(inner, rels, ctx, env, ids, ctx.cutoff) && !exists(inner, rels, ctx, env, ids, Some(d))
                }
                _ => exists(inner, rels, ctx, env, ids, ctx.cutoff),
            };
            if holds != *negated { exec(plan, i + 1, rels, ctx, env, ids, emit) } else { true }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn visit(
    plan: &Plan,
    i: usize,
    rels: &[Relation],
    ctx: &Ctx,
    env: &mut [Option<Value>],
    ids: &mut [u32],
    emit: &mut Emit,
    rel: &Relation,
    atom: Option<usize>,
    args: &[ArgOp],
    id: usize,
) -> bool {
    let row = &rel.rows[id];
    let mut matched = true;
    for (c, a) in args.iter().enumerate() {
        match a {
            ArgOp::Bind(s) => env[*s] = Some(row[c].clone()),
            ArgOp::Check(s) => {
                if !env[*s].as_ref().is_some_and(|v| same(v, &row[c])) {
                    matched = false;
                    break;
                }
            }
            ArgOp::Key(_) | ArgOp::Ignore => {}
        }
    }
    if let Some(slot) = atom.and_then(|o| ids.get_mut(o)) {
        *slot = id as u32;
    }
    let more = !matched || exec(plan, i + 1, rels, ctx, env, ids, emit);
    // Slots a scan binds were unbound before it, so clearing them restores the state.
    for a in args {
        if let ArgOp::Bind(s) = a {
            env[*s] = None;
        }
    }
    more
}

/// Compares two costs of the weak constraints: the higher levels first, a
/// level missing from one counting as weight 0 there.
pub fn compare_cost(a: &[(i64, i64)], b: &[(i64, i64)]) -> std::cmp::Ordering {
    let weight = |c: &[(i64, i64)], level: i64| c.iter().find(|x| x.0 == level).map_or(0, |x| x.1);
    let mut levels: Vec<i64> = a.iter().chain(b).map(|x| x.0).collect();
    levels.sort_unstable_by(|x, y| y.cmp(x));
    levels.dedup();
    levels.iter().map(|&l| weight(a, l).cmp(&weight(b, l))).find(|o| o.is_ne()).unwrap_or(std::cmp::Ordering::Equal)
}
