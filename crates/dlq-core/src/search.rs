//! Model search: search over derivation orders.
//!
//! Strata whose outcome does not depend on the order of derivation are
//! evaluated step-wise, deterministically. In a *choice* stratum (one whose rules read
//! the stratum itself through `~{..}` or through a full attributive inside a
//! recursive cycle) the search fires one rule instance at a time and branches
//! on which one: an instance is applicable when its body holds in the current
//! state, reading every attributive over the stratum as "already / not yet",
//! and has not fired before (minimality principle). A branch ends when no
//! instance is applicable; then
//!
//! * every cyclic `~[..]` an instance relied on must still hold in the final
//!   model (it means "does not exist", not "not yet"); in stable mode the same
//!   is required of every `~{..}`;
//! * the restrictions must hold.
//!
//! With weak constraints the search goes on over every derivation order and
//! keeps only the models of the least cost (see [`crate::eval::compare_cost`]).
//!
//! The surviving outcomes are the models. For programs without counters these
//! are the answer sets of the program read with `~` as negation as failure
//! (computation-based characterization). States and models are compared up
//! to counter renumbering, so permutations that only renumber facts are
//! explored once.

use std::collections::{HashMap, HashSet};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use crate::compile::{AttrKind, Step};
use crate::eval::{Derived, Engine, Mark, ModelView, Outcome, SearchStats, SearchTrace, TraceEvent, compare_cost, sources};
use crate::value::Value;

pub(crate) fn run(engine: &mut Engine, stable: bool, out: &mut Outcome) {
    let trace = engine.opts.trace.then(SearchTrace::default);
    let mut s = Search {
        eng: engine,
        stable,
        memo: HashSet::new(),
        model_keys: HashMap::new(),
        fired: Vec::new(),
        fired_keys: HashSet::new(),
        models: Vec::new(),
        stats: SearchStats { complete: true, ..SearchStats::default() },
        stopped: None,
        serial: 0,
        trace,
        found: 0,
    };
    let start = s.eng.mark();
    s.explore();
    s.eng.restore(&start);
    let Search { models, stats, stopped, trace, .. } = s;
    out.ran = true;
    out.stopped = stopped;
    out.relations = engine.views(true).into_iter().filter(|r| r.ext).collect();
    out.facts = models.first().map_or(0, |m| m.relations.iter().map(|r| r.rows.len()).sum());
    out.answers = models.first().map(|m| m.answers.clone()).unwrap_or_default();
    out.cost = models.first().map(|m| m.cost.clone()).unwrap_or_default();
    out.models = models;
    out.search = Some(stats);
    out.trace = trace;
}

/// The events a trace keeps: enough to watch, small enough to send to a page.
const TRACE_LIMIT: usize = 3_000;

struct Fired {
    rule: usize,
    env: Vec<Option<Value>>,
}

struct Candidate {
    rule: usize,
    row: Vec<Value>,
    env: Vec<Option<Value>>,
    key: (usize, Vec<u32>),
}

struct Search<'e, 'c> {
    eng: &'e mut Engine<'c>,
    stable: bool,
    memo: HashSet<u64>,
    /// Each distinct model's key and its number in the order found.
    model_keys: HashMap<u64, usize>,
    /// Distinct models found so far (some dropped by the weak constraints).
    found: usize,
    fired: Vec<Fired>,
    fired_keys: HashSet<(usize, Vec<u32>)>,
    models: Vec<ModelView>,
    stats: SearchStats,
    stopped: Option<String>,
    /// Stamp of the latest fact: facts are numbered in derivation order.
    serial: u32,
    trace: Option<SearchTrace>,
}

/// The search's work, on an explicit stack rather than the call stack: a
/// derivation order may run to thousands of facts (a counter numbering new
/// facts for ever), deeper than the call stack - above all WebAssembly's - holds.
enum Task {
    /// Evaluate the deterministic strata from this one, then branch or end.
    Enter(usize),
    /// Undo what an `Enter` derived.
    Leave { mark: Mark, serial: u32 },
    /// A choice point in this stratum.
    Branch(usize),
    /// Fire the next of a choice point's candidates.
    Try { si: usize, cands: std::vec::IntoIter<Candidate> },
    /// Undo a fired candidate once its subtree is explored.
    Unfire { mark: Mark, serial: u32, key: (usize, Vec<u32>) },
}

impl Search<'_, '_> {
    /// Depth-first over the derivation orders; stops early at a limit or an error.
    fn explore(&mut self) {
        let mut stack = vec![Task::Enter(0)];
        while let Some(task) = stack.pop() {
            let more = match task {
                Task::Enter(si) => self.enter(si, &mut stack),
                Task::Leave { mark, serial } => {
                    self.eng.restore(&mark);
                    self.serial = serial;
                    true
                }
                Task::Branch(si) => self.branch(si, &mut stack),
                Task::Try { si, cands } => {
                    self.try_next(si, cands, &mut stack);
                    true
                }
                Task::Unfire { mark, serial, key } => {
                    self.fired.pop();
                    self.fired_keys.remove(&key);
                    self.eng.restore(&mark);
                    self.serial = serial;
                    true
                }
            };
            if !more {
                return;
            }
        }
    }

    fn enter(&mut self, mut si: usize, stack: &mut Vec<Task>) -> bool {
        let c = self.eng.c;
        stack.push(Task::Leave { mark: self.eng.mark(), serial: self.serial });
        while si < c.strata.len() && !c.strata[si].choice {
            if let Err(m) = self.eng.run_stratum(&c.strata[si], &mut self.serial) {
                self.stopped = Some(m);
                return false;
            }
            si += 1;
        }
        if si == c.strata.len() {
            return self.leaf();
        }
        stack.push(Task::Branch(si));
        true
    }

    fn branch(&mut self, si: usize, stack: &mut Vec<Task>) -> bool {
        if self.stats.states >= self.eng.opts.max_states {
            self.stats.complete = false;
            self.stopped = Some(format!("search stopped after {} states (the limit)", self.stats.states));
            return false;
        }
        if self.fired.len() >= self.eng.opts.max_depth {
            self.stats.complete = false;
            self.stopped = Some(format!(
                "search stopped: one derivation order passed {} facts without ending (the limit); the program does not converge under model search",
                self.fired.len()
            ));
            return false;
        }
        if !self.memo.insert(self.state_key(si)) {
            self.record(|depth| TraceEvent::Seen { depth });
            return true;
        }
        self.stats.states += 1;
        let cands = self.candidates(si);
        if cands.is_empty() {
            stack.push(Task::Enter(si + 1));
        } else {
            stack.push(Task::Try { si, cands: cands.into_iter() });
        }
        true
    }

    /// Fires the next candidate that derives a new fact, and schedules its
    /// subtree, then its undoing, then the candidates after it.
    fn try_next(&mut self, si: usize, mut cands: std::vec::IntoIter<Candidate>, stack: &mut Vec<Task>) {
        while let Some(cand) = cands.next() {
            let mark = self.eng.mark();
            let serial = self.serial;
            self.serial += 1;
            let from = if cand.env.is_empty() { Vec::new() } else { sources(&self.eng.c.rules[cand.rule], &cand.key.1) };
            let fired_row = if self.trace.is_some() { cand.row.clone() } else { Vec::new() };
            if self.eng.insert(vec![Derived { rule: cand.rule, row: cand.row, from }], self.serial) == 0 {
                self.serial = serial;
                continue;
            }
            self.fired_keys.insert(cand.key.clone());
            self.fired.push(Fired { rule: cand.rule, env: cand.env });
            if self.trace.is_some() {
                let pred = self.eng.c.preds[self.eng.c.rules[cand.rule].pred].name.clone();
                self.record(|depth| TraceEvent::Fire { depth, pred, row: fired_row });
            }
            stack.push(Task::Try { si, cands });
            stack.push(Task::Unfire { mark, serial, key: cand.key });
            stack.push(Task::Branch(si));
            return;
        }
    }

    /// The rule instances of stratum `si` that may fire now.
    fn candidates(&self, si: usize) -> Vec<Candidate> {
        let eng: &Engine = self.eng;
        let c = eng.c;
        let mut out: Vec<Candidate> = Vec::new();
        let mut rows_seen: HashSet<(usize, Vec<Value>)> = HashSet::new();
        for &ri in &c.strata[si].rules {
            let r = &c.rules[ri];
            let bag = c.preds[r.pred].bag();
            let mut offer = |row: Vec<Value>, env: Vec<Option<Value>>, key: (usize, Vec<u32>)| {
                if self.fired_keys.contains(&key) {
                    return;
                }
                let Some(row) = eng.coerce_row(r, row) else { return };
                if !bag && (eng.rels[r.pred].contains(&row) || !rows_seen.insert((r.pred, row.clone()))) {
                    return;
                }
                out.push(Candidate { rule: ri, row, env, key });
            };
            if r.agg {
                for (i, row) in eng.agg_rows(ri).into_iter().enumerate() {
                    offer(row, Vec::new(), (ri, vec![i as u32]));
                }
                continue;
            }
            eng.solutions(r, &r.full, None, &mut |env, ids| {
                if let Some(row) = eng.head_row(r, env) {
                    offer(row, env.to_vec(), (ri, ids.to_vec()));
                }
                true
            });
        }
        out
    }

    fn leaf(&mut self) -> bool {
        self.stats.leaves += 1;
        if let Some(rule) = self.broken_rule() {
            self.stats.rejected_by_persistence += 1;
            self.record(|depth| TraceEvent::Persistence { depth, rule });
            return true;
        }
        let violations = self.eng.restrictions();
        if !violations.is_empty() {
            self.stats.rejected_by_restrictions += 1;
            let message = violations.join("; ");
            self.record(|depth| TraceEvent::Restriction { depth, message });
            return true;
        }
        let key = self.model_key();
        if let Some(&index) = self.model_keys.get(&key) {
            self.record(|depth| TraceEvent::Model { depth, index, new: false, cost: Vec::new() });
            return true;
        }
        let index = self.found;
        self.found += 1;
        self.model_keys.insert(key, index);
        let cost = match self.eng.cost() {
            Ok(c) => c,
            Err(m) => {
                self.stopped = Some(m);
                return false;
            }
        };
        let shown = cost.clone();
        self.record(|depth| TraceEvent::Model { depth, index, new: true, cost: shown });
        // the weak constraints: keep the cheapest models only
        match self.models.first().map(|m| compare_cost(&cost, &m.cost)) {
            Some(std::cmp::Ordering::Greater) => {
                self.stats.costlier += 1;
                return true;
            }
            Some(std::cmp::Ordering::Less) => {
                self.stats.costlier += self.models.len();
                self.models.clear();
            }
            _ => {}
        }
        self.models.push(ModelView { relations: self.eng.views(false), answers: self.eng.answers(), cost });
        if self.models.len() >= self.eng.opts.max_models {
            self.stats.complete = false;
            self.stopped = Some(format!("search stopped after {} models (the limit)", self.models.len()));
            return false;
        }
        true
    }

    /// A fired rule whose cyclic `~[..]` (in stable mode, also `~{..}`) no
    /// longer holds in the outcome, if there is one.
    fn broken_rule(&self) -> Option<usize> {
        let eng: &Engine = self.eng;
        let c = eng.c;
        self.fired.iter().filter(|f| !f.env.is_empty()).find_map(|f| {
            let r = &c.rules[f.rule];
            let broken = r.full.steps.iter().any(|s| match s {
                Step::Exists { negated: true, kind, plan, .. } if *kind == AttrKind::Cyclic || (self.stable && *kind == AttrKind::Partial) => {
                    eng.witness(r, plan, &f.env)
                }
                _ => false,
            });
            broken.then_some(f.rule)
        })
    }

    /// Adds an event to the trace, if there is one and it has room.
    fn record(&mut self, event: impl FnOnce(usize) -> TraceEvent) {
        let depth = self.fired.len();
        if let Some(t) = &mut self.trace {
            if t.events.len() < TRACE_LIMIT {
                t.events.push(event(depth));
            } else {
                t.truncated = true;
            }
        }
    }

    /// The derived facts up to counter renumbering.
    fn model_key(&self) -> u64 {
        let c = self.eng.c;
        let mut h = DefaultHasher::new();
        for (p, rel) in self.eng.rels.iter().enumerate() {
            if c.preds[p].ext {
                continue;
            }
            let keep = &c.canon[p];
            let mut rows: Vec<u64> = rel
                .rows
                .iter()
                .map(|row| {
                    let mut rh = DefaultHasher::new();
                    row.iter().zip(keep).filter(|(_, k)| **k).for_each(|(v, _)| v.hash(&mut rh));
                    rh.finish()
                })
                .collect();
            rows.sort_unstable();
            (p, rows).hash(&mut h);
        }
        h.finish()
    }

    fn state_key(&self, si: usize) -> u64 {
        let mut h = DefaultHasher::new();
        (si, self.model_key()).hash(&mut h);
        h.finish()
    }
}
