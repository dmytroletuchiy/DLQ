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
//! The surviving outcomes are the models. For programs without counters these
//! are the answer sets of the program read with `~` as negation as failure
//! (computation-based characterization). States and models are compared up
//! to counter renumbering, so permutations that only renumber facts are
//! explored once.

use std::collections::HashSet;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use crate::compile::{AttrKind, Step};
use crate::eval::{Derived, Engine, ModelView, Outcome, SearchStats, sources};
use crate::value::Value;

pub(crate) fn run(engine: &mut Engine, stable: bool, out: &mut Outcome) {
    let mut s = Search {
        eng: engine,
        stable,
        memo: HashSet::new(),
        model_keys: HashSet::new(),
        fired: Vec::new(),
        fired_keys: HashSet::new(),
        models: Vec::new(),
        stats: SearchStats { complete: true, ..SearchStats::default() },
        stopped: None,
        serial: 0,
    };
    s.dfs(0);
    let Search { models, stats, stopped, serial: _, .. } = s;
    out.ran = true;
    out.stopped = stopped;
    out.relations = engine.views(true).into_iter().filter(|r| r.ext).collect();
    out.facts = models.first().map_or(0, |m| m.relations.iter().map(|r| r.rows.len()).sum());
    out.answers = models.first().map(|m| m.answers.clone()).unwrap_or_default();
    out.models = models;
    out.search = Some(stats);
}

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
    model_keys: HashSet<u64>,
    fired: Vec<Fired>,
    fired_keys: HashSet<(usize, Vec<u32>)>,
    models: Vec<ModelView>,
    stats: SearchStats,
    stopped: Option<String>,
    /// Stamp of the latest fact: facts are numbered in derivation order.
    serial: u32,
}

impl Search<'_, '_> {
    /// Explores from stratum `si`; returns false to stop the whole search.
    fn dfs(&mut self, mut si: usize) -> bool {
        let c = self.eng.c;
        let mark = self.eng.mark();
        let serial = self.serial;
        let mut more = true;
        while si < c.strata.len() && !c.strata[si].choice {
            if let Err(m) = self.eng.run_stratum(&c.strata[si], &mut self.serial) {
                self.stopped = Some(m);
                more = false;
                break;
            }
            si += 1;
        }
        if more {
            more = if si == c.strata.len() { self.leaf() } else { self.branch(si) };
        }
        self.eng.restore(&mark);
        self.serial = serial;
        more
    }

    fn branch(&mut self, si: usize) -> bool {
        if self.stats.states >= self.eng.opts.max_states {
            self.stats.complete = false;
            self.stopped = Some(format!("search stopped after {} states (the limit)", self.stats.states));
            return false;
        }
        if !self.memo.insert(self.state_key(si)) {
            return true;
        }
        self.stats.states += 1;
        let cands = self.candidates(si);
        if cands.is_empty() {
            return self.dfs(si + 1);
        }
        for cand in cands {
            let mark = self.eng.mark();
            let serial = self.serial;
            self.serial += 1;
            let from = if cand.env.is_empty() { Vec::new() } else { sources(&self.eng.c.rules[cand.rule], &cand.key.1) };
            if self.eng.insert(vec![Derived { rule: cand.rule, row: cand.row, from }], self.serial) == 0 {
                self.serial = serial;
                continue;
            }
            self.fired_keys.insert(cand.key.clone());
            self.fired.push(Fired { rule: cand.rule, env: cand.env });
            let more = self.branch(si);
            self.fired.pop();
            self.fired_keys.remove(&cand.key);
            self.eng.restore(&mark);
            self.serial = serial;
            if !more {
                return false;
            }
        }
        true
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
        let eng: &Engine = self.eng;
        let c = eng.c;
        for f in self.fired.iter().filter(|f| !f.env.is_empty()) {
            let r = &c.rules[f.rule];
            let broken = r.full.steps.iter().any(|s| match s {
                Step::Exists { negated: true, kind, plan, .. } if *kind == AttrKind::Cyclic || (self.stable && *kind == AttrKind::Partial) => {
                    eng.witness(r, plan, &f.env)
                }
                _ => false,
            });
            if broken {
                self.stats.rejected_by_persistence += 1;
                return true;
            }
        }
        if !eng.restrictions().is_empty() {
            self.stats.rejected_by_restrictions += 1;
            return true;
        }
        if self.model_keys.insert(self.model_key()) {
            self.models.push(ModelView { relations: eng.views(false), answers: eng.answers() });
            if self.models.len() >= eng.opts.max_models {
                self.stats.complete = false;
                self.stopped = Some(format!("search stopped after {} models (the limit)", self.models.len()));
                return false;
            }
        }
        true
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
