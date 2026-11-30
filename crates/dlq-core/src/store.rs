//! The step-stamped fact store.
//!
//! Every fact records the step that derived it (0 for given facts). Rows are
//! appended in step order, so the facts of one step form a contiguous range:
//! the delta of the semi-naive evaluation, the partial model `~{..}` reads
//! (everything before the current step), and, later, the trail a search
//! backtracks by truncating.

use std::collections::{HashMap, HashSet};

use crate::ast::Type;
use crate::value::Value;

/// The derivation of a fact: the rule, and the (predicate, fact id) each of
/// its top-level body atoms matched. Empty for an aggregate.
pub type Prov = (u32, Box<[(u32, u32)]>);

/// Which facts a scan sees, by stamp.
#[derive(Clone, Copy, Debug)]
pub enum Mode {
    All,
    /// Exactly the facts of this step.
    Delta(u32),
    /// The facts of earlier steps.
    Old(u32),
}

pub struct Relation {
    pub types: Vec<Type>,
    pub rows: Vec<Vec<Value>>,
    pub stamps: Vec<u32>,
    /// How each fact was first derived (None: a given fact).
    pub prov: Vec<Option<Prov>>,
    /// The next number a fresh counter value gets.
    pub next_counter: i64,
    /// Duplicate filter; `None` for predicates with a counter column.
    set: Option<HashSet<Vec<Value>>>,
    indexes: Vec<(u64, HashMap<Vec<Value>, Vec<u32>>)>,
    counter_cols: Vec<usize>,
}

impl Relation {
    pub fn new(types: Vec<Type>, bag: bool) -> Self {
        let counter_cols = types.iter().enumerate().filter(|(_, t)| **t == Type::Counter).map(|(i, _)| i).collect();
        Relation {
            types,
            rows: Vec::new(),
            stamps: Vec::new(),
            prov: Vec::new(),
            next_counter: 1,
            set: (!bag).then(HashSet::new),
            indexes: Vec::new(),
            counter_cols,
        }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn add_index(&mut self, mask: u64) {
        if self.indexes.iter().any(|(m, _)| *m == mask) {
            return;
        }
        let mut map: HashMap<Vec<Value>, Vec<u32>> = HashMap::new();
        for (id, row) in self.rows.iter().enumerate() {
            map.entry(key_of(row, mask)).or_default().push(id as u32);
        }
        self.indexes.push((mask, map));
    }

    /// Appends a fact; returns false if an equal fact is already stored.
    pub fn insert(&mut self, row: Vec<Value>, stamp: u32, prov: Option<Prov>) -> bool {
        debug_assert!(self.stamps.last().is_none_or(|&s| s <= stamp), "stamps must not decrease");
        if let Some(set) = &mut self.set {
            if set.contains(&row) {
                return false;
            }
            set.insert(row.clone());
        }
        let id = self.rows.len() as u32;
        for (mask, map) in &mut self.indexes {
            map.entry(key_of(&row, *mask)).or_default().push(id);
        }
        for &c in &self.counter_cols {
            if let Value::Int(v) = row[c] {
                if v >= self.next_counter {
                    self.next_counter = v.saturating_add(1);
                }
            }
        }
        self.rows.push(row);
        self.stamps.push(stamp);
        self.prov.push(prov);
        true
    }

    /// Is an equal fact stored? (Always false for counter predicates.)
    pub fn contains(&self, row: &[Value]) -> bool {
        self.set.as_ref().is_some_and(|s| s.contains(row))
    }

    /// Undoes the latest insertions down to `len` facts (the search's backtracking).
    pub fn truncate(&mut self, len: usize, next_counter: i64) {
        while self.rows.len() > len {
            let row = self.rows.pop().expect("non-empty");
            self.stamps.pop();
            self.prov.pop();
            let id = self.rows.len() as u32;
            for (mask, map) in &mut self.indexes {
                let key = key_of(&row, *mask);
                if let Some(ids) = map.get_mut(&key) {
                    debug_assert_eq!(ids.last(), Some(&id), "the newest fact is last in its index list");
                    ids.pop();
                    if ids.is_empty() {
                        map.remove(&key);
                    }
                }
            }
            if let Some(set) = &mut self.set {
                set.remove(&row);
            }
        }
        self.next_counter = next_counter;
    }

    /// Ids of the facts whose masked columns equal `key`, in ascending order.
    pub fn lookup(&self, mask: u64, key: &[Value]) -> &[u32] {
        self.indexes.iter().find(|(m, _)| *m == mask).and_then(|(_, map)| map.get(key)).map_or(&[], Vec::as_slice)
    }

    /// The id range a mode admits.
    pub fn bounds(&self, mode: Mode) -> (usize, usize) {
        match mode {
            Mode::All => (0, self.len()),
            Mode::Delta(d) => (self.stamps.partition_point(|&s| s < d), self.stamps.partition_point(|&s| s <= d)),
            Mode::Old(d) => (0, self.stamps.partition_point(|&s| s < d)),
        }
    }
}

fn key_of(row: &[Value], mask: u64) -> Vec<Value> {
    row.iter().enumerate().filter(|(c, _)| mask >> c & 1 == 1).map(|(_, v)| v.clone()).collect()
}
