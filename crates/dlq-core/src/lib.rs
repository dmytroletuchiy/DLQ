//! DLQ (Quantified Datalog): parser, analysis and two evaluation modes.
//!
//! Pipeline: [`lexer`] -> [`parser`] (AST in [`ast`]) -> [`compile`] (name
//! resolution, safety, stratification, query plans) -> [`eval`] (step-wise
//! semi-naive evaluation) or [`search`] (model search over derivation
//! orders), both over the step-stamped fact store in [`store`].
//! [`data`] and [`sqlite`] load external tables and export models.

pub mod ast;
pub mod compile;
pub mod data;
pub mod diag;
pub mod eval;
pub mod graph;
pub mod json;
pub mod layout;
pub mod lexer;
pub mod outline;
pub mod parser;
mod search;
pub mod sqlite;
pub mod store;
pub mod value;

pub use data::ExtTable;
pub use eval::{AnswerView, ModelView, Options, Outcome, RelationView, RuleInfo, RunMode, SearchStats, SearchTrace, TraceEvent, compare_cost, run};
