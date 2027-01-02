//! Symbolic finite-state safety checking for TLA+.
//!
//! The crate takes a bound safety question, a [`SymbolicInput`], and answers
//! it on binary decision diagrams ([`dive_bdd`]): exact distinct and generated
//! state counts, an inductive proof, or a counterexample candidate. It is the
//! Rust implementation of the symbolic engine (ADR 0168).
//!
//! # API stability
//!
//! The engine modules in this crate are unstable implementation interfaces.
//! They are public so that other workspace crates can assemble and test the
//! engines. Applications should use `dive_api::symbolic`. The compatibility
//! policy for reports and stored proofs applies to their serialized formats
//! independently of these Rust interfaces (ADR 0169).
//!
//! # Purity
//!
//! Nothing here reads or writes a file, the clock, the environment or a
//! subprocess. Callers pass document bytes in and get typed rows and bytes
//! back. Budgets and cancellation arrive through [`Limits`]. A counterexample
//! leaves as an unvalidated [`witness::Trace`]; `dive-api` replays it through
//! the independent validator before anything reports a violation.
//!
#![forbid(unsafe_code)]

/// The SHA-256 of this crate's covered sources, computed by its build script
/// (ADR 0175). The symbolic implementation identity combines it with the
/// other covered crates' digests, so a stored receipt, seal or obligation
/// cache from a build with other sources authorizes nothing.
pub const SOURCE_DIGEST: &str = env!("DIVE_SOURCE_DIGEST");

pub mod allocate;
pub mod bdd;
pub mod bind;
pub mod branches;
mod conjuncts;
pub mod count;
pub mod datum;
pub mod dialect;
pub mod encode;
pub mod error;
pub mod eval;
pub mod finding;
pub mod fixture;
pub mod formats;
pub mod induction;
mod inferred;
pub use inferred::{
    Ahead, TRIALS as LAYOUT_TRIALS, Unanswered, over_layouts, over_packed_layouts,
    over_reached_packed_layouts,
};
pub mod input;
pub mod layout;
pub mod limits;
pub mod lower;
pub mod model;
pub mod named;
pub mod occupancy;
pub mod ops;
pub mod orbit;
pub mod ordered;
pub mod packed;
pub mod partition;
pub mod path;
pub mod predicate;
pub mod property;
pub mod pyjson;
pub mod pyrepr;
pub mod recheck;
pub mod refine;
pub mod report;
pub mod schedule;
pub mod seal;
pub mod search;
pub mod select;
pub mod session;
pub mod spec;
pub mod step_box;
pub mod symmetry;
pub mod system;
pub mod temporal;
pub mod term;
pub mod value;
pub mod whole;
pub mod witness;

pub use error::{Error, LayoutExit, StopReason};
pub use input::{
    Constant, InputFormat, NamedExpr, Profile, SymbolicInput, Symmetry, VIEW_OBLIGATION,
};
pub use limits::{CancelHook, Config, Limits};
pub use ordered::OrderedMap;
pub use pyjson::Json;
pub use report::{Row, Status};
pub use session::{Finding, Flow, Mode, Options, Session, Step};
