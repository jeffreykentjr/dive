//! Symbolic finite-state safety checking for TLA+.
//!
//! The crate takes a bound safety question, a [`SymbolicInput`], and answers
//! it on binary decision diagrams ([`dive_bdd`]): exact distinct and generated
//! state counts, an inductive proof, or a counterexample candidate. It is the
//! Rust port of dive's symbolic preview (ADR 0168).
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
pub mod input;
pub mod layout;
pub mod limits;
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
pub mod probe;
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
pub mod sort;
pub mod space;
pub mod spec;
#[allow(
    clippy::all,
    clippy::pedantic,
    clippy::unwrap_used,
    clippy::expect_used,
    missing_docs,
    reason = "throwaway spike"
)]
pub mod spike;
pub mod symmetry;
pub mod system;
pub mod term;
pub mod unroll;
pub mod value;
pub mod whole;
pub mod witness;

pub use error::{Error, StopReason};
pub use input::{Constant, InputFormat, NamedExpr, Profile, SymbolicInput, Symmetry};
pub use limits::{CancelHook, Config, Limits};
pub use ordered::OrderedMap;
pub use probe::Probe;
pub use pyjson::Json;
pub use report::{Row, Status};
pub use session::{Finding, Flow, Mode, Options, Session, Step};
