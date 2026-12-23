//! What lowering and engines report besides a result (ADR 0181 s.3).

use std::fmt;

use dive_ir::Origin;

/// The kind of a model error. A model error is not an unsupported feature.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum FaultClass {
    /// Evaluating an expression failed.
    Evaluation,
    /// An `ASSUME` is false.
    Assumption,
    /// The configuration is wrong.
    Configuration,
}

/// Something a problem needs that an engine may lack.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Feature {
    /// State invariants.
    Invariants,
    /// Deadlock checking.
    Deadlock,
    /// `[][A]_v` properties.
    ActionProperty,
    /// Temporal properties.
    Temporal,
    /// Strong fairness.
    StrongFairness,
    /// Invariants over traces.
    TraceInvariant,
    /// State constraints.
    Constraint,
    /// Action constraints.
    ActionConstraint,
    /// Symmetry reduction.
    Symmetry,
    /// `VIEW`.
    View,
    /// Inductive proof.
    Induction,
    /// Bounded checking.
    Bounded,
    /// Sampling.
    Sample,
    /// Constants left open.
    OpenConstants,
    /// Values without a finite bound.
    UnboundedValues,
    /// A language form lowering or a backend lacks.
    Construct(&'static str),
}

/// A refusal: nothing was approximated. No code reads `detail` to decide what
/// to do next.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsupported {
    /// What is missing.
    pub feature: Feature,
    /// The explanation for the user.
    pub detail: String,
    /// Where the specification uses it.
    pub at: Option<Origin>,
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.detail)
    }
}

impl std::error::Error for Unsupported {}
