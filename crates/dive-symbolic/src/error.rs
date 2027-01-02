//! Why the engine did not produce a result.
//!
//! The variants mirror the exceptions of the Python engine. [`Error::Refusal`]
//! and [`Error::NeedsValuePermutation`] become an `unsupported` row
//! ([`Status::Unsupported`]), [`Error::Stopped`] a
//! `stopped` row ([`Status::Stopped`]) and
//! [`Error::Bug`] an `error` row ([`Status::Error`]).
//! [`Error::Grow`] and [`Error::ChangedRelation`] steer the
//! set-domain refinement loop and never reach a caller of a finished port.

use std::fmt;

use dive_bdd::BddError;

use crate::pyrepr::Key;
use crate::report::Status;

/// A reachable set member missing from a refined set-valued field: the field's
/// path and the member's key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Coord {
    /// The field: the variable's name, then the function indices that lead
    /// to it.
    pub path: Vec<Key>,
    /// The member.
    pub key: Key,
}

/// Why a run stopped without a semantic result.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum StopReason {
    /// A diagram operation needed more nodes than [`Limits`](crate::Limits)
    /// allows.
    NodeBudget {
        /// The budget, in decision nodes.
        budget: usize,
    },
    /// The cancel hook fired. The caller knows whether that was a deadline or
    /// an interrupt and words the row.
    Canceled,
    /// A named size budget of one strategy was reached.
    Budget(String),
    /// A violation was found, but its counterexample is longer than the
    /// limit. It was not built, so nothing confirms the violation.
    LongCounterexample {
        /// What is violated, such as `invariant Safe`.
        violated: String,
        /// The states the counterexample has at least, when that is known.
        states: Option<usize>,
        /// The most states it may have.
        limit: u64,
    },
}

impl fmt::Display for StopReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NodeBudget { .. } => f.write_str("memory exhausted"),
            Self::Canceled => f.write_str("interrupted"),
            Self::Budget(reason) => f.write_str(reason),
            Self::LongCounterexample {
                violated,
                states,
                limit,
            } => {
                write!(f, "found a violation of {violated}")?;
                if let Some(states) = states {
                    write!(f, " with a counterexample of at least {states} states")?;
                }
                write!(
                    f,
                    ", more than the limit of {limit} states; no trace is shown and the \
                     violation is not confirmed by a replay"
                )
            }
        }
    }
}

/// Where a reached state's action leaves the finite layout. A caller that can
/// answer over another layout matches this, not the reason's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutExit {
    /// The search reached a source of the step.
    Reached,
    /// A source in a layer of the bounded path takes the step.
    PathSource,
}

impl LayoutExit {
    /// The reason the row carries.
    #[must_use]
    pub const fn reason(self) -> &'static str {
        match self {
            Self::Reached => "reachable source emits an assignment outside finite layout",
            Self::PathSource => "symbolic path source emits outside the finite layout",
        }
    }
}

/// Why the engine did not produce a result.
///
/// ```
/// use dive_symbolic::{Error, Status};
///
/// let refusal = Error::refusal("empty Init");
/// assert_eq!(refusal.to_string(), "empty Init");
/// assert_eq!(refusal.status(), Status::Unsupported);
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The finite fragment or this layout cannot represent the program.
    /// Nothing was approximated. The text is the reason the row carries.
    Refusal(String),
    /// No layout was named and no configured invariant declares one. A
    /// caller that can infer a layout matches this, not the reason's text.
    NoLayout(String),
    /// A search over an inferred layout answered while the declared one was
    /// being bound ([`Ahead`](crate::Ahead)), so the bind ended there. The
    /// caller has the answer.
    Answered,
    /// A primed expression needs a variable the action has not bound.
    /// A literal subscripted ENABLED may decide that free choice (D-060).
    FreePrime(String),
    /// A partial operator failed in an exact search layer. A source checker
    /// may confirm the error and its trace in the original model.
    ReachedPartial {
        /// The operator's reason, as for the underlying refusal.
        reason: String,
        /// Number of states in a path to the failing layer, including Init.
        depth: usize,
    },
    /// The binder evaluated an assumption to false. A source checker can
    /// confirm that same premise without parsing a refusal's text.
    FalseAssumption {
        /// Zero-based position in the bound assumptions.
        index: usize,
        /// The named or numbered refusal for an engine without sources.
        reason: String,
    },
    /// A refusal that binding answers by retrying with value-permutation
    /// symmetry: a scalar value or a group action cannot be represented by
    /// swapping simple indices.
    NeedsValuePermutation(String),
    /// A refusal because the layout does not hold a successor.
    LeavesLayout(LayoutExit),
    /// The current coordinate system misses these reachable set members.
    Grow(Vec<Coord>),
    /// The edited model must be bound again in a fresh manager.
    ChangedRelation,
    /// A budget was reached or the run was canceled.
    Stopped(StopReason),
    /// An internal invariant did not hold. This is a bug in dive.
    Bug(String),
}

impl Error {
    /// A refusal with this reason.
    ///
    /// ```
    /// use dive_symbolic::Error;
    ///
    /// assert_eq!(Error::refusal("operator arity"), Error::Refusal("operator arity".into()));
    /// ```
    #[must_use]
    pub fn refusal(reason: impl Into<String>) -> Self {
        Self::Refusal(reason.into())
    }

    /// Whether the Python engine would raise `Unsupported` here: a refusal or
    /// a request for value-permutation symmetry.
    ///
    /// ```
    /// use dive_symbolic::Error;
    ///
    /// assert!(Error::NeedsValuePermutation("permuted atoms in a scalar field".into()).is_unsupported());
    /// assert!(!Error::ChangedRelation.is_unsupported());
    /// ```
    #[must_use]
    pub fn is_unsupported(&self) -> bool {
        matches!(
            self,
            Self::Refusal(_)
                | Self::NoLayout(_)
                | Self::FreePrime(_)
                | Self::ReachedPartial { .. }
                | Self::FalseAssumption { .. }
                | Self::NeedsValuePermutation(_)
                | Self::LeavesLayout(_)
        )
    }

    /// Annotate only a recorded partial failure checked against an exact
    /// layer. A limit or interruption during the check is still a stop.
    pub(crate) fn at_layer(self, depth: usize) -> Self {
        match self {
            Self::Refusal(reason) => Self::ReachedPartial { reason, depth },
            other => other,
        }
    }

    /// The reason of a refusal, other than a request for value-permutation
    /// symmetry.
    ///
    /// ```
    /// use dive_symbolic::{Error, LayoutExit};
    ///
    /// let exit = Error::LeavesLayout(LayoutExit::Reached);
    /// assert_eq!(exit.refusal_reason(), Some(exit.to_string()));
    /// assert_eq!(Error::ChangedRelation.refusal_reason(), None);
    /// ```
    #[must_use]
    pub fn refusal_reason(&self) -> Option<String> {
        match self {
            Self::Refusal(reason)
            | Self::NoLayout(reason)
            | Self::FreePrime(reason)
            | Self::ReachedPartial { reason, .. }
            | Self::FalseAssumption { reason, .. } => Some(reason.clone()),
            Self::LeavesLayout(exit) => Some(exit.reason().to_owned()),
            _ => None,
        }
    }

    /// The status of a run that ends with this error.
    #[must_use]
    pub fn status(&self) -> Status {
        match self {
            Self::Refusal(_)
            | Self::NoLayout(_)
            | Self::FreePrime(_)
            | Self::ReachedPartial { .. }
            | Self::FalseAssumption { .. }
            | Self::NeedsValuePermutation(_)
            | Self::LeavesLayout(_) => Status::Unsupported,
            Self::Stopped(_) => Status::Stopped,
            Self::Answered | Self::Grow(_) | Self::ChangedRelation | Self::Bug(_) => Status::Error,
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refusal(reason)
            | Self::NoLayout(reason)
            | Self::FreePrime(reason)
            | Self::ReachedPartial { reason, .. }
            | Self::FalseAssumption { reason, .. }
            | Self::NeedsValuePermutation(reason)
            | Self::Bug(reason) => f.write_str(reason),
            Self::LeavesLayout(exit) => f.write_str(exit.reason()),
            Self::Answered => f.write_str("a bind given up outside its check"),
            Self::Grow(_) => f.write_str("set-domain growth outside refinement"),
            Self::ChangedRelation => f.write_str("changed relation outside refinement"),
            Self::Stopped(reason) => reason.fmt(f),
        }
    }
}

impl std::error::Error for Error {}

impl From<BddError> for Error {
    /// A budget or a cancellation stops the run; anything else is a bug,
    /// because the engine only hands the manager its own variables and
    /// handles.
    fn from(error: BddError) -> Self {
        match error {
            BddError::NodeBudgetExceeded { budget } => {
                Self::Stopped(StopReason::NodeBudget { budget })
            }
            BddError::Canceled => Self::Stopped(StopReason::Canceled),
            BddError::ThreadUnavailable => {
                Self::Stopped(StopReason::Budget(BddError::ThreadUnavailable.to_string()))
            }
            other => Self::Bug(other.to_string()),
        }
    }
}

/// Refuses with `reason` unless `condition` holds: the Python engine's
/// `require`.
///
/// # Errors
///
/// [`Error::Refusal`] when `condition` is false.
///
/// ```
/// use dive_symbolic::error::require;
///
/// assert!(require(true, "empty Init").is_ok());
/// assert_eq!(require(false, "empty Init").unwrap_err().to_string(), "empty Init");
/// ```
pub fn require(condition: bool, reason: &str) -> Result<(), Error> {
    if condition {
        Ok(())
    } else {
        Err(Error::Refusal(reason.to_owned()))
    }
}

/// Asks for value-permutation symmetry unless `condition` holds: the Python
/// engine's `require_index_permutation`.
///
/// # Errors
///
/// [`Error::NeedsValuePermutation`] when `condition` is false.
pub fn require_index_permutation(condition: bool, reason: &str) -> Result<(), Error> {
    if condition {
        Ok(())
    } else {
        Err(Error::NeedsValuePermutation(reason.to_owned()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bdd_errors_stop_or_report_a_bug() {
        assert_eq!(
            Error::from(BddError::NodeBudgetExceeded { budget: 8 }),
            Error::Stopped(StopReason::NodeBudget { budget: 8 })
        );
        assert_eq!(Error::from(BddError::Canceled).status(), Status::Stopped);
        assert_eq!(Error::from(BddError::ForeignHandle).status(), Status::Error);
    }

    #[test]
    fn control_flow_that_escapes_is_an_error() {
        assert_eq!(Error::ChangedRelation.status(), Status::Error);
        assert_eq!(Error::Grow(Vec::new()).status(), Status::Error);
    }
}
