//! The process status of a symbolic check, in the table Core uses.
//!
//! `dive check` has one exit-code table for every strategy (ADR 0173): the
//! finite strategies and proofs exit as Core does for the same outcome, under
//! the same `--exit-codes` convention. The engine's [`Status`] stays the
//! worker protocol's status, which the Python oracle shares; this module maps
//! it, with the kind of the first counterexample the rows report, to the
//! [`exit`](crate::exit) codes.

use crate::ExitConvention;
use crate::exit;

use super::{Json, Row, Status};

/// TLC's `EC.ExitStatus.VIOLATION_SAFETY`, Core's status for an invariant
/// violation under the TLC convention.
const TLC_SAFETY: u8 = 12;
/// TLC's `EC.ExitStatus.VIOLATION_LIVENESS`, also its status for an action
/// property.
const TLC_PROPERTY: u8 = 13;
/// TLC's `EC.ExitStatus.VIOLATION_ASSUMPTION`.
const TLC_ASSUMPTION: u8 = 10;

/// What the first counterexample of a check ends in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ending {
    Invariant,
    Property,
    /// A temporal property refuted by a finite prefix, which TLC records as a
    /// safety error (D-055).
    BadPrefix,
    Deadlock,
    Assumption,
    /// An evaluation error, with Core's status for it under the TLC
    /// convention.
    Evaluation(u8),
    /// A temporal formula TLC cannot handle, with TLC's status for it.
    Model(u8),
}

/// Watches the rows of a symbolic check and gives its `dive check` status.
///
/// Feed it every row [`check`](super::check) delivers, then ask for the
/// status of the outcome:
///
/// | Outcome | Exit |
/// | --- | --- |
/// | [`Status::Success`] | 0 |
/// | [`Status::Violation`], an invariant | 12 (TLC convention) or 10 (native) |
/// | [`Status::Violation`], an action or temporal property | 13 (TLC convention) or 10 (native) |
/// | [`Status::Violation`], a temporal property refuted by a finite prefix | 12 (TLC convention) or 10 (native) |
/// | [`Status::Violation`], a deadlock | 11 |
/// | [`Status::Violation`], a failed assumption | 10 (TLC convention) or 12 (native) |
/// | [`Status::Violation`], an evaluation error | TLC's status for it (TLC convention) or 13 (native) |
/// | [`Status::Violation`], a temporal formula TLC cannot handle | 255 (TLC convention) or 1 (native) |
/// | [`Status::Unsupported`]: a refusal or an inconclusive proof | 3 |
/// | [`Status::Error`] | 4 |
/// | [`Status::Stopped`]: a budget ran out or the check was interrupted | 5 |
///
/// When a session reports several counterexamples (`--recheck`), the first
/// one in row order decides between the violation codes.
///
/// ```
/// use dive_api::ExitConvention;
/// use dive_api::symbolic::{ExitStatus, Row, Status};
///
/// let mut exit = ExitStatus::default();
/// let mut row = Row::new();
/// row.insert("verdict", "deadlock");
/// exit.observe(&row);
/// assert_eq!(exit.code(Status::Violation, ExitConvention::Tlc), 11);
/// assert_eq!(ExitStatus::default().code(Status::Violation, ExitConvention::Tlc), 12);
/// assert_eq!(ExitStatus::default().code(Status::Violation, ExitConvention::Native), 10);
/// assert_eq!(ExitStatus::default().code(Status::Unsupported, ExitConvention::Tlc), 3);
/// assert_eq!(ExitStatus::default().code(Status::Stopped, ExitConvention::Native), 5);
/// ```
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExitStatus {
    first: Option<Ending>,
}

impl ExitStatus {
    /// Notes the row's counterexample, if it is the first one.
    pub fn observe(&mut self, row: &Row) {
        if self.first.is_some() {
            return;
        }
        self.first = match row.get("verdict") {
            Some(Json::Str(verdict)) if verdict == "invariant-violation" => Some(Ending::Invariant),
            Some(Json::Str(verdict))
                if verdict == "liveness-violation"
                    && row
                        .get("ending")
                        .and_then(|ending| ending.get("kind"))
                        .and_then(Json::as_str)
                        == Some("bad-prefix") =>
            {
                Some(Ending::BadPrefix)
            }
            Some(Json::Str(verdict))
                if verdict == "action-property-violation"
                    || verdict == "property-violation"
                    || verdict == "liveness-violation" =>
            {
                Some(Ending::Property)
            }
            Some(Json::Str(verdict)) if verdict == "deadlock" => Some(Ending::Deadlock),
            Some(Json::Str(verdict)) if verdict == "assumption-failure" => Some(Ending::Assumption),
            Some(Json::Str(verdict)) => row
                .get("tlc_exit_status")
                .and_then(Json::as_int)
                .and_then(|status| u8::try_from(status).ok())
                .map(if verdict == "model-error" {
                    Ending::Model
                } else {
                    Ending::Evaluation
                }),
            _ => None,
        };
    }

    /// The process status of a check that ended in `status`.
    #[must_use]
    pub fn code(&self, status: Status, convention: ExitConvention) -> u8 {
        match status {
            Status::Success => exit::SUCCESS,
            Status::Violation => match (self.first, convention) {
                (Some(Ending::Deadlock), _) => exit::DEADLOCK,
                (Some(Ending::Assumption), ExitConvention::Native) => exit::ASSUMPTION,
                (Some(Ending::Assumption), _) => TLC_ASSUMPTION,
                (Some(Ending::Evaluation(_)), ExitConvention::Native) => exit::EVALUATION,
                (Some(Ending::Model(_)), ExitConvention::Native) => exit::REJECTED,
                (Some(Ending::Evaluation(status) | Ending::Model(status)), _) => status,
                (_, ExitConvention::Native) => exit::VIOLATION,
                (Some(Ending::Property), _) => TLC_PROPERTY,
                _ => TLC_SAFETY,
            },
            Status::Unsupported => exit::UNSUPPORTED,
            Status::Stopped => exit::STOPPED,
            _ => exit::INTERNAL,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ExitStatus, Row, Status};
    use crate::ExitConvention::{Native, Tlc};

    fn row(verdict: &str) -> Row {
        let mut row = Row::new();
        row.insert("verdict", verdict);
        row
    }

    #[test]
    fn every_status_has_cores_code() {
        let exit = ExitStatus::default();
        for convention in [Tlc, Native] {
            assert_eq!(exit.code(Status::Success, convention), 0);
            assert_eq!(exit.code(Status::Unsupported, convention), 3);
            assert_eq!(exit.code(Status::Error, convention), 4);
            assert_eq!(exit.code(Status::Stopped, convention), 5);
        }
    }

    #[test]
    fn the_first_counterexample_decides() {
        let mut exit = ExitStatus::default();
        for verdict in ["success", "invariant-violation", "deadlock"] {
            exit.observe(&row(verdict));
        }
        assert_eq!(exit.code(Status::Violation, Tlc), 12);
        assert_eq!(exit.code(Status::Violation, Native), 10);
        let mut exit = ExitStatus::default();
        for verdict in ["deadlock", "invariant-violation"] {
            exit.observe(&row(verdict));
        }
        assert_eq!(exit.code(Status::Violation, Tlc), 11);
        assert_eq!(exit.code(Status::Violation, Native), 11);
    }

    #[test]
    fn a_finite_refutation_exits_as_a_safety_error() {
        for (kind, status) in [("bad-prefix", 12), ("lasso", 13), ("stuttering", 13)] {
            let mut first = row("liveness-violation");
            first.insert("ending", super::Json::object([("kind", kind.into())]));
            let mut exit = ExitStatus::default();
            exit.observe(&first);
            assert_eq!(exit.code(Status::Violation, Tlc), status, "{kind}");
            assert_eq!(exit.code(Status::Violation, Native), 10, "{kind}");
        }
    }

    #[test]
    fn a_verdict_with_cores_status_exits_with_it() {
        for (verdict, status) in [("assertion-failure", 14_u64), ("overflow", 255)] {
            let mut first = row(verdict);
            first.insert("tlc_exit_status", status);
            let mut exit = ExitStatus::default();
            exit.observe(&first);
            assert_eq!(u64::from(exit.code(Status::Violation, Tlc)), status);
            assert_eq!(exit.code(Status::Violation, Native), 13);
        }
    }
}
