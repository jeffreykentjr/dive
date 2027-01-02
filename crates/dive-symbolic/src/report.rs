//! Report rows.
//!
//! A [`Row`] is one JSON object of a strategy's report, with its keys in the
//! order the Python engine writes them. Python builds a row as a `dict` and
//! the order of its keys is the order of first assignment, so `Row` has the
//! same rules ([`OrderedMap`]): each strategy assigns its own fields in its
//! own file, in Python's order, and the key order follows.
//!
//! This file holds what every strategy shares: the row type, the exit
//! [`Status`], exact [`Count`]s, the [`Ending`] of a counterexample, the
//! terminal rows of a refusal or a stop, and the tail (`trace_validated`,
//! `format`, `module`, `config`, `seconds`). The engine never knows a path or
//! the time; where Python assigns `module`, `config` or `seconds` before
//! other fields, the engine [reserves](Row::reserve) the key and `dive-api`
//! fills it.

use num_bigint::BigUint;

use crate::error::Error;
use crate::ordered::OrderedMap;
use crate::pyjson::{self, Json};

/// How a run ended, with the worker protocol's status code, which the
/// Python engine shared. `dive check --strategy ...` exits with
/// Core's code for the same outcome instead (`dive_api::symbolic::ExitStatus`,
/// ADR 0173).
///
/// ```
/// use dive_symbolic::Status;
///
/// assert_eq!(Status::Success.exit_code(), 0);
/// assert_eq!(Status::Stopped.exit_code(), 4);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Status {
    /// Every obligation holds (exit 0).
    Success,
    /// A validated counterexample was reported (exit 1).
    Violation,
    /// The request was refused by name, or a proof was inconclusive (exit 2).
    Unsupported,
    /// An internal error; no verdict was published (exit 3).
    Error,
    /// A budget was reached or the run was canceled (exit 4).
    Stopped,
}

impl Status {
    /// The worker protocol's status code (`check.py`'s exit status).
    #[must_use]
    pub fn exit_code(self) -> u8 {
        match self {
            Self::Success => 0,
            Self::Violation => 1,
            Self::Unsupported => 2,
            Self::Error => 3,
            Self::Stopped => 4,
        }
    }
}

/// An exact state or transition count. It is written as a bare JSON integer
/// of any size.
///
/// ```
/// use dive_symbolic::report::{Count, Row};
///
/// let mut row = Row::new();
/// row.insert("distinct", Count(594_616_815_u64.into()));
/// assert_eq!(row.dumps()?, r#"{"distinct": 594616815}"#);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Count(pub BigUint);

impl From<Count> for Json {
    fn from(count: Count) -> Self {
        Self::Int(count.0.into())
    }
}

/// What a counterexample ends in.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ending {
    /// The last state violates this invariant.
    Invariant {
        /// The invariant's configured name.
        name: String,
    },
    /// The last step breaks this action property.
    Property {
        /// The property's configured name.
        name: String,
    },
    /// The initial state breaks this property.
    Initial {
        /// The property's configured name.
        name: String,
    },
    /// The last state has no successor.
    Deadlock,
    /// The behavior loops back to this state.
    Lasso {
        /// Its index.
        back_to: usize,
        /// The violated property.
        property: String,
    },
    /// The behavior stutters for ever in its last state.
    Stuttering {
        /// The violated property.
        property: String,
    },
    /// Every behavior that starts this way breaks this temporal property.
    BadPrefix {
        /// The property's configured name.
        name: String,
    },
}

impl Ending {
    /// The row's `verdict` for a counterexample with this ending.
    #[must_use]
    pub fn verdict(&self) -> &'static str {
        match self {
            Self::Invariant { .. } => "invariant-violation",
            Self::Property { .. } => "action-property-violation",
            Self::Initial { .. } => "property-violation",
            Self::Deadlock => "deadlock",
            Self::Lasso { .. } | Self::Stuttering { .. } | Self::BadPrefix { .. } => {
                "liveness-violation"
            }
        }
    }

    /// The `ending` object of a row and of a trace document.
    ///
    /// ```
    /// use dive_symbolic::pyjson;
    /// use dive_symbolic::report::Ending;
    ///
    /// let ending = Ending::Invariant { name: "TypeOK".into() };
    /// assert_eq!(pyjson::dumps(&ending.to_json())?, r#"{"kind": "invariant", "name": "TypeOK"}"#);
    /// assert_eq!(pyjson::dumps(&Ending::Deadlock.to_json())?, r#"{"kind": "deadlock"}"#);
    /// # Ok::<(), dive_symbolic::Error>(())
    /// ```
    #[must_use]
    pub fn to_json(&self) -> Json {
        match self {
            Self::Invariant { name } => Json::object([
                ("kind", Json::from("invariant")),
                ("name", Json::from(name.as_str())),
            ]),
            Self::Property { name } | Self::Initial { name } => Json::object([
                ("kind", Json::from("property")),
                ("name", Json::from(name.as_str())),
            ]),
            Self::Deadlock => Json::object([("kind", Json::from("deadlock"))]),
            Self::Lasso { back_to, .. } => Json::object([
                ("kind", Json::from("lasso")),
                ("back_to", Json::from(*back_to as u64)),
            ]),
            Self::Stuttering { .. } => Json::object([("kind", Json::from("stuttering"))]),
            Self::BadPrefix { name } => Json::object([
                ("kind", Json::from("bad-prefix")),
                ("name", Json::from(name.as_str())),
            ]),
        }
    }
}

/// One row of a report.
///
/// ```
/// use dive_symbolic::report::Row;
///
/// let mut row = Row::new();
/// row.insert("verdict", "success");
/// row.insert("depth", 3_u64);
/// row.envelope("dive-symbolic-report-v1", "Spec.tla", "Spec.cfg");
/// assert_eq!(
///     row.dumps()?,
///     r#"{"verdict": "success", "depth": 3, "format": "dive-symbolic-report-v1", "module": "Spec.tla", "config": "Spec.cfg"}"#
/// );
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// A row without a result has no `format`: [`Row::terminal`] and a row a
/// strategy marks with [`Row::without_format`]. Set-domain refinement
/// reports a refusal or a stop of a pass that way, with `module`, `config`,
/// its own fields and `seconds`:
///
/// ```
/// use dive_symbolic::report::Row;
/// use dive_symbolic::Error;
///
/// let mut row = Row::terminal(&Error::refusal("outside finite layout"));
/// row.reserve("module").reserve("config").insert("refinement_rounds", 1_u64).reserve("seconds");
/// row.envelope("dive-symbolic-report-v1", "Mail.tla", "edited.cfg");
/// let keys: Vec<&str> = row.iter().map(|(key, _)| key).collect();
/// assert_eq!(keys, ["verdict", "reason", "module", "config", "refinement_rounds", "seconds"]);
/// ```
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Row {
    fields: OrderedMap<String, Json>,
    without_format: bool,
}

impl Row {
    /// An empty row.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Explain why a multi-worker request still ran a serial strategy.
    /// Adaptive images and packed layers have their own scheduling.
    pub(crate) fn serial_workers(&mut self, requested: usize) {
        if requested > 1 {
            self.insert("workers_used", 1_u64);
        }
    }

    /// Assigns `key`. A new key goes to the end; a present key keeps its
    /// position.
    pub fn insert(&mut self, key: &str, value: impl Into<Json>) -> &mut Self {
        self.fields.insert(key.to_owned(), value.into());
        self
    }

    /// Fixes the position of `key` now, with `null`, for a value the caller
    /// supplies later. A present key is left alone.
    pub fn reserve(&mut self, key: &str) -> &mut Self {
        self.fields
            .get_or_insert_with(key.to_owned(), || Json::Null);
        self
    }

    /// The value of `key`.
    #[must_use]
    pub fn get(&self, key: &str) -> Option<&Json> {
        self.fields.get(&key.to_owned())
    }

    /// Removes `key` and returns its value.
    pub fn remove(&mut self, key: &str) -> Option<Json> {
        self.fields.remove(&key.to_owned())
    }

    /// The fields in order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &Json)> {
        self.fields.iter().map(|(key, value)| (key.as_str(), value))
    }

    /// The row as a JSON object.
    #[must_use]
    pub fn to_json(&self) -> Json {
        Json::Object(self.fields.clone())
    }

    /// The row as the line Python's `json.dumps` writes, without a newline.
    ///
    /// # Errors
    ///
    /// A value in the row cannot be serialized as JSON.
    pub fn dumps(&self) -> Result<String, Error> {
        pyjson::dumps(&self.to_json())
    }

    /// Marks the row as one without a result: [`Row::envelope`] then adds
    /// no `format`.
    pub fn without_format(&mut self) -> &mut Self {
        self.without_format = true;
        self
    }

    /// The row a run ends with when it has no result: `verdict` and `reason`,
    /// and no `format`.
    ///
    /// ```
    /// use dive_symbolic::report::Row;
    /// use dive_symbolic::Error;
    ///
    /// let row = Row::terminal(&Error::refusal("outside finite layout"));
    /// assert_eq!(
    ///     row.dumps()?,
    ///     r#"{"verdict": "unsupported", "reason": "outside finite layout"}"#
    /// );
    /// # Ok::<(), dive_symbolic::Error>(())
    /// ```
    #[must_use]
    pub fn terminal(error: &Error) -> Self {
        let verdict = match error.status() {
            Status::Stopped => "stopped",
            Status::Unsupported => "unsupported",
            Status::Success | Status::Violation | Status::Error => "error",
        };
        let mut row = Self::new();
        row.insert("verdict", verdict)
            .insert("reason", error.to_string())
            .without_format();
        row
    }

    /// Records that the independent validator accepted the counterexample:
    /// `trace_validated`, then the path the trace was published to or, with
    /// no path, the trace itself. Only `dive-api` calls this, after the
    /// replay. A strategy that writes these keys elsewhere than at the end
    /// reserves them; [`Options::trace_file`](crate::Options::trace_file)
    /// tells it which of the two the caller will assign. The row's `ending`
    /// becomes the trace's: the replay can name another part of a property.
    pub fn validated(&mut self, trace_file: Option<&str>, trace: Json) -> &mut Self {
        if let (Some(_), Some(ending)) = (self.get("ending"), trace.get("ending")) {
            self.insert("ending", ending.clone());
        }
        self.insert("trace_validated", true);
        match trace_file {
            Some(path) => self.insert("trace_file", path),
            None => self.insert("trace", trace),
        }
    }

    /// Assigns `format`, `module` and `config`; a row
    /// [without a result](Row::without_format) gets no `format`.
    pub fn envelope(&mut self, format: &str, module: &str, config: &str) -> &mut Self {
        if !self.without_format {
            self.insert("format", format);
        }
        self.insert("module", module).insert("config", config)
    }

    /// Assigns `seconds`, rounded to microseconds.
    pub fn seconds(&mut self, seconds: f64) -> &mut Self {
        self.insert("seconds", Json::Float((seconds * 1e6).round() / 1e6))
    }
}

#[cfg(test)]
mod tests {
    use super::{Row, Status};
    use crate::error::{Error, StopReason};
    use crate::pyjson::Json;

    fn keys(row: &Row) -> Vec<&str> {
        row.iter().map(|(key, _)| key).collect()
    }

    #[test]
    fn reserved_keys_keep_their_place() {
        // engine.py's proof row: format, module, config, proof,
        // failed_obligation, seconds, then the whole-values fields.
        let mut row = Row::new();
        row.insert("format", "dive-symbolic-report-v1")
            .reserve("module")
            .reserve("config")
            .insert("proof", "inductive-safety")
            .insert("failed_obligation", Json::Null)
            .reserve("seconds")
            .insert("encoding", "whole-values");
        row.envelope("dive-symbolic-report-v1", "M.tla", "M.cfg")
            .seconds(0.25);
        assert_eq!(
            keys(&row),
            [
                "format",
                "module",
                "config",
                "proof",
                "failed_obligation",
                "seconds",
                "encoding"
            ]
        );
        assert_eq!(row.get("module").and_then(Json::as_str), Some("M.tla"));
        assert_eq!(row.get("seconds"), Some(&Json::Float(0.25)));
    }

    #[test]
    fn a_finding_row_ends_with_the_tail() {
        // engine.py's failure row after validate_finding and the envelope.
        let mut row = Row::new();
        row.insert("verdict", "deadlock")
            .insert("depth", 2_u64)
            .insert("reused", false);
        row.validated(Some("out.json"), Json::Null)
            .envelope("dive-symbolic-report-v1", "M.tla", "M.cfg")
            .seconds(1.0);
        assert_eq!(
            keys(&row),
            [
                "verdict",
                "depth",
                "reused",
                "trace_validated",
                "trace_file",
                "format",
                "module",
                "config",
                "seconds"
            ]
        );
        assert_eq!(row.remove("trace_file"), Some(Json::from("out.json")));
    }

    /// The rows of `refine_one` in engine.py: the pass's row with the
    /// refinement fields after its tail.
    #[test]
    fn refined_rows_keep_pythons_order() {
        let tail = |row: &mut Row| {
            row.insert("refinement_rounds", 2_u64)
                .insert("learned_members", 5_u64)
                .insert("initial_hint_members", 0_u64);
        };
        let finding = |trace_file: Option<&str>| {
            let mut row = Row::new();
            row.insert("verdict", "invariant-violation")
                .insert("depth", 3_u64)
                .insert("reused", false)
                .reserve("trace_validated");
            if trace_file.is_none() {
                row.reserve("trace");
            }
            for key in ["format", "module", "config", "seconds"] {
                row.reserve(key);
            }
            if trace_file.is_some() {
                row.reserve("trace_file");
            }
            tail(&mut row);
            row.validated(
                trace_file,
                Json::object([("format", Json::from("dive-trace"))]),
            )
            .envelope("dive-symbolic-report-v1", "M.tla", "M.cfg")
            .seconds(0.5);
            row
        };
        assert_eq!(
            keys(&finding(Some("t.json"))),
            [
                "verdict",
                "depth",
                "reused",
                "trace_validated",
                "format",
                "module",
                "config",
                "seconds",
                "trace_file",
                "refinement_rounds",
                "learned_members",
                "initial_hint_members"
            ]
        );
        assert_eq!(
            keys(&finding(None)),
            [
                "verdict",
                "depth",
                "reused",
                "trace_validated",
                "trace",
                "format",
                "module",
                "config",
                "seconds",
                "refinement_rounds",
                "learned_members",
                "initial_hint_members"
            ]
        );

        let mut refused = Row::terminal(&Error::refusal("outside finite layout"));
        refused.reserve("module").reserve("config");
        tail(&mut refused);
        refused.reserve("seconds");
        refused
            .envelope("dive-symbolic-report-v1", "M.tla", "M.cfg")
            .seconds(0.5);
        assert_eq!(
            keys(&refused),
            [
                "verdict",
                "reason",
                "module",
                "config",
                "refinement_rounds",
                "learned_members",
                "initial_hint_members",
                "seconds"
            ]
        );
    }

    #[test]
    fn terminal_rows_keep_their_json_and_exit() -> Result<(), Error> {
        for (error, code, golden) in [
            (
                Error::refusal("outside finite layout"),
                2,
                r#"{"verdict": "unsupported", "reason": "outside finite layout"}"#,
            ),
            (
                Error::Bug("missing predecessor".into()),
                3,
                r#"{"verdict": "error", "reason": "missing predecessor"}"#,
            ),
            (
                Error::Stopped(StopReason::Canceled),
                4,
                r#"{"verdict": "stopped", "reason": "interrupted"}"#,
            ),
        ] {
            assert_eq!(Row::terminal(&error).dumps()?, golden);
            assert_eq!(error.status().exit_code(), code);
        }
        assert_eq!(Status::Success.exit_code(), 0);
        assert_eq!(Status::Violation.exit_code(), 1);
        Ok(())
    }
}
