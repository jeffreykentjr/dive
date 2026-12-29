//! `dive check --strategy <name>` as an implementation under test
//! (`run --impl dive:symbolic`, `dive:symbolic-path`, `dive:compiled`,
//! `dive:auto`), graded against the same TLC goldens as Core.
//!
//! The strategy runs as a user would run it: the module, its configuration
//! and no other model option. A refusal is `unsupported` with its reason and
//! never agreement. A counterexample the trace validator rejects is not a
//! refusal but a disagreement.
//!
//! **Outcomes pair exactly.** Against a success of TLC's, `symbolic-path`
//! agrees only with `bounded-safe` and every other strategy only with
//! `success`. A model with no behavior has no paths, so there every strategy
//! says `success`.
//!
//! **Where the question differs** the comparison is masked:
//! - a counterexample row reports no state counts or search depth (a strategy
//!   checks whole layers); verdict, property, exit, length and ending are
//!   compared;
//! - `symbolic-path` asks about paths of a bounded number of steps, not the
//!   reachable state count. The bound comes from the golden: one less than
//!   its counterexample length, or than its depth, which covers every state
//!   TLC reached. Only verdict, property, exit and counterexample are
//!   compared;
//! - D-030: a refutation may name another violation than TLC's when it is at
//!   a depth no greater than TLC's and its word validates. It is reported as
//!   `expected-divergence`, never as agreement;
//! - D-062, D-067 and D-070, each for the models named with its rule.
//!
//! A divergence is excused only in the default profile.
//!
//! `auto`'s Core fallback takes no `--seed` or `--fp`, so a fallback is run a
//! second time with the goldens' `--seed 0 --fp 0`. Fallbacks are graded
//! seeded: the unseeded run is not compared.

use super::{DiveImplementation, DiveProvenance, bare};
use crate::compare::FieldDiff;
use crate::divergence::Profile;
use crate::error::Result;
use crate::implementation::{ImplResult, Implementation, ModelRequest};
use crate::process::ProcessOutcome;
use crate::sany::SanyResult;
use crate::tlc::codes::verdict_for_code;
use crate::tlc::result::{Counts, OracleResult, Trace, TraceEnding, Verdict};
use crate::trace_check::TraceCheck;
use serde_json::Value;
use std::ffi::OsString;
use std::path::Path;
use std::time::Duration;

/// A `--strategy` the harness grades.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolicStrategy {
    /// `symbolic`.
    Symbolic,
    /// `symbolic-path`.
    Path,
    /// `compiled`.
    Compiled,
    /// `auto`, including its Core fallback.
    Auto,
}

impl SymbolicStrategy {
    /// The strategy named `name`, if it is one the harness grades.
    #[must_use]
    pub fn parse(name: &str) -> Option<Self> {
        [Self::Symbolic, Self::Path, Self::Compiled, Self::Auto]
            .into_iter()
            .find(|strategy| strategy.name() == name)
    }

    /// The name `--strategy` takes.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Symbolic => "symbolic",
            Self::Path => "symbolic-path",
            Self::Compiled => "compiled",
            Self::Auto => "auto",
        }
    }
}

/// One `dive` strategy under test.
#[derive(Debug, Clone)]
pub struct SymbolicImplementation {
    /// The binary, profile and library paths.
    pub dive: DiveImplementation,
    /// The strategy it runs.
    pub strategy: SymbolicStrategy,
}

/// The least path bound for a golden that stops without a counterexample:
/// TLC reports no depth, or a small one, for a state it failed to expand.
const ERROR_BOUND: u64 = 10;

/// The path bound that asks `symbolic-path` the golden's question.
fn path_bound(golden: &OracleResult) -> u64 {
    if let Some(trace) = &golden.trace {
        return trace.length.saturating_sub(1);
    }
    let depth = golden.counts.depth.unwrap_or(0);
    if golden.verdict == Verdict::Success {
        depth.saturating_sub(1)
    } else {
        depth.max(ERROR_BOUND)
    }
}

/// The corpus models a strategy answers where D-062 makes a success of TLC's
/// evaluation error. Their registry entries pin state counts, which paths do
/// not have.
const D062_MODELS: [&str; 3] = [
    "specifications/ExceptMember/ExceptMember.cfg",
    "specifications/FunctionMember/FunctionMember.cfg",
    "specifications/MakeFcnMember/MakeFcnMember.cfg",
];

/// D-062 literal memberships have a two-state evaluation error trace.
/// The default path has no trace and supplies no state counts. A whole
/// run must still meet the registry's exact generated-count pair.
const D062_LITERALS: [&str; 2] = [
    "specifications/RawScalarPrefixError/RawScalarPrefixError.cfg",
    "specifications/RawTuplePrefixError/RawTuplePrefixError.cfg",
];

fn refused(reason: impl Into<String>) -> ImplResult<OracleResult> {
    ImplResult::Unsupported(reason.into())
}

/// The last row of a strategy's JSON lines.
fn last_row(stdout: &str) -> Option<Value> {
    stdout
        .lines()
        .rev()
        .filter_map(|line| serde_json::from_str::<Value>(line.trim()).ok())
        .find(|row| row["verdict"].is_string())
}

/// The reason a strategy gives when the validator rejects its counterexample.
const INVALID_TRACE: &str = "independent trace validation failed: ";

/// Whether a row ending `verdict` answers the question `strategy` was asked.
/// `golden` is TLC's result, when there is one.
fn paired(strategy: SymbolicStrategy, verdict: &str, golden: Option<&OracleResult>) -> bool {
    let path = strategy == SymbolicStrategy::Path;
    let succeeded = golden.filter(|g| g.verdict == Verdict::Success);
    let no_behavior = succeeded.is_some_and(|g| g.counts.distinct_states == Some(0));
    match verdict {
        "success" => !path || no_behavior,
        "bounded-safe" => path,
        // No execution is that long. TLC's success reached the bound.
        "executions-too-short" => {
            path && succeeded.is_none()
                && !golden
                    .is_some_and(|g| g.verdict == Verdict::EvaluationError && g.trace.is_some())
        }
        _ => true,
    }
}

/// Do not discard a contradictory observation or turn a malformed
/// count into a missing count when reading a successful row.
fn conflicting_success_fields(row: &Value) -> bool {
    [
        "trace",
        "violated_property",
        "ending",
        "trace_file",
        "tlc_code",
        "tlc_exit_status",
    ]
    .iter()
    .any(|field| !row[field].is_null())
        || (!row["error_class"].is_null() && row["error_class"] != "TLC_SUCCESS")
        || ["distinct", "generated", "depth"]
            .iter()
            .any(|field| !row[field].is_null() && !row[field].is_u64())
}

fn finite_trace(row: &Value) -> Option<Trace> {
    let word = &row["trace"];
    word["states"].as_array().map(|states| Trace {
        length: states.len() as u64,
        ending: TraceEnding::Finite,
        json: Some(word.clone()),
        steps: None,
        omitted: None,
        json_unavailable: None,
    })
}

/// A property broken by a step, or by an initial state (`property-violation`).
fn broken_property(result: &mut OracleResult, verdict: &str, row: &Value) {
    result.trace = finite_trace(row);
    result.violated_property = row["ending"]["name"].as_str().map(str::to_owned);
    let (found, class) = if verdict == "property-violation" {
        (Verdict::SafetyViolation, "TLC_PROPERTY_VIOLATED_INITIAL")
    } else {
        (
            Verdict::ActionPropertyViolation,
            "TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR",
        )
    };
    result.verdict = found;
    result.error_class = Some(class.to_owned());
}

/// A temporal property false on the row's word: an infinite one, or a finite
/// prefix no extension of which satisfies it. The row's ending and the names in
/// its word are the claim; the validator decides whether that word violates
/// exactly those properties. A prefix names its one property in its ending.
fn liveness_violation(result: &mut OracleResult, row: &Value) {
    let back_to = row["ending"]["back_to"].as_u64();
    let ending = match (row["ending"]["kind"].as_str(), back_to) {
        (Some("stuttering"), _) => TraceEnding::Stuttering,
        // TLC numbers states from one, the word from zero.
        (Some("lasso"), Some(back_to)) => TraceEnding::Lasso {
            back_to: Some(back_to.saturating_add(1)),
        },
        (Some("bad-prefix"), None) => TraceEnding::Finite,
        _ => {
            result.note = Some("liveness-violation row without a temporal ending".to_owned());
            return;
        }
    };
    let names: Vec<String> = match &row["trace"]["properties"] {
        Value::Null if ending == TraceEnding::Finite => {
            let name = row["ending"]["name"].as_str();
            name.map(str::to_owned).into_iter().collect()
        }
        // One name that is no string leaves the claim unnamed.
        names => names
            .as_array()
            .and_then(|names| {
                names
                    .iter()
                    .map(|n| n.as_str().map(str::to_owned))
                    .collect()
            })
            .unwrap_or_default(),
    };
    result.verdict = Verdict::LivenessViolation;
    result.error_class = Some("TLC_TEMPORAL_PROPERTY_VIOLATED".to_owned());
    result.violated_property =
        (!names.is_empty()).then(|| crate::trace_check::property_names(&names));
    result.trace = finite_trace(row).map(|trace| Trace { ending, ..trace });
    result.counts = Counts {
        distinct_states: row["distinct"].as_u64(),
        states_generated: row["generated"].as_u64(),
        states_left_on_queue: None,
        depth: row["depth"].as_u64(),
    };
}

/// The oracle result of a `liveness-violation` row.
pub(crate) fn liveness_result(row: &Value, exit_code: Option<i32>) -> OracleResult {
    let mut result = bare(Verdict::Unclassified, exit_code, String::new());
    liveness_violation(&mut result, row);
    result
}

/// An evaluation error or a failed `Assert` that the search reached, with the
/// code, class and counts the row reports. The code decides the verdict as it
/// does in a golden: TLC's `GENERAL` is `other-error`. A code of another kind
/// contradicts the row, and so does a missing one. Where TLC ends in the same
/// kind of error, its code and exit status must be the row's.
fn reached_error(
    result: &mut OracleResult,
    verdict: &str,
    row: &Value,
    golden: Option<&OracleResult>,
) {
    result.verdict_code = row["tlc_code"].as_i64().and_then(|v| i32::try_from(v).ok());
    let kind = result.verdict_code.and_then(verdict_for_code);
    result.verdict = match (verdict, kind) {
        ("assertion-failure", Some(Verdict::AssertionFailure)) => Verdict::AssertionFailure,
        ("evaluation-error", Some(Verdict::EvaluationError)) => Verdict::EvaluationError,
        ("evaluation-error", Some(Verdict::OtherError)) => Verdict::OtherError,
        _ => {
            let code = result.verdict_code;
            result.note = Some(format!("verdict `{verdict}` contradicts TLC code {code:?}"));
            Verdict::Unclassified
        }
    };
    result.exit_status = row["tlc_exit_status"]
        .as_i64()
        .and_then(|v| i32::try_from(v).ok())
        .and_then(crate::tlc::codes::exit_status_name)
        .map(str::to_owned);
    if let Some(golden) = golden.filter(|golden| golden.verdict == result.verdict)
        && (golden.verdict_code != result.verdict_code || golden.exit_status != result.exit_status)
    {
        result.verdict = Verdict::Unclassified;
        result.note = Some(format!(
            "TLC ends with code {:?} and {:?}, the row with {:?} and {:?}",
            golden.verdict_code, golden.exit_status, result.verdict_code, result.exit_status
        ));
    }
    result.error_class = row["error_class"].as_str().map(str::to_owned);
    result.trace = finite_trace(row);
    result.counts = Counts {
        distinct_states: row["distinct"].as_u64(),
        states_generated: row["generated"].as_u64(),
        states_left_on_queue: row["left_on_queue"].as_u64(),
        depth: row["depth"].as_u64(),
    };
}

/// Maps a strategy's row into the oracle vocabulary. Use the reported
/// evaluation error class and derive violation classes from the ending.
fn row_result(
    strategy: SymbolicStrategy,
    golden: Option<&OracleResult>,
    row: &Value,
    exit_code: Option<i32>,
) -> ImplResult<OracleResult> {
    let reason = || {
        row["reason"]
            .as_str()
            .unwrap_or("no reason given")
            .to_owned()
    };
    let mut result = bare(Verdict::Unclassified, exit_code, String::new());
    result.note = row["strategy"].as_str().map(|s| format!("strategy {s}"));
    let verdict = row["verdict"].as_str().unwrap_or_default();
    match verdict {
        _ if !paired(strategy, verdict, golden) => {
            result.note = Some(format!(
                "verdict `{verdict}` does not answer a {} question",
                strategy.name()
            ));
        }
        "success" | "bounded-safe" if conflicting_success_fields(row) => {
            result.note = Some(format!("inconsistent fields in {verdict} row"));
        }
        "success" | "bounded-safe" | "executions-too-short" => {
            result.verdict = Verdict::Success;
            result.error_class = Some("TLC_SUCCESS".to_owned());
            result.counts = Counts {
                distinct_states: row["distinct"].as_u64(),
                states_generated: row["generated"].as_u64(),
                states_left_on_queue: None,
                depth: row["depth"].as_u64(),
            };
            result.native_unreduced_symmetry = row["not_applied"]
                .as_array()
                .is_some_and(|names| names.iter().any(|name| name == "SYMMETRY"));
        }
        "invariant-violation" | "deadlock" => {
            result.trace = finite_trace(row);
            let length = result.trace.as_ref().map(|trace| trace.length);
            if verdict == "deadlock" {
                result.verdict = Verdict::Deadlock;
                result.error_class = Some("TLC_DEADLOCK_REACHED".to_owned());
            } else {
                result.verdict = Verdict::SafetyViolation;
                result.violated_property = row["ending"]["name"].as_str().map(str::to_owned);
                result.error_class = Some(
                    if length == Some(1) {
                        "TLC_INVARIANT_VIOLATED_INITIAL"
                    } else {
                        "TLC_INVARIANT_VIOLATED_BEHAVIOR"
                    }
                    .to_owned(),
                );
            }
        }
        "action-property-violation" | "property-violation" => {
            broken_property(&mut result, verdict, row);
        }
        "liveness-violation" => liveness_violation(&mut result, row),
        "evaluation-error" | "assertion-failure" => {
            reached_error(&mut result, verdict, row, golden);
        }
        "assumption-failure" => {
            let reason = reason();
            let falsified = reason
                .strip_prefix("Assumption ")
                .and_then(|rest| rest.strip_suffix(" is false."));
            result.verdict = Verdict::AssumptionFailure;
            result.violated_property = falsified.map(str::to_owned);
            result.error_class = Some(
                if falsified.is_some() {
                    "TLC_ASSUMPTION_FALSE"
                } else {
                    "TLC_ASSUMPTION_EVALUATION_ERROR"
                }
                .to_owned(),
            );
        }
        "unsupported" if reason().contains(INVALID_TRACE) => result.note = Some(reason()),
        "unsupported" => return refused(reason()),
        "stopped" => {
            result.verdict = Verdict::Timeout;
            result.note = Some(format!("stopped: {}", reason()));
        }
        other => result.note = Some(format!("verdict `{other}`: {}", reason())),
    }
    ImplResult::Completed {
        result,
        command: Vec::new(),
        elapsed: Duration::ZERO,
    }
}

impl SymbolicImplementation {
    fn answer(
        &self,
        req: &ModelRequest<'_>,
        bound: Option<u64>,
        golden: Option<&OracleResult>,
    ) -> Result<ImplResult<OracleResult>> {
        let (time_limit, max_memory) = if req.budgets {
            (
                format!("{}ms", req.timeout.as_millis().max(1)),
                req.xmx.to_owned(),
            )
        } else {
            ("none".to_owned(), "none".to_owned())
        };
        let mut args: Vec<OsString> = vec![
            "--strategy".into(),
            self.strategy.name().into(),
            "--config".into(),
            req.corpus_root.join(&req.model.id).into_os_string(),
            "--time-limit".into(),
            time_limit.into(),
            "--max-memory".into(),
            max_memory.into(),
        ];
        if let Some(bound) = bound {
            args.extend(["--path-bound".into(), bound.to_string().into()]);
        } else {
            args.extend(["--workers".into(), req.workers.to_string().into()]);
        }
        let (command, outcome) = self.invoke(req, &args)?;
        self.map(req, &args, &command, &outcome, golden)
    }

    fn invoke(
        &self,
        req: &ModelRequest<'_>,
        args: &[OsString],
    ) -> Result<(Vec<String>, ProcessOutcome)> {
        let borrowed: Vec<&std::ffi::OsStr> = args.iter().map(OsString::as_os_str).collect();
        let timeout = if req.budgets {
            req.timeout.saturating_add(crate::pipeline::KILL_GRACE)
        } else {
            req.timeout
        };
        self.dive.run(
            "check",
            &borrowed,
            req.corpus_root,
            &req.model.module,
            timeout,
        )
    }

    fn map(
        &self,
        req: &ModelRequest<'_>,
        args: &[OsString],
        command: &[String],
        outcome: &ProcessOutcome,
        golden: Option<&OracleResult>,
    ) -> Result<ImplResult<OracleResult>> {
        let done = |result| ImplResult::Completed {
            result,
            command: command.to_vec(),
            elapsed: outcome.elapsed,
        };
        if outcome.timed_out {
            return Ok(done(bare(
                Verdict::Timeout,
                None,
                "hit the harness timeout".to_owned(),
            )));
        }
        // A Core report: `auto`'s fallback, or a module the front end rejects.
        if let Ok(report) = serde_json::from_str::<Value>(outcome.stdout.trim())
            && report["command"] == "check"
        {
            let fallback = outcome
                .stderr
                .lines()
                .find(|line| line.starts_with("dive: auto selected Core"))
                .map(str::to_owned);
            let unresolved = super::errors(&report)
                .into_iter()
                .find(|(code, _)| code.starts_with("DIVE-E00"));
            if let Some((code, message)) = unresolved {
                return Ok(refused(format!("frontend: {code}: {message}")));
            }
            if fallback.is_none() {
                let first = super::errors(&report).into_iter().next();
                return Ok(refused(first.map_or_else(
                    || "frontend rejected the model".to_owned(),
                    |(code, message)| format!("frontend: {code}: {message}"),
                )));
            }
            let mut seeded = args.to_vec();
            seeded.extend(["--seed", "0", "--fp", "0"].map(OsString::from));
            let (command, outcome) = self.invoke(req, &seeded)?;
            if outcome.timed_out {
                return Ok(done(bare(
                    Verdict::Timeout,
                    None,
                    "hit the harness timeout".to_owned(),
                )));
            }
            let mut answer = self.dive.core_answer(req, command, &outcome);
            match &mut answer {
                ImplResult::Completed { result, .. } => result.note = fallback,
                ImplResult::Unsupported(why) => {
                    *why = format!("{}: {why}", fallback.unwrap_or_default());
                }
            }
            return Ok(answer);
        }
        Ok(match last_row(&outcome.stdout) {
            Some(row) => match row_result(self.strategy, golden, &row, outcome.exit_code) {
                ImplResult::Completed { result, .. } => done(result),
                refusal @ ImplResult::Unsupported(_) => refusal,
            },
            None if outcome.exit_code == Some(2) => {
                refused(format!("usage: {}", outcome.stderr.trim()))
            }
            None => done(bare(
                Verdict::Unclassified,
                outcome.exit_code,
                format!(
                    "no result row (exit {:?}); stderr: {}",
                    outcome.exit_code,
                    outcome.stderr.trim().chars().take(400).collect::<String>()
                ),
            )),
        })
    }

    /// Whether `result` is this strategy's own, not `auto`'s Core fallback.
    fn own(result: &OracleResult) -> bool {
        result.engine.is_none()
    }
}

/// Drops the counts a row does not report: after a violation, and on paths.
fn mask(strategy: SymbolicStrategy, result: &OracleResult, diffs: &mut Vec<FieldDiff>) {
    // An action property's counterexample reports no counts either. D-030
    // does not extend to it.
    let refuted = refutation(result.verdict) || result.verdict == Verdict::ActionPropertyViolation;
    if result.engine.is_none() && (refuted || strategy == SymbolicStrategy::Path) {
        diffs.retain(|d| !(d.field.starts_with("counts.") && d.actual.is_null()));
    }
}

/// A violation the strategies report.
fn refutation(verdict: Verdict) -> bool {
    matches!(verdict, Verdict::SafetyViolation | Verdict::Deadlock)
}

/// The exit code and error class TLC gives the violation `result` reports.
fn canonical(result: &OracleResult) -> bool {
    let initial = result.trace.as_ref().is_some_and(|t| t.length == 1);
    let (exit, class) = match result.verdict {
        Verdict::SafetyViolation if initial => (12, "TLC_INVARIANT_VIOLATED_INITIAL"),
        Verdict::SafetyViolation => (12, "TLC_INVARIANT_VIOLATED_BEHAVIOR"),
        Verdict::Deadlock => (11, "TLC_DEADLOCK_REACHED"),
        _ => return false,
    };
    result.exit_code == Some(exit) && result.error_class.as_deref() == Some(class)
}

/// D-062: the invariant holds where TLC fails to evaluate it. A count may be
/// missing, as on paths, but not different.
fn d062(
    model: &str,
    golden: &OracleResult,
    result: &OracleResult,
    diffs: &[FieldDiff],
) -> Option<String> {
    let covered = |diff: &FieldDiff| {
        matches!(diff.field.as_str(), "verdict" | "error_class" | "exit_code")
            || diff.field.starts_with("counts.") && diff.actual.is_null()
    };
    (D062_MODELS.contains(&model)
        && golden.verdict == Verdict::EvaluationError
        && result.verdict == Verdict::Success
        && result.exit_code == Some(0)
        && diffs.iter().all(covered))
    .then(|| "expected divergence D-062: the invariant holds".to_owned())
}

/// D-062 empty products whose projection fails on the initial state.
/// The registry requires a generated count for whole searches. Only the
/// bounded strategy omits it, and neither side may carry a trace here.
fn projected_path(
    strategy: SymbolicStrategy,
    model: &str,
    golden: &OracleResult,
    result: &OracleResult,
    diffs: &[FieldDiff],
) -> Option<String> {
    (strategy == SymbolicStrategy::Path
        && matches!(
            model,
            "specifications/AppendMember/AppendMember.cfg"
                | "specifications/BaseValidIntervals/BaseValidIntervals.cfg"
                | "specifications/ReceiverAfterProjection/ReceiverAfterProjection.cfg"
        )
        && golden.verdict == Verdict::EvaluationError
        && golden.exit_code == Some(75)
        && golden.error_class.as_deref() == Some("TLC_FINGERPRINT_EXCEPTION")
        && golden.counts.states_generated == Some(1)
        && golden.counts.distinct_states == Some(1)
        && golden.counts.states_left_on_queue == Some(1)
        && golden.counts.depth == Some(1)
        && golden.violated_property.is_none()
        && golden.trace.is_none()
        && result.verdict == Verdict::Success
        && result.exit_code == Some(0)
        && result.error_class.as_deref() == Some("TLC_SUCCESS")
        && result.counts == Counts::default()
        && result.violated_property.is_none()
        && result.trace.is_none()
        && diffs
            .iter()
            .all(|diff| matches!(diff.field.as_str(), "verdict" | "error_class" | "exit_code")))
    .then(|| "expected divergence D-062: projected empty product on the path".to_owned())
}

/// Only the missing counts of a bounded path prevent the ordinary
/// registered difference from applying here. Never accept a reported
/// count, property or error trace through this route.
fn literal_path(
    strategy: SymbolicStrategy,
    model: &str,
    golden: &OracleResult,
    result: &OracleResult,
    diffs: &[FieldDiff],
) -> Option<String> {
    (strategy == SymbolicStrategy::Path
        && D062_LITERALS.contains(&model)
        && golden.verdict == Verdict::EvaluationError
        && golden.exit_code == Some(76)
        && golden.error_class.as_deref() == Some("TLC_INVARIANT_EVALUATION_FAILED")
        && golden.counts.states_generated == Some(2)
        && golden.counts.distinct_states == Some(2)
        && golden.counts.states_left_on_queue == Some(0)
        && golden.counts.depth == Some(2)
        && golden.violated_property.is_none()
        && matches!(
            &golden.trace,
            Some(Trace {
                length: 2,
                ending: TraceEnding::Finite,
                ..
            })
        )
        && result.verdict == Verdict::Success
        && result.exit_code == Some(0)
        && result.error_class.as_deref() == Some("TLC_SUCCESS")
        && result.counts == Counts::default()
        && result.violated_property.is_none()
        && result.trace.is_none()
        && diffs.iter().all(|diff| {
            matches!(
                diff.field.as_str(),
                "verdict" | "error_class" | "exit_code" | "trace.length" | "trace.ending"
            )
        }))
    .then(|| "expected divergence D-062: literal membership holds on the path".to_owned())
}

/// The two models whose `VIEW` hides a state that breaks `Small`, four states
/// deep, from TLC.
const D067_MODELS: [&str; 2] = [
    "specifications/ViewComputed/ViewComputed.cfg",
    "specifications/ViewHides/ViewHides.cfg",
];

/// D-067: the strategies do not apply `VIEW`, so they report the violation it
/// hides from TLC. The trace has been validated, or `diffs` would say not.
fn d067(
    model: &str,
    golden: &OracleResult,
    result: &OracleResult,
    diffs: &[FieldDiff],
) -> Option<String> {
    let covered = [
        "verdict",
        "error_class",
        "exit_code",
        "trace.length",
        "trace.ending",
    ];
    (D067_MODELS.contains(&model)
        && golden.verdict == Verdict::Success
        && result.verdict == Verdict::SafetyViolation
        && canonical(result)
        && result.violated_property.as_deref() == Some("Small")
        && result.trace.as_ref().is_some_and(|t| t.length == 4)
        && diffs.iter().all(|d| covered.contains(&d.field.as_str())))
    .then(|| "expected divergence D-067: the VIEW is not applied".to_owned())
}

/// The model whose `EXCEPT` of a tuple at a model value TLC cannot evaluate.
const D070_MODEL: &str = "specifications/ModelKeyOnSequence/ModelKeyOnSequence.cfg";

/// D-070: the strategies leave the tuple unchanged, so the model's two states
/// pass. A count may be missing, as on paths, but not different.
fn d070(
    model: &str,
    golden: &OracleResult,
    result: &OracleResult,
    diffs: &[FieldDiff],
) -> Option<String> {
    let covered = |diff: &FieldDiff| {
        let count = |n: u64| diff.actual.is_null() || diff.actual == n;
        match diff.field.as_str() {
            "verdict" | "error_class" | "exit_code" => true,
            "counts.distinct_states" | "counts.depth" => count(2),
            "counts.states_generated" => count(3),
            _ => false,
        }
    };
    (model == D070_MODEL
        && golden.verdict == Verdict::EvaluationError
        && result.verdict == Verdict::Success
        && result.exit_code == Some(0)
        && diffs.iter().all(covered))
    .then(|| "expected divergence D-070: the tuple is unchanged".to_owned())
}

/// D-030: another violation than TLC's, no deeper than TLC's. It is reported
/// with that violation's own exit code and error class.
fn d030(golden: &OracleResult, result: &OracleResult, diffs: &[FieldDiff]) -> Option<String> {
    let length = |r: &OracleResult| r.trace.as_ref().map(|t| t.length);
    let covered = [
        "verdict",
        "error_class",
        "exit_code",
        "violated_property",
        "trace.length",
        "trace.ending",
    ];
    let another =
        golden.verdict != result.verdict || golden.violated_property != result.violated_property;
    (refutation(golden.verdict)
        && canonical(result)
        && another
        && length(result).is_some()
        && length(result) <= length(golden)
        && diffs.iter().all(|d| covered.contains(&d.field.as_str())))
    .then(|| {
        format!(
            "expected divergence D-030: {:?} {} at length {:?}, TLC {:?} {} at length {:?}",
            result.verdict,
            result.violated_property.as_deref().unwrap_or(""),
            length(result),
            golden.verdict,
            golden.violated_property.as_deref().unwrap_or(""),
            length(golden),
        )
    })
}

impl Implementation for SymbolicImplementation {
    fn name(&self) -> String {
        format!("dive:{}", self.strategy.name())
    }

    fn is_oracle(&self) -> bool {
        false
    }

    fn profile(&self) -> Option<Profile> {
        self.dive.profile()
    }

    fn dive_provenance(&self) -> Option<DiveProvenance> {
        self.dive.dive_provenance()
    }

    fn check_model(&self, req: &ModelRequest<'_>) -> Result<ImplResult<OracleResult>> {
        if self.strategy == SymbolicStrategy::Path {
            return Ok(refused("not graded: no golden to take a path bound from"));
        }
        if req.model.mode != crate::corpus::ModelMode::Exhaustive {
            return Ok(refused("not graded: not an exhaustive model"));
        }
        self.answer(req, None, None)
    }

    fn check_model_against(
        &self,
        req: &ModelRequest<'_>,
        golden: &OracleResult,
    ) -> Result<ImplResult<OracleResult>> {
        if req.model.mode != crate::corpus::ModelMode::Exhaustive {
            return Ok(refused("not graded: not an exhaustive model"));
        }
        let path = self.strategy == SymbolicStrategy::Path;
        self.answer(req, path.then(|| path_bound(golden)), Some(golden))
    }

    fn mask(&self, result: &OracleResult, diffs: &mut Vec<FieldDiff>) {
        mask(self.strategy, result, diffs);
    }

    fn excuse(
        &self,
        model: &str,
        golden: &OracleResult,
        result: &OracleResult,
        diffs: &[FieldDiff],
    ) -> Option<String> {
        // The divergences are authorized for the default profile only: under
        // the TLC profiles every difference is a finding.
        if !Self::own(result) || !matches!(self.profile(), Some(Profile::Dive)) {
            return None;
        }
        d062(model, golden, result, diffs)
            .or_else(|| literal_path(self.strategy, model, golden, result, diffs))
            .or_else(|| projected_path(self.strategy, model, golden, result, diffs))
            .or_else(|| d030(golden, result, diffs))
            .or_else(|| d067(model, golden, result, diffs))
            .or_else(|| d070(model, golden, result, diffs))
    }

    fn trace_validated(
        &self,
        req: &ModelRequest<'_>,
        result: &OracleResult,
        golden: &OracleResult,
    ) -> TraceCheck {
        self.dive.trace_validated(req, result, golden)
    }

    fn parse_module(
        &self,
        corpus_root: &Path,
        module: &str,
        timeout: Duration,
    ) -> Result<ImplResult<SanyResult>> {
        self.dive.parse_module(corpus_root, module, timeout)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compare::{CompareContext, diff_results};
    use crate::dive::DiveEngine;
    use crate::trace_check::{tlc_document, validate_counterexample};
    use dive_api::trace::{Ending, SpecModel, TraceDoc, TraceOptions};
    use serde_json::json;

    fn result(row: &Value) -> Option<OracleResult> {
        asked(SymbolicStrategy::Symbolic, None, row)
    }

    fn asked(
        strategy: SymbolicStrategy,
        golden: Option<&OracleResult>,
        row: &Value,
    ) -> Option<OracleResult> {
        match row_result(strategy, golden, row, Some(0)) {
            ImplResult::Completed { result, .. } => Some(result),
            ImplResult::Unsupported(_) => None,
        }
    }

    fn violation(name: &str, states: usize) -> Value {
        json!({"verdict": "invariant-violation", "ending": {"kind": "invariant", "name": name},
               "trace": {"states": vec![0; states]}})
    }

    #[test]
    fn only_a_row_without_symmetry_is_unreduced() {
        for (names, unreduced) in [
            (json!(["SYMMETRY"]), true),
            (json!(["ALIAS", "SYMMETRY"]), true),
            (json!(["ALIAS"]), false),
            (Value::Null, false),
        ] {
            let row = json!({"verdict": "success", "distinct": 3, "not_applied": names});
            let read = result(&row).map(|r| r.native_unreduced_symmetry);
            assert_eq!(read, Some(unreduced), "{row}");
        }
    }

    #[test]
    fn a_refusal_is_never_a_result() {
        assert!(result(&json!({"verdict": "unsupported", "reason": "no layout"})).is_none());
    }

    #[test]
    fn rows_map_into_the_oracle_vocabulary() {
        let ok = result(&json!({"verdict": "success", "distinct": 3, "generated": 5, "depth": 2}));
        assert_eq!(
            ok.map(|r| (r.verdict, r.counts.distinct_states, r.counts.depth)),
            Some((Verdict::Success, Some(3), Some(2)))
        );
        let bad = result(&violation("Safe", 2));
        assert_eq!(
            bad.and_then(|r| r.error_class),
            Some("TLC_INVARIANT_VIOLATED_BEHAVIOR".to_owned())
        );
        let error = result(&json!({"verdict": "error", "reason": "x"}));
        assert_eq!(error.map(|r| r.verdict), Some(Verdict::Unclassified));
    }

    #[test]
    fn a_rejected_counterexample_is_a_disagreement_not_a_refusal() {
        let reason = format!("{INVALID_TRACE}{{\"ok\": false}}");
        let row = json!({"verdict": "unsupported", "reason": reason});
        assert_eq!(result(&row).map(|r| r.verdict), Some(Verdict::Unclassified));
    }

    /// Rows a wrong engine would print: each must fail to agree with a success.
    #[test]
    fn a_success_pairs_only_with_the_strategys_own_word() {
        use SymbolicStrategy::{Auto, Compiled, Path, Symbolic};
        let mut golden = bare(Verdict::Success, Some(0), String::new());
        golden.counts.distinct_states = Some(3);
        let verdict = |strategy, word: &str| {
            asked(strategy, Some(&golden), &json!({"verdict": word})).map(|r| r.verdict)
        };
        for strategy in [Symbolic, Compiled, Auto] {
            assert_eq!(verdict(strategy, "success"), Some(Verdict::Success));
            for wrong in ["bounded-safe", "executions-too-short"] {
                assert_eq!(verdict(strategy, wrong), Some(Verdict::Unclassified));
            }
        }
        assert_eq!(verdict(Path, "bounded-safe"), Some(Verdict::Success));
        for wrong in ["success", "executions-too-short"] {
            assert_eq!(verdict(Path, wrong), Some(Verdict::Unclassified));
        }
    }

    #[test]
    fn a_success_row_that_names_a_failure_is_no_success() {
        use SymbolicStrategy::{Compiled, Path, Symbolic};
        for (strategy, word) in [
            (Symbolic, "success"),
            (Compiled, "success"),
            (Path, "bounded-safe"),
        ] {
            let verdict = |field: &str, value: Value| {
                let mut row = json!({"verdict": word, "distinct": 3});
                row[field] = value;
                asked(strategy, None, &row).map(|r| r.verdict)
            };
            let kept = verdict("error_class", json!("TLC_SUCCESS"));
            assert_eq!(kept, Some(Verdict::Success), "{word}");
            for (field, value) in [
                ("violated_property", json!("Safe")),
                ("error_class", json!("TLC_DEADLOCK_REACHED")),
                ("tlc_code", json!(2114)),
                ("tlc_exit_status", json!(11)),
                ("trace", json!({"states": [0]})),
                ("ending", json!({"kind": "deadlock"})),
                ("distinct", json!("3")),
            ] {
                let found = verdict(field, value);
                assert_eq!(found, Some(Verdict::Unclassified), "{word} {field}");
            }
        }
    }

    #[test]
    fn a_reached_error_must_have_tlcs_code_and_exit_status() {
        let row = json!({"verdict": "evaluation-error", "tlc_code": 2111, "tlc_exit_status": 76,
            "error_class": "TLC_INVARIANT_EVALUATION_FAILED", "trace": {"states": [0, 1]}});
        let golden = result(&row);
        for strategy in [SymbolicStrategy::Symbolic, SymbolicStrategy::Path] {
            let verdict = |row: &Value| asked(strategy, golden.as_ref(), row).map(|r| r.verdict);
            assert_eq!(verdict(&row), Some(Verdict::EvaluationError));
            for (field, value) in [
                ("tlc_code", Value::Null),
                ("tlc_code", json!(2179)),
                ("tlc_exit_status", Value::Null),
                ("tlc_exit_status", json!(75)),
            ] {
                let mut wrong = row.clone();
                wrong[field] = value.clone();
                let found = verdict(&wrong);
                assert_eq!(found, Some(Verdict::Unclassified), "{field} {value}");
            }
        }
    }

    fn goldens_under(dir: &Path, found: &mut Vec<std::path::PathBuf>) -> std::io::Result<()> {
        for entry in std::fs::read_dir(dir)? {
            let path = entry?.path();
            if path.is_dir() {
                goldens_under(&path, found)?;
            } else if path.to_string_lossy().ends_with(".cfg.json") {
                found.push(path);
            }
        }
        Ok(())
    }

    /// A mutant that calls every model safe, in the strategy's own word, must
    /// agree with none of the scoreboard goldens that TLC did not pass.
    #[test]
    fn a_constant_safe_mutant_agrees_with_no_failing_golden() -> Result<()> {
        use SymbolicStrategy::{Auto, Compiled, Path as Paths, Symbolic};
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/golden/tlc-2026.10.06.014338/scoreboard");
        let mut files = Vec::new();
        goldens_under(&dir, &mut files).map_err(|e| crate::error::Error::io(&dir, &e))?;
        let context = CompareContext {
            workers: 1,
            counts_comparable: true,
        };
        let mut failing = 0;
        for file in files {
            let golden = crate::golden::read_model_golden(&file)?;
            if golden.result.verdict == Verdict::Success {
                continue;
            }
            failing += 1;
            for (strategy, word) in [
                (Paths, "bounded-safe"),
                (Symbolic, "success"),
                (Compiled, "success"),
                (Auto, "success"),
            ] {
                let row = json!({"verdict": word});
                let Some(safe) = asked(strategy, Some(&golden.result), &row) else {
                    continue;
                };
                let mut diffs = diff_results(&golden.result, &safe, context);
                mask(strategy, &safe, &mut diffs);
                let model = &golden.model.id;
                assert_ne!(diffs, [], "{model} {}", strategy.name());
                assert!(d030(&golden.result, &safe, &diffs).is_none(), "{model}");
                assert!(
                    d062(model, &golden.result, &safe, &diffs).is_none(),
                    "{model}"
                );
            }
        }
        assert!(failing > 0);
        Ok(())
    }

    #[test]
    fn a_model_with_no_behavior_has_no_paths_to_bound() {
        let mut golden = bare(Verdict::Success, Some(0), String::new());
        golden.counts.distinct_states = Some(0);
        let verdict = |word: &str| {
            let row = json!({"verdict": word});
            asked(SymbolicStrategy::Path, Some(&golden), &row).map(|r| r.verdict)
        };
        assert_eq!(verdict("success"), Some(Verdict::Success));
        assert_eq!(verdict("executions-too-short"), Some(Verdict::Unclassified));
    }

    #[test]
    fn a_reached_error_preserves_the_reported_code_status_and_word() {
        let row = json!({"verdict": "evaluation-error", "tlc_code": 2111, "tlc_exit_status": 76,
            "error_class": "TLC_INVARIANT_EVALUATION_FAILED", "depth":2, "generated":3,
            "distinct":2, "left_on_queue":1, "trace":{"states":[0,1]}});
        for strategy in [SymbolicStrategy::Symbolic, SymbolicStrategy::Path] {
            let found = asked(strategy, None, &row);
            let answer = found.as_ref();
            assert_eq!(answer.map(|r| r.verdict), Some(Verdict::EvaluationError));
            assert_eq!(
                answer.and_then(|r| r.error_class.as_deref()),
                Some("TLC_INVARIANT_EVALUATION_FAILED")
            );
            assert_eq!(answer.and_then(|r| r.verdict_code), Some(2111));
            assert_eq!(
                answer.and_then(|r| r.exit_status.as_deref()),
                Some("FAILURE_SAFETY_EVAL")
            );
            assert_eq!(answer.and_then(|r| r.counts.states_generated), Some(3));
            assert_eq!(
                answer
                    .and_then(|r| r.trace.as_ref())
                    .and_then(|trace| trace.json.as_ref()),
                Some(&row["trace"])
            );
        }
    }

    #[test]
    fn a_failed_assumption_is_named_as_tlc_names_it() {
        let read = |reason: &str| {
            result(&json!({"verdict": "assumption-failure", "reason": reason}))
                .map(|r| (r.verdict, r.error_class, r.violated_property))
        };
        assert_eq!(
            read("Assumption line 4 of module M is false."),
            Some((
                Verdict::AssumptionFailure,
                Some("TLC_ASSUMPTION_FALSE".to_owned()),
                Some("line 4 of module M".to_owned())
            ))
        );
        assert_eq!(
            read("Evaluating assumption line 4 of module M failed."),
            Some((
                Verdict::AssumptionFailure,
                Some("TLC_ASSUMPTION_EVALUATION_ERROR".to_owned()),
                None
            ))
        );
    }

    #[test]
    fn a_broken_action_property_maps_and_is_not_covered_by_d030() {
        let row = json!({"verdict": "action-property-violation",
            "ending": {"kind": "property", "name": "Small"}, "trace": {"states": [0, 1]}});
        let mut broken =
            result(&row).unwrap_or_else(|| bare(Verdict::Success, None, String::new()));
        broken.exit_code = Some(13);
        assert_eq!(broken.verdict, Verdict::ActionPropertyViolation);
        assert_eq!(broken.violated_property.as_deref(), Some("Small"));
        assert_eq!(broken.trace.as_ref().map(|t| t.length), Some(2));
        let golden = refuted("Safe", 3, 12);
        let diffs = [diff("violated_property", json!("Small"))];
        assert!(d030(&golden, &broken, &diffs).is_none());
        let mut diffs = vec![diff("counts.depth", Value::Null)];
        mask(SymbolicStrategy::Symbolic, &broken, &mut diffs);
        assert_eq!(diffs, []);
    }

    /// A property refutation counts only if the harness validates its trace
    /// and the property is TLC's. State `state`'s `x` is then changed to 1.
    #[allow(clippy::expect_used, reason = "test fixtures")]
    fn property_refutation(verdict: &str, model: &str, property: &str, state: usize) {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let (corpus, name) = model.split_once('/').expect("corpus/name");
        let golden = crate::golden::read_model_golden(&root.join(format!(
            "conformance/golden/tlc-2026.10.06.014338/{corpus}/specifications/{name}/{name}.cfg.json"
        )))
        .expect("golden")
        .result;
        let dir = root.join(format!("conformance/corpus/{corpus}/specifications/{name}"));
        let spec = SpecModel::load(
            &dir.join(format!("{name}.tla")),
            &dir.join(format!("{name}.cfg")),
            &TraceOptions::default(),
        )
        .expect("model");
        let (_, trace) = spec.read(&tlc_document(&golden).expect("TLC document"));
        let document = spec.to_doc(&trace.expect("trace")).expect("document");

        let judge = |property: &str, document: &TraceDoc| {
            let mut word = document
                .clone()
                .with_ending(Ending::Property(property.into()))
                .to_json();
            // A strategy's row lists its states where `TraceDoc` does.
            let row = json!({"verdict": verdict,
                "ending": {"kind": "property", "name": property}, "trace": word.take()});
            let mut found = result(&row).expect("a result");
            found.exit_code = golden.exit_code;
            let context = CompareContext {
                workers: 1,
                counts_comparable: true,
            };
            let mut diffs = diff_results(&golden, &found, context);
            mask(SymbolicStrategy::Symbolic, &found, &mut diffs);
            (
                diffs,
                validate_counterexample(&spec, &found, &golden).validated,
            )
        };
        assert_eq!(judge(property, &document), (Vec::new(), true));
        let (diffs, validated) = judge("Other", &document);
        assert!(!validated && diffs.iter().any(|d| d.field == "violated_property"));
        let mut tampered = document.clone();
        tampered.states[state].insert("x".to_owned(), json!(1));
        assert!(!judge(property, &tampered).1);
    }

    #[test]
    fn an_action_property_refutation_needs_a_valid_trace_and_tlcs_name() {
        property_refutation(
            "action-property-violation",
            "symbolic-step/StepRejected",
            "Small",
            1,
        );
    }

    #[test]
    fn an_initial_property_refutation_needs_a_valid_trace_and_tlcs_name() {
        property_refutation(
            "property-violation",
            "symbolic-refinement/RefineInitBad",
            "AInit",
            0,
        );
    }

    /// The differences left between `golden` and a row the engine would print,
    /// and whether the harness validated the row's word, as the pipeline
    /// combines them.
    fn graded(
        corpus: &str,
        name: &str,
        row: &Value,
        exit: i32,
    ) -> (Vec<String>, crate::trace_check::TraceCheck) {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let dir = root.join(format!("conformance/corpus/{corpus}/specifications/{name}"));
        graded_in(&dir, corpus, name, row, exit)
    }

    /// [`graded`], with the model `name` of `dir` against the golden of its
    /// namesake in `corpus`.
    #[allow(clippy::expect_used, reason = "test fixtures")]
    fn graded_in(
        dir: &Path,
        corpus: &str,
        name: &str,
        row: &Value,
        exit: i32,
    ) -> (Vec<String>, crate::trace_check::TraceCheck) {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let golden = crate::golden::read_model_golden(&root.join(format!(
            "conformance/golden/tlc-2026.10.06.014338/{corpus}/specifications/{name}/{name}.cfg.json"
        )))
        .expect("golden")
        .result;
        let spec = SpecModel::load(
            &dir.join(format!("{name}.tla")),
            &dir.join(format!("{name}.cfg")),
            &TraceOptions::default(),
        )
        .expect("model");
        let mut found = result(row).expect("a result");
        found.exit_code = Some(exit);
        let context = CompareContext {
            workers: 1,
            counts_comparable: true,
        };
        let mut diffs = diff_results(&golden, &found, context);
        let check = validate_counterexample(&spec, &found, &golden);
        crate::compare::apply_word_attribution(&mut diffs, &golden, &found, &check);
        mask(SymbolicStrategy::Symbolic, &found, &mut diffs);
        (diffs.into_iter().map(|d| d.field).collect(), check)
    }

    fn changed(row: &Value, pointer: &str, value: Value) -> Value {
        let mut row = row.clone();
        if let Some(field) = row.pointer_mut(pointer) {
            *field = value;
        }
        row
    }

    /// `x` counts 0, 1, 2, 3 and returns to 1, so `<>(x = 4)` is false.
    fn lasso_row() -> Value {
        let states: Vec<Value> = (0..4).map(|x| json!({"values": {"x": x}})).collect();
        let ending = json!({"kind": "lasso", "back_to": 1});
        json!({"verdict": "liveness-violation", "generated": 6, "distinct": 4, "depth": 4,
            "ending": ending, "trace": {"format": "dive-trace", "version": 1,
                "variables": ["x"], "states": states, "ending": ending,
                "properties": ["Escapes"]}})
    }

    #[test]
    fn a_liveness_violation_needs_tlcs_counts_exit_and_a_valid_word() {
        let judge = |row: &Value, exit| graded("symbolic-temporal", "ConstrainedLasso", row, exit);
        let row = lasso_row();
        let (diffs, check) = judge(&row, 13);
        assert_eq!((diffs, check.validated), (Vec::new(), true), "{check:?}");
        for (pointer, value, field) in [
            ("/generated", json!(7), "counts.states_generated"),
            ("/distinct", json!(5), "counts.distinct_states"),
            ("/depth", json!(3), "counts.depth"),
            ("/generated", Value::Null, "counts.states_generated"),
        ] {
            assert_eq!(judge(&changed(&row, pointer, value), 13).0, [field]);
        }
        assert_eq!(judge(&row, 12).0, ["exit_code"]);
        // The word is false on `Escapes` alone, and only if it is a word.
        for (pointer, value) in [
            ("/trace/properties", json!(["Returns"])),
            ("/trace/properties", json!(["Escapes", "Returns"])),
            ("/trace/properties", json!([])),
            ("/trace/states/2/values/x", json!(3)),
            ("/trace/ending", json!({"kind": "stuttering"})),
            ("/ending", json!({"kind": "stuttering"})),
        ] {
            let (_, check) = judge(&changed(&row, pointer, value.clone()), 13);
            assert!(!check.validated, "{pointer} {value}");
        }
        let finite = changed(&row, "/ending", json!({"kind": "invariant"}));
        assert_eq!(
            result(&finite).map(|r| r.verdict),
            Some(Verdict::Unclassified)
        );
    }

    #[test]
    fn a_liveness_violation_names_every_property_false_on_its_word() {
        let state = |first| json!({"values": {"done": {"fcn": [[1, first], [2, false]]}}});
        let ending = json!({"kind": "stuttering"});
        let row = json!({"verdict": "liveness-violation", "generated": 5, "distinct": 4,
            "depth": 3, "ending": ending, "trace": {"format": "dive-trace", "version": 1,
                "variables": ["done"], "states": [state(false), state(true)],
                "ending": ending, "properties": ["Second", "Every", "Follows"]}});
        let judge = |row: &Value| graded("symbolic-temporal", "UnfairProcs", row, 13);
        let (diffs, check) = judge(&row);
        assert_eq!((diffs, check.validated), (Vec::new(), true), "{check:?}");
        let some = changed(&row, "/trace/properties", json!(["Second", "Every"]));
        let (diffs, check) = judge(&some);
        assert!(!check.validated);
        assert_eq!(diffs, ["violated_property"]);
    }

    #[test]
    fn a_failed_assert_needs_tlcs_counts_exit_and_a_valid_word() {
        let state = |n: i32| json!({"values": {"f": {"record": {"a": n, "b": 0}}, "x": n}});
        let ending = json!({"kind": "error", "ec": "TLC_VALUE_ASSERT_FAILED", "endpoint": {
            "stage": "next-ordered-terminal", "deciding": 2132, "reported": 2132,
            "source": {"module": "TlcAssertFails", "start": 250, "end": 272, "instance": null}}});
        let row = json!({"verdict": "assertion-failure", "reason": "Assert evaluated to FALSE",
            "tlc_code": 2132, "tlc_exit_status": 14, "error_class": "TLC_VALUE_ASSERT_FAILED",
            "generated": 2, "distinct": 2, "depth": 2, "left_on_queue": 0, "ending": ending,
            "trace": {"format": "dive-trace", "version": 1, "variables": ["x", "f"],
                "states": [state(0), state(1)], "ending": ending}});
        let judge = |row: &Value, exit| graded("symbolic-tlc-module", "TlcAssertFails", row, exit);
        let (diffs, check) = judge(&row, 14);
        assert_eq!((diffs, check.validated), (Vec::new(), true), "{check:?}");
        for (pointer, value, field) in [
            ("/generated", json!(3), "counts.states_generated"),
            ("/distinct", json!(1), "counts.distinct_states"),
            ("/depth", json!(1), "counts.depth"),
        ] {
            assert_eq!(judge(&changed(&row, pointer, value), 14).0, [field]);
        }
        assert_eq!(judge(&row, 12).0, ["exit_code"]);
        let class = changed(&row, "/error_class", json!("TLC_NESTED_EXPRESSION"));
        assert!(judge(&class, 14).0.contains(&"error_class".to_owned()));
        for (pointer, value) in [
            ("/trace/states/1/values/x", json!(2)),
            (
                "/trace/ending",
                json!({"kind": "invariant", "name": "Small"}),
            ),
        ] {
            assert!(!judge(&changed(&row, pointer, value), 14).1.validated);
        }
    }

    /// TLC's error for a temporal property on an initial state, with the
    /// violation of `name` at the initial state `x`.
    fn initial_violation_row(x: i32, name: &str) -> Value {
        let ending = json!({"kind": "invariant", "name": name});
        json!({"verdict": "evaluation-error", "reason": "a property fails",
            "tlc_code": 1000, "tlc_exit_status": 255, "error_class": "GENERAL",
            "generated": 2, "distinct": 2, "depth": 1, "left_on_queue": 2, "ending": ending,
            "trace": {"format": "dive-trace", "version": 1, "variables": ["x"],
                "states": [{"values": {"x": x}}], "ending": ending}})
    }

    /// TLC prints the initial state that violates `Inv`, here `x = 1`, with a
    /// property's error on an earlier one.
    #[test]
    fn an_error_beside_an_initial_violation_needs_that_state() {
        let row = initial_violation_row(1, "Inv");
        let judge = |name: &str, row: &Value| graded("temporal-init-error-order", name, row, 255);
        let (diffs, check) = judge("InvLater", &row);
        assert_eq!((diffs, check.validated), (Vec::new(), true), "{check:?}");
        // `Inv` holds in the first state, and the second is not initial.
        for x in [0, 2] {
            let (_, check) = judge(
                "InvLater",
                &changed(&row, "/trace/states/0/values/x", json!(x)),
            );
            assert!(check.refuted && !check.validated, "{x}: {check:?}");
        }
        for (pointer, value) in [
            ("/trace/ending/name", json!("Live")),
            ("/trace/ending", json!({"kind": "behavior"})),
            ("/tlc_code", json!(2102)),
        ] {
            let (_, check) = judge("InvLater", &changed(&row, pointer, value.clone()));
            assert!(!check.validated, "{pointer} {value}");
        }
        let (diffs, _) = judge("InvLater", &changed(&row, "/trace", Value::Null));
        assert_eq!(diffs, ["trace.length", "trace.ending"]);
        // TLC names the state in the error here, and reports 2102.
        let state = changed(&row, "/tlc_code", json!(2102));
        let state = changed(&state, "/error_class", json!("TLC_INITIAL_STATE"));
        let (diffs, check) = judge("FcnInv", &state);
        assert_eq!((diffs, check.validated), (Vec::new(), true), "{check:?}");
        assert!(!judge("FcnInv", &row).1.validated);
        assert!(!judge("InvLater", &state).1.validated);
        // TLC reports the violation here and no error.
        let first = changed(&row, "/trace/states/0/values/x", json!(0));
        assert!(!judge("InvOther", &first).1.validated);
    }

    /// The word is the oracle's own violation: its state, and the first
    /// configured invariant that fails there. The first state of each model
    /// raises the error and the second or third one breaks an invariant.
    #[test]
    #[allow(clippy::expect_used, reason = "test fixtures")]
    fn an_error_beside_an_initial_violation_needs_the_oracles_violation() {
        let folder =
            std::env::temp_dir().join(format!("dive-initial-violation-{}", std::process::id()));
        std::fs::create_dir_all(&folder).expect("a folder");
        for (inv, low, x, name, accepted) in [
            ("x # 1", "x # 3", 1, "Inv", true),
            ("x # 1", "x # 3", 3, "Low", false),
            ("x \\notin {1, 3}", "TRUE \\/ x = 0", 1, "Inv", true),
            ("x \\notin {1, 3}", "TRUE \\/ x = 0", 3, "Inv", false),
            ("x # 1", "x \\notin {1, 3}", 1, "Inv", true),
            ("x # 1", "x \\notin {1, 3}", 1, "Low", false),
            ("x # 3", "x # 1", 1, "Low", true),
        ] {
            let module = format!(
                "---- MODULE InvLater ----\nEXTENDS Naturals\nVARIABLE x\n\
                 Init == x \\in {{0, 1, 3}}\nNext == x' = x\nInv == {inv}\nLow == {low}\n\
                 Live == <>(x = 0 => 1 \\div x = 0)\nSpec == Init /\\ [][Next]_x\n====\n"
            );
            std::fs::write(folder.join("InvLater.tla"), module).expect("a module");
            std::fs::write(
                folder.join("InvLater.cfg"),
                "SPECIFICATION Spec\nINVARIANT Inv\nINVARIANT Low\nPROPERTY Live\n",
            )
            .expect("a configuration");
            let row = initial_violation_row(x, name);
            let corpus = "temporal-init-error-order";
            let (_, check) = graded_in(&folder, corpus, "InvLater", &row, 255);
            let judged = (check.validated, check.refuted);
            assert_eq!(
                judged,
                (accepted, !accepted),
                "{inv}; {low}; {name} at {x}: {check:?}"
            );
        }
        std::fs::remove_dir_all(folder).expect("the folder goes");
    }

    /// ADR 0126: names are right for the word that has them. This word is
    /// false on `Q` alone, although TLC's own word is false on `P`.
    #[test]
    fn liveness_names_follow_the_reported_word() {
        let row = |x: i32, names: Value| {
            let ending = json!({"kind": "stuttering"});
            json!({"verdict": "liveness-violation", "generated": 5, "distinct": 3, "depth": 2,
                "ending": ending, "trace": {"format": "dive-trace", "version": 1,
                    "variables": ["x"], "ending": ending, "properties": names,
                    "states": [{"values": {"x": 0}}, {"values": {"x": x}}]}})
        };
        let judge = |row: &Value| graded("word-relative-liveness", "Mutual", row, 13);
        for (x, name) in [(1, "Q"), (2, "P")] {
            let (diffs, check) = judge(&row(x, json!([name])));
            assert_eq!((diffs, check.validated), (Vec::new(), true), "{check:?}");
        }
        for (x, names) in [
            (1, json!(["P"])),
            (2, json!(["Q"])),
            (1, json!(["P", "Q"])),
            (2, json!(["P", 7])),
            (2, Value::Null),
        ] {
            let (_, check) = judge(&row(x, names.clone()));
            assert!(!check.validated, "{x} {names}");
        }
    }

    /// `[](x = 1 => [](x = 1))` is false once `x` has been 1 and then 2.
    fn prefix_row(states: &[i32], name: &str) -> Value {
        let states: Vec<Value> = states.iter().map(|x| json!({"values": {"x": x}})).collect();
        let ending = json!({"kind": "bad-prefix", "name": name});
        json!({"verdict": "liveness-violation", "generated": 4, "distinct": 4, "depth": 4,
            "ending": ending, "trace": {"format": "dive-trace", "version": 7,
                "variables": ["x"], "states": states, "ending": ending}})
    }

    #[test]
    fn a_finite_refutation_needs_a_prefix_that_refutes_its_property() {
        let judge =
            |row: &Value, exit| graded("temporal-finite-prefix", "TfpSafetyBounded", row, exit);
        let row = prefix_row(&[0, 1, 2], "P");
        let (diffs, check) = judge(&row, 12);
        assert_eq!((diffs, check.validated), (Vec::new(), true), "{check:?}");
        for exit in [0, 11, 13] {
            assert_eq!(judge(&row, exit).0, ["exit_code"]);
        }
        // Too short to refute `P`, no behavior, or no such property.
        for (states, name) in [
            (&[0][..], "P"),
            (&[0, 1][..], "P"),
            (&[0, 2, 3][..], "P"),
            (&[1, 2, 3][..], "P"),
            (&[][..], "P"),
            (&[0, 1, 2][..], "Q"),
        ] {
            let (_, check) = judge(&prefix_row(states, name), 12);
            assert!(!check.validated, "{states:?} {name}");
        }
        for (pointer, value) in [
            ("/ending/name", json!("Q")),
            ("/ending/name", Value::Null),
            ("/ending", json!({"kind": "stuttering"})),
            ("/ending", json!({"kind": "lasso", "back_to": 2})),
            ("/trace/ending", json!({"kind": "stuttering"})),
            ("/trace/version", json!(1)),
            ("/trace", Value::Null),
        ] {
            let (_, check) = judge(&changed(&row, pointer, value.clone()), 12);
            assert!(!check.validated, "{pointer} {value}");
        }
        for pointer in ["/generated", "/distinct", "/depth"] {
            let (diffs, _) = judge(&changed(&row, pointer, json!(9)), 12);
            assert_eq!(diffs.len(), 1, "{pointer} {diffs:?}");
        }
        let success = changed(&row, "/verdict", json!("success"));
        assert!(judge(&success, 12).0.contains(&"verdict".to_owned()));
    }

    /// `<>(x = 4)` needs an infinite word: some extension of any prefix
    /// satisfies it.
    #[test]
    fn a_prefix_never_refutes_an_eventuality() {
        for states in [&[0][..], &[0, 1, 2, 3][..]] {
            let row = prefix_row(states, "Escapes");
            let (_, check) = graded("symbolic-temporal", "ConstrainedLasso", &row, 12);
            assert!(!check.validated, "{states:?}");
        }
    }

    #[test]
    fn a_success_row_with_a_counterexample_is_no_success() {
        for field in ["trace", "ending"] {
            let row = json!({"verdict": "success", field: {"kind": "stuttering"}});
            assert_eq!(result(&row).map(|r| r.verdict), Some(Verdict::Unclassified));
        }
    }

    #[test]
    fn a_reached_error_has_the_verdict_of_its_code() {
        for (word, code, expected) in [
            ("evaluation-error", 1000, Verdict::OtherError),
            ("evaluation-error", 2179, Verdict::EvaluationError),
            ("evaluation-error", 2132, Verdict::Unclassified),
            ("evaluation-error", 2116, Verdict::Unclassified),
            ("assertion-failure", 2132, Verdict::AssertionFailure),
            ("assertion-failure", 1000, Verdict::Unclassified),
        ] {
            let row = json!({"verdict": word, "tlc_code": code});
            let found = result(&row).map(|r| r.verdict);
            assert_eq!(found, Some(expected), "{word} {code}");
        }
    }

    #[test]
    fn the_last_row_decides() {
        let row = last_row("{\"verdict\": \"success\"}\n{\"verdict\": \"stopped\"}\nnoise\n");
        assert_eq!(row.map(|r| r["verdict"].clone()), Some(json!("stopped")));
    }

    #[test]
    fn strategies_parse_by_their_command_line_names() {
        for name in ["symbolic", "symbolic-path", "compiled", "auto"] {
            assert_eq!(
                SymbolicStrategy::parse(name).map(SymbolicStrategy::name),
                Some(name)
            );
        }
        assert_eq!(SymbolicStrategy::parse("core"), None);
    }

    #[test]
    fn the_path_bound_reaches_the_goldens_last_state() {
        let mut golden = bare(Verdict::Success, Some(0), String::new());
        golden.counts.depth = Some(7);
        assert_eq!(path_bound(&golden), 6);
        golden.verdict = Verdict::EvaluationError;
        assert_eq!(path_bound(&golden), ERROR_BOUND);
        golden.trace = result(&violation("Safe", 3)).and_then(|r| r.trace);
        assert_eq!(path_bound(&golden), 2);
    }

    fn diff(field: &str, actual: Value) -> FieldDiff {
        FieldDiff {
            field: field.to_owned(),
            expected: json!(1),
            actual,
        }
    }

    fn refuted(name: &str, states: usize, exit: i32) -> OracleResult {
        let mut r = result(&violation(name, states))
            .unwrap_or_else(|| bare(Verdict::Unclassified, None, String::new()));
        r.exit_code = Some(exit);
        r
    }

    #[test]
    fn d030_needs_another_violation_reported_canonically() {
        let golden = refuted("Safe", 3, 12);
        let other = [diff("violated_property", json!("Other"))];
        assert!(d030(&golden, &refuted("Other", 3, 12), &other).is_some());
        // A wrong exit code, alone or with another property, is not D-030.
        let exit = [diff("exit_code", json!(1))];
        assert!(d030(&golden, &refuted("Safe", 3, 1), &exit).is_none());
        assert!(d030(&golden, &refuted("Other", 3, 1), &other).is_none());
        let mut class = refuted("Other", 3, 12);
        class.error_class = Some("GENERAL".to_owned());
        assert!(d030(&golden, &class, &other).is_none());
        // The same violation is no divergence, even by a shorter word; a
        // deeper one is not covered, and neither is an unvalidated word or a
        // wrong count.
        assert!(d030(&golden, &refuted("Safe", 3, 12), &exit).is_none());
        let shorter = [diff("trace.length", json!(2))];
        assert!(d030(&golden, &refuted("Safe", 2, 12), &shorter).is_none());
        assert!(d030(&golden, &refuted("Other", 4, 12), &other).is_none());
        for field in ["trace.validated", "trace.invalid", "counts.depth"] {
            let diffs = [diff(field, json!(0))];
            assert!(d030(&golden, &refuted("Other", 3, 12), &diffs).is_none());
        }
    }

    #[test]
    fn d062_needs_exit_zero_and_only_its_fields() {
        let mut golden = bare(Verdict::EvaluationError, Some(75), String::new());
        golden.counts.depth = Some(1);
        let good = bare(Verdict::Success, Some(0), String::new());
        let diffs = [diff("verdict", json!("success"))];
        let model = D062_MODELS[0];
        assert!(d062(model, &golden, &good, &diffs).is_some());
        assert!(d062("other.cfg", &golden, &good, &diffs).is_none());
        let bad = bare(Verdict::Success, Some(3), String::new());
        assert!(d062(model, &golden, &bad, &diffs).is_none());
        let missing = [diff("counts.depth", Value::Null)];
        assert!(d062(model, &golden, &good, &missing).is_some());
        let wrong = [diff("counts.depth", json!(9))];
        assert!(d062(model, &golden, &good, &wrong).is_none());
        let property = [diff("violated_property", json!("x"))];
        assert!(d062(model, &golden, &good, &property).is_none());
    }

    fn path_adapter() -> SymbolicImplementation {
        SymbolicImplementation {
            dive: DiveImplementation {
                options: Vec::new(),
                engine: DiveEngine::Core,
                profile: Profile::Dive,
                bin: "dive".into(),
                module_path: Vec::new(),
                provenance: None,
                tmp_root: "tmp".into(),
                cache_root: "cache".into(),
            },
            strategy: SymbolicStrategy::Path,
        }
    }

    #[test]
    fn projected_products_require_the_registered_initial_error_and_no_trace() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/golden/tlc-2026.10.06.014338");
        let context = CompareContext {
            workers: 1,
            counts_comparable: true,
        };
        for (corpus, name) in [
            ("product-receivers", "AppendMember"),
            ("product-receivers", "BaseValidIntervals"),
            ("set-conversion-demand", "ReceiverAfterProjection"),
        ] {
            let path = format!("specifications/{name}/{name}.cfg");
            let file = root.join(corpus).join(format!("{path}.json"));
            let golden = crate::golden::read_model_golden(&file)?.result;
            assert_eq!(path_bound(&golden), ERROR_BOUND);
            let good = asked(
                SymbolicStrategy::Path,
                Some(&golden),
                &json!({"verdict":"bounded-safe"}),
            )
            .ok_or_else(|| crate::error::Error::Config("missing path row".to_owned()))?;
            let mut adapter = path_adapter();
            let mut diffs = diff_results(&golden, &good, context);
            adapter.mask(&good, &mut diffs);
            assert_ne!(diffs, []);
            assert!(
                adapter.excuse(&path, &golden, &good, &diffs).is_some(),
                "{diffs:?}"
            );
            assert!(
                adapter
                    .excuse("sibling.cfg", &golden, &good, &diffs)
                    .is_none()
            );
            let mut failed = golden.clone();
            failed.exit_code = Some(76);
            assert!(adapter.excuse(&path, &failed, &good, &diffs).is_none());
            failed = golden.clone();
            failed.counts.depth = Some(2);
            assert!(adapter.excuse(&path, &failed, &good, &diffs).is_none());
            let mut bad = good.clone();
            bad.counts.states_generated = Some(3);
            assert!(adapter.excuse(&path, &golden, &bad, &diffs).is_none());
            bad = good.clone();
            bad.violated_property = Some("Bad".to_owned());
            assert!(adapter.excuse(&path, &golden, &bad, &diffs).is_none());
            bad = good.clone();
            bad.trace = refuted("Bad", 1, 12).trace;
            assert!(adapter.excuse(&path, &golden, &bad, &diffs).is_none());
            for strategy in [
                SymbolicStrategy::Symbolic,
                SymbolicStrategy::Compiled,
                SymbolicStrategy::Auto,
            ] {
                assert!(projected_path(strategy, &path, &golden, &good, &diffs).is_none());
            }
            for profile in [Profile::Tlc, Profile::TlcWithOverrides(Vec::new())] {
                adapter.dive.profile = profile;
                assert!(adapter.excuse(&path, &golden, &good, &diffs).is_none());
            }
        }
        Ok(())
    }

    #[test]
    fn literal_path_requires_the_registered_error_and_a_clean_bounded_answer() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/golden/tlc-2026.10.06.014338/literal-set-history-primary");
        let context = CompareContext {
            workers: 1,
            counts_comparable: true,
        };
        for model in D062_LITERALS {
            let file = root.join(format!("{model}.json"));
            let golden = crate::golden::read_model_golden(&file)?.result;
            assert_eq!(path_bound(&golden), 1);
            let strategy = SymbolicStrategy::Path;
            let good = asked(strategy, Some(&golden), &json!({"verdict":"bounded-safe"}));
            let Some(good) = good else {
                return Err(crate::error::Error::Config("missing path row".to_owned()));
            };
            let mut implementation = path_adapter();
            let mut diffs = diff_results(&golden, &good, context);
            implementation.mask(&good, &mut diffs);
            assert!(diffs.iter().any(|d| d.field == "trace.length"));
            assert!(
                implementation
                    .excuse(model, &golden, &good, &diffs)
                    .is_some(),
                "{diffs:?}"
            );
            assert!(
                implementation
                    .excuse("other.cfg", &golden, &good, &diffs)
                    .is_none()
            );
            for profile in [Profile::Tlc, Profile::TlcWithOverrides(Vec::new())] {
                implementation.dive.profile = profile;
                assert!(
                    implementation
                        .excuse(model, &golden, &good, &diffs)
                        .is_none()
                );
            }
            implementation.dive.profile = Profile::Dive;
            implementation.strategy = SymbolicStrategy::Symbolic;
            assert!(
                implementation
                    .excuse(model, &golden, &good, &diffs)
                    .is_none()
            );
            implementation.strategy = strategy;
            let rejected = |result: &OracleResult| {
                implementation
                    .excuse(model, &golden, result, &diffs)
                    .is_none()
            };
            for row in [
                json!({"verdict":"bounded-safe","trace":{"states":[]}}),
                json!({"verdict":"bounded-safe","violated_property":"Inv"}),
                json!({"verdict":"bounded-safe","error_class":"TLC_DEADLOCK_REACHED"}),
                json!({"verdict":"bounded-safe","depth":2}),
                json!({"verdict":"bounded-safe","generated":2}),
                json!({"verdict":"bounded-safe","generated":-1}),
                json!({"verdict":"executions-too-short"}),
                json!({"verdict":"success"}),
            ] {
                assert!(
                    asked(strategy, Some(&golden), &row).is_some_and(|r| rejected(&r)),
                    "{row}"
                );
            }
            let mut bad = good.clone();
            bad.trace.clone_from(&golden.trace);
            assert!(rejected(&bad));
            bad = good.clone();
            bad.exit_code = Some(76);
            assert!(rejected(&bad));
            let mut wrong = golden.clone();
            wrong.counts.states_generated = Some(1);
            assert!(
                implementation
                    .excuse(model, &wrong, &good, &diffs)
                    .is_none()
            );
            diffs.push(diff("violated_property", json!("Inv")));
            assert!(
                implementation
                    .excuse(model, &golden, &good, &diffs)
                    .is_none()
            );
        }
        Ok(())
    }

    #[test]
    fn divergences_are_excused_only_in_the_default_profile() {
        let mut implementation = path_adapter();
        let golden = bare(Verdict::EvaluationError, Some(75), String::new());
        let good = bare(Verdict::Success, Some(0), String::new());
        let diffs = [diff("verdict", json!("success"))];
        let unsafe_golden = refuted("Safe", 3, 12);
        let another = refuted("Other", 3, 12);
        let renamed = [diff("violated_property", json!("Other"))];
        implementation.dive.profile = Profile::Dive;
        assert!(
            implementation
                .excuse("M.cfg", &unsafe_golden, &another, &renamed)
                .is_some()
        );
        for profile in [Profile::Tlc, Profile::TlcWithOverrides(Vec::new())] {
            implementation.dive.profile = profile;
            assert!(
                implementation
                    .excuse("M.cfg", &unsafe_golden, &another, &renamed)
                    .is_none()
            );
        }
        let holds = bare(Verdict::Success, Some(0), String::new());
        let mut hidden = refuted("Small", 4, 12);
        hidden.error_class = Some("TLC_INVARIANT_VIOLATED_BEHAVIOR".to_owned());
        let seen = [diff("verdict", json!("safety-violation"))];
        let cases = D067_MODELS
            .map(|model| (model, &holds, &hidden, &seen))
            .into_iter()
            .chain([(D070_MODEL, &golden, &good, &diffs)]);
        for (model, golden, result, diffs) in cases {
            implementation.dive.profile = Profile::Dive;
            let excused = |i: &SymbolicImplementation, m: &str, d: &[FieldDiff]| {
                i.excuse(m, golden, result, d).is_some()
            };
            assert!(excused(&implementation, model, diffs), "{model}");
            // Another model, or a trace the validator did not accept.
            assert!(!excused(&implementation, "M.cfg", diffs));
            for field in ["trace.validated", "trace.invalid"] {
                let mut unproved = diffs.to_vec();
                unproved.push(diff(field, json!(false)));
                assert!(!excused(&implementation, model, &unproved));
            }
            for profile in [Profile::Tlc, Profile::TlcWithOverrides(Vec::new())] {
                implementation.dive.profile = profile;
                assert!(!excused(&implementation, model, diffs));
            }
        }
        for model in D062_MODELS {
            implementation.dive.profile = Profile::Dive;
            assert!(
                implementation
                    .excuse(model, &golden, &good, &diffs)
                    .is_some()
            );
            for profile in [Profile::Tlc, Profile::TlcWithOverrides(Vec::new())] {
                implementation.dive.profile = profile;
                assert!(
                    implementation
                        .excuse(model, &golden, &good, &diffs)
                        .is_none()
                );
            }
        }
    }

    #[test]
    fn only_unreported_counts_are_masked() {
        let violation = refuted("Safe", 3, 12);
        let mut diffs = vec![
            diff("counts.depth", Value::Null),
            diff("counts.distinct_states", json!(9)),
            diff("exit_code", json!(1)),
        ];
        mask(SymbolicStrategy::Symbolic, &violation, &mut diffs);
        let kept: Vec<&str> = diffs.iter().map(|d| d.field.as_str()).collect();
        assert_eq!(kept, ["counts.distinct_states", "exit_code"]);
        // A success that lost a count is a difference, except on paths.
        let success = bare(Verdict::Success, Some(0), String::new());
        let lost = vec![diff("counts.depth", Value::Null)];
        let mut diffs = lost.clone();
        mask(SymbolicStrategy::Symbolic, &success, &mut diffs);
        assert_eq!(diffs.len(), 1);
        mask(SymbolicStrategy::Path, &success, &mut diffs);
        assert_eq!(diffs, []);
    }
}
