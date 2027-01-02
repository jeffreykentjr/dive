//! Independent replay of the finite counterexample a Core run reports.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use dive_eval::{HostControl, Interrupted, RunConfig};
use dive_runtime::budget::{EvaluationControl, Phase as BudgetPhase};
use dive_runtime::{CheckOptions, CheckResult, Verdict};
use dive_trace::stream::{StateSource, Streamed};
use dive_trace::{Check, Ending, ErrorPlace, Session, TraceDoc, Validation, ValidationRunError};
use dive_value::stop::{Ask, stoppable};
use serde_json::Value;

use super::{CheckReport, Phase, trace_doc};

/// How many times a replay may poll its control, besides once for each
/// state. The evaluator polls every 1,024 loop steps, so the bound is an
/// amount of work, the same on every machine. The largest replay in the
/// corpora that decides its counterexample polls 19,031 times.
const WORK_LIMIT: u64 = 1 << 15;

/// What replaying the reported counterexample established.
#[derive(Clone, Debug)]
pub(super) enum Replay {
    Valid,
    /// The validator refutes the counterexample.
    Contradicted {
        reason: String,
        /// The refuted document, which names the ending Core claimed.
        trace: Value,
    },
    /// The validator cannot decide it, and why.
    Undecided(String),
    /// The validator or the evaluator reports a bug in itself.
    Broken {
        reason: String,
        trace: Value,
    },
}

impl Replay {
    /// The `counterexample.validation` value of a JSON report.
    pub(super) const fn name(&self) -> &'static str {
        match self {
            Self::Valid => "valid",
            Self::Contradicted { .. } => "invalid",
            Self::Undecided(_) | Self::Broken { .. } => "undecided",
        }
    }

    /// Why the counterexample is not valid.
    pub(super) fn reason(&self) -> Option<&str> {
        match self {
            Self::Valid => None,
            Self::Contradicted { reason, .. }
            | Self::Undecided(reason)
            | Self::Broken { reason, .. } => Some(reason),
        }
    }
}

/// Confirms an evaluation error as the search reports it, or, where the order
/// of the search cannot be replayed, by the claim that needs no order: the
/// path is valid and the error's place raises it in the last state (D-061).
/// A refuted error becomes an internal error; one that stays open is left to
/// the caller.
///
/// `ordered` is false where `dive validate-trace` cannot replay the order: the
/// configuration names a `VIEW` or `SYMMETRY`, though this search may not have
/// applied it.
pub(super) fn confirm_error(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    ordered: bool,
) {
    if report.core.is_none() || report.replay.is_some() {
        return;
    }
    let Some((place, length, _)) = error_place(report, ir) else {
        return;
    };
    // The ending of a constraint's error names no place and needs no order.
    let first = match place {
        ErrorPlace::Next => ordered && report.next_error_endpoint.is_some(),
        ErrorPlace::Constraint => true,
        _ => false,
    };
    if first {
        let limit = WORK_LIMIT.saturating_add(u64::try_from(length).unwrap_or(u64::MAX));
        match attempt(report, ir, config, options, limit, Scope::Claim) {
            Replay::Undecided(_) => {}
            decided => return apply(report, decided),
        }
    }
    confirm_place(report, ir, config, options);
}

/// Confirms an evaluation error by the claim that needs no order. It has no
/// limit but the run's own budget. Whether the validator decides it.
pub(super) fn confirm_place(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) -> bool {
    let Some((_, _, endpoint)) = error_place(report, ir) else {
        return false;
    };
    report.error_endpoint = Some(endpoint);
    match attempt(report, ir, config, options, u64::MAX, Scope::Claim) {
        Replay::Undecided(_) => {
            report.error_endpoint = None;
            false
        }
        decided => {
            apply(report, decided);
            true
        }
    }
}

/// The place of the reported evaluation error, the length of its
/// counterexample, and the claim. An invariant's error has its own ending.
fn error_place(
    report: &CheckReport,
    ir: &dive_ir::Ir,
) -> Option<(ErrorPlace, usize, dive_trace::ErrorEndpoint)> {
    let Phase::Checked(result) = &report.phase else {
        return None;
    };
    place_of(result, ir)
}

fn place_of(
    result: &CheckResult,
    ir: &dive_ir::Ir,
) -> Option<(ErrorPlace, usize, dive_trace::ErrorEndpoint)> {
    use dive_runtime::ErrorSite;
    let Verdict::EvaluationError { site, cause, .. } = &result.verdict else {
        return None;
    };
    let place = match site {
        ErrorSite::Next => ErrorPlace::Next,
        ErrorSite::Constraint => ErrorPlace::Constraint,
        ErrorSite::ActionConstraint => ErrorPlace::ActionConstraint,
        ErrorSite::ImpliedAction => ErrorPlace::ActionProperty,
        ErrorSite::View => ErrorPlace::View,
        ErrorSite::TemporalState => ErrorPlace::TemporalState,
        ErrorSite::TemporalStep => ErrorPlace::TemporalStep,
        _ => return None,
    };
    let length = result.counterexample.as_ref()?.states.len();
    let endpoint = dive_trace::ErrorEndpoint::from_error(ir, cause, place)?;
    Some((place, length, endpoint))
}

/// The place of the evaluation error that `result` reports, when the validator
/// confirms its counterexample by the claim of [`confirm_place`]. A search that
/// goes on after the error asks for this first, so that a limit it reaches
/// leaves the error.
pub(crate) fn confirmed_place(
    result: &CheckResult,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) -> Option<dive_trace::ErrorEndpoint> {
    let (_, _, endpoint) = place_of(result, ir)?;
    let path = result.counterexample.as_ref()?;
    let endpoints = super::Endpoints {
        error: Some(&endpoint),
        ..super::Endpoints::default()
    };
    let trace = trace_doc(result, &path.states, options.eval.ctx, endpoints).ok()?;
    let run = Some(super::candidate_error::run_config(options));
    let control = EvaluationControl::new(&options.budget, BudgetPhase::Validation).ok()?;
    let read = validate(&trace, ir, config, options, run, control).ok()?;
    matches!(read, Read::Report(Validation::Valid)).then_some(endpoint)
}

/// Replays the counterexample of a Core verdict that no earlier rule has
/// replayed. A refuted one becomes an internal error that keeps its trace, as
/// does one whose replay meets a bug in the validator or the evaluator;
/// an undecided one leaves the verdict as it is and adds a note, except that
/// an evaluation error is not reported when the run's budget ended the replay.
pub(super) fn settle(
    report: &mut CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
) {
    if report.core.is_none() || report.replay.is_some() {
        return;
    }
    let Phase::Checked(result) = &report.phase else {
        return;
    };
    let Some(path) = result
        .counterexample
        .as_ref()
        .filter(|_| result.verdict.is_verdict())
    else {
        return;
    };
    let limit = WORK_LIMIT.saturating_add(u64::try_from(path.states.len()).unwrap_or(u64::MAX));
    let replay = replay(report, ir, config, options, limit);
    if matches!(replay, Replay::Undecided(_))
        && matches!(result.verdict, Verdict::EvaluationError { .. })
        && let Some(stop) = super::stopped_in_validation(options)
        && let Phase::Checked(result) = &mut report.phase
    {
        result.verdict = stop;
        result.counterexample = None;
        result.tlc_prints_stats = false;
        return;
    }
    apply(report, replay);
}

fn apply(report: &mut CheckReport, replay: Replay) {
    let claim = report.verdict();
    let Phase::Checked(result) = &mut report.phase else {
        return;
    };
    match &replay {
        Replay::Valid => {}
        Replay::Contradicted { reason, .. } | Replay::Broken { reason, .. } => {
            let found = if matches!(replay, Replay::Broken { .. }) {
                "independent validation of its counterexample failed"
            } else {
                "independent validation refutes its counterexample"
            };
            let property = result
                .verdict
                .property()
                .map(|name| format!(" of {name}"))
                .unwrap_or_default();
            result.verdict = Verdict::InternalError {
                message: format!("the search reported {claim}{property}, but {found}: {reason}"),
            };
            result.tlc_prints_stats = false;
        }
        Replay::Undecided(reason) => result.notes.push(note(reason)),
    }
    report.replay = Some(replay);
}

fn note(reason: &str) -> String {
    format!("The counterexample was not independently validated: {reason}")
}

fn replay(
    report: &CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    limit: u64,
) -> Replay {
    let checked = attempt(report, ir, config, options, limit, Scope::Claim);
    let Replay::Undecided(reason) = &checked else {
        return checked;
    };
    if !steps_stand_alone(report) {
        return checked;
    }
    // The validator stops at the first check it cannot decide, which may come
    // before a step that is not one of the specification's.
    let steps = match attempt(report, ir, config, options, limit, Scope::Steps) {
        refuted @ (Replay::Contradicted { .. } | Replay::Broken { .. }) => return refuted,
        Replay::Valid => crate::trace::STEPS_CONFIRMED,
        Replay::Undecided(_) => crate::trace::STEPS_OPEN,
    };
    Replay::Undecided(format!("{reason}{steps}"))
}

/// What one replay reads of the counterexample.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    /// The behavior and the violation it ends in.
    Claim,
    /// The behavior alone: `Init`, and `Next` at every step.
    Steps,
}

/// Whether the counterexample's states are a behavior whatever its ending
/// claims: the search generated each of them from the one before.
fn steps_stand_alone(report: &CheckReport) -> bool {
    matches!(
        &report.phase,
        Phase::Checked(result) if matches!(
            result.verdict,
            Verdict::InvariantViolated { .. }
                | Verdict::PropertyViolatedInitially { .. }
                | Verdict::ActionPropertyViolated { .. }
                | Verdict::Deadlock
        )
    )
}

fn attempt(
    report: &CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    limit: u64,
    scope: Scope,
) -> Replay {
    let control = match EvaluationControl::new(&options.budget, BudgetPhase::Validation) {
        Ok(budget) => Arc::new(Bounded {
            budget,
            polls: AtomicU64::new(0),
            raised: AtomicBool::new(false),
            limit,
        }),
        Err(error) => return Replay::Undecided(error.to_string()),
    };
    let checked = read(report, ir, config, options, &control, scope);
    // The validator returns an error for each stop it meets. If one was taken
    // for "no value" on the way, the report says nothing.
    let checked = match checked {
        Ok(_) if control.raised.load(Ordering::Relaxed) => Err("the replay was stopped".into()),
        checked => checked,
    };
    let stopped = || {
        if control.budget.check().is_err() {
            Some("the run's budget ran out during the replay")
        } else if control.polls.load(Ordering::Relaxed) > limit {
            Some("the replay reached its work limit")
        } else {
            None
        }
    };
    // The document that names the ending Core claimed.
    let claimed = || {
        document(report, options)
            .and_then(Result::ok)
            .unwrap_or_default()
    };
    match checked {
        Ok(Read::Fault(reason)) => Replay::Broken {
            reason,
            trace: claimed(),
        },
        Ok(Read::Report(Validation::Valid)) => Replay::Valid,
        // The document could not carry a value, which says nothing about
        // the behavior, or the control stopped its reading.
        Ok(Read::Report(Validation::Invalid(failure))) if failure.check == Check::Shape => {
            Replay::Undecided(stopped().map_or_else(
                || format!("the trace does not read back: {}", failure.detail),
                str::to_owned,
            ))
        }
        // The trace and its error stand. TLC evaluates the step again to
        // print the error, and may then stop with another one.
        Ok(Read::Report(Validation::Invalid(failure))) if failure.check == Check::Diagnostic => {
            Replay::Undecided(format!(
                "evaluating the error again does not end in the same error: {}",
                failure.detail
            ))
        }
        Ok(Read::Report(Validation::Invalid(failure))) => Replay::Contradicted {
            reason: format!(
                "state {} (numbered from 1), check `{}`: {}",
                failure.state + 1,
                failure.check.name(),
                failure.detail
            ),
            trace: claimed(),
        },
        Ok(Read::Report(Validation::Unsupported(reason))) => Replay::Undecided(reason),
        Ok(Read::Report(other)) => {
            Replay::Undecided(format!("the validator returned {}", other.kind()))
        }
        Err(reason) => Replay::Undecided(stopped().map_or(reason, str::to_owned)),
    }
}

/// Validates the report's counterexample with the run's own settings. A word
/// whose ending needs no source descriptor is read one state at a time, so
/// it is never held as JSON and the control can stop its reading.
fn read(
    report: &CheckReport,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    control: &Arc<Bounded>,
    scope: Scope,
) -> Result<Read, String> {
    let run = Some(super::candidate_error::run_config(options));
    let Phase::Checked(result) = &report.phase else {
        return Err("the run has no result".into());
    };
    let Some(path) = &result.counterexample else {
        return Err("the counterexample is missing".into());
    };
    let mut header = super::trace_header(
        result,
        path.states.len(),
        options.eval.ctx,
        report.endpoints(),
    )?;
    if !matches!(
        header.ending,
        Some(
            Ending::Invariant(_)
                | Ending::Property(_)
                | Ending::Deadlock
                | Ending::Error { .. }
                | Ending::Assertion
                | Ending::InvariantError { .. }
        )
    ) {
        let trace = document(report, options).ok_or("the counterexample is missing")??;
        return validate(&trace, ir, config, options, run, control.clone());
    }
    if scope == Scope::Steps {
        header.ending = Some(Ending::Behavior);
    }
    let states = States {
        result,
        path: &path.states,
        ctx: options.eval.ctx,
        control,
    };
    let session = session(ir, config, options, run);
    crate::trace::on_big_stack(|| session.read_safety_source(&header, &states, control.clone()))
        .map_err(|error| error.to_string())
        .and_then(Read::of)
}

/// The states of a counterexample, encoded as they are read.
struct States<'a> {
    result: &'a CheckResult,
    path: &'a [dive_runtime::TraceState],
    ctx: dive_value::Ctx,
    control: &'a Arc<Bounded>,
}

impl StateSource for States<'_> {
    fn len(&self) -> usize {
        self.path.len()
    }

    fn states(&self, each: &mut dyn FnMut(Streamed) -> Result<(), String>) -> Result<(), String> {
        for (index, state) in self.path.iter().enumerate() {
            if index.is_multiple_of(1024) && self.control.check().is_err() {
                return Err("the replay was stopped".into());
            }
            if state.partial.is_some() {
                return Err("a state leaves a variable unassigned".into());
            }
            // A value can have many more parts than it takes memory.
            let ask: Arc<dyn Ask> = self.control.clone();
            let state = stoppable(&ask, || {
                super::trace_state(self.result, index, state, self.ctx)
            });
            each(state.ok_or("the replay was stopped")??)?;
        }
        Ok(())
    }
}

/// The run's own budget, and a bound on the replay's work.
#[derive(Debug)]
struct Bounded {
    budget: Arc<EvaluationControl>,
    polls: AtomicU64,
    /// Whether it has stopped the replay.
    raised: AtomicBool,
    limit: u64,
}

impl Bounded {
    fn note(&self, answer: Result<(), Interrupted>) -> Result<(), Interrupted> {
        if answer.is_err() {
            self.raised.store(true, Ordering::Relaxed);
        }
        answer
    }
}

impl Ask for Bounded {
    fn stop(&self) -> bool {
        self.stopping().is_err()
    }
}

impl HostControl for Bounded {
    fn check(&self) -> Result<(), Interrupted> {
        self.note(self.budget.check())?;
        self.note(if self.polls.fetch_add(1, Ordering::Relaxed) < self.limit {
            Ok(())
        } else {
            Err(Interrupted::new(0))
        })
    }

    fn stopping(&self) -> Result<(), Interrupted> {
        self.note(self.budget.check())
    }
}

/// The reported finite counterexample as the validator's document: `None`
/// without one.
pub(super) fn document(
    report: &CheckReport,
    options: &CheckOptions,
) -> Option<Result<Value, String>> {
    let Phase::Checked(result) = &report.phase else {
        return None;
    };
    let path = result.counterexample.as_ref()?;
    Some(trace_doc(
        result,
        &path.states,
        options.eval.ctx,
        report.endpoints(),
    ))
}

/// The independent validator's reading of `trace` on a freshly bound model.
pub(super) fn validate(
    trace: &Value,
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    run: Option<RunConfig>,
    control: Arc<dyn HostControl>,
) -> Result<Read, String> {
    let doc = TraceDoc::from_json(trace)?;
    let session = session(ir, config, options, run);
    crate::trace::on_big_stack(|| session.read_controlled(&doc, control))
        .map_err(|error| error.to_string())
        .and_then(|checked| Read::of(checked.map(|(report, _)| report)))
}

/// What the validator says about a document.
pub(super) enum Read {
    Report(Validation),
    /// The validator or the evaluator reports a bug in itself.
    Fault(String),
}

impl Read {
    /// # Errors
    /// Why the validation did not finish.
    fn of(checked: Result<dive_trace::Report, ValidationRunError>) -> Result<Self, String> {
        #[cfg(test)]
        let checked = tests::broken(checked);
        match checked {
            Ok(report) => Ok(match report.bug() {
                Some(bug) => Self::Fault(bug.to_owned()),
                None => Self::Report(report.validation),
            }),
            Err(error) if error.is_fault() => Ok(Self::Fault(error.to_string())),
            Err(error) => Err(error.to_string()),
        }
    }
}

fn session(
    ir: &Arc<dive_ir::Ir>,
    config: &dive_config::ModelConfig,
    options: &CheckOptions,
    run: Option<RunConfig>,
) -> Session {
    let recipe = dive_model::Recipe::new(
        ir.clone(),
        config.clone(),
        options.eval,
        options.no_deadlock,
    )
    .with_symmetry_liveness(options.symmetry_liveness);
    Session::new(recipe, run).with_java_time(options.java_time)
}

#[cfg(test)]
#[allow(clippy::expect_used, clippy::panic, reason = "test assertions")]
mod tests {
    use super::*;
    use crate::check::{CheckRequest, FileMode, InitialStates, check_file_in};

    thread_local! {
        /// The bug that the next replays of this thread meet.
        static BUG: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    }

    /// `checked`, or what the validator returns when its `ENABLED` search
    /// meets the forced bug.
    pub(super) fn broken(
        checked: Result<dive_trace::Report, ValidationRunError>,
    ) -> Result<dive_trace::Report, ValidationRunError> {
        match BUG.get() {
            Some(bug) => checked.map(|report| dive_trace::Report {
                validation: Validation::Unsupported(bug.to_owned()),
                fault: Some(dive_trace::Fault::Bug(bug.to_owned())),
                ..report
            }),
            None => checked,
        }
    }

    const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    fn module(next: &str) -> String {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == {next}\nInv == x < 2\n====\n"
        )
    }

    /// Core's report on `reported`, replayed against `actual` as if the
    /// search had read that specification wrongly.
    fn settled(
        reported: &str,
        actual: &str,
        compat_tlc: bool,
        options: impl FnOnce(&mut CheckOptions),
    ) -> CheckReport {
        settled_as(reported, &module(actual), compat_tlc, options)
    }

    /// [`settled`] against a whole module.
    fn settled_as(
        reported: &str,
        actual: &str,
        compat_tlc: bool,
        options: impl FnOnce(&mut CheckOptions),
    ) -> CheckReport {
        settled_on(&module(reported), &lowered(actual), compat_tlc, options)
    }

    fn lowered(module: &str) -> Arc<dive_ir::Ir> {
        let analysis = dive_sema::analyze_source("M.tla", module, &dive_sema::Options::default());
        Arc::new(dive_ir::lower(&analysis).expect("IR"))
    }

    /// Core's report on the module `reported`, replayed against `actual`.
    fn settled_on(
        reported: &str,
        actual: &Arc<dive_ir::Ir>,
        compat_tlc: bool,
        options: impl FnOnce(&mut CheckOptions),
    ) -> CheckReport {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let directory = std::env::temp_dir().join(format!(
            "dive-replay-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&directory).expect("directory");
        let file = directory.join("M.tla");
        std::fs::write(&file, reported).expect("module");
        std::fs::write(file.with_extension("cfg"), CFG).expect("configuration");
        let request = CheckRequest {
            file,
            compat_tlc,
            seed: Some(0),
            workers: Some(1),
            ..CheckRequest::default()
        };
        let mut report =
            check_file_in(&request, None, FileMode::Ordinary, None, InitialStates::All)
                .expect("report");
        let _ = std::fs::remove_dir_all(&directory);
        assert_eq!(report.to_json()["counterexample"]["validation"], "valid");
        let config = dive_config::parse(CFG).into_config().expect("config");
        report.replay = None;
        let mut settings = report.opts.clone();
        options(&mut settings);
        settle(&mut report, actual, &config, &settings);
        report
    }

    #[test]
    fn a_refuted_counterexample_is_an_internal_error_that_keeps_its_trace() {
        for compat_tlc in [false, true] {
            let report = settled("x' = x + 1", "x' = x + 3", compat_tlc, |_| {});
            assert_eq!(report.exit_code(), 4);
            let json = report.to_json();
            assert_eq!(json["verdict"], "internal-error", "{json}");
            assert!(json["tlc"].is_null(), "{json}");
            let message = json["message"].as_str().expect("message");
            assert!(
                message.contains("invariant-violation of Inv")
                    && message.contains("state 2 (numbered from 1), check `next`"),
                "{message}"
            );
            let counterexample = &json["counterexample"];
            assert_eq!(counterexample["validation"], "invalid", "{json}");
            assert!(counterexample["validation_reason"].is_string(), "{json}");
            assert_eq!(counterexample["length"], 3, "{json}");
            assert_eq!(
                counterexample["trace"]["ending"],
                serde_json::json!({"kind": "invariant", "name": "Inv"}),
                "{json}"
            );
            let text = report.render_human();
            assert!(text.contains("x = 2"), "{text}");
            assert!(text.contains("independent validation refutes"), "{text}");
        }
    }

    /// The invariant stops the replay in the first state, before the steps.
    /// A false step is refuted all the same. A false claim about true steps
    /// stays unvalidated, and is refuted when the validator can decide it.
    #[test]
    fn what_an_undecided_check_hides_is_refuted_or_named() {
        const LAZY: &str = "~IsFiniteSet({e \\in Nat : e > x})";
        let module = |next: &str, invariant: &str| {
            format!(
                "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == {next}\nInv == {invariant}\n====\n"
            )
        };
        let (step, false_step) = ("x' = x + 1", "x' = x + 3");
        let (claim, false_claim) = (format!("{LAZY} => x = 0"), format!("{LAZY} => x < 9"));
        for compat_tlc in [false, true] {
            for invariant in [&claim, &false_claim] {
                let report = settled_as(step, &module(step, invariant), compat_tlc, |_| {});
                let json = report.to_json();
                assert_eq!(json["verdict"], "invariant-violation", "{json}");
                assert_eq!(report.exit_code_for(crate::ExitConvention::Tlc), 12);
                let counterexample = &json["counterexample"];
                assert_eq!(counterexample["validation"], "undecided", "{json}");
                let reason = counterexample["validation_reason"].as_str().expect("why");
                assert!(reason.ends_with(crate::trace::STEPS_CONFIRMED), "{reason}");
                let text = report.render_human();
                assert!(text.contains(&note(reason)), "{text}");
            }
            for (next, invariant, state, check) in [
                (false_step, claim.as_str(), 2, "next"),
                (false_step, false_claim.as_str(), 2, "next"),
                (step, "x < 9", 3, "ending"),
            ] {
                let report = settled_as(step, &module(next, invariant), compat_tlc, |_| {});
                let json = report.to_json();
                assert_eq!(report.exit_code(), 4, "{json}");
                let counterexample = &json["counterexample"];
                assert_eq!(counterexample["validation"], "invalid", "{json}");
                assert_eq!(
                    counterexample["trace"]["ending"]["kind"], "invariant",
                    "{json}"
                );
                let message = json["message"].as_str().expect("message");
                let place = format!("state {state} (numbered from 1), check `{check}`");
                assert!(message.contains(&place), "{message}");
            }
        }
    }

    /// A specification may print dive's own words for a bug.
    #[test]
    fn only_a_reported_fault_is_a_bug() {
        for text in [
            "internal error: a slot",
            "internal evaluator error (a bug): a slot",
        ] {
            let report = |fault| {
                Ok(dive_trace::Report {
                    validation: Validation::Unsupported(text.to_owned()),
                    notes: vec![text.to_owned()],
                    length: 1,
                    fault,
                })
            };
            let read = Read::of(report(None)).expect("a report");
            assert!(
                matches!(read, Read::Report(Validation::Unsupported(reason)) if reason == text)
            );
            let read =
                Read::of(report(Some(dive_trace::Fault::Bug(text.to_owned())))).expect("a report");
            assert!(matches!(read, Read::Fault(bug) if bug == text));
        }
        let error = dive_eval::EvalError::bug("a slot");
        let progress = dive_trace::ValidationProgress {
            checks_passed: 0,
            state: None,
            check: None,
        };
        let stopped = ValidationRunError::EvaluationFailure { error, progress };
        assert!(matches!(Read::of(Err(stopped)), Ok(Read::Fault(_))));
    }

    #[test]
    fn a_bug_met_by_the_replay_is_an_internal_error_that_keeps_the_trace() {
        const FAULT: &str = "DIVE-T0020: ENABLED: unsupported internal error: a slot";
        for compat_tlc in [false, true] {
            let report = settled("x' = x + 1", "x' = x + 1", compat_tlc, |_| {
                BUG.set(Some(FAULT));
            });
            BUG.set(None);
            let json = report.to_json();
            assert_eq!(report.exit_code(), 4, "{json}");
            assert_eq!(json["verdict"], "internal-error", "{json}");
            let counterexample = &json["counterexample"];
            assert_eq!(counterexample["validation"], "undecided", "{json}");
            assert_eq!(counterexample["length"], 3, "{json}");
            assert_eq!(
                counterexample["trace"]["ending"],
                serde_json::json!({"kind": "invariant", "name": "Inv"}),
                "{json}"
            );
            let message = json["message"].as_str().expect("message");
            assert!(
                message.contains("independent validation of its counterexample failed")
                    && message.ends_with(FAULT),
                "{message}"
            );
            let text = report.render_human();
            assert!(text.contains("x = 2") && text.contains(FAULT), "{text}");
        }
    }

    /// The replay of a deadlock runs `Next` again with the recorded draws.
    #[test]
    fn a_bug_met_with_the_recorded_draws_is_an_internal_error() {
        let source = "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == 424242 > 0 /\\ LET r == RandomElement({1, 2}) IN r = 0 /\\ x' = x + 1\nInv == x < 2\n====\n";
        let ir = lowered(source);
        let planted = crate::core_temporal::resource_tests::with_bug(&ir);
        let report = settled_on(source, &ir, true, |_| {});
        let json = report.to_json();
        assert_eq!(json["verdict"], "deadlock", "{json}");
        assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
        let draws = &json["counterexample"]["trace"]["ending_draws"];
        assert_eq!(draws[0].as_array().map(Vec::len), Some(1), "{json}");
        let report = settled_on(source, &planted, true, |_| {});
        let json = report.to_json();
        assert_eq!(report.exit_code(), 4, "{json}");
        assert_eq!(json["verdict"], "internal-error", "{json}");
        let message = json["message"].as_str().expect("message");
        assert!(message.contains("@ outside EXCEPT"), "{message}");
    }

    #[test]
    fn a_replay_that_cannot_finish_leaves_the_violation_and_says_so() {
        let cancel = |options: &mut CheckOptions| {
            let flag = Arc::new(std::sync::atomic::AtomicBool::new(true));
            let budget = dive_runtime::budget::Budget::new(None, None).with_cancel(Some(flag));
            let watchdog = budget.start().expect("budget").expect("watchdog");
            options.budget = watchdog.budget().clone();
        };
        let report = settled("x' = x + 1", "x' = x + 1", false, cancel);
        let json = report.to_json();
        assert_eq!(json["verdict"], "invariant-violation", "{json}");
        assert_eq!(report.exit_code_for(crate::ExitConvention::Tlc), 12);
        assert_eq!(json["counterexample"]["validation"], "undecided", "{json}");
        assert_eq!(
            json["counterexample"]["validation_reason"],
            format!(
                "the run's budget ran out during the replay{}",
                crate::trace::STEPS_OPEN
            ),
            "{json}"
        );
        assert!(
            report
                .render_human()
                .contains("The counterexample was not independently validated: the run's budget"),
            "{}",
            report.render_human()
        );
    }

    #[test]
    fn the_work_limit_stops_a_replay() {
        let control = Bounded {
            budget: EvaluationControl::new(
                &dive_runtime::budget::Budget::new(None, None),
                BudgetPhase::Validation,
            )
            .expect("control"),
            polls: AtomicU64::new(0),
            raised: AtomicBool::new(false),
            limit: 2,
        };
        assert!(control.check().is_ok());
        assert!(control.check().is_ok());
        assert!(!control.raised.load(Ordering::Relaxed));
        assert!(control.check().is_err());
        assert!(control.raised.load(Ordering::Relaxed));
        assert!(control.polls.load(Ordering::Relaxed) > control.limit);
    }

    /// Wherever a stop comes, the replay of a right counterexample is valid or
    /// undecided: no place takes the stop for a value.
    #[test]
    fn a_replay_stopped_anywhere_refutes_nothing() {
        let next = r"x' = x + 1 /\ (\A i \in 1..20000 : i > 0) /\ (\E p \in ((1..x) \X (1..3)) \cup ({x} \X {7}) : p # <<>>)
            /\ <<x, 1>> \in [1..2 -> 0..9] /\ Cardinality({<<x>>, <<x, x>>}) = 2
            /\ (CHOOSE f \in [1..2 -> 0..x] : TRUE) # <<>>";
        let source = module(next).replace("Naturals", "Integers, Sequences, FiniteSets");
        let config = dive_config::parse(CFG).into_config().expect("config");
        for compat_tlc in [false, true] {
            let ir = lowered(&source);
            let report = settled_on(&source, &ir, compat_tlc, |_| {});
            let mut stopped = 0;
            for limit in 0.. {
                match attempt(&report, &ir, &config, &report.opts, limit, Scope::Claim) {
                    Replay::Valid => break,
                    Replay::Undecided(reason) => {
                        assert_eq!(reason, "the replay reached its work limit", "{limit}");
                        stopped += 1;
                    }
                    other => panic!("{limit}: {other:?}"),
                }
            }
            assert!(stopped > 11, "{stopped}");
        }
    }
}
