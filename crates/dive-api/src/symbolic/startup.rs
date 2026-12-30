//! Errors in the temporal properties that end a check before its search, and
//! those on the initial states that come before what a search finds.
//!
//! TLC converts and normalizes the temporal properties before it evaluates
//! any `ASSUME` or initial state. A property it finds to be a tautology
//! (2253) ends the check there, and so does a formula it cannot handle (2213
//! and 2214), which only the TLC profile reports (D-048). The rule is Core's,
//! read on the source model, so every route reports the same error first.

use dive_eval::{AssumptionOutcome, EvalError, Interrupted};
use dive_liveness::initial::{self, InitialEvent};
use dive_model::{BindError, Ec, ErrorKind, InitialViolation, Model};
use dive_runtime::CheckOptions;
use dive_symbolic::{Error, Json};

use super::budget::Watch;
use super::request::{CheckRequest, Replay, Revision};
use super::strategy::Diagnostic;
use super::{BoundInput, ExportError, Row, core_search, validate};
use crate::trace::{Ending, TraceDoc};

/// The error that ends the check of `m` before its first `ASSUME`.
pub(super) fn before_assumptions(m: &Model) -> Result<(), ExportError> {
    if m.implied_temporals.is_empty() {
        return Ok(());
    }
    let tlc = m.evaluator.options().is_tlc();
    let options = CheckOptions::tlc(0, 0);
    let limits = crate::temporal::core_file_configuration().limits;
    if tlc && let Some(error) = dive_liveness::analyze::startup_formula_error(m, &options, limits) {
        if let ErrorKind::Unsupported { feature } = error.kind {
            return Err(ExportError::Unsupported { feature });
        }
        if let Some(error) = reported(&error) {
            return Err(error);
        }
    }
    if dive_liveness::analyze::startup_tautology(m, &options, limits)
        && let Some(error) = reported(&BindError::tlc(Ec::TlcLiveFormulaTautology, &[]))
    {
        return Err(error);
    }
    Ok(())
}

/// The binder's own finding of a tautology, an empty bounded `\A` property,
/// when it printed nothing before it that the check would refuse.
pub(super) fn while_binding(failure: &dive_model::Failure) -> Option<ExportError> {
    (failure.output.iter().all(super::is_startup_warning)
        && failure.error.code() == Some(Ec::TlcLiveFormulaTautology.code()))
    .then(|| reported(&failure.error))
    .flatten()
}

fn reported(error: &BindError) -> Option<ExportError> {
    let ErrorKind::Tlc(class) = error.kind else {
        return None;
    };
    Some(ExportError::Startup {
        code: class.code(),
        name: class.name(),
        message: error.message.clone(),
    })
}

/// The row of a check that ends with `error`, if it is one of these.
pub(super) fn row(error: &ExportError) -> Option<Row> {
    let ExportError::Startup {
        code,
        name,
        message,
    } = error
    else {
        return None;
    };
    // Core's verdicts for the same errors.
    let verdict = if *code == Ec::TlcLiveFormulaTautology.code() {
        "evaluation-error"
    } else {
        "model-error"
    };
    let mut row = Row::new();
    core_search::mark(&mut row);
    row.insert("verdict", verdict)
        .insert("reason", message.as_str())
        .insert("tlc_code", u64::from(*code))
        .insert(
            "tlc_exit_status",
            u64::from(dive_runtime::tlc_exit_status(*code)),
        )
        .insert("error_class", *name);
    Some(row)
}

/// The evaluation error with which TLC ends the check of `bound` ahead of a
/// violation its search found, when a temporal property's state predicate has
/// no value on an initial state. `None` when the violation comes first, and
/// when the initial states or a predicate cannot be evaluated here: the
/// violation is then reported as it is.
///
/// Any strategy that checks temporal properties calls this for a finding with
/// `initial_temporal` false, before it validates or delivers the finding, and
/// delivers the returned row in its place with
/// [`Status::Violation`](dive_symbolic::Status). The walk uses the source
/// model in `bound` and nothing from the strategy's engine. It belongs to this
/// crate because `dive-symbolic` does not depend on the evaluator.
///
/// The enumeration of the initial states may have ended at a violation. TLC
/// prints that state with the error, and the result then carries it as a
/// validated word.
///
/// # Errors
///
/// A stop, or a word that the validator rejects.
pub(super) fn before_finding(
    request: &CheckRequest,
    revision: &Revision,
    bound: &BoundInput,
    watch: &Watch,
) -> Result<Option<Diagnostic>, Error> {
    let Some(model) = bound.source.as_deref().filter(|_| !bound.effectful) else {
        return Ok(None);
    };
    let limits = crate::temporal::core_file_configuration().limits.formula;
    let mut poll = || {
        watch
            .limits()
            .check()
            .map_err(|_| EvalError::interrupted(Interrupted::new(0)))
    };
    let event = initial::first_event(model, limits, &mut poll);
    watch.limits().check()?;
    let Ok(InitialEvent::Error(found)) = event else {
        return Ok(None);
    };
    let code = match (found.repeated, found.initial_state) {
        (true, _) => 2103,
        (false, true) => 2102,
        (false, false) => 1000,
    };
    // TLC exits with the status of the error it met on the state.
    let exit = if code == 2102 {
        found.error.ec().code()
    } else {
        code
    };
    let mut row = Row::new();
    core_search::mark(&mut row);
    row.insert("verdict", "evaluation-error")
        .insert(
            "reason",
            format!(
                "a temporal property fails to evaluate on an initial state: {}",
                found.error.message()
            ),
        )
        .insert("tlc_code", u64::from(code))
        .insert(
            "tlc_exit_status",
            u64::from(dive_runtime::tlc_exit_status(exit)),
        )
        .insert("error_class", dive_runtime::class::ec_name(code))
        .insert("depth", 1_u64);
    // TLC's counts are of its second enumeration when that one fails.
    if !found.repeated {
        row.insert("distinct", found.distinct)
            .insert("generated", found.generated)
            .insert("left_on_queue", found.distinct);
    }
    let trace = match &found.violation {
        Some(violation) if !found.repeated => violating(request, revision, model, violation)?,
        _ => None,
    };
    watch.limits().check()?;
    if let Some(ending) = trace.as_ref().and_then(|trace| trace.get("ending")) {
        row.insert("ending", ending.clone());
    }
    Ok(Some(Diagnostic { row, trace }))
}

/// The one-state word of `violation`, once the validator confirms it. `None`
/// when the state cannot be written or replayed, or replay cannot decide it.
///
/// # Errors
///
/// Replay rejects the word, or meets a bug in dive.
fn violating(
    request: &CheckRequest,
    revision: &Revision,
    model: &Model,
    violation: &InitialViolation,
) -> Result<Option<Json>, Error> {
    let Ok(word) = word(model, violation) else {
        return Ok(None);
    };
    let trace = validate::candidate(revision, validate::from_value(&word.to_json()));
    let replay = Replay::of(request.profile());
    let Ok(document) = validate::to_value(&trace) else {
        return Ok(None);
    };
    let Ok(report) = validate::replay_report(revision, &document, replay, None, None) else {
        return Ok(None);
    };
    let Err(text) = validate::accepted(&report) else {
        return Ok(Some(trace));
    };
    let error = validate::rejected(revision, &document, replay, &report, text).quoted();
    if error.is_unsupported() {
        return Ok(None);
    }
    Err(error)
}

fn word(model: &Model, violation: &InitialViolation) -> Result<TraceDoc, String> {
    let ctx = model.evaluator.options().ctx;
    let variables: Vec<String> = model
        .ir
        .vars()
        .iter()
        .map(|&declared| model.ir.decl(declared).name.clone())
        .collect();
    let mut values = serde_json::Map::new();
    for (name, value) in variables.iter().zip(violation.state.iter()) {
        let value = value.as_ref().ok_or("an unassigned variable")?;
        values.insert(name.clone(), dive_trace::value_json::to_json(value, ctx)?);
    }
    let name = violation.name.clone();
    let mut word = TraceDoc::behavior(vec![values.into()])?.with_ending(if violation.invariant {
        Ending::Invariant(name)
    } else {
        Ending::Property(name)
    });
    word.variables = variables;
    Ok(word)
}

/// The row for a search that ended with `error`, a refusal. A property that the
/// search could not read may have no value on an initial state. That ends the
/// check whatever a search finds, once every `ASSUME` holds.
///
/// # Errors
///
/// As [`before_finding`].
pub(super) fn behind_refusal(
    request: &CheckRequest,
    revision: &Revision,
    bound: &BoundInput,
    error: &Error,
    watch: &Watch,
) -> Result<Option<Diagnostic>, Error> {
    if !error.is_unsupported()
        || bound.input.temporal.is_empty()
        || !bound.source.as_deref().is_some_and(|model| {
            !bound.effectful && matches!(model.check_assumptions(), AssumptionOutcome::AllTrue)
        })
    {
        return Ok(None);
    }
    before_finding(request, revision, bound, watch)
}
