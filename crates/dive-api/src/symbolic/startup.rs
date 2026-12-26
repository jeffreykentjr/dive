//! Errors in the temporal properties that end a check before its search.
//!
//! TLC converts and normalizes the temporal properties before it evaluates
//! any `ASSUME` or initial state. A property it finds to be a tautology
//! (2253) ends the check there, and so does a formula it cannot handle (2213
//! and 2214), which only the TLC profile reports (D-048). The rule is Core's,
//! read on the source model, so every route reports the same error first.

use dive_model::{BindError, Ec, ErrorKind, Model};
use dive_runtime::CheckOptions;

use super::{ExportError, Row};

/// The error that ends the check of `m` before its first `ASSUME`.
pub(super) fn before_assumptions(m: &Model) -> Result<(), ExportError> {
    if m.implied_temporals.is_empty() {
        return Ok(());
    }
    let tlc = m.evaluator.options().is_tlc();
    let options = CheckOptions::tlc(0, 0);
    let limits = crate::temporal::core_file_configuration().limits;
    if tlc
        && let Some(error) = dive_liveness::analyze::startup_formula_error(m, &options, limits)
        && let Some(error) = reported(&error)
    {
        return Err(error);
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
    (failure.output.iter().all(super::is_constant_invariant)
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
