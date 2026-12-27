//! Select one admitted finite representation, or ask the caller to run Core.

use std::sync::Arc;
use std::time::Instant;

use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::model::Cx;
use dive_symbolic::select::{self, Admitted, Bits};
use dive_symbolic::witness::Trace;
use dive_symbolic::{Error, Row, Status, StopReason, formats, search, whole};

use super::super::budget::{self, Watch};
use super::super::request::{CheckRequest, Outcome, Replay, Revision, Strategy};
use super::super::validate;
use super::symbolic::{FRONTEND, python_path};

/// Runs the single fresh exhaustive check selected by `auto`.
pub(in crate::symbolic) fn run(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
) -> Result<Outcome, Error> {
    let Strategy::Auto { workers } = request.strategy else {
        return Err(Error::Bug("expected an auto check".to_owned()));
    };
    let revision = request
        .revisions
        .first()
        .ok_or_else(|| Error::Bug("an auto check without a revision".to_owned()))?;
    let watch = budget::limits(&request.budget)?;
    let started = Instant::now();
    let checked =
        on_engine_stack(|| check(request, revision, workers, &watch)).and_then(|checked| checked);
    watch.limits().check().map_err(|stop| watch.reason(stop))?;
    // A finite strategy that admitted the model and then could not finish it
    // leaves the answer to Core, which has the rest of the budget.
    let checked = match checked {
        Ok(checked) => checked,
        Err(error) => match fallback(&error) {
            Some(reason) => Checked::Core(reason),
            None => return Err(watch.reason(error)),
        },
    };
    let (strategy, mut row, status) = match checked {
        Checked::Core(reason) => return Ok(Outcome::UseCore { reason }),
        Checked::Finite(strategy, row, status) => (strategy, row, status),
    };
    // Only the compiled choice forwards the requested width to a
    // finite search. Core supplies its own report on fallback.
    if workers > 1 && matches!(strategy, "symbolic" | "occupancy") {
        row.insert("workers_used", 1_u64);
    }
    if status == Status::Success {
        row.insert("left_on_queue", 0_u64);
    }
    row.insert("format", formats::REPORT)
        .insert("strategy", strategy)
        .insert("module", python_path(&revision.module))
        .insert("config", python_path(&revision.config))
        .seconds(started.elapsed().as_secs_f64());
    rows(&row);
    Ok(Outcome::Done(status))
}

/// Why Core answers instead of a finite strategy that ended in `error`: a
/// refusal or a size budget of its representation. `None` for a
/// cancellation or a bug, which a counterexample the independent validator
/// rejects is: a fault of the search to report and not to hide.
fn fallback(error: &Error) -> Option<String> {
    match error {
        Error::Refusal(reason)
        | Error::FreePrime(reason)
        | Error::ReachedPartial { reason, .. }
        | Error::FalseAssumption { reason, .. }
        | Error::NeedsValuePermutation(reason)
        | Error::Stopped(StopReason::Budget(reason)) => Some(reason.clone()),
        Error::LeavesLayout(exit) => Some(exit.reason().to_owned()),
        Error::Stopped(StopReason::NodeBudget { .. }) => {
            Some("symbolic node budget exhausted".to_owned())
        }
        _ => None,
    }
}

enum Checked {
    Core(String),
    Finite(&'static str, Row, Status),
}

fn check(
    request: &CheckRequest,
    revision: &Revision,
    workers: u8,
    watch: &Watch,
) -> Result<Checked, Error> {
    let input = match super::symbolic::export(request, revision) {
        Ok(bound) => bound.input,
        Err(Error::Refusal(reason)) => {
            return Ok(Checked::Core(
                reason.strip_prefix(FRONTEND).unwrap_or(&reason).to_owned(),
            ));
        }
        Err(error) => return Err(error),
    };
    let limits = watch.limits();
    let replay = Replay::of(input.profile);
    let admitted = select::admit(&input, limits, budget::bounded(request.budget.max_memory))?;
    limits.check()?;
    match admitted {
        Admitted::Core => Ok(Checked::Core(select::NO_LAYOUT.to_owned())),
        Admitted::Occupancy { model, .. } => {
            let (row, status) = super::occupancy::search_bound(request, revision, &model, watch)?;
            Ok(Checked::Finite("occupancy", row, status))
        }
        Admitted::WholeValues { mut model, .. } => {
            let (row, trace) = whole::step(&mut model, false)?;
            symbolic_finding(revision, replay, row, trace)
        }
        Admitted::Bits { model, .. } => {
            let Bits {
                mut manager,
                mut bound,
                program,
            } = *model;
            let ir = Arc::clone(&bound.model.doc.ir);
            let mut cx = Cx::new(&ir, &mut manager, &mut bound.model, &*bound.dialect, limits);
            if let Some(program) = program {
                // Auto's request validation keeps its witness in the report.
                let (row, status, _) = super::compiled::search_bound(
                    request,
                    revision,
                    workers,
                    watch,
                    &mut cx,
                    &program.into(),
                )?;
                return Ok(Checked::Finite("compiled", row, status));
            }
            let (row, trace) = search::step(&mut cx)?;
            symbolic_finding(revision, replay, row, trace)
        }
        _ => Err(Error::Bug("unknown automatic representation".to_owned())),
    }
}

fn symbolic_finding(
    revision: &Revision,
    replay: Replay,
    mut row: Row,
    trace: Option<Trace>,
) -> Result<Checked, Error> {
    let status = if let Some(trace) = trace {
        let mut trace = validate::candidate(revision, trace.to_json());
        if let Err(report) = validate::generated(revision, &mut trace, replay) {
            return Err(Error::Bug(format!(
                "{}{}",
                validate::FAILED,
                validate::tail(&report)
            )));
        }
        row.validated(None, trace);
        Status::Violation
    } else {
        Status::Success
    };
    Ok(Checked::Finite("symbolic", row, status))
}

#[cfg(test)]
mod tests {
    use dive_symbolic::{Error, LayoutExit, StopReason};

    use super::fallback;

    #[test]
    fn a_representation_limit_falls_back_and_a_cancellation_does_not() {
        let named = |error| fallback(&error);
        assert_eq!(
            named(Error::refusal("emits outside")).as_deref(),
            Some("emits outside")
        );
        assert_eq!(
            named(Error::Stopped(StopReason::NodeBudget { budget: 8 })).as_deref(),
            Some("symbolic node budget exhausted")
        );
        assert_eq!(
            named(Error::Stopped(StopReason::Budget("too large".to_owned()))).as_deref(),
            Some("too large")
        );
        assert_eq!(named(Error::Stopped(StopReason::Canceled)), None);
        assert_eq!(
            named(Error::LeavesLayout(LayoutExit::Reached)).as_deref(),
            Some(LayoutExit::Reached.reason())
        );
        assert_eq!(named(Error::Bug("broken".to_owned())), None);
    }
}
