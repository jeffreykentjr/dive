//! Select one admitted finite representation, or ask the caller to run Core.

use std::sync::Arc;
use std::time::Instant;

use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::model::Cx;
use dive_symbolic::probe::Silent;
use dive_symbolic::select::{self, Admitted, Bits};
use dive_symbolic::witness::Trace;
use dive_symbolic::{Error, Row, Status, formats, search, whole};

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
    let (strategy, mut row, status) = match checked.map_err(|error| watch.reason(error))? {
        Checked::Core(reason) => return Ok(Outcome::UseCore { reason }),
        Checked::Finite(strategy, row, status) => (strategy, row, status),
    };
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
        Ok(input) => input,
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
            let (row, trace) = whole::step(&mut model, false, &mut Silent)?;
            symbolic_finding(revision, replay, row, trace)
        }
        Admitted::Bits { model, .. } => {
            let Bits {
                mut manager,
                mut bound,
                program,
            } = *model;
            let ir = Arc::clone(&bound.model.doc.ir);
            let mut probe = Silent;
            let mut cx = Cx::new(
                &ir,
                &mut manager,
                &mut bound.model,
                &*bound.dialect,
                limits,
                &mut probe,
            );
            if let Some(program) = program {
                // Auto's request validation keeps its witness in the report.
                let (row, status, _) = super::compiled::search_bound(
                    request, revision, workers, watch, &mut cx, &program,
                )?;
                return Ok(Checked::Finite("compiled", row, status));
            }
            // A recorded partial operator that a reached state meets is
            // Core's evaluation error, which Core reports.
            let deferred = !cx.model.no_partials(cx.manager);
            let (row, trace) = match search::step(&mut cx) {
                Err(Error::Refusal(reason)) if deferred => return Ok(Checked::Core(reason)),
                checked => checked?,
            };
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
        let trace = validate::candidate(revision, trace.to_json());
        if let Err(report) = validate::validate_trace(revision, &trace, replay) {
            return Err(Error::refusal(format!(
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
