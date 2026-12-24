//! Property proofs: `--property-proof NAME`.
//!
//! Exports each revision, steps one engine session in its property-proof
//! mode over them, replays a counterexample with
//! the request's profile ([`Replay::of`](super::super::Replay::of)), and publishes the trace and
//! the predicate file. The session runs on the engine's stack, as
//! [`symbolic`](super::symbolic)'s does.
//!
//! Ported from `scripts/symbolic/property_proof.py` (`check_revisions`).

use std::sync::mpsc;
use std::time::Instant;

use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::probe::Silent;
use dive_symbolic::report::Ending;
use dive_symbolic::{Error, Finding, Flow, Row, Session, StopReason, formats, pyjson};

use super::super::budget;
use super::super::request::{CheckRequest, Mode, Outcome, Replay, Revision};
use super::super::{files, validate};
use super::symbolic::{deliver, export, options, printed, python_path, read_predicate, settle};

/// Refusal: the validator rejected the counterexample candidate.
pub(in crate::symbolic) const UNVALIDATED: &str =
    "projected witness could not be validated on the original model";

/// Runs the strategy, delivering its rows.
pub(in crate::symbolic) fn run(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
) -> Result<Outcome, Error> {
    let (sender, receiver) = mpsc::channel::<Row>();
    std::thread::scope(|scope| {
        let engine = std::thread::Builder::new()
            .name("dive-property-proof".to_owned())
            .spawn_scoped(scope, move || {
                on_engine_stack(move || session(request, &sender)).and_then(|result| result)
            })
            .map_err(|_| {
                Error::Stopped(StopReason::Budget(
                    "the system did not start an engine thread".to_owned(),
                ))
            })?;
        for row in receiver {
            rows(&row);
        }
        engine
            .join()
            .map_err(|_| Error::Bug("the engine thread panicked".to_owned()))?
    })
}

/// `check_revisions` over the request's revisions, on the engine stack.
fn session(request: &CheckRequest, rows: &mpsc::Sender<Row>) -> Result<Outcome, Error> {
    let watch = budget::limits(&request.budget)?;
    let options = options(request)?;
    let mut engine = Session::new(watch.limits().clone());
    for (index, revision) in request.revisions.iter().enumerate() {
        let started = Instant::now();
        let module = printed(index, &revision.module);
        let config = printed(index, &revision.config);
        let input = export(request, revision).map_err(|error| settle(&watch, error))?;
        let mut options = options.clone();
        let step = (|| {
            watch.limits().check()?;
            if let Some(path) = &request.verify_predicate {
                // The engine meets a file it cannot read where it loads it:
                // after the bind, and as a failed candidate when the proof
                // also writes a predicate.
                let bytes = read_predicate(path).unwrap_or_else(|error| {
                    engine
                        .property_state()
                        .unreadable_predicate(error.to_string());
                    Vec::new()
                });
                options.verify_predicate = Some(bytes);
            }
            engine.step(&input, &options, &mut Silent)
        })()
        .map_err(|error| settle(&watch, error))?;
        let mut row = step.row;
        if let Some(finding) = &step.finding {
            validated(request, revision, &mut row, finding)
                .map_err(|error| settle(&watch, error))?;
        }
        if let Some((path, bytes)) = request.write_predicate.as_deref().zip(step.predicate) {
            files::write_atomic(path, &bytes)
                .map_err(|error| settle(&watch, Error::refusal(error.to_string())))?;
        }
        watch
            .limits()
            .check()
            .map_err(|error| watch.reason(error))?;
        row.envelope(formats::PROPERTY_PROOF, &module, &config)
            .seconds(started.elapsed().as_secs_f64());
        deliver(rows, row)?;
        if let Flow::Stop(status) = step.flow {
            return Ok(Outcome::Done(status));
        }
    }
    Ok(Outcome::Done(engine.finish()))
}

/// Replays `finding` in the request's profile and records it in `row`; the
/// trace goes to the request's trace file when it has one.
fn validated(
    request: &CheckRequest,
    revision: &Revision,
    row: &mut Row,
    finding: &Finding,
) -> Result<(), Error> {
    let trace = finding.trace.to_json();
    let replay = Replay::of(request.profile());
    let checked = match (&request.mode, &finding.trace.ending) {
        (Mode::PropertyProof { property }, Ending::Invariant { .. }) => {
            validate::validate_property_trace(revision, &trace, replay, property)
        }
        _ => validate::validate_trace(revision, &trace, replay),
    };
    if checked.is_err() {
        return Err(Error::refusal(UNVALIDATED));
    }
    match request.trace.as_deref() {
        Some(path) => {
            let mut raw = pyjson::dumps(&trace)?;
            raw.push('\n');
            files::write_atomic(path, raw.as_bytes())
                .map_err(|error| Error::refusal(error.to_string()))?;
            row.validated(Some(&python_path(path)), trace);
        }
        None => {
            row.validated(None, trace);
        }
    }
    Ok(())
}
