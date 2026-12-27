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
use dive_symbolic::report::Ending;
use dive_symbolic::{Error, Finding, Flow, Json, Row, Session, StopReason, formats, pyjson};

use super::super::budget;
use super::super::request::{CheckRequest, Fallback, Held, Mode, Outcome, Replay, Revision};
use super::super::{core_search, files, validate};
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
        let bound = export(request, revision).map_err(|error| settle(&watch, error))?;
        let input = &bound.input;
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
            engine.step(input, &options)
        })()
        .map_err(|error| settle(&watch, error));
        if let Err(error) = &step
            && let Some(mut row) = super::assumption(&bound, error)
        {
            watch
                .limits()
                .check()
                .map_err(|error| watch.reason(error))?;
            row.envelope(formats::PROPERTY_PROOF, &module, &config)
                .seconds(started.elapsed().as_secs_f64());
            deliver(rows, row)?;
            return Ok(Outcome::Done(dive_symbolic::Status::Violation));
        }
        let step = step?;
        let mut row = step.row;
        // The proof checks every labeling, including during a search
        // for an earlier failure (D-075). Report this per revision.
        if input.symmetry.is_some() {
            row.insert("not_applied", Json::Array(vec![Json::from("SYMMETRY")]));
        }
        if let Some(finding) = &step.finding {
            // Whether a configured check besides the proved property could
            // end Core's search first.
            let competing = input.check_deadlock
                || matches!(&request.mode, Mode::PropertyProof { property }
                    if input.invariants.iter().any(|other| &other.name != property));
            let envelope = |row: &mut Row| {
                row.envelope(formats::PROPERTY_PROOF, &module, &config)
                    .seconds(started.elapsed().as_secs_f64());
            };
            validated(request, revision, &mut row, finding, competing, &envelope)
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
    competing: bool,
    envelope: &dyn Fn(&mut Row),
) -> Result<(), Error> {
    let replay = Replay::of(request.profile());
    // Neither search reads every configured check: the deadlock search reads
    // no other invariant, and the property's search no other invariant and no
    // deadlock. Where one of those may fail or error first, Core's exact
    // search decides.
    let undecided = match finding.trace.ending {
        Ending::Deadlock => unproved(row),
        _ => competing,
    };
    let mut trace = finding.trace.to_json();
    let mut checked = || match (&request.mode, &finding.trace.ending) {
        (Mode::PropertyProof { property }, Ending::Invariant { .. }) => {
            validate::validate_property_trace(revision, &mut trace, replay, property)
        }
        _ => validate::generated(revision, &mut trace, replay),
    };
    if undecided {
        // Core only decides which failure comes first: hold this one in case
        // the budget stops that search.
        if checked().is_ok() {
            hold(request, row.clone(), trace.clone(), envelope)?;
        }
        reachable(request, revision, row)?;
        release(&request.budget.fallback);
        return Ok(());
    }
    if checked().is_err() {
        return Err(Error::refusal(UNVALIDATED));
    }
    publish(request, row, trace)
}

/// Holds the validated `trace` for the supervisor to report.
fn hold(
    request: &CheckRequest,
    mut row: Row,
    trace: Json,
    envelope: &dyn Fn(&mut Row),
) -> Result<(), Error> {
    let trace_file = if let Some(path) = request.trace.as_deref() {
        let mut raw = pyjson::dumps(&trace)?;
        raw.push('\n');
        row.validated(Some(&python_path(path)), trace);
        Some((path.to_path_buf(), raw.into_bytes()))
    } else {
        row.validated(None, trace);
        None
    };
    envelope(&mut row);
    *lock(&request.budget.fallback) = Some(Held { row, trace_file });
    Ok(())
}

/// Drops the held finding: Core's answer replaced it.
fn release(fallback: &Fallback) {
    lock(fallback).take();
}

fn lock(fallback: &Fallback) -> std::sync::MutexGuard<'_, Option<Held>> {
    fallback
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// Whether the row names a configured invariant the proof leaves unchecked.
fn unproved(row: &Row) -> bool {
    matches!(row.get("unchecked_invariants"), Some(Json::Array(names)) if !names.is_empty())
}

/// Reports in `row` the first failure Core finds, replayed in the request's
/// profile, in place of the violation the symbolic search reached.
fn reachable(request: &CheckRequest, revision: &Revision, row: &mut Row) -> Result<(), Error> {
    let (found, status) =
        core_search::first_failure(revision, request.profile(), request.budget.cancel.clone())?;
    if validate::replay_value(revision, &found.trace, Replay::of(request.profile())).is_err() {
        return Err(Error::refusal(UNVALIDATED));
    }
    let trace = validate::from_value(&found.trace);
    let depth = found
        .trace
        .get("states")
        .and_then(serde_json::Value::as_array)
        .map_or(0, Vec::len);
    // The exit status of a verdict without a code of its own, such as an
    // evaluation error or a failed `Assert`, is Core's.
    if !matches!(
        found.verdict.as_str(),
        "invariant-violation" | "action-property-violation" | "deadlock" | "assumption-failure"
    ) {
        row.insert("tlc_exit_status", status);
    }
    row.insert("verdict", found.verdict)
        .insert("ending", trace.get("ending").cloned().unwrap_or(Json::Null))
        .insert("depth", depth);
    publish(request, row, trace)
}

/// Records the validated `trace` in `row` and in the request's trace file.
pub(super) fn publish(request: &CheckRequest, row: &mut Row, trace: Json) -> Result<(), Error> {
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
