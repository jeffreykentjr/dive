//! The symbolic engine: `--strategy symbolic`.
//!
//! Exports each revision, steps one engine session over them, replays
//! every counterexample in the request's profile, and publishes the trace and
//! predicate files. `--prove-inductive`, `--verify-predicate`,
//! `--refine-domains` and `--recheck` are options of the same session.
//!
//! The whole session runs on the engine's stack
//! ([`on_engine_stack`]): engine values are not `Send`, so the session is
//! built there and every row crosses back to the caller's thread, which
//! delivers it as soon as it is made.
//!
//! Ported from `scripts/symbolic/engine.py` (`run`, `check_revisions`,
//! `validate_finding`).

use std::fs::File;
use std::io::{self, Read as _};
use std::path::Path;
use std::sync::mpsc;
use std::time::Instant;

use dive_eval::AssumptionOutcome;
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::report::Ending;
use dive_symbolic::temporal::Refuted;
use dive_symbolic::{
    Error, Finding, Flow, InputFormat, Json, Mode, Options, Row, Session, Step, StopReason,
    formats, pyjson, pyrepr,
};

use super::super::budget;
use super::super::request::{CheckRequest, Outcome, Replay, Revision, Strategy};
use super::super::{Applies, ExportError, files, keyfile, read_and_bind, startup, validate};
use crate::trace::{Report, Validation};

/// The prefix of an exporter refusal, as `engine.py` labels its exporter.
pub(in crate::symbolic) const FRONTEND: &str = "Dive frontend: ";

/// Runs the strategy, delivering its rows.
pub(in crate::symbolic) fn run(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
) -> Result<Outcome, Error> {
    let (sender, receiver) = mpsc::channel::<Row>();
    std::thread::scope(|scope| {
        let engine = std::thread::Builder::new()
            .name("dive-symbolic-session".to_owned())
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

/// The refusal of `refined_search` for an option set-domain refinement
/// does not combine with.
pub(in crate::symbolic) const REFINE_ONLY: &str =
    "set-domain refinement supports reachability and validated traces";

/// `engine.py`'s `run` and `check_revisions` over the request's
/// revisions, on the engine stack. Each finished row goes to `rows`.
fn session(request: &CheckRequest, rows: &mpsc::Sender<Row>) -> Result<Outcome, Error> {
    if request.refine_domains
        && (request.verify_predicate.is_some()
            || request.mode == dive_symbolic::Mode::ProveInductive
            || request.write_predicate.is_some())
    {
        return Err(Error::refusal(REFINE_ONLY));
    }
    let watch = budget::limits(&request.budget)?;
    let options = options(request)?;
    let mut engine = Session::new(watch.limits().clone());
    for (index, revision) in request.revisions.iter().enumerate() {
        // A refusal during export belongs to this revision too.
        if let Some(progress) = &request.budget.search_progress {
            progress.clear();
        }
        let started = Instant::now();
        let module = printed(index, &revision.module);
        let config = printed(index, &revision.config);
        let report = |mut row: Row| {
            row.envelope(formats::REPORT, &module, &config)
                .seconds(started.elapsed().as_secs_f64());
            deliver(rows, row)
        };
        let mut bound = match bound(request, revision) {
            Ok(input) => input,
            Err(error) => {
                let ended = startup::row(&error);
                let error = settle(&watch, refused(&error));
                if let Some(row) = ended.filter(|_| !matches!(error, Error::Stopped(_))) {
                    report(row)?;
                    return Ok(Outcome::Done(dive_symbolic::Status::Violation));
                }
                if !request.refine_domains || matches!(error, Error::Stopped(_)) {
                    return Err(error);
                }
                // `refine_one` reports the refusal of its worker with the
                // fields of a pass. A later revision retries once without
                // the resident worker or its hints.
                let mut row = Row::terminal(&error);
                row.insert("module", module.clone())
                    .insert("config", config.clone())
                    .insert(
                        "refinement_rounds",
                        if index == 0 || engine.violated() {
                            1_u64
                        } else {
                            2
                        },
                    )
                    .insert("learned_members", 0_u64)
                    .insert("initial_hint_members", 0_u64)
                    .seconds(started.elapsed().as_secs_f64());
                deliver(rows, row)?;
                return Ok(Outcome::Done(error.status()));
            }
        };
        let mut options = options.clone();
        watch
            .limits()
            .check()
            .map_err(|error| settle(&watch, error))?;
        if let Some(path) = &request.verify_predicate {
            options.verify_predicate =
                Some(read_predicate(path).map_err(|error| settle(&watch, error))?);
        }
        let ended = ended(&mut engine, request, revision, &mut bound, &options, &watch)?;
        let step = match ended {
            Attempt::Done(step) => *step,
            Attempt::Error(row) => {
                stopped(&watch)?;
                report(row)?;
                return Ok(Outcome::Done(dive_symbolic::Status::Violation));
            }
        };
        let mut row = step.row;
        if let Some((path, bytes)) = request.write_predicate.as_deref().zip(step.predicate) {
            files::write_atomic(path, &bytes)
                .map_err(|error| settle(&watch, Error::refusal(error.to_string())))?;
        }
        super::induction::explain_failure(&mut row, revision, request.profile(), step.induction);
        if let Some(finding) = &step.finding {
            validated(request, revision, &mut row, finding)
                .map_err(|error| settle(&watch, error))?;
        }
        stopped(&watch)?;
        report(row)?;
        if let Flow::Stop(status) = step.flow {
            return Ok(Outcome::Done(status));
        }
    }
    Ok(Outcome::Done(engine.finish()))
}

fn stopped(watch: &budget::Watch) -> Result<(), Error> {
    watch.limits().check().map_err(|error| watch.reason(error))
}

/// Hands `row` to the caller's thread.
pub(super) fn deliver(rows: &mpsc::Sender<Row>, row: Row) -> Result<(), Error> {
    rows.send(row)
        .map_err(|_| Error::Bug("the caller stopped taking rows".to_owned()))
}

/// `error`, or the stop of a deadline or interrupt that came first: Python's
/// supervisor reports the stop whatever the worker was doing.
pub(super) fn settle(watch: &budget::Watch, error: Error) -> Error {
    match watch.limits().check() {
        Err(stop) => watch.reason(stop),
        Ok(()) => watch.reason(error),
    }
}

/// A revision's path as the rows print it. `check.py` reads the checked
/// module and configuration as `Path`s, and the `--recheck` pairs as the
/// strings given.
pub(in crate::symbolic) fn printed(index: usize, path: &Path) -> String {
    if index == 0 {
        python_path(path)
    } else {
        path.to_string_lossy().into_owned()
    }
}

/// The engine options of `request`, the same for every revision.
pub(super) fn options(request: &CheckRequest) -> Result<Options, Error> {
    let mut options = Options::default();
    options.mode = request.mode.clone();
    options.type_invariant.clone_from(&request.type_invariant);
    options.refine_domains = request.refine_domains;
    options.order_by_path = request.ablation.order_by_path;
    options.single_partition = request.ablation.single_partition;
    options.write_predicate = request.write_predicate.is_some();
    options.trace_file = request.trace.is_some();
    // `bool(args.recheck or args.write_predicate)` and
    // `keep_refined_layers = bool(args.recheck)`.
    let recheck = request.revisions.len() > 1;
    options.retain = recheck || request.write_predicate.is_some();
    options.keep_refined_layers = recheck;
    options.proof_key = keyfile::proof_key(&request.proof_key)?;
    options.image_threads = request.budget.image_threads;
    options.adaptive_layers = !recheck;
    Ok(options)
}

/// The document of `revision`, or the exporter's refusal.
pub(super) fn export(
    request: &CheckRequest,
    revision: &Revision,
) -> Result<super::super::BoundInput, Error> {
    bound(request, revision).map_err(|error| refused(&error))
}

fn refused(error: &ExportError) -> Error {
    Error::refusal(format!("{FRONTEND}{}", error.message()))
}

fn bound(
    request: &CheckRequest,
    revision: &Revision,
) -> Result<super::super::BoundInput, ExportError> {
    let searches = request.revisions.len() == 1
        && request.mode == Mode::Search
        && !request.refine_domains
        && request.write_predicate.is_none()
        && request.verify_predicate.is_none();
    read_and_bind(
        revision,
        InputFormat::Safety,
        request.profile(),
        Applies {
            occupancy: false,
            failing_views: searches,
            action_constraints: searches && matches!(request.strategy, Strategy::Symbolic),
            action_properties: searches && matches!(request.strategy, Strategy::Symbolic),
            temporal: searches && matches!(request.strategy, Strategy::Symbolic),
        },
        request.budget.cancel.as_ref(),
    )
}

/// The first bytes of the predicate file at `path`, one more than the file
/// limit at most, as `induction.read` reads them; the engine refuses an
/// oversized file by name.
pub(super) fn read_predicate(path: &Path) -> Result<Vec<u8>, Error> {
    let read = || -> io::Result<Vec<u8>> {
        let cap = u64::try_from(files::MAX_BYTES)
            .unwrap_or(u64::MAX)
            .saturating_add(1);
        let mut bytes = Vec::new();
        File::open(path)?.take(cap).read_to_end(&mut bytes)?;
        Ok(bytes)
    };
    read().map_err(|error| Error::refusal(os_error(&error, path)))
}

/// `str(OSError)` for an error on `path`: `[Errno 2] No such file or
/// directory: 'p.json'`. An error without an errno, or a path Python would
/// quote with characters `pyrepr` does not write, keeps Rust's text.
pub(super) fn os_error(error: &io::Error, path: &Path) -> String {
    let text = error.to_string();
    let Some(code) = error.raw_os_error() else {
        return text;
    };
    let suffix = format!(" (os error {code})");
    let Some(message) = text.strip_suffix(&suffix) else {
        return text;
    };
    match pyrepr::str_repr(&python_path(path)) {
        Ok(name) => format!("[Errno {code}] {message}: {name}"),
        Err(_) => text,
    }
}

/// Replays `finding` with the validator in the request's profile and records it
/// in `row`: `validate_finding`. The session's first counterexample goes
/// to the request's trace file, when it has one; the others stay in their
/// rows.
fn validated(
    request: &CheckRequest,
    revision: &Revision,
    row: &mut Row,
    finding: &Finding,
) -> Result<(), Error> {
    let mut trace = validate::candidate(revision, finding.trace.to_json());
    let failed =
        |text: String| Error::Bug(format!("{}{}", validate::FAILED, validate::tail(&text)));
    loop {
        let document = validate::to_value(&trace).map_err(failed)?;
        let replay = Replay::of(request.profile());
        let report = validate::replay_report(revision, &document, replay, None, Some(&mut trace))
            .map_err(failed)?;
        let Err(text) = validate::accepted(&report) else {
            break;
        };
        if named(&mut trace, &text) {
            continue;
        }
        return Err(match undecided(&finding.trace.ending, &report) {
            Some(reason) => Error::refusal(reason),
            None => validate::rejected(&report, text).quoted(),
        });
    }
    match request.trace.as_deref() {
        Some(path) if finding.first => {
            let mut raw = pyjson::dumps(&trace)?;
            raw.push('\n');
            files::write_atomic(path, raw.as_bytes())
                .map_err(|error| Error::refusal(error.to_string()))?;
            row.validated(Some(&python_path(path)), trace);
        }
        _ => {
            row.validated(None, trace);
        }
    }
    Ok(())
}

/// Why replay neither confirms nor contradicts a temporal counterexample. The
/// search can decide `ENABLED` by projection where the validator, which looks
/// for a successor, cannot evaluate it. A counterexample the validator rejects
/// and a bug the evaluator reports in itself give no reason: both remain an
/// internal error.
fn undecided(ending: &Ending, report: &Report) -> Option<String> {
    let (Ending::Lasso { property, .. } | Ending::Stuttering { property }) = ending else {
        return None;
    };
    let Validation::Unsupported(reason) = &report.validation else {
        return None;
    };
    // Replay's own words for such a bug, and `EvalError`'s, which an `ENABLED`
    // search passes on.
    let bug = |text: &String| {
        text.contains("internal evaluator error (a bug)") || text.contains("internal error: ")
    };
    if bug(reason) || report.notes.iter().any(bug) {
        return None;
    }
    Some(format!(
        "the search found a counterexample to {property}, and independent trace replay cannot \
         decide it: {}",
        validate::tail(reason)
    ))
}

/// The error that a step's refusal stands for. A property that the search
/// could not read may have no value on an initial state. That ends the check
/// whatever a search finds, once every `ASSUME` holds.
fn explained(
    request: &CheckRequest,
    revision: &Revision,
    bound: &super::super::BoundInput,
    error: &Error,
    watch: &budget::Watch,
    first: bool,
) -> Result<Option<Row>, Error> {
    let row = super::diagnosis(request, revision, bound, error, watch, first)?;
    if row.is_some()
        || !error.is_unsupported()
        || bound.input.temporal.is_empty()
        || !bound.source.as_deref().is_some_and(|model| {
            !bound.effectful && matches!(model.check_assumptions(), AssumptionOutcome::AllTrue)
        })
    {
        return Ok(row);
    }
    startup::before_finding(bound, watch)
}

/// What [`attempt`] ends with.
enum Attempt {
    Done(Box<Step>),
    /// The row of an error of the model that ends the check.
    Error(Row),
}

/// [`attempt`], with a refusal replaced by the error it stands for. A stop
/// that came first is the error of either.
fn ended(
    engine: &mut Session,
    request: &CheckRequest,
    revision: &Revision,
    bound: &mut super::super::BoundInput,
    options: &Options,
    watch: &budget::Watch,
) -> Result<Attempt, Error> {
    attempt(engine, request, revision, bound, options, watch).or_else(|error| {
        let error = settle(watch, error);
        match explained(request, revision, bound, &error, watch, !engine.violated()) {
            Ok(Some(row)) => Ok(Attempt::Error(row)),
            Ok(None) => Err(error),
            Err(stop) => Err(settle(watch, stop)),
        }
    })
}

/// One step of `engine` over `bound`. The validator may not see that a finite
/// prefix refutes the property. Then the violation needs its lasso, as on
/// Core, and a fresh session looks for it.
///
/// The initial states are walked before that second session, whose search can
/// also end in a refusal or without a finding. The walk reads the source
/// model, which both sessions share, so its answer holds for the second too.
fn attempt(
    engine: &mut Session,
    request: &CheckRequest,
    revision: &Revision,
    bound: &mut super::super::BoundInput,
    options: &Options,
    watch: &budget::Watch,
) -> Result<Attempt, Error> {
    let step = Box::new(engine.step(&bound.input, options)?);
    let Some(finding) = &step.finding else {
        return Ok(Attempt::Done(step));
    };
    if !finding.initial_temporal
        && let Some(row) = startup::before_finding(bound, watch)?
    {
        return Ok(Attempt::Error(row));
    }
    if !matches!(finding.trace.ending, Ending::BadPrefix { .. })
        || refutes(request, revision, finding)
    {
        return Ok(Attempt::Done(step));
    }
    for property in &mut bound.input.temporal {
        property.refuted = Refuted::Never;
    }
    *engine = Session::new(engine.limits().clone());
    engine
        .step(&bound.input, options)
        .map(|step| Attempt::Done(Box::new(step)))
}

/// Whether the validator proves that the finite prefix of `finding` refutes
/// its property.
fn refutes(request: &CheckRequest, revision: &Revision, finding: &Finding) -> bool {
    let mut trace = validate::candidate(revision, finding.trace.to_json());
    validate::generated(revision, &mut trace, Replay::of(request.profile())).is_ok()
}

/// Adds to a lasso's `properties` the one the validator's `report` says the
/// word also violates, so that the trace names every one (ADR 0126).
fn named(trace: &mut Json, report: &str) -> bool {
    let Some(name) = report
        .split_once("violated temporal property ")
        .and_then(|(_, rest)| rest.split_once(" was omitted"))
        .map(|(name, _)| Json::from(name))
    else {
        return false;
    };
    let Json::Object(members) = trace else {
        return false;
    };
    match members.get_mut(&"properties".to_owned()) {
        Some(Json::Array(names)) if !names.contains(&name) => {
            names.push(name);
            true
        }
        _ => false,
    }
}

/// `str(Path(path))`: empty and `.` names dropped, separators collapsed, a
/// trailing separator removed, and exactly two leading separators kept.
pub(in crate::symbolic) fn python_path(path: &Path) -> String {
    let text = path.to_string_lossy();
    let root = if text.starts_with("//") && !text.starts_with("///") {
        "//"
    } else if text.starts_with('/') {
        "/"
    } else {
        ""
    };
    let names: Vec<&str> = text
        .split('/')
        .filter(|name| !name.is_empty() && *name != ".")
        .collect();
    let joined = format!("{root}{}", names.join("/"));
    if joined.is_empty() {
        ".".to_owned()
    } else {
        joined
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use dive_symbolic::report::Ending;

    use super::{os_error, printed, python_path, undecided};
    use crate::trace::{Report, Validation};

    #[test]
    fn only_an_undecided_temporal_replay_is_a_refusal() {
        let report = |reason: &str, notes: &[&str]| Report {
            validation: Validation::Unsupported(reason.to_owned()),
            notes: notes.iter().map(|&note| note.to_owned()).collect(),
            length: 1,
        };
        let stuttering = Ending::Stuttering {
            property: "Live".to_owned(),
        };
        let lasso = Ending::Lasso {
            back_to: 0,
            property: "Live".to_owned(),
        };
        let refusal = "unsupported temporal validation: fairness ENABLED";
        for ending in [&stuttering, &lasso] {
            let reason = undecided(ending, &report(refusal, &[]));
            assert!(
                reason.is_some_and(|text| text.contains("Live") && text.ends_with(refusal)),
                "{ending:?}"
            );
        }
        let invariant = Ending::Invariant {
            name: "Safe".to_owned(),
        };
        for ending in [&invariant, &Ending::Deadlock] {
            assert_eq!(undecided(ending, &report(refusal, &[])), None, "{ending:?}");
        }
        for (reason, note) in [
            ("internal evaluator error (a bug): a slot", ""),
            ("fairness ENABLED: internal error: a slot", ""),
            (refusal, "internal error: a slot"),
        ] {
            assert_eq!(
                undecided(&lasso, &report(reason, &[note])),
                None,
                "{reason}"
            );
        }
        let valid = Report {
            validation: Validation::Valid,
            ..report(refusal, &[])
        };
        assert_eq!(undecided(&lasso, &valid), None);
    }

    #[test]
    fn paths_print_as_pathlib_prints_them() {
        for (given, printed) in [
            ("MCKVS.tla", "MCKVS.tla"),
            ("./MCKVS.tla", "MCKVS.tla"),
            ("a//b/./c/", "a/b/c"),
            ("a/../b", "a/../b"),
            ("", "."),
            (".", "."),
            ("/", "/"),
            ("//x", "//x"),
            ("///x", "/x"),
        ] {
            assert_eq!(python_path(Path::new(given)), printed, "{given}");
        }
    }

    #[test]
    fn recheck_paths_print_as_given() {
        let path = Path::new("./sub//MCKVS.tla");
        assert_eq!(printed(0, path), "sub/MCKVS.tla");
        for index in [1, 2] {
            assert_eq!(printed(index, path), "./sub//MCKVS.tla");
        }
    }

    #[test]
    fn os_errors_read_as_python_words_them() {
        let missing = std::io::Error::from_raw_os_error(2);
        assert_eq!(
            os_error(&missing, Path::new("./p.json")),
            "[Errno 2] No such file or directory: 'p.json'"
        );
        let other = std::io::Error::other("short read");
        assert_eq!(os_error(&other, Path::new("p.json")), "short read");
    }
}
