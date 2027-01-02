//! Bounded paths and k-induction: `--strategy symbolic-path`.
//!
//! Exports the revision, solves the path bounds over one relation
//! ([`dive_symbolic::path`]), replays a counterexample with
//! the request's profile, and verifies and writes the path receipt
//! ([`dive_symbolic::formats::PATH_RECEIPT`]). The row is `bounded_path.py`'s: the
//! solver's result, `receipt_rechecked` or the validated trace, then the
//! query and the size and timings of the relation. The public check adds
//! the report version, module, configuration and elapsed seconds.
//!
//! Ported from `scripts/symbolic/bounded_path.py` (`check`, `main`).

use std::fs;
use std::io;
use std::path::Path;
use std::time::{Duration, Instant};

use dive_symbolic::bdd::Manager;
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::path::{self as engine, Query};
use dive_symbolic::predicate;
use dive_symbolic::report::Ending;
use dive_symbolic::{Error, InputFormat, Json, Row, Status, pyjson, pyrepr};

use super::super::budget::{self, Output, Watch};
use super::super::request::{CheckRequest, Outcome, PathReceipt, Replay, Revision, Strategy};
use super::super::{Applies, BoundInput, ExportError, files, read_and_bind, startup, validate};

/// The prefix of an exporter refusal, as `bounded_path.py` labels its
/// exporter.
const FRONTEND: &str = "Dive frontend: ";

/// The verdict of a k-induction whose step does not close.
const INCONCLUSIVE: &str = "induction-inconclusive";

/// Refusal: the module or configuration changed while it was exported.
pub(in crate::symbolic) const CHANGED: &str = "source or CFG changed during binding";

/// Runs the strategy, delivering its row.
pub(in crate::symbolic) fn run(request: &CheckRequest, out: Output<'_>) -> Result<Outcome, Error> {
    let Strategy::SymbolicPath {
        bounds,
        k_induction,
        receipt,
    } = &request.strategy
    else {
        return Err(Error::Bug(
            "the symbolic-path strategy ran another strategy".to_owned(),
        ));
    };
    // Engine values are not `Send`: the whole check runs on the engine's
    // stack and only the finished row comes back.
    let (row, status) =
        on_engine_stack(move || check(request, bounds, *k_induction, receipt)).and_then(|r| r)?;
    Ok(out.answer(row, status))
}

/// `bounded_path.py`'s `main` and `check`, on the engine stack.
fn check(
    request: &CheckRequest,
    bounds: &[u32],
    k_induction: Option<u32>,
    receipt: &PathReceipt,
) -> Result<(Row, Status), Error> {
    let watch = budget::limits(&request.budget)?;
    let stop = |error| settle(&watch, error);
    let revision = request
        .revisions
        .first()
        .ok_or_else(|| Error::Bug("a check without a revision".to_owned()))?;
    let sources = digests(revision).map_err(stop)?;
    let bound = match export(request, revision) {
        Ok(bound) => bound,
        Err(error) => {
            let ended = startup::row(&error);
            let error = stop(Error::refusal(format!("{FRONTEND}{}", error.message())));
            return match ended {
                // An error of a temporal formula ends the check at start-up.
                Some(row) if !matches!(error, Error::Stopped(_)) => Ok((row, Status::Violation)),
                _ => Err(error),
            };
        }
    };
    let again = digests(revision).map_err(stop)?;
    if again != sources {
        return Err(stop(Error::refusal(CHANGED)));
    }
    watch.limits().check().map_err(stop)?;
    let query = Query {
        type_invariant: engine::layout_invariant(&bound.input, request.type_invariant.as_deref()),
        bounds,
        k_induction,
    };
    solve(request, revision, &bound, &query, &sources, receipt, &watch).map_err(stop)
}

/// How long the replay of a violation that a stop left behind may take.
const REPLAY: Duration = Duration::from_secs(10);

/// The temporal violation that the search had already found when `error`, a
/// refusal, a limit or an interrupt, ended it: its row, once the validator
/// confirms it. Every other error stands. The interrupt has done its work, so
/// its flag does not stop the replay; on the command line, a second signal
/// ends the process.
pub(in crate::symbolic) fn held(request: &CheckRequest, error: &Error) -> Option<Row> {
    if !error.is_unsupported() && !matches!(error, Error::Stopped(_)) {
        return None;
    }
    let progress = request.budget.path_progress.as_ref()?;
    let held = progress.take_held()?;
    let completed = progress.completed();
    let mut budget = request.budget.clone();
    budget.time_limit = Some(REPLAY);
    budget.memory_base = None;
    budget.cancel = None;
    let stopped = error.to_string();
    let request = request.clone();
    let mut rows = Vec::new();
    let ended = budget::supervise_job(
        budget,
        &mut |row: &Row| rows.push(row.clone()),
        None,
        move || {
            Ok(move |_, _: Output<'_>| {
                let revision = request
                    .revisions
                    .first()
                    .ok_or_else(|| Error::Bug("a check without a revision".to_owned()))?;
                let mut row = held.row;
                let trace = validated(&request, revision, held.trace, Some(&held.ending))?;
                let output = placed(&request, &mut row, trace, true)?;
                row.insert("completed_bounds", Json::Array(completed))
                    .insert("model_proved", false)
                    .insert("strategy", engine::STRATEGY)
                    .insert("search_stopped", stopped);
                Ok((row, output))
            })
        },
    );
    let Ok(budget::Ended::Returned((row, output))) = ended else {
        return None;
    };
    if let Some(output) = output {
        output.commit().ok()?;
    }
    Some(row)
}

/// Core supplies the diagnostic. Only the symbolic worker can report
/// which smaller bounds it finished on the final layout.
fn completed_bounds(request: &CheckRequest, row: &mut Row) {
    if let Some(progress) = &request.budget.path_progress {
        let completed = progress.completed();
        if !completed.is_empty() {
            row.insert("completed_bounds", Json::Array(completed))
                .insert("model_proved", false);
        }
    }
}

/// The part of `check` after the export: the query, the receipt, the
/// solver, the validated trace and the files.
fn solve(
    request: &CheckRequest,
    revision: &Revision,
    bound: &BoundInput,
    query: &Query<'_>,
    sources: &[String],
    receipt: &PathReceipt,
    watch: &Watch,
) -> Result<(Row, Status), Error> {
    let input = &bound.input;
    engine::admit(input)?;
    let binding = engine::binding(input, query, sources)?;
    let expect = match &receipt.verify {
        Some(path) => {
            let expect = engine::read_receipt(&read_receipt_file(path)?)?;
            if !engine::bound_by(&expect, &binding) {
                return Err(Error::refusal(engine::BINDING_MISMATCH));
            }
            Some(expect)
        }
        None => None,
    };
    let answer = answered(request, revision, bound, query, watch);
    let answer = match answer {
        Ok(Answered::Search(answer)) => Ok(*answer),
        Ok(Answered::Error(row)) => {
            watch.limits().check()?;
            return Ok((row, Status::Violation));
        }
        Err(error) => Err(error),
    };
    if request.simulation_seed.is_none()
        && request.max_error.is_none()
        && let Err(error) = &answer
        && let Some(mut row) = super::diagnosis(request, revision, bound, error, watch, true)?
    {
        watch.limits().check()?;
        completed_bounds(request, &mut row);
        return Ok((row, Status::Violation));
    }
    if let Err(error) = &answer
        && let Some(found) = startup::behind_refusal(request, revision, bound, error, watch)?
    {
        return Ok((found.published(request, true)?, Status::Violation));
    }
    let answer = answer?;
    let mut row = result_row(request, &answer);
    if let Some(expect) = &expect {
        if answer.trace.is_some() || !engine::same_receipt(expect, &binding, &answer.result) {
            return Err(Error::refusal(engine::RECEIPT_DIFFERS));
        }
        row.insert("receipt_rechecked", true);
    }
    let candidate = answer
        .trace
        .as_ref()
        .map(dive_symbolic::witness::Trace::to_json)
        .or_else(|| answer.example.clone());
    if request.example_trace.is_some() {
        row.insert("example_available", candidate.is_some());
    }
    // Stage every requested file before replacing any existing output.
    let mut outputs = Vec::new();
    if let Some(candidate) = candidate {
        let trace = validated(
            request,
            revision,
            candidate,
            answer.trace.as_ref().map(|trace| &trace.ending),
        )?;
        if request.max_error.is_some() {
            let mut traces = vec![trace.clone()];
            for extra in &answer.additional {
                watch.limits().check()?;
                traces.push(validated(
                    request,
                    revision,
                    extra.to_json(),
                    Some(&extra.ending),
                )?);
            }
            row.insert("counterexample_count", traces.len())
                .insert("counterexamples", Json::Array(traces));
        }
        outputs.extend(placed(request, &mut row, trace, answer.trace.is_some())?);
    }
    if answer.trace.is_none()
        && let Some(path) = &receipt.write
    {
        let bytes = engine::receipt_bytes(&engine::receipt(&binding, &answer.result))?;
        outputs.push(stage(path, &bytes)?);
    }
    for (key, value) in answer.tail(&binding).iter() {
        row.insert(key, value.clone());
    }
    watch.limits().check()?;
    for output in outputs {
        output.commit().map_err(|e| Error::refusal(e.to_string()))?;
    }
    // A step that does not close proves nothing, so the request for a proof
    // ends as every unproved one does (ADR 0173). `executions-too-short`
    // has checked every state there is, as in Core's bounded path.
    let inconclusive = answer.result.get("verdict").and_then(Json::as_str) == Some(INCONCLUSIVE);
    let status = if answer.trace.is_some() {
        Status::Violation
    } else if inconclusive {
        Status::Unsupported
    } else {
        Status::Success
    };
    Ok((row, status))
}

/// Puts the validated `trace`, a counterexample or else an example, in `row`
/// or in the staged file the request names.
fn placed(
    request: &CheckRequest,
    row: &mut Row,
    trace: Json,
    violated: bool,
) -> Result<Option<files::StagedWrite>, Error> {
    let output = if violated {
        request.trace.as_ref().or(request.example_trace.as_ref())
    } else {
        request.example_trace.as_ref()
    };
    let Some(path) = output else {
        if violated {
            row.validated(None, trace);
        } else {
            row.insert("example_trace", trace)
                .insert("trace_validated", true);
        }
        return Ok(None);
    };
    let mut raw = pyjson::dumps(&trace)?;
    raw.push('\n');
    let staged = stage(path, raw.as_bytes())?;
    if violated {
        row.validated(Some(&python_path(path)), trace);
    } else {
        // Only counterexamples use trace_file. An ordinary behavior must
        // never enter a violation export.
        row.insert("trace_validated", true)
            .insert("example_trace_file", python_path(path));
    }
    Ok(Some(staged))
}

fn result_row(request: &CheckRequest, answer: &engine::Answer) -> Row {
    let mut row = answer.result.clone();
    if let Some(limit) = request.max_error {
        row.insert("max_error", u64::from(limit))
            .insert("counterexample_count", 0_u64)
            .insert("counterexamples", Json::Array(Vec::new()));
        if let Some(view) = &request.view {
            row.insert("view", view.as_str());
        }
    }
    row
}

/// What [`answered`] ends with.
enum Answered {
    Search(Box<engine::Answer>),
    /// The row of an error of the model that ends the check.
    Error(Row),
}

/// [`explore`]. A temporal property undefined on an initial state comes before
/// what the search found. When the validator does not prove that a finite
/// prefix refutes its property, that property needs its lasso. A search over
/// the same bound looks for one, or for the prefix of another property.
fn answered(
    request: &CheckRequest,
    revision: &Revision,
    bound: &BoundInput,
    query: &Query<'_>,
    watch: &Watch,
) -> Result<Answered, Error> {
    let answer = explore(request, &bound.input, query, watch)?;
    if answer.trace.is_none() || bound.input.temporal.is_empty() {
        return Ok(Answered::Search(Box::new(answer)));
    }
    if let Some(found) = startup::before_finding(request, revision, bound, watch)? {
        return Ok(Answered::Error(found.published(request, true)?));
    }
    let replay = Replay::of(request.profile());
    let mut answer = answer;
    let mut input = bound.input.clone();
    while let Some(trace) = &answer.trace
        && validate::needs_lasso(revision, trace, replay, &mut input.temporal)
    {
        answer = explore(request, &input, query, watch)?;
    }
    Ok(Answered::Search(Box::new(answer)))
}

/// `trace` as the validator confirms it. An example ends as nothing.
fn validated(
    request: &CheckRequest,
    revision: &Revision,
    trace: Json,
    ending: Option<&Ending>,
) -> Result<Json, Error> {
    let mut trace = validate::candidate(revision, trace);
    validate::complete(revision, &mut trace, ending, Replay::of(request.profile()))?;
    Ok(trace)
}

fn explore(
    request: &CheckRequest,
    input: &dive_symbolic::SymbolicInput,
    query: &Query<'_>,
    watch: &Watch,
) -> Result<engine::Answer, Error> {
    let mut manager = Manager::new(watch.limits())?;
    let started = Instant::now();
    if let Some(limit) = request.max_error {
        engine::enumerate(
            &mut manager,
            input,
            query,
            watch.limits(),
            &mut || started.elapsed().as_secs_f64(),
            engine::Enumeration {
                limit,
                view: request.view.as_deref(),
            },
        )
    } else if let Some(seed) = request.simulation_seed {
        engine::simulate(
            &mut manager,
            input,
            query,
            watch.limits(),
            &mut || started.elapsed().as_secs_f64(),
            seed,
        )
    } else {
        engine::check_with_example(
            &mut manager,
            input,
            query,
            watch.limits(),
            &mut || started.elapsed().as_secs_f64(),
            request.example_trace.is_some(),
        )
    }
}

fn stage(path: &Path, bytes: &[u8]) -> Result<files::StagedWrite, Error> {
    if path.is_dir() {
        return Err(Error::refusal(format!("{} is a directory", path.display())));
    }
    files::stage_write(path, bytes).map_err(|e| Error::refusal(e.to_string()))
}

/// `error`, or the stop of a deadline or interrupt that came first: Python's
/// supervisor reports the stop whatever the worker was doing.
fn settle(watch: &Watch, error: Error) -> Error {
    match watch.limits().check() {
        Err(stop) => watch.reason(stop),
        Ok(()) => watch.reason(error),
    }
}

/// The bytes of the receipt file at `path`. At most one byte more than
/// [`predicate::MAX_BYTES`] is read, so a huge or endless file (`/dev/zero`)
/// is refused without being read whole.
fn read_receipt_file(path: &Path) -> Result<Vec<u8>, Error> {
    files::read_capped(path, predicate::MAX_BYTES)
        .map_err(|error| Error::refusal(os_error(&error, path)))?
        .ok_or_else(|| Error::refusal(engine::RECEIPT_FILE_LIMIT))
}

/// The SHA-256 of the module and of the configuration, in that order.
fn digests(revision: &Revision) -> Result<Vec<String>, Error> {
    [
        (&revision.module, fs::read(&revision.module)),
        (&revision.config, revision.config_bytes()),
    ]
    .into_iter()
    .map(|(path, bytes)| {
        bytes
            .map(|bytes| dive_symbolic::formats::digest(&bytes))
            .map_err(|error| Error::refusal(os_error(&error, path)))
    })
    .collect()
}

/// The document of `revision`, or the exporter's refusal.
fn export(request: &CheckRequest, revision: &Revision) -> Result<BoundInput, ExportError> {
    read_and_bind(
        revision,
        InputFormat::Safety,
        request.profile(),
        // A path query does not visit every state.
        Applies {
            occupancy: false,
            failing_views: false,
            action_constraints: true,
            action_properties: true,
            // One sampled or several enumerated paths are finite.
            temporal: request.simulation_seed.is_none() && request.max_error.is_none(),
            unreduced: true,
            // An induction step is about the formula, not the steps of `Next`.
            steps_of_next: request.mode == dive_symbolic::Mode::Search
                && matches!(
                    request.strategy,
                    Strategy::SymbolicPath {
                        k_induction: None,
                        ..
                    }
                ),
        },
        request.budget.cancel.as_ref(),
    )
}

/// `str(OSError)` for an error on `path`: `[Errno 2] No such file or
/// directory: 'p.json'`. An error without an errno, or a path Python would
/// quote with characters `pyrepr` does not write, keeps Rust's text. The
/// same rule as the symbolic strategy's.
fn os_error(error: &io::Error, path: &Path) -> String {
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

/// `str(Path(path))`: empty and `.` names dropped, separators collapsed, a
/// trailing separator removed, and exactly two leading separators kept.
fn python_path(path: &Path) -> String {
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
    #![allow(
        clippy::expect_used,
        clippy::panic,
        reason = "test code: a failed expectation is a test failure"
    )]

    use std::path::{Path, PathBuf};

    use dive_symbolic::{Json, Row, formats};

    use super::super::super::check;
    use super::super::super::request::{CheckRequest, Outcome, PathReceipt, Status, Strategy};

    const SOURCE: &str = r"---- MODULE PathControls ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ /\ x = 0 /\ x' = 0
        \/ /\ x \in 1..2 /\ x' = x + 1
TypeOK == x \in 0..3
Safe == x # 3
Weaker == x \in 0..3
Admitted == x # 3
====
";
    const CFG: &str = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Safe\nCHECK_DEADLOCK FALSE\n";

    /// A directory of its own for one test, removed afterwards.
    struct Folder(PathBuf);

    impl Folder {
        fn new(name: &str) -> Self {
            let path = std::env::temp_dir()
                .join(format!("dive-symbolic-path-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&path);
            std::fs::create_dir_all(&path).expect("a test directory");
            Self(path)
        }

        fn file(&self, name: &str) -> PathBuf {
            self.0.join(name)
        }

        fn write(&self, source: &str, cfg: &str) {
            std::fs::write(self.file("PathControls.tla"), source).expect("the module");
            std::fs::write(self.file("PathControls.cfg"), cfg).expect("the configuration");
        }

        fn run(
            &self,
            k_induction: Option<u32>,
            receipt: PathReceipt,
            trace: Option<PathBuf>,
        ) -> (Status, Row) {
            let mut request = CheckRequest::new(
                self.file("PathControls.tla"),
                self.file("PathControls.cfg"),
                Strategy::symbolic_path(vec![0, 2, 5], k_induction, receipt),
            );
            request.type_invariant = Some("TypeOK".to_owned());
            request.trace = trace;
            let mut printed = Vec::new();
            let outcome =
                check(&request, &mut |row| printed.push(row.clone())).expect("a valid request");
            let Outcome::Done(status) = outcome else {
                panic!("no row: {outcome:?}");
            };
            assert_eq!(printed.len(), 1, "{printed:?}");
            (status, printed.remove(0))
        }
    }

    impl Folder {
        /// The status and row of `bounds` and `k_induction` on the files.
        fn query(&self, bounds: Vec<u32>, k_induction: Option<u32>) -> (Status, Row) {
            let mut request = CheckRequest::new(
                self.file("PathControls.tla"),
                self.file("PathControls.cfg"),
                Strategy::symbolic_path(bounds, k_induction, PathReceipt::default()),
            );
            request.type_invariant = Some("TypeOK".to_owned());
            let mut printed = Vec::new();
            let outcome =
                check(&request, &mut |row| printed.push(row.clone())).expect("a valid request");
            assert_eq!(printed.len(), 1, "{printed:?}");
            let Outcome::Done(status) = outcome else {
                panic!("no row: {outcome:?}");
            };
            (status, printed.remove(0))
        }
    }

    impl Drop for Folder {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn text(row: &Row, key: &str) -> String {
        row.get(key)
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned()
    }

    fn int(json: Option<&Json>) -> u64 {
        json.and_then(Json::as_int)
            .and_then(|int| u64::try_from(int).ok())
            .expect("an integer")
    }

    fn reason(row: &Row) -> String {
        text(row, "reason")
    }

    fn verify(path: &Path) -> PathReceipt {
        PathReceipt::new(None, Some(path.to_owned()))
    }

    #[test]
    fn a_canceled_check_keeps_an_exact_prefix_and_a_new_check_clears_it() {
        use super::{Manager, Query, engine};
        use dive_symbolic::{Error, Limits};
        use std::sync::Arc;

        let folder = Folder::new("cancel-bounds");
        folder.write(SOURCE, CFG);
        let request = CheckRequest::new(
            folder.file("PathControls.tla"),
            folder.file("PathControls.cfg"),
            Strategy::symbolic_path(vec![1, 2, 5], None, PathReceipt::default()),
        );
        let input = super::export(&request, &request.revisions[0])
            .expect("input")
            .input;
        let progress = engine::Progress::default();
        let watcher = progress.clone();
        let limits = Limits::default()
            .with_path_progress(progress.clone())
            .with_cancel(Arc::new(move || watcher.completed().len() == 2));
        let mut manager = Manager::new(&limits).expect("manager");
        let query = Query {
            type_invariant: Some("TypeOK"),
            bounds: &[1, 2, 5],
            k_induction: None,
        };
        let result = engine::check(&mut manager, &input, &query, &limits, &mut || 0.0);
        assert!(matches!(result, Err(Error::Stopped(_))));
        assert_eq!(
            progress
                .completed()
                .iter()
                .map(|b| int(b.get("path_bound")))
                .collect::<Vec<_>>(),
            [1, 2]
        );
        let next = Limits::default().with_path_progress(progress.clone());
        let mut fresh = Manager::new(&next).expect("new manager");
        let query = Query {
            type_invariant: Some("UnknownName"),
            ..query
        };
        assert!(engine::check(&mut fresh, &input, &query, &next, &mut || 0.0).is_err());
        assert_eq!(progress.completed(), Vec::<Json>::new());
    }

    /// Stops the search at every poll after it has found a violation: in the
    /// search for an action property that the closing step breaks, and in the
    /// search for a smaller bound.
    #[test]
    fn a_stop_does_not_lose_a_temporal_violation() {
        use super::{Manager, Query, engine};
        use dive_symbolic::{Error, Limits, StopReason};
        use std::sync::Arc;
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

        let source = r"---- MODULE PathControls ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Near == [][x' > x - 4]_x
Up == [][x' > x]_x
Seven == <>(x = 7)
TypeOK == x \in 0..3
====
";
        let folder = Folder::new("held-violation");
        for (properties, bounds, interrupted) in [
            ("Near Seven", &[3][..], false),
            ("Near Seven", &[3], true),
            ("Seven", &[3, 4, 5], false),
            ("Seven", &[3, 4, 5], true),
            ("Up Seven", &[3], false),
            ("Up Seven", &[3], true),
        ] {
            folder.write(
                source,
                &format!("SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTIES {properties}\n"),
            );
            let mut request = CheckRequest::new(
                folder.file("PathControls.tla"),
                folder.file("PathControls.cfg"),
                Strategy::symbolic_path(bounds.to_vec(), None, PathReceipt::default()),
            );
            let progress = engine::Progress::default();
            request.budget.path_progress = Some(progress.clone());
            let input = super::export(&request, &request.revisions[0])
                .expect("input")
                .input;
            let query = Query {
                type_invariant: Some("TypeOK"),
                bounds,
                k_induction: None,
            };
            let mut stops = 0;
            for after in 0.. {
                let polls = Arc::new(AtomicUsize::new(0));
                let watcher = progress.clone();
                let limits = Limits::default()
                    .with_path_progress(progress.clone())
                    .with_cancel(Arc::new(move || {
                        watcher.holds() && polls.fetch_add(1, Ordering::Relaxed) >= after
                    }));
                let mut manager = Manager::new(&limits).expect("manager");
                let result = engine::check(&mut manager, &input, &query, &limits, &mut || 0.0);
                let Err(error) = result else {
                    assert!(!progress.holds());
                    break;
                };
                assert!(matches!(error, Error::Stopped(_)), "{error:?}");
                stops += 1;
                let bug = Error::Bug("a fault".to_owned());
                assert!(super::held(&request, &bug).is_none());
                assert!(progress.holds());
                // After an interrupt the caller's flag stays set.
                request.budget.cancel = Some(Arc::new(AtomicBool::new(interrupted)));
                let (stop, reason) = if interrupted {
                    (StopReason::Canceled, "interrupted")
                } else {
                    (StopReason::Budget("time limit".to_owned()), "time limit")
                };
                let row = super::held(&request, &Error::Stopped(stop));
                if properties == "Up Seven" {
                    // The loop is no counterexample: its last step breaks `Up`.
                    assert!(row.is_none(), "{row:?}");
                    continue;
                }
                let row = row.expect("the violation");
                assert_eq!(
                    row.get("verdict").and_then(Json::as_str),
                    Some("liveness-violation")
                );
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                assert_eq!(
                    row.get("search_stopped").and_then(Json::as_str),
                    Some(reason)
                );
            }
            assert!(stops > 0, "{properties}");
        }
    }

    #[test]
    fn a_confirmed_error_keeps_only_finished_bounds_of_the_final_layout() {
        let folder = Folder::new("partial-bounds");
        let source = r"---- MODULE PathControls ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 8
TypeOK == x \in 0..7
Safe == IF x=4 THEN 1 % (x - x) = 0 ELSE TRUE
====
";
        for cfg in [CFG.to_owned(), CFG.replace("TypeOK ", "")] {
            folder.write(source, &cfg);
            let request = CheckRequest::new(
                folder.file("PathControls.tla"),
                folder.file("PathControls.cfg"),
                Strategy::symbolic_path(vec![4, 2, 6, 1, 2], None, PathReceipt::default()),
            );
            let mut rows = Vec::new();
            let outcome = check(&request, &mut |row| rows.push(row.clone())).expect("valid check");
            assert!(
                matches!(outcome, Outcome::Done(Status::Violation)),
                "{rows:?}"
            );
            let [row] = rows.as_slice() else {
                panic!("expected one row: {rows:?}")
            };
            assert!(text(row, "reason").contains("modulus"), "{row:?}");
            assert_eq!(text(row, "verdict"), "evaluation-error");
            assert_eq!(int(row.get("tlc_exit_status")), 76);
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            let Some(Json::Array(bounds)) = row.get("completed_bounds") else {
                panic!("no progress: {row:?}")
            };
            let depths: Vec<_> = bounds.iter().map(|b| int(b.get("path_bound"))).collect();
            assert_eq!(depths, [1, 2], "{row:?}");
            assert!(bounds.iter().all(|b| int(b.get("admitted_states")) == 1));
            assert_eq!(row.get("model_proved"), Some(&Json::Bool(false)));
        }
        folder.write(&source.replace("x=4", "x=0"), CFG);
        let (status, row) = folder.query(vec![0, 1], None);
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert!(text(&row, "reason").contains("modulus"), "{row:?}");
        assert!(row.get("trace").is_none(), "{row:?}");
        assert!(row.get("completed_bounds").is_none(), "{row:?}");
    }

    #[test]
    fn bounds_receipts_and_refusals_follow_bounded_path() {
        let folder = Folder::new("controls");
        folder.write(SOURCE, CFG);
        let (status, row) = folder.run(None, PathReceipt::default(), None);
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe");
        assert_eq!(row.get("model_proved"), Some(&Json::Bool(false)));
        let Some(Json::Array(completed)) = row.get("completed_bounds") else {
            panic!("no completed bounds: {row:?}");
        };
        let admitted: Vec<u64> = completed
            .iter()
            .map(|bound| int(bound.get("admitted_states")))
            .collect();
        assert_eq!(admitted, [1, 1, 1]);
        assert_eq!(text(&row, "strategy"), "symbolic-path");
        assert_eq!(text(&row, "format"), "dive-symbolic-path-report-v1");
        assert_eq!(
            text(&row, "module"),
            folder.file("PathControls.tla").to_string_lossy()
        );
        assert_eq!(
            text(&row, "config"),
            folder.file("PathControls.cfg").to_string_lossy()
        );
        assert!(matches!(row.get("seconds"), Some(Json::Float(s)) if *s >= 0.0));

        let receipt = folder.file("path-receipt.json");
        let (status, row) =
            folder.run(Some(2), PathReceipt::new(Some(receipt.clone()), None), None);
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "verdict"), "induction-inconclusive");
        let induction = row.get("induction").expect("an induction step");
        assert_eq!(induction.get("base").and_then(Json::as_str), Some("unsat"));
        assert_eq!(induction.get("step").and_then(Json::as_str), Some("sat"));
        assert!(row.get("trace").is_none());
        let written = std::fs::read_to_string(&receipt).expect("a receipt");
        assert!(written.contains(formats::PATH_RECEIPT) && written.ends_with("}\n"));

        let (status, row) = folder.run(Some(2), verify(&receipt), None);
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(row.get("receipt_rechecked"), Some(&Json::Bool(true)));

        let forged = folder.file("forged-receipt.json");
        std::fs::write(
            &forged,
            written.replace("\"model_proved\": false", "\"model_proved\": true"),
        )
        .expect("a forged receipt");
        let (status, row) = folder.run(Some(2), verify(&forged), None);
        assert_eq!(status, Status::Unsupported);
        assert_eq!(
            reason(&row),
            "path receipt differs from freshly checked obligations"
        );
        let (_, row) = folder.run(Some(1), verify(&receipt), None);
        assert_eq!(reason(&row), "path receipt does not match the bound query");
        folder.write(SOURCE, &CFG.replace("TypeOK Safe", "TypeOK Weaker"));
        let (_, row) = folder.run(Some(2), verify(&receipt), None);
        assert_eq!(reason(&row), "path receipt does not match the bound query");
        folder.write(&SOURCE.replacen("x # 3", "x # 2", 1), CFG);
        let (_, row) = folder.run(Some(2), verify(&receipt), None);
        assert_eq!(reason(&row), "path receipt does not match the bound query");

        let (_, row) = folder.run(Some(2), verify(&folder.file("missing.json")), None);
        assert!(
            reason(&row).starts_with("[Errno 2] No such file or directory: '"),
            "{row:?}"
        );
        let broken = folder.file("broken.json");
        std::fs::write(&broken, "{").expect("a broken receipt");
        let (_, row) = folder.run(Some(2), verify(&broken), None);
        assert!(
            reason(&row).starts_with("unreadable path receipt: "),
            "{row:?}"
        );
    }

    #[test]
    fn a_violation_is_validated_at_its_path_depth() {
        let folder = Folder::new("violation");
        folder.write(
            &SOURCE.replace("x' = 0", "x' = 1"),
            &format!("{CFG}CONSTRAINT Admitted\n"),
        );
        let trace = folder.file("word.json");
        let (status, row) = folder.run(None, PathReceipt::default(), Some(trace.clone()));
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(int(row.get("path_depth")), 3);
        assert_eq!(
            row.get("ending").and_then(|ending| ending.get("name")),
            Some(&Json::from("Safe"))
        );
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        assert!(std::fs::read_to_string(&trace).is_ok_and(|text| text.contains("dive-trace")));
        // A counterexample is never a receipt.
        let receipt = folder.file("receipt.json");
        let (_, row) = folder.run(None, PathReceipt::new(Some(receipt.clone()), None), None);
        assert_eq!(text(&row, "verdict"), "invariant-violation");
        assert!(!receipt.exists());
    }

    /// Deadlock is checked unless the configuration says
    /// `CHECK_DEADLOCK FALSE`.
    const DEFAULT_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

    #[test]
    fn a_default_deadlock_is_found_and_validated() {
        let folder = Folder::new("deadlock");
        let stops = r"---- MODULE PathControls ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
TypeOK == x \in 0..2
====
";
        folder.write(stops, DEFAULT_CFG);
        let (status, row) = folder.query(vec![2], Some(2));
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(text(&row, "verdict"), "deadlock");
        assert_eq!(int(row.get("path_depth")), 2);
        assert_eq!(
            row.get("ending").and_then(|ending| ending.get("kind")),
            Some(&Json::from("deadlock"))
        );
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        assert_eq!(row.get("model_proved"), Some(&Json::Bool(false)));
        let (_, row) = folder.query(vec![1], None);
        assert_eq!(text(&row, "verdict"), "bounded-safe");

        folder.write(stops, &format!("{DEFAULT_CFG}CHECK_DEADLOCK FALSE\n"));
        let (status, row) = folder.query(vec![2], Some(2));
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), "inductive-safety");
    }

    #[test]
    fn an_unreachable_deadlock_defeats_only_the_induction_step() {
        let folder = Folder::new("unreachable-deadlock");
        let source = r"---- MODULE PathControls ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ x = 2 /\ x' = 0
        \/ x = 4 /\ x' = 3
TypeOK == x \in 0..4
====
";
        folder.write(source, DEFAULT_CFG);
        let (status, row) = folder.query(vec![3], Some(1));
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "verdict"), "induction-inconclusive");
        assert_eq!(row.get("model_proved"), Some(&Json::Bool(false)));
        let step = row.get("induction").expect("an induction step");
        assert_eq!(
            step.get("final_assignment")
                .and_then(|state| state.get("x")),
            Some(&Json::from(3_u64))
        );

        folder.write(source, &format!("{DEFAULT_CFG}CHECK_DEADLOCK FALSE\n"));
        let (_, row) = folder.query(vec![3], Some(1));
        assert_eq!(text(&row, "verdict"), "inductive-safety");
    }

    #[test]
    fn a_configuration_without_an_invariant_checks_deadlock() {
        let folder = Folder::new("deadlock-only");
        let check_cfg = || {
            let request = CheckRequest::new(
                folder.file("PathControls.tla"),
                folder.file("PathControls.cfg"),
                Strategy::symbolic_path(vec![5], None, PathReceipt::default()),
            );
            let mut printed = Vec::new();
            let outcome =
                check(&request, &mut |row| printed.push(row.clone())).expect("a valid request");
            let Outcome::Done(status) = outcome else {
                panic!("no row: {outcome:?}");
            };
            (status, printed.remove(0))
        };
        // `x` stays 0, or walks 0 to 3 and has no step there.
        let stuck = SOURCE.replace("x' = 0", "x' = 1");
        assert_ne!(stuck, SOURCE);
        for deadlock in ["", "CHECK_DEADLOCK TRUE\n"] {
            let cfg = format!("INIT Init\nNEXT Next\n{deadlock}");
            folder.write(SOURCE, &cfg);
            let (status, row) = check_cfg();
            assert_eq!(status, Status::Success, "{row:?}");
            assert_eq!(text(&row, "verdict"), "bounded-safe");
            folder.write(&stuck, &cfg);
            let (_, row) = check_cfg();
            assert_eq!(text(&row, "verdict"), "deadlock", "{row:?}");
        }
        folder.write(&stuck, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
        let (status, row) = check_cfg();
        assert_eq!(status, Status::Success, "{row:?}");
    }

    #[test]
    fn a_model_whose_initial_states_are_all_excluded_succeeds() {
        let folder = Folder::new("no-behavior");
        let source = r"---- MODULE PathControls ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
TypeOK == x \in 0..3
Above0 == x > 0
Not0 == x # 0
Partial == 1 \div x = 1
====
";
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
        let excluded = format!("{cfg}CONSTRAINT Above0\n");
        // `generated` counts Init witnesses, the repeated one too, as TLC does.
        for (init, generated) in [("x = 0", 1), ("x = 0 \\/ x = 0", 2)] {
            let source = source.replace("Init == x = 0", &format!("Init == {init}"));
            folder.write(&source, &excluded);
            for induction in [None, Some(1)] {
                let (status, row) = folder.query(vec![0, 2], induction);
                assert_eq!(status, Status::Success, "{row:?}");
                assert_eq!(text(&row, "verdict"), "success", "{row:?}");
                assert_eq!(int(row.get("distinct")), 0);
                assert_eq!(int(row.get("generated")), generated);
                assert_eq!(int(row.get("depth")), 1);
                assert_eq!(row.get("model_proved"), Some(&Json::Bool(true)));
            }
        }
        // One initial state survives, so executions exist.
        folder.write(
            &source.replace("Init == x = 0", r"Init == x \in 0..1"),
            &excluded,
        );
        let (_, row) = folder.query(vec![2], None);
        assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
        // An excluded initial state still has its invariants checked.
        folder.write(source, &format!("{excluded}INVARIANT Not0\n"));
        let (status, row) = folder.query(vec![2], None);
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(text(&row, "verdict"), "invariant-violation");
        // A constraint that cannot be evaluated excludes nothing by proof.
        folder.write(source, &format!("{cfg}CONSTRAINT Partial\n"));
        let (status, row) = folder.query(vec![2], None);
        assert_ne!(status, Status::Success, "{row:?}");
    }

    #[test]
    fn short_executions_and_proved_induction() {
        let folder = Folder::new("short");
        folder.write(&SOURCE.replace("x' = 0", r"x' = 0 /\ FALSE"), CFG);
        let (status, row) = folder.run(None, PathReceipt::default(), None);
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), "executions-too-short");
        let Some(Json::Array(completed)) = row.get("completed_bounds") else {
            panic!("no completed bounds: {row:?}");
        };
        let executions: Vec<&str> = completed
            .iter()
            .filter_map(|bound| bound.get("executions").and_then(Json::as_str))
            .collect();
        assert_eq!(executions, ["sat", "unsat", "unsat"]);

        folder.write(&SOURCE.replace("x \\in 1..2", "x = 1"), CFG);
        let (_, row) = folder.run(Some(2), PathReceipt::default(), None);
        assert_eq!(text(&row, "verdict"), "inductive-safety");
        assert_eq!(row.get("model_proved"), Some(&Json::Bool(true)));
    }

    #[test]
    fn symmetric_layers_count_labeled_states_and_validate_the_path() {
        let folder = Folder::new("symmetry");
        let fixtures =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/symbolic/fixtures");
        let request = CheckRequest::new(
            fixtures.join("ReplayTiny.tla"),
            fixtures.join("ReplayTiny.cfg"),
            Strategy::symbolic_path(vec![1], None, PathReceipt::default()),
        );
        let mut printed = Vec::new();
        let outcome = check(&request, &mut |row| printed.push(row.clone()));
        assert_eq!(outcome, Ok(Outcome::Done(Status::Success)), "{printed:?}");
        let Some(Json::Array(bounds)) = printed[0].get("completed_bounds") else {
            panic!("{printed:?}");
        };
        assert_eq!(bounds[0].get("admitted_states"), Some(&Json::from(3_u64)));
        let source = std::fs::read_to_string(fixtures.join("ReplayTiny.tla"))
            .expect("source")
            .replace("ReplayTiny", "PathControls")
            .replace("TypeInvariant", "TypeOK");
        let config = std::fs::read_to_string(fixtures.join("ReplayTiny.cfg"))
            .expect("config")
            .replace("TypeInvariant", "TypeOK");
        folder.write(&source, &config);
        let receipt = folder.file("symmetric-receipt.json");
        let (status, row) = folder.run(None, PathReceipt::new(Some(receipt.clone()), None), None);
        assert_eq!(status, Status::Success, "{row:?}");
        let (status, row) = folder.run(None, verify(&receipt), None);
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(row.get("receipt_rechecked"), Some(&Json::Bool(true)));
        folder.write(&source, &config.replace("TypeOK", "TypeOK NeverDone"));
        let (status, row) = folder.run(None, PathReceipt::default(), None);
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("path_depth"), Some(&Json::from(2_u64)));
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    }

    #[test]
    fn symmetric_tuple_values_keep_all_labels_and_refuse_asymmetry() {
        let folder = Folder::new("tuple-symmetry");
        let source = r"---- MODULE PathControls ----
EXTENDS Naturals, TLC
CONSTANT P, First
VARIABLES q, x
Perms == Permutations(P)
TypeOK == q \in P \X {1,2} /\ x \in 0..2
Init == q \in P \X {1,2} /\ x = 0
Next == \E a \in P : q' = <<a,3-q[2]>> /\ x<2 /\ x' = x+1
Bad == x # 2
Asym == q[1] # First
====
";
        let cfg = "CONSTANTS P = {p1,p2,p3} First = p1\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
        folder.write(source, cfg);
        let (status, row) = folder.query(vec![0, 1, 2], None);
        assert_eq!(status, Status::Success, "{row:?}");
        let Some(Json::Array(bounds)) = row.get("completed_bounds") else {
            panic!("{row:?}");
        };
        let admitted: Vec<_> = bounds
            .iter()
            .map(|bound| int(bound.get("admitted_states")))
            .collect();
        assert_eq!(admitted, [6, 6, 6]);
        folder.write(source, &format!("{cfg}INVARIANT Bad\n"));
        let (status, row) = folder.query(vec![2], None);
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("path_depth"), Some(&Json::from(2_u64)));
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        folder.write(source, &format!("{cfg}INVARIANT Asym\n"));
        let (status, row) = folder.query(vec![2], None);
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(reason(&row), "asymmetric Init, constraint or invariant");
    }

    #[test]
    fn refusals_before_binding_name_the_configuration() {
        let folder = Folder::new("refusals");
        // x = 2 is admitted and steps to 3, outside the layout and against
        // `TypeOK`: the inferred layout reports it (#2024).
        folder.write(
            &SOURCE
                .replace("x' = 0", "x' = 1")
                .replace("x \\in 0..3", "x \\in 0..2"),
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
        );
        let (status, row) = folder.run(None, PathReceipt::default(), None);
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(text(&row, "layout"), "inferred", "{row:?}");
        std::fs::remove_file(folder.file("PathControls.tla")).expect("the module");
        let (_, row) = folder.run(None, PathReceipt::default(), None);
        assert!(
            reason(&row).starts_with("[Errno 2] No such file or directory: '"),
            "{row:?}"
        );
    }

    #[test]
    fn an_oversized_or_endless_receipt_is_refused_without_reading_it_whole() {
        let folder = Folder::new("oversized");
        folder.write(SOURCE, CFG);
        let limit = "path receipt exceeds the file limit";
        // One byte over the limit, as a sparse file.
        let large = folder.file("large.json");
        std::fs::File::create(&large)
            .and_then(|file| {
                file.set_len(u64::try_from(dive_symbolic::predicate::MAX_BYTES + 1).unwrap_or(0))
            })
            .expect("a sparse receipt");
        let (status, row) = folder.run(Some(2), verify(&large), None);
        assert_eq!(status, Status::Unsupported);
        assert_eq!(reason(&row), limit);
        // An endless file: the read stops one byte past the limit, so this
        // returns at all only because the read is bounded.
        let endless = Path::new("/dev/zero");
        if endless.exists() {
            assert_eq!(
                super::read_receipt_file(endless).map_err(|error| error.to_string()),
                Err(limit.to_owned())
            );
            let (status, row) = folder.run(Some(2), verify(endless), None);
            assert_eq!(status, Status::Unsupported);
            assert_eq!(reason(&row), limit);
        }
    }

    #[test]
    fn a_deadline_stops_the_check() {
        let folder = Folder::new("deadline");
        folder.write(SOURCE, CFG);
        let mut request = CheckRequest::new(
            folder.file("PathControls.tla"),
            folder.file("PathControls.cfg"),
            Strategy::symbolic_path(vec![0, 2, 5], None, PathReceipt::default()),
        );
        request.type_invariant = Some("TypeOK".to_owned());
        request.budget.time_limit = Some(std::time::Duration::from_nanos(1));
        let mut printed = Vec::new();
        let outcome = check(&request, &mut |row| printed.push(row.clone()));
        assert_eq!(outcome, Ok(Outcome::Done(Status::Stopped)));
        assert_eq!(reason(&printed[0]), "time limit");
        assert_eq!(
            text(&printed[0], "format"),
            "dive-symbolic-terminal-report-v1"
        );
        assert!(matches!(printed[0].get("seconds"), Some(Json::Float(s)) if *s >= 0.0));
    }
}
