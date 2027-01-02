//! The entry points of a symbolic check and the dispatch to its strategy.
//!
//! The dispatch in [`check`] names one file per strategy; a slice that ports
//! a strategy fills that file and leaves this one alone. The option rules
//! are in [`usage`](super::usage).

use std::sync::Arc;
use std::time::Instant;

use super::VIEW_OBLIGATION;
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::{
    Constant, Error, Flow, InputFormat, Json, Options, Profile, Row, Session, SymbolicInput,
};
use dive_symbolic::{StopReason, formats};
use serde_json::Value;

use super::budget::{self, Ended, Output};
use super::request::{
    Budget, CheckOptions, CheckRequest, Fallback, Mode, Outcome, Status, Strategy, UsageError,
};
use super::{Flags, constants, files, strategy, usage};

/// Version the public row after the strategy and supervisor have finished
/// assembling it. A stop can happen before a strategy even sees the request.
fn version(row: &mut Row, result_format: &str) {
    if row.get("format").is_none() {
        let format = match row.get("verdict").and_then(Json::as_str) {
            Some("unsupported" | "stopped" | "error") => formats::TERMINAL_REPORT,
            _ => result_format,
        };
        row.insert("format", format);
    }
}

fn describe(row: &mut Row, request: &CheckRequest, seconds: f64) {
    if let Some(seed) = request.simulation_seed {
        row.insert("seed", seed).insert("model_proved", false);
    }
    if row.get("format").is_some() {
        return;
    }
    let format = match request.strategy {
        Strategy::SymbolicPath { .. } => formats::PATH_REPORT,
        Strategy::Smt { .. } => formats::SMT_REPORT,
        _ => formats::REPORT,
    };
    version(row, format);
    if matches!(
        request.strategy,
        Strategy::SymbolicPath { .. } | Strategy::Smt { .. }
    ) && let Some(revision) = request.revisions.first()
    {
        use strategy::symbolic::python_path;
        row.insert("module", python_path(&revision.module))
            .insert("config", python_path(&revision.config))
            .seconds(seconds);
    }
}

/// Runs a symbolic check.
///
/// Every result row goes to `rows` as it is produced; the command line
/// prints each as one line of JSON ([`Row::dumps`]). An engine refusal,
/// stop or failure is a row too, and the outcome carries its status.
///
/// The strategy runs on a thread of its own while this one watches the
/// budget (`check.py`'s supervisor): at the time limit, when the cancel
/// flag is set, or when the process has grown by more than `max_memory`,
/// the check ends at once as [`Status::Stopped`] with a `time limit`,
/// `interrupted` or `memory exhausted` row, after the rows delivered
/// before it. Once the last row is delivered the outcome is its own, and no
/// later stop adds a row. The compiled strategy publishes its trace file after the
/// supervisor accepts the terminal finding.
///
/// ```
/// use dive_api::symbolic::{self, CheckRequest, Json, Outcome, Status, Strategy};
///
/// let request = CheckRequest::new("Spec.tla".into(), "Spec.cfg".into(), Strategy::occupancy(None));
/// let mut reasons = Vec::new();
/// let outcome = symbolic::check(&request, &mut |row| reasons.extend(row.get("reason").cloned()))?;
/// assert_eq!(outcome, Outcome::Done(Status::Unsupported));
/// assert!(matches!(
///     reasons.as_slice(),
///     [Json::Str(reason)] if reason.starts_with("bound exporter: ")
/// ));
/// # Ok::<(), symbolic::UsageError>(())
/// ```
///
/// # Errors
///
/// A [`UsageError`] when the request combines options the checker does not
/// accept together, or when a file it writes is another file it writes or
/// one it reads. No row is delivered.
pub fn check(request: &CheckRequest, rows: &mut dyn FnMut(&Row)) -> Result<Outcome, UsageError> {
    run_check(request, rows, None)
}

/// Runs [`check`] with a separate progress stream. On the caller's thread,
/// `progress` receives one line without its newline every thirty seconds.
/// The line can include the last sampled layer and resident memory. It
/// never carries a verdict and is separate from the result rows.
///
/// ~~~
/// use dive_api::symbolic::{self, CheckRequest, Strategy};
/// let request = CheckRequest::new("Model.tla".into(), "Model.cfg".into(), Strategy::Symbolic);
/// let outcome = symbolic::check_with_progress(&request, &mut |_| {}, &mut |line| {
///     eprintln!("{line}");
/// })?;
/// # Ok::<(), symbolic::UsageError>(())
/// ~~~
///
/// # Errors
/// As [`check`].
pub fn check_with_progress(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
    progress: &mut dyn FnMut(&str),
) -> Result<Outcome, UsageError> {
    run_check(request, rows, Some(progress))
}

fn run_check(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
    progress: Option<&mut dyn FnMut(&str)>,
) -> Result<Outcome, UsageError> {
    request.validate()?;
    files::separate_paths(request)?;
    // Predicates that cannot stand in for the configured ones are a usage
    // error. A file that cannot be read is the strategy's to report.
    for revision in &request.revisions {
        if let Err(error) = revision.config_bytes()
            && error.kind() == std::io::ErrorKind::InvalidInput
        {
            return Err(UsageError::new(error.to_string()));
        }
    }
    let mut run_dir = request
        .run_dir
        .as_deref()
        .map(|dir| {
            let profile = match request.profile() {
                super::Profile::Tlc => dive_eval::Profile::Tlc,
                super::Profile::Default => dive_eval::Profile::Dive,
            };
            super::run_dir::RunDir::new(dir, profile)
        })
        .transpose()
        .map_err(UsageError::new)?;
    // Every row names the profile, as Core's report does in
    // `options.profile`.
    let started = Instant::now();
    let profile = request.profile().as_str();
    let not_applied = not_applied(request);
    let outer = rows;
    let rows = &mut |row: &Row| {
        let mut row = row.clone();
        describe(&mut row, request, started.elapsed().as_secs_f64());
        request.guidance.describe(&mut row);
        row.insert("profile", profile);
        hide_view_obligation(&mut row);
        if !not_applied.is_empty() {
            let mut names: Vec<_> = not_applied.iter().map(|name| Json::from(*name)).collect();
            if let Some(Json::Array(extra)) = row.get("not_applied") {
                names.extend(extra.iter().cloned());
            }
            row.insert("not_applied", Json::Array(names));
        }
        if let Some(run_dir) = &mut run_dir {
            run_dir.record(request, &mut row);
        }
        outer(&row);
    };
    if let Some(name) = &request.const_init {
        return super::family::check(request, name, rows);
    }
    if let Some(reason) = request
        .revisions
        .iter()
        .find_map(|revision| super::dropped_fairness(revision, request.profile()))
    {
        let error = Error::refusal(reason);
        rows(&Row::terminal(&error));
        return Ok(Outcome::Done(error.status()));
    }
    let fallback = Fallback::default();
    let mut request = request.clone();
    request.budget.fallback = Arc::clone(&fallback);
    if matches!(request.strategy, Strategy::SymbolicPath { .. }) {
        request.budget.path_progress = Some(dive_symbolic::path::Progress::default());
        if progress.is_some() {
            request.budget.search_progress = Some(dive_symbolic::search::Progress::default());
        }
    } else if matches!(
        request.strategy,
        Strategy::Symbolic | Strategy::Compiled { .. }
    ) && request.mode == Mode::Search
        && request.verify_predicate.is_none()
    {
        request.budget.search_progress = Some(dive_symbolic::search::Progress::default());
    }
    let result = budget::supervise(&request, rows, progress, dispatch).map(|ended| match ended {
        Ended::Answered(status) => Outcome::Done(status),
        Ended::Returned(Finished::Ordinary(outcome)) => outcome,
        Ended::Returned(Finished::Compiled(completion)) => completion.deliver(rows),
    });
    Ok(result.unwrap_or_else(|error| {
        if let Some(status) = report_held(&fallback, &error, rows) {
            return Outcome::Done(status);
        }
        if let Some(row) = strategy::path::held(&request, &error) {
            rows(&row);
            return Outcome::Done(Status::Violation);
        }
        rows(&unfinished(&request, &error));
        Outcome::Done(error.status())
    }))
}

/// The last row of a check that `error` ended, with what it had answered.
fn unfinished(request: &CheckRequest, error: &Error) -> Row {
    let mut row = Row::terminal(error);
    if matches!(error.status(), Status::Stopped | Status::Unsupported)
        && let Some(progress) = &request.budget.path_progress
    {
        let completed = progress.completed();
        if !completed.is_empty() {
            row.insert("completed_bounds", Json::Array(completed))
                .insert("model_proved", false);
        }
    }
    if matches!(error.status(), Status::Stopped | Status::Unsupported)
        && !matches!(request.strategy, Strategy::SymbolicPath { .. })
        && let Some(progress) = &request.budget.search_progress
        && let Some(sample) = progress.latest()
    {
        row.insert("progress", sample);
    }
    row
}

/// Delivers the finding held in `fallback` if `error` is a time or memory
/// stop, and returns its status. An interrupt and every other error stand.
fn report_held(fallback: &Fallback, error: &Error, rows: &mut dyn FnMut(&Row)) -> Option<Status> {
    let Error::Stopped(reason @ (StopReason::Budget(_) | StopReason::NodeBudget { .. })) = error
    else {
        return None;
    };
    let mut held = fallback
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .take()?;
    if let Some((path, bytes)) = &held.trace_file
        && let Err(failure) = files::write_atomic(path, bytes)
    {
        let failure = Error::refusal(failure.to_string());
        rows(&Row::terminal(&failure));
        return Some(failure.status());
    }
    held.row.insert("core_search_stopped", reason.to_string());
    rows(&held.row);
    Some(Status::Violation)
}

/// Takes the obligation that evaluates a `VIEW` out of the row's invariants.
fn hide_view_obligation(row: &mut Row) {
    if let Some(Json::Array(names)) = row.get("invariants") {
        let mut names = names.clone();
        names.retain(|name| *name != Json::from(VIEW_OBLIGATION));
        row.insert("invariants", Json::Array(names));
    }
}

/// The configuration statements a check accepts and does not apply, so
/// every row can name them. `ALIAS` changes how TLC prints a
/// counterexample and nothing it checks; the rows hold the states
/// themselves. `VIEW` makes TLC identify states by less than their values,
/// and can hide a violation from it; the check visits every state (D-067).
/// `SYMMETRY` can hide the violation of a property in the same way (D-005).
/// A file that cannot be read or parsed is reported by the
/// strategy.
fn not_applied(request: &CheckRequest) -> Vec<&'static str> {
    let (reading, _) = super::profile_options(request.profile());
    let configs: Vec<_> = request
        .revisions
        .iter()
        .filter_map(|revision| std::fs::read_to_string(&revision.config).ok())
        .filter_map(|text| dive_config::parse_with(&text, reading).into_config())
        .collect();
    let mut names = Vec::new();
    if configs.iter().any(|config| config.alias.is_some()) {
        names.push("ALIAS");
    }
    // The TLC profile refuses `VIEW`, so it applies to no row there.
    if request.profile() != Profile::Tlc && configs.iter().any(|config| config.view.is_some()) {
        names.push("VIEW");
    }
    // With a property, a path search keeps the states a symmetry folds.
    let dropped = |config: &dive_config::ModelConfig| {
        config.symmetry.is_some() && !config.properties.is_empty()
    };
    if matches!(request.strategy, Strategy::SymbolicPath { .. }) && configs.iter().any(dropped) {
        names.push("SYMMETRY");
    }
    names
}

enum Finished {
    Ordinary(Outcome),
    Compiled(strategy::compiled::Completion),
}

/// The strategy of `request`, run on the thread [`budget::supervise`]
/// starts.
fn dispatch(request: &CheckRequest, out: Output<'_>) -> Result<Finished, Error> {
    if request.induction_names.is_some() {
        return strategy::induction::run(request, out).map(Finished::Ordinary);
    }
    if let Some(outcome) = constants::run(request, out) {
        return Ok(Finished::Ordinary(outcome));
    }
    match (&request.strategy, &request.mode) {
        (Strategy::Auto { .. }, _) => strategy::auto::run(request, out),
        (Strategy::Symbolic, Mode::PropertyProof { .. }) => strategy::property::run(request, out),
        (Strategy::Symbolic, _) => strategy::symbolic::run(request, out),
        (Strategy::Occupancy { .. }, _) => strategy::occupancy::run(request, out),
        (Strategy::Compiled { .. }, _) => {
            return strategy::compiled::run(request).map(Finished::Compiled);
        }
        (Strategy::FiniteInduction, _) => strategy::finite_induction::run(request, out),
        (Strategy::SymbolicPath { .. }, _) => strategy::path::run(request, out),
        (Strategy::Smt { .. }, _) => strategy::smt::run(request, out),
    }
    .map(Finished::Ordinary)
}

/// Checks an already-bound safety document in memory. This entry point can
/// establish reachability counts and proofs. When the engine finds a
/// counterexample candidate, use [`check`] with the original sources for
/// independent replay. The bound document alone yields a named refusal.
/// Constants and overrides use the same JSON depth limit as symbolic files.
///
/// ```
/// use dive_api::symbolic::{self, CheckOptions, InputFormat, Profile, Status};
/// let analysis = dive_api::dive_sema::analyze_source(
///     "Flag.tla",
///     "---- MODULE Flag ----\nVARIABLE on\nTypeInvariant == on \\in {\"no\", \"yes\"}\n\
///      Init == on = \"no\"\nNext == on' = IF on = \"no\" THEN \"yes\" ELSE \"no\"\n====\n",
///     &dive_api::dive_sema::Options::default(),
/// );
/// let input = symbolic::export(&analysis, "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n", InputFormat::Safety, Profile::Default)?;
/// let (status, row) = symbolic::check_input(&input, &CheckOptions::default());
/// assert_eq!(status, Status::Success);
/// assert_eq!(row.get("distinct"), Some(&symbolic::Json::from(2_u64)));
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[must_use]
pub fn check_input(input: &SymbolicInput, options: &CheckOptions) -> (Status, Row) {
    let mut answer = Row::new();
    let mut keep = |row: &Row| answer = row.clone();
    let ended = budget::supervise_job(options.budget.clone(), &mut keep, None, || {
        let input = on_engine_stack(|| {
            validate_input(input)?;
            Ok::<_, Error>(input.clone())
        })??;
        let options = options.clone();
        Ok(move |budget, out: Output<'_>| {
            let (status, row) = on_engine_stack(|| in_memory(&input, &options, &budget))??;
            out.answer(row, status);
            Ok(status)
        })
    });
    let (status, mut row) = match ended {
        Ok(Ended::Answered(status) | Ended::Returned(status)) => (status, answer),
        Err(error) => (error.status(), Row::terminal(&error)),
    };
    version(&mut row, formats::REPORT);
    (status, row)
}

fn in_memory(
    input: &SymbolicInput,
    request: &CheckOptions,
    budget: &Budget,
) -> Result<(Status, Row), Error> {
    let flags = Flags {
        property_proof: match &request.mode {
            Mode::PropertyProof { property } => Some(property.clone()),
            _ => None,
        },
        refine_domains: request.refine_domains,
        prove_inductive: request.mode == Mode::ProveInductive,
        order_by_path: request.ablation.order_by_path,
        single_partition: request.ablation.single_partition,
        ..Flags::default()
    };
    usage(&flags).map_err(|error| Error::refusal(error.to_string()))?;
    if request.refine_domains && request.mode != Mode::Search {
        return Err(Error::refusal(strategy::symbolic::REFINE_ONLY));
    }
    let watch = budget::limits(budget)?;
    let mut options = Options::default();
    options.mode = request.mode.clone();
    options.type_invariant.clone_from(&request.type_invariant);
    options.refine_domains = request.refine_domains;
    options.order_by_path = request.ablation.order_by_path;
    options.single_partition = request.ablation.single_partition;
    options.image_threads = budget.image_threads;
    let mut session = Session::new(watch.limits().clone());
    let step = session
        .step(input, &options)
        .map_err(|error| watch.reason(error))?;
    if step.finding.is_some() {
        return Err(Error::refusal(
            "in-memory counterexample validation requires the original sources",
        ));
    }
    let status = match step.flow {
        Flow::Continue => session.finish(),
        Flow::Stop(status) => status,
    };
    Ok((status, step.row))
}

fn validate_input(input: &SymbolicInput) -> Result<(), Error> {
    if input.format != InputFormat::Safety {
        return Err(Error::refusal(
            "in-memory checking requires a bound safety document",
        ));
    }
    dive_eval::validate_ir(&input.ir).map_err(|error| Error::refusal(error.to_string()))?;
    let predicates = [input.init, input.next]
        .into_iter()
        .chain(input.constraints.iter().copied())
        .chain(
            input
                .assumptions
                .iter()
                .chain(&input.invariants)
                .map(|entry| entry.expr),
        );
    if predicates
        .into_iter()
        .any(|id| id.index() >= input.ir.nodes().len())
    {
        return Err(Error::refusal(
            "in-memory predicate does not belong to its IR",
        ));
    }
    if input
        .overrides
        .keys()
        .any(|id| id.index() >= input.ir.defs().len())
    {
        return Err(Error::refusal(
            "in-memory override does not belong to its IR",
        ));
    }
    if input.constants.len() != input.ir.consts().len() || input.step_properties.is_some() {
        return Err(Error::refusal(
            "in-memory bindings do not describe a safety question",
        ));
    }
    let constants = input
        .constants
        .iter()
        .filter_map(|constant| match constant {
            Constant::Value(value) => Some(value),
            Constant::Unbound { .. } => None,
        });
    if constants
        .chain(input.overrides.values())
        .any(|value| !bounded_nesting(value, files::MAX_DEPTH))
    {
        return Err(Error::refusal(files::TOO_DEEP));
    }
    Ok(())
}

fn bounded_nesting(value: &Value, remaining: usize) -> bool {
    match value {
        Value::Array(items) => {
            remaining > 0 && items.iter().all(|v| bounded_nesting(v, remaining - 1))
        }
        Value::Object(items) => {
            remaining > 0 && items.values().all(|v| bounded_nesting(v, remaining - 1))
        }
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::{CheckRequest, Error, Row, Strategy, describe};
    use crate::symbolic::PathReceipt;

    /// Starts with one process set, so with one class of `n` states, and
    /// reaches every subset.
    const SET: &str = r"---- MODULE Set ----
EXTENDS TLC
CONSTANT P
VARIABLE on
TypeOK == on \in [P -> BOOLEAN]
Init == \E p \in P : on = [q \in P |-> q = p]
Next == \E p \in P : on' = [on EXCEPT ![p] = ~on[p]]
Perms == Permutations(P)
====
";

    /// The first sample of a search, and its final count.
    fn sampled(
        name: &str,
        processes: &str,
        symmetry: &str,
        strategy: Strategy,
        refine: bool,
    ) -> Result<(Row, Row), Box<dyn std::error::Error>> {
        let folder =
            std::env::temp_dir().join(format!("dive-progress-unit-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&folder)?;
        let (module, config) = (folder.join("Set.tla"), folder.join("Set.cfg"));
        std::fs::write(&module, SET)?;
        std::fs::write(
            &config,
            format!(
                "CONSTANT P = {{{processes}}}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n{symmetry}"
            ),
        )?;
        let mut request = CheckRequest::new(module, config, strategy);
        request.refine_domains = refine;
        let progress = dive_symbolic::search::Progress::default();
        request.budget.search_progress = Some(progress.clone());
        let mut rows = Vec::new();
        let mut keep = |row: &Row| rows.push(row.clone());
        let finished = super::budget::supervise(&request, &mut keep, None, super::dispatch)?;
        if let super::Ended::Returned(super::Finished::Compiled(completion)) = finished {
            completion.deliver(&mut keep);
        }
        std::fs::remove_dir_all(&folder)?;
        let last = rows.pop().ok_or("no row")?;
        let mut sample = Row::new();
        for key in ["depth", "admitted_states", "unit"] {
            let latest = progress.latest().ok_or("no sample")?;
            if let Some(value) = latest.get(key) {
                sample.insert(key, value.clone());
            }
        }
        Ok((sample, last))
    }

    #[test]
    fn a_progress_sample_names_what_it_counts_under_symmetry()
    -> Result<(), Box<dyn std::error::Error>> {
        let symmetric = "SYMMETRY Perms\n";
        let compiled = || Strategy::Compiled { workers: 1 };
        // The first layer has one class, of as many states as processes.
        for (name, processes, symmetry, strategy, refine, first, unit, distinct) in [
            (
                "plain",
                "a, b, c",
                "",
                Strategy::Symbolic,
                false,
                3_u64,
                None,
                8_u64,
            ),
            (
                "whole",
                "a, b, c",
                symmetric,
                Strategy::Symbolic,
                false,
                3,
                Some("states"),
                4,
            ),
            (
                "refined",
                "a, b, c",
                symmetric,
                Strategy::Symbolic,
                true,
                3,
                Some("states"),
                4,
            ),
            (
                "reduced",
                "a, b, c, d",
                symmetric,
                Strategy::Symbolic,
                false,
                1,
                Some("classes"),
                5,
            ),
            (
                "compiled",
                "a, b, c",
                symmetric,
                compiled(),
                false,
                1,
                Some("classes"),
                4,
            ),
            ("packed", "a, b, c", "", compiled(), false, 3, None, 8),
        ] {
            let (sample, row) = sampled(name, processes, symmetry, strategy, refine)?;
            assert_eq!(
                row.get("distinct"),
                Some(&distinct.into()),
                "{name}: {row:?}"
            );
            assert_eq!(
                sample.get("unit"),
                unit.map(super::Json::from).as_ref(),
                "{name}"
            );
            // A slow run may have been sampled again in a later layer.
            if sample.get("depth") == Some(&1_u64.into()) {
                assert_eq!(sample.get("admitted_states"), Some(&first.into()), "{name}");
            }
        }
        Ok(())
    }

    #[test]
    fn query_versions_and_source_fields_are_stable() -> Result<(), Error> {
        for (strategy, result) in [
            (
                Strategy::symbolic_path(vec![1], None, PathReceipt::default()),
                "dive-symbolic-path-report-v1",
            ),
            (Strategy::smt(Some(1), None), "dive-smt-report-v1"),
        ] {
            let request = CheckRequest::new("M.tla".into(), "M.cfg".into(), strategy);
            let mut row = Row::new();
            row.insert("verdict", "bounded-safe");
            describe(&mut row, &request, 0.125);
            assert_eq!(
                row.dumps()?,
                format!(
                    r#"{{"verdict": "bounded-safe", "format": "{result}", "module": "M.tla", "config": "M.cfg", "seconds": 0.125}}"#
                )
            );
            let mut refusal = Row::terminal(&Error::refusal("no layout"));
            describe(&mut refusal, &request, 0.125);
            assert_eq!(
                refusal.dumps()?,
                r#"{"verdict": "unsupported", "reason": "no layout", "format": "dive-symbolic-terminal-report-v1", "module": "M.tla", "config": "M.cfg", "seconds": 0.125}"#
            );
        }
        Ok(())
    }
}
