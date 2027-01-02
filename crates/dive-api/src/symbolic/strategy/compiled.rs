//! Exact packed search: `--strategy compiled`.
//!
//! Exports the module, binds it on at most 512 state bits, lowers it to a
//! packed program and searches that on a dense bitset, all in process: no
//! compiler is needed at run time (#1411). A violation of one invariant on
//! its first failing layer gets its word from the packed witness pass; a
//! deadlock, or several findings on one layer, asks Core for the word
//! ([`core_search::core_witness`]), unless the model has temporal properties:
//! Core would check those too, so the packed pass takes a finding in the
//! order of `--strategy symbolic`. A search that finds nothing goes on to the
//! temporal properties, over the graph it reached ([`Explicit`]). Every word is replayed in
//! the request's profile ([`Replay::of`]) before it is reported.
//!
//! The whole check runs on the engine's stack ([`on_engine_stack`]) and
//! delivers one row. A stop of the deadline or the cancel flag is the
//! supervisor's bare row, as `check.py` prints it; any other refusal, stop
//! or error is the worker's row, with the report's envelope.
//! The supervisor accepts the terminal result before the caller publishes
//! the staged trace and delivers that row.
//!
//! Ported from `scripts/symbolic/compiled.py`.

use std::cell::Cell;
use std::sync::Arc;
use std::time::Instant;

use dive_symbolic::bdd::Manager;
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::model::Cx;
use dive_symbolic::packed::checked::CheckedProgram;
use dive_symbolic::packed::lower::{CHECKED_NODE_LIMIT, NODE_LIMIT};
use dive_symbolic::packed::search::{Failed, Outcome as Found, PropertyFinding, Violation};
use dive_symbolic::packed::witness::Target;
use dive_symbolic::packed::word::{Packed, Wide};
use dive_symbolic::packed::{graph, lower};

use dive_symbolic::path::INFERRED_LAYOUT;
use dive_symbolic::report::Ending;
use dive_symbolic::temporal::{self, Explicit};
use dive_symbolic::witness::Trace;
use dive_symbolic::{
    Ahead, Error, InputFormat, Json, LAYOUT_TRIALS, Limits, Row, Status, StopReason, Unanswered,
    formats, over_packed_layouts, over_reached_packed_layouts, pyjson,
};

use super::super::budget::{self, Watch};
use super::super::request::{CheckRequest, Outcome, Replay, Revision, Strategy};
use super::super::{Applies, BoundInput, core_search, files, read_and_bind, startup, validate};
use super::symbolic::{FRONTEND, python_path};

/// The `strategy` of every row.
const STRATEGY: &str = "compiled";

/// `compiled.py`'s error when the validator rejects a word.
const NOT_VALIDATED: &str =
    "RuntimeError: independent trace replay did not validate the compiled finding";

/// `compiled.py`'s error when the witness pass returns a path of another
/// length than the layer the search reported.
const OTHER_LAYER: &str =
    "RuntimeError: compiled witness search returned a path at a different layer";

/// The row of a check before its envelope, its status and its staged trace.
type Checked = (Row, Status, Option<files::TraceStage>);

/// The compiled worker's single result and any staged counterexample file.
pub(in crate::symbolic) struct Completion {
    row: Row,
    status: Status,
    trace: Option<files::TraceStage>,
    module: String,
    config: String,
    seconds: f64,
}

impl Completion {
    /// Commits the trace and delivers the row after the supervisor accepts the result.
    pub(in crate::symbolic) fn deliver(mut self, rows: &mut dyn FnMut(&Row)) -> Outcome {
        if let Some(trace) = self.trace
            && let Err(error) = trace.commit()
        {
            let error = trace_io(&error);
            self.row = failure(&error);
            self.status = error.status();
        }
        self.row
            .insert("format", formats::REPORT)
            .insert("strategy", STRATEGY)
            .insert("module", self.module)
            .insert("config", self.config)
            .seconds(self.seconds);
        rows(&self.row);
        Outcome::Done(self.status)
    }
}

/// Runs the strategy and prepares its terminal result.
pub(in crate::symbolic) fn run(request: &CheckRequest) -> Result<Completion, Error> {
    let started = Instant::now();
    let Strategy::Compiled { workers } = request.strategy else {
        return Err(Error::Bug(
            "the compiled strategy ran another strategy's request".to_owned(),
        ));
    };
    let revision = request
        .revisions
        .first()
        .ok_or_else(|| Error::Bug("a compiled check without a revision".to_owned()))?;
    let watch = budget::limits(&request.budget)?;
    let checked = on_engine_stack(|| check(request, revision, workers, &watch))
        .and_then(|checked| checked)
        .and_then(|checked| {
            // The supervisor stops a worker that is still validating.
            watch.limits().check()?;
            Ok(checked)
        });
    let (row, status, trace) = match checked {
        Ok(checked) => checked,
        Err(error) => {
            if watch.limits().check().is_err() {
                // check.py's supervisor kills the worker and prints
                // `{"verdict": "stopped", "reason": ...}` alone.
                let stop = watch.limits().check().err().unwrap_or(error);
                return Err(watch.reason(stop));
            }
            let error = watch.reason(error);
            (failure(&error), error.status(), None)
        }
    };
    Ok(Completion {
        row,
        status,
        trace,
        module: python_path(&revision.module),
        config: python_path(&revision.config),
        seconds: started.elapsed().as_secs_f64(),
    })
}

/// The worker's row of an exception: `unsupported`, `stopped` or `error`
/// with its reason, before the envelope.
fn failure(error: &Error) -> Row {
    let verdict = match error.status() {
        Status::Stopped => "stopped",
        Status::Unsupported => "unsupported",
        _ => "error",
    };
    let mut row = Row::new();
    row.insert("verdict", verdict)
        .insert("reason", error.to_string());
    if let Error::Stopped(StopReason::LongCounterexample {
        violated, states, ..
    }) = error
    {
        row.insert("unconfirmed_violation", violated.as_str());
        if let Some(states) = states {
            row.insert("depth", *states);
        }
    }
    row
}

/// `compiled.py`'s `run` and `search`: the row before its envelope and the
/// status it exits with.
fn check(
    request: &CheckRequest,
    revision: &Revision,
    workers: u8,
    watch: &Watch,
) -> Result<(Row, Status, Option<files::TraceStage>), Error> {
    let limits = watch.limits();
    let source = match read_and_bind(
        revision,
        InputFormat::Safety,
        request.profile(),
        Applies {
            occupancy: false,
            failing_views: true,
            action_constraints: true,
            action_properties: true,
            temporal: true,
            unreduced: false,
            steps_of_next: true,
        },
        request.budget.cancel.as_ref(),
    ) {
        Ok(source) => source,
        Err(error) => {
            limits.check()?;
            // An error of a temporal formula ends the check at start-up.
            return match startup::row(&error) {
                Some(row) => Ok((row, Status::Violation, None)),
                None => Err(Error::refusal(format!("{FRONTEND}{}", error.message()))),
            };
        }
    };
    limits.check()?;
    let mut result = check_source(request, revision, workers, watch, &source);
    if let Err(error) = &result {
        if let Some(found) = super::confirmation(request, revision, &source, error, watch)? {
            result = diagnosed(request, found);
        } else if let Some(found) =
            startup::behind_refusal(request, revision, &source, error, watch)?
        {
            result = diagnosed(request, found);
        }
    }
    result.map(|(mut row, status, trace)| {
        source.note_unreduced(&mut row);
        (row, status, trace)
    })
}

/// The answer for an error that the evaluator of the source model reports,
/// with its trace staged when it has one.
fn diagnosed(
    request: &CheckRequest,
    super::Diagnostic { mut row, trace }: super::Diagnostic,
) -> Result<(Row, Status, Option<files::TraceStage>), Error> {
    let staged = match trace {
        Some(trace) => stage_trace(request, &mut row, trace)?,
        None => None,
    };
    Ok((row, Status::Violation, staged))
}

fn check_source(
    request: &CheckRequest,
    revision: &Revision,
    workers: u8,
    watch: &Watch,
    source: &BoundInput,
) -> Result<Checked, Error> {
    // The states a wide layout is reached in may fit in a far smaller one.
    let ahead = Ahead::new(watch.limits());
    let checked = after_attempt(request, revision, workers, watch, source, &ahead);
    ahead.or_violation(checked)
}

/// The check that makes the attempt `ahead` when its declared layout is wide.
fn after_attempt(
    request: &CheckRequest,
    revision: &Revision,
    workers: u8,
    watch: &Watch,
    source: &BoundInput,
    ahead: &Ahead<Checked>,
) -> Result<Checked, Error> {
    let limits = watch.limits();
    let input = &source.input;
    // Without a named layout the bind reads TypeInvariant, or else the
    // first configured invariant that declares one.
    let mut manager = Manager::new(limits)?;
    let infers = names_an_invariant(request, source);
    let answered = || {
        let share = watch.attempt();
        ahead.answers(|limits| inferred(request, revision, workers, &share, source, limits))
    };
    let bound = lower::bind_checked(
        &mut manager,
        input,
        request.type_invariant.as_deref(),
        limits,
        if infers { Some(&answered) } else { None },
    );
    if let Some(answer) = ahead.answer() {
        return answer;
    }
    let inferred = || match ahead.refusal() {
        Some(refused) => Err(refused),
        None => inferred(request, revision, workers, watch, source, limits),
    };
    let mut bound = match bound {
        Err(refusal) if refusal.is_unsupported() => {
            if let Some(row) = super::assumption(source, &refusal) {
                limits.check()?;
                return Ok((row, Status::Violation, None));
            }
            if !infers {
                return Err(refusal);
            }
            return inferred().map_err(|unanswered| {
                match unanswered.error {
                    // The layout bound successfully. Keep the reached layer for
                    // independent confirmation of this failure in the source model.
                    error @ Error::ReachedPartial { .. } => error,
                    ref error if error.is_unsupported() => unanswered.after(refusal),
                    error => error,
                }
            });
        }
        bound => bound?,
    };
    let ir = Arc::clone(&bound.model.doc.ir);
    let mut cx = Cx::new(&ir, &mut manager, &mut bound.model, &*bound.dialect, limits);
    let mut unanswered = None;
    if lower::may_leave(&mut cx)? {
        // An inferred layout can expose a violation of the declared one.
        // If the destination cannot be represented, the packed search can
        // still prove no reached row ever emits it. A reached source stops
        // that search before its incomplete successors can affect a result.
        match inferred() {
            Err(refused) if refused.error.is_unsupported() => unanswered = Some(refused),
            result => return result.map_err(|unanswered| unanswered.error),
        }
    }
    let by = (CHECKED_NODE_LIMIT, &Cell::new(false));
    lowered(request, revision, source, workers, watch, &mut cx, by).map_err(|refusal| {
        match unanswered {
            Some(unanswered) if refusal.is_unsupported() => unanswered.after(refusal),
            _ => refusal,
        }
    })
}

/// Whether the layout the request names, if any, is a configured invariant.
/// Another name is an input error, which no inferred layout may hide.
fn names_an_invariant(request: &CheckRequest, source: &BoundInput) -> bool {
    request.type_invariant.as_ref().is_none_or(|name| {
        source
            .input
            .invariants
            .iter()
            .any(|invariant| invariant.name == *name)
    })
}

/// Lowers the bound model to the narrowest word that holds its layout and
/// searches it. `nodes` is the most decision nodes the program may have, and
/// `searching` is set once there is a program.
fn lowered(
    request: &CheckRequest,
    revision: &Revision,
    source: &BoundInput,
    workers: u8,
    watch: &Watch,
    cx: &mut Cx<'_>,
    (nodes, searching): (usize, &Cell<bool>),
) -> Result<(Row, Status, Option<files::TraceStage>), Error> {
    let source = Some(source);
    match cx.model.variables().count() {
        0..=63 => {
            let program = CheckedProgram::<u64>::lower_within(cx, nodes)?;
            searching.set(true);
            cx.limits.searching(true);
            search_bound(request, revision, source, workers, watch, cx, program)
        }
        64..=128 => {
            let program = CheckedProgram::<u128>::lower_within(cx, nodes)?;
            searching.set(true);
            cx.limits.searching(true);
            search_bound(request, revision, source, workers, watch, cx, program)
        }
        _ => {
            let program = CheckedProgram::<Wide>::lower_within(cx, nodes)?;
            searching.set(true);
            cx.limits.searching(true);
            search_bound(request, revision, source, workers, watch, cx, program)
        }
    }
}

/// The search over a layout inferred from `Init`, for a model whose
/// configured layout is unusable, as `--strategy symbolic` does.
fn inferred(
    request: &CheckRequest,
    revision: &Revision,
    workers: u8,
    watch: &Watch,
    source: &BoundInput,
    limits: &Limits,
) -> Result<(Row, Status, Option<files::TraceStage>), Unanswered> {
    // The layouts a reached state left, whether the last search refused for
    // another reason, and the decision nodes a program may have.
    let (left, refused_state) = (Cell::new(0), Cell::new(false));
    let nodes = Cell::new(NODE_LIMIT);
    let mut attempt = |cx: &mut Cx<'_>| {
        // A program that does not lower was not searched.
        let searching = Cell::new(false);
        let by = (nodes.get(), &searching);
        let result = lowered(request, revision, source, workers, watch, cx, by);
        let search_refused = searching.get() && result.as_ref().is_err_and(Error::is_unsupported);
        let leaves = matches!(result, Err(Error::LeavesLayout(_)));
        left.set(left.get() + usize::from(leaves));
        refused_state.set(search_refused && !leaves);
        result
    };
    let mut answered = over_packed_layouts(&source.input, limits, &mut attempt);
    // Growing by the values of every encodable state takes the fewest layouts,
    // and a small one holds most models. Where that is refused, the values that
    // reached states need may fit in a larger one, unless the search ran out
    // of layouts.
    if left.get() < LAYOUT_TRIALS
        && !refused_state.get()
        && answered
            .as_ref()
            .is_err_and(|unanswered| unanswered.error.is_unsupported())
    {
        nodes.set(CHECKED_NODE_LIMIT);
        left.set(0);
        answered = over_reached_packed_layouts(&source.input, limits, &mut attempt);
    }
    answered.map(|(mut row, status, trace)| {
        row.insert("layout", INFERRED_LAYOUT);
        (row, status, trace)
    })
}

/// Searches an already lowered program with its bound source for witness
/// replay. A membership bitset that does not fit the memory budget gives way to
/// the rows of the states reached, where it can. `source` is what the model was
/// bound from, for one with temporal properties: an error of one
/// on an initial state comes before a finding.
pub(super) fn search_bound<W: Packed>(
    request: &CheckRequest,
    revision: &Revision,
    source: Option<&BoundInput>,
    workers: u8,
    watch: &Watch,
    cx: &mut Cx<'_>,
    program: CheckedProgram<W>,
) -> Result<(Row, Status, Option<files::TraceStage>), Error> {
    let program = if watch.bitset(program.bitset_bytes()).is_err() {
        program.in_rows()
    } else {
        program
    };
    watch.bitset(program.bitset_bytes())?;
    let program = &program;
    let searched = Instant::now();
    match decided(request, revision, source, watch, cx)? {
        Some(Decided::Violated(mut row, trace)) => {
            let staged = stage_trace(request, &mut row, trace)?;
            row.insert("witness_strategy", STRATEGY);
            sizes(&mut row, workers, program, searched.elapsed().as_secs_f64());
            return Ok((row, Status::Violation, staged));
        }
        Some(Decided::Undefined(found)) => return diagnosed(request, found),
        None => {}
    }
    let (found, reached) =
        program.search_growing(cx, workers, watch.sparse_rows(size_of::<W>()))?;
    let search_seconds = searched.elapsed().as_secs_f64();
    let (mut row, status, staged) = match (found, reached) {
        (Found::Success(_), reached) => {
            let mut row = Row::new();
            row.insert("verdict", "success")
                .insert("left_on_queue", 0_u64);
            for (key, value) in found.row().iter() {
                row.insert(key, value.clone());
            }
            let trace = match reached {
                Some(reached) if !cx.model.doc.temporal.is_empty() => {
                    let started = Instant::now();
                    let mut graph =
                        Explicit::new(cx, program, reached, watch.graph(program.bitset_bytes()))?;
                    let first = || undefined_first(request, revision, source, watch);
                    let trace = match temporal(request, revision, cx, &mut graph, &mut row, first)?
                    {
                        Temporal::Hold => None,
                        Temporal::Violated(trace) => Some(trace),
                        Temporal::Undefined(found) => return diagnosed(request, found),
                    };
                    row.insert("temporal_seconds", rounded(started.elapsed().as_secs_f64()));
                    trace
                }
                _ => None,
            };
            match trace {
                None => (row, Status::Success, None),
                Some(trace) => {
                    cx.limits.check()?;
                    let staged = stage_trace(request, &mut row, trace)?;
                    row.insert("witness_strategy", STRATEGY);
                    (row, Status::Violation, staged)
                }
            }
        }
        (Found::Finding { .. } | Found::Property(_), _) => {
            let started = Instant::now();
            if let Some(found) = undefined_first(request, revision, source, watch)? {
                return diagnosed(request, found);
            }
            let longest = graph::longest(watch.graph(program.bitset_bytes()), cx.model);
            let (mut row, trace, strategy) =
                safety(request, revision, cx, program, &found, longest)?;
            cx.limits.check()?;
            let staged = stage_trace(request, &mut row, trace)?;
            row.insert("witness_strategy", strategy)
                .insert("witness_seconds", rounded(started.elapsed().as_secs_f64()));
            (row, Status::Violation, staged)
        }
    };
    sizes(&mut row, workers, program, search_seconds);
    Ok((row, status, staged))
}

/// Puts in `row` the size of `program` and the time of its search. No compiler
/// runs: the program is searched as soon as it is lowered.
fn sizes<W: Packed>(row: &mut Row, workers: u8, program: &CheckedProgram<W>, search_seconds: f64) {
    row.insert("workers_requested", u64::from(workers))
        .insert("state_bits", program.bits().len())
        .insert("membership_bits", program.membership_bits())
        .insert("compile_seconds", rounded(0.0))
        .insert("search_seconds", rounded(search_seconds));
}

/// What the temporal properties come to before the search.
enum Decided {
    /// The row of a property that no behavior satisfies, and its replayed word.
    Violated(Row, Json),
    /// The error that one ends with on an initial state.
    Undefined(super::Diagnostic),
}

/// The violation of a temporal property that no behavior satisfies, or the
/// error that comes before it. TLC reports it once it has expanded one
/// initial state, so a deeper finding of the search does not come first.
/// `None` leaves the check to the search.
fn decided(
    request: &CheckRequest,
    revision: &Revision,
    source: Option<&BoundInput>,
    watch: &Watch,
    cx: &mut Cx<'_>,
) -> Result<Option<Decided>, Error> {
    let (found, trace) = match temporal::decided(cx) {
        Ok(Some(found)) => found,
        Ok(None) => return Ok(None),
        // The search meets the same operator, or never reaches it.
        Err(refusal) if refusal.is_unsupported() => return Ok(None),
        Err(error) => return Err(error),
    };
    if let Some(found) = undefined_first(request, revision, source, watch)? {
        return Ok(Some(Decided::Undefined(found)));
    }
    let replay = Replay::of(request.profile());
    if validate::unproved_prefix(revision, &trace, replay) {
        return Ok(None);
    }
    let mut document = validate::candidate(revision, trace.to_json());
    validate::complete(revision, &mut document, Some(&trace.ending), replay)?;
    let mut row = Row::new();
    for key in ["verdict", "distinct", "generated", "depth", "ending"] {
        if let Some(value) = found.get(key) {
            row.insert(key, value.clone());
        }
    }
    Ok(Some(Decided::Violated(row, document)))
}

/// The error of a temporal property on an initial state that comes before a
/// finding of the search.
fn undefined_first(
    request: &CheckRequest,
    revision: &Revision,
    source: Option<&BoundInput>,
    watch: &Watch,
) -> Result<Option<super::Diagnostic>, Error> {
    match source {
        Some(source) if !source.input.temporal.is_empty() => {
            startup::before_finding(request, revision, source, watch)
        }
        _ => Ok(None),
    }
}

/// What the temporal properties come to on a closed search.
enum Temporal {
    Hold,
    /// The replayed behavior that violates one.
    Violated(Json),
    /// The error that one ends with on an initial state.
    Undefined(super::Diagnostic),
}

/// Checks the temporal properties on the states of a closed search and
/// replays the behavior that violates one, unless the error `undefined` finds
/// comes first. `row` reports the outcome.
fn temporal<W: Packed>(
    request: &CheckRequest,
    revision: &Revision,
    cx: &mut Cx<'_>,
    graph: &mut Explicit<'_, W>,
    row: &mut Row,
    undefined: impl FnOnce() -> Result<Option<super::Diagnostic>, Error>,
) -> Result<Temporal, Error> {
    let replay = Replay::of(request.profile());
    let closed = row.clone();
    let mut properties = cx.model.doc.temporal.clone();
    let mut found = graph.check(cx, row, &properties)?;
    if found.is_some()
        && let Some(found) = undefined()?
    {
        return Ok(Temporal::Undefined(found));
    }
    // A violation the validator does not prove from its prefix needs its
    // infinite word, as on Core (D-055).
    while let Some(trace) = &found
        && validate::needs_lasso(revision, trace, replay, &mut properties)
    {
        row.clone_from(&closed);
        found = graph.check(cx, row, &properties)?;
    }
    let Some(trace) = found else {
        return Ok(Temporal::Hold);
    };
    let mut document = validate::candidate(revision, trace.to_json());
    validate::complete(revision, &mut document, Some(&trace.ending), replay)?;
    Ok(Temporal::Violated(document))
}

/// The row, the word and its source for the first layer with a finding. A
/// word decoded here has at most `longest` states.
fn safety<W: Packed>(
    request: &CheckRequest,
    revision: &Revision,
    cx: &mut Cx<'_>,
    program: &CheckedProgram<W>,
    found: &Found,
    longest: u64,
) -> Result<(Row, Json, &'static str), Error> {
    let found = match *found {
        Found::Property(found) => found,
        Found::Finding {
            invariant,
            deadlock,
        } => PropertyFinding {
            initial: None,
            step: None,
            invariant,
            deadlock,
        },
        Found::Success(_) => return Err(Error::Bug("a compiled success as a finding".to_owned())),
    };
    let initial = found.initial.map(|failed| Violation { depth: 1, failed });
    let one = |violation: Option<Violation>| {
        violation.is_some_and(|violation| matches!(violation.failed, Failed::One(_)))
    };
    let kinds = [
        (Target::Deadlock, found.deadlock, false),
        (
            Target::Invariant,
            found.invariant.map(|violation| violation.depth),
            one(found.invariant),
        ),
        (
            Target::Initial,
            initial.map(|violation| violation.depth),
            one(initial),
        ),
        (
            Target::Step,
            found.step.map(|violation| violation.depth),
            one(found.step),
        ),
    ];
    let mut shown = kinds
        .iter()
        .filter_map(|&(target, depth, one)| Some((target, depth?, one)));
    let first = shown
        .next()
        .ok_or_else(|| Error::Bug("a compiled finding of nothing".to_owned()))?;
    if (first.2 && shown.next().is_none()) || !cx.model.doc.temporal.is_empty() {
        let depth = layer(Some(first.1))?;
        let trace = compiled_witness(cx, program, depth, first.0, longest)?;
        let mut document = trace.to_json();
        validate::generated(revision, &mut document, Replay::of(request.profile()))
            .map_err(|rejected| rejected.error(|_| NOT_VALIDATED.to_owned()))?;
        let row = finding(
            trace.ending.verdict(),
            &trace.ending.to_json(),
            trace.states.len(),
            true,
        )?;
        return Ok((row, document, STRATEGY));
    }
    let depths = [
        ("deadlock", layer(found.deadlock)?),
        (
            "invariant-violation",
            layer(found.invariant.map(|violation| violation.depth))?,
        ),
        (
            "property-violation",
            layer(initial.map(|violation| violation.depth))?,
        ),
        (
            "action-property-violation",
            layer(found.step.map(|violation| violation.depth))?,
        ),
    ];
    let found = core_search::core_witness(
        revision,
        request.profile(),
        &depths,
        request.budget.cancel.clone(),
    )?;
    validate::replay_value(revision, &found.trace, Replay::of(request.profile()))
        .map_err(|rejected| rejected.error(|_| NOT_VALIDATED.to_owned()))?;
    let trace = validate::from_value(&found.trace);
    let states = found
        .trace
        .get("states")
        .and_then(serde_json::Value::as_array)
        .map_or(0, Vec::len);
    let ending = trace.get("ending").cloned().unwrap_or(Json::Null);
    let row = finding(&found.verdict, &ending, states, true)?;
    Ok((row, trace, "core"))
}

/// A depth of the search as Core's layer: 0 for none.
fn layer(depth: Option<u64>) -> Result<usize, Error> {
    usize::try_from(depth.unwrap_or(0))
        .map_err(|_| Error::Bug("a compiled finding layer outside the address space".to_owned()))
}

/// `compiled_witness` and `decode_rows`: the packed witness of a finding of
/// the kind `target` on layer `depth`, decoded as the trace of the bound
/// model, when it has at most `longest` states.
fn compiled_witness<W: Packed>(
    cx: &mut Cx<'_>,
    program: &CheckedProgram<W>,
    depth: usize,
    target: Target,
    longest: u64,
) -> Result<Trace, Error> {
    let (rows, property) = program.finding(depth, target, cx.limits)?;
    same_layer(&rows, depth)?;
    let model = &*cx.model;
    let mut steps = model.doc.step_properties.iter().flatten();
    let name = match target {
        Target::Invariant => model.properties.get(property).map(|(name, _)| name.clone()),
        Target::Initial => model
            .init_properties
            .get(property)
            .map(|(name, _)| name.clone()),
        Target::Step => steps.nth(property).map(|named| named.name.clone()),
        Target::Deadlock => Some(String::new()),
    }
    .ok_or_else(|| Error::Bug("a compiled finding of no checked property".to_owned()))?;
    let violated = match target {
        Target::Invariant => format!("invariant {name}"),
        Target::Initial | Target::Step => format!("property {name}"),
        Target::Deadlock => "deadlock freedom".to_owned(),
    };
    graph::fits(&violated, rows.len(), longest)?;
    let states = rows
        .iter()
        .map(|&row| program.decode(cx, row))
        .collect::<Result<_, _>>()?;
    Ok(Trace {
        variables: cx.model.names.clone(),
        states,
        ending: match target {
            Target::Invariant => Ending::Invariant { name },
            Target::Initial => Ending::Initial { name },
            Target::Step => Ending::Property { name },
            Target::Deadlock => Ending::Deadlock,
        },
    })
}

/// The witness pass's path must end on the layer the search reported.
fn same_layer<W>(rows: &[W], depth: usize) -> Result<(), Error> {
    if rows.len() == depth {
        Ok(())
    } else {
        Err(Error::Bug(OTHER_LAYER.to_owned()))
    }
}

/// `validate`'s row of a replayed word: verdict, depth and ending, or the
/// error when the validator rejected it.
fn finding(verdict: &str, ending: &Json, states: usize, replayed: bool) -> Result<Row, Error> {
    if !replayed {
        return Err(Error::Bug(NOT_VALIDATED.to_owned()));
    }
    let mut row = Row::new();
    row.insert("verdict", verdict)
        .insert("depth", states)
        .insert("ending", ending.clone());
    Ok(row)
}

/// Records the validated word and stages the requested file as `json.dumps(trace)`
/// followed by a newline.
fn stage_trace(
    request: &CheckRequest,
    row: &mut Row,
    trace: Json,
) -> Result<Option<files::TraceStage>, Error> {
    let path = request.trace.as_deref();
    let staged = if let Some(path) = path {
        let mut raw = pyjson::dumps(&trace)?;
        raw.push('\n');
        Some(
            request
                .budget
                .trace_stage
                .write(path, raw.as_bytes())
                .map_err(|error| trace_io(&error))?,
        )
    } else {
        None
    };
    row.validated(path.map(python_path).as_deref(), trace);
    Ok(staged)
}

fn trace_io(error: &std::io::Error) -> Error {
    Error::Bug(format!("OSError: {error}"))
}

/// Seconds rounded to microseconds, as `round(seconds, 6)`.
fn rounded(seconds: f64) -> Json {
    Json::Float((seconds * 1e6).round() / 1e6)
}

#[cfg(test)]
mod tests {
    //! `test_compiled.py`'s model cases on the Rust engine, with Core's exact
    //! search as the reference for the counts and the competing-invariant
    //! ending. Nothing here starts a process.

    use std::path::PathBuf;
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };
    use std::time::Duration;

    use serde_json::Value;

    use dive_symbolic::{Error, Json, StopReason, pyjson};

    use super::super::super::request::{CheckRequest, Outcome, Replay, Revision, Status, Strategy};
    use super::super::super::{budget, check, core_search, validate};
    use super::{NOT_VALIDATED, OTHER_LAYER, finding, on_engine_stack, same_layer};

    type Checked = Result<(), Box<dyn std::error::Error>>;

    const RECEIPTS: &str = r"---- MODULE Receipts ----
CONSTANT IDs
VARIABLE got
TypeInvariant == got \subseteq IDs
Init == got = {}
Receive == \E i \in IDs \ got : got' = got \union {i}
Next == \/ Receive
        \/ Receive
        \/ UNCHANGED got
Empty == got = {}
DeadEnd == Receive
Restricted == got = {}
====
";

    const RECEIPTS_BASE: &str =
        "CONSTANT IDs = {red, green, blue}\nINIT Init\nINVARIANT TypeInvariant\n";

    const WIDE: &str = r#"---- MODULE WideReceipts ----
EXTENDS TLC
CONSTANT IDs
VARIABLE got
Tokens == {"red", "blue", "a", "b", "c", "d", "e", "f", "g", "h", "i", "j"}
TypeInvariant == got \in [IDs -> SUBSET Tokens]
OnlyRed == \A id \in IDs : got[id] \subseteq {"red"}
OnlyBlue == \A id \in IDs : got[id] \subseteq {"blue"}
OnlyColors == \A id \in IDs : got[id] \subseteq {"red", "blue"}
SomeEmpty == \E id \in IDs : got[id] = {}
Never == \E id \in IDs : got[id] = {"red"} /\ got[id] = {"blue"}
Symmetric == Permutations(IDs)
Init == got = [id \in IDs |-> {}]
Receive(token) == \E id \in IDs :
    /\ got[id] = {}
    /\ got' = [got EXCEPT ![id] = {token}]
Next == \/ Receive("red")
        \/ Receive("red")
        \/ UNCHANGED got
NextBad == \/ Next
           \/ Receive("blue")
Mixed == \/ /\ \A id \in IDs : got[id] = {}
            /\ Receive("red")
         \/ /\ \A id \in IDs : got[id] = {}
            /\ Receive("blue")
         \/ /\ ~(\A id \in IDs : got[id] /= {"red"})
            /\ Receive("a")
====
"#;

    const WIDE_BASE: &str =
        "CONSTANT IDs = {p1, p2, p3}\nINIT Init\nINVARIANT TypeInvariant\nSYMMETRY Symmetric\n";

    /// A module in a fresh folder, removed on drop.
    struct Model {
        folder: PathBuf,
        revision: Revision,
    }

    impl Model {
        fn new(test: &str, name: &str, source: &str) -> std::io::Result<Self> {
            let folder =
                std::env::temp_dir().join(format!("dive-compiled-{test}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&folder);
            std::fs::create_dir_all(&folder)?;
            let module = folder.join(format!("{name}.tla"));
            std::fs::write(&module, source)?;
            let revision = Revision::new(module, folder.join(format!("{name}.cfg")));
            Ok(Self { folder, revision })
        }

        fn configure(&self, text: &str) -> std::io::Result<()> {
            std::fs::write(&self.revision.config, text)
        }

        fn request(&self, workers: u8) -> CheckRequest {
            CheckRequest::new(
                self.revision.module.clone(),
                self.revision.config.clone(),
                Strategy::compiled(workers),
            )
        }

        /// The status and the one row of `request`.
        fn run(request: &CheckRequest) -> Result<(Status, Value), Box<dyn std::error::Error>> {
            let mut rows = Vec::new();
            let outcome = check(request, &mut |row| {
                rows.push(validate::to_value(&row.to_json()));
            })?;
            let Outcome::Done(status) = outcome else {
                return Err("the compiled strategy asked for Core".into());
            };
            assert_eq!(rows.len(), 1, "one row");
            Ok((status, rows.remove(0)?))
        }

        fn check(&self, workers: u8) -> Result<(Status, Value), Box<dyn std::error::Error>> {
            Self::run(&self.request(workers))
        }

        /// Core's exact search in the default profile, the requests' own.
        fn core(&self) -> Result<Value, Error> {
            core_search::search(&self.revision, dive_symbolic::Profile::Default)
                .map(|report| report.report)
        }
    }

    impl Drop for Model {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.folder);
        }
    }

    /// The counts `test_compiled.py` compares with Core's statistics.
    fn counts(row: &Value) -> Vec<Value> {
        [
            "initial_generated",
            "distinct",
            "generated",
            "depth",
            "left_on_queue",
        ]
        .iter()
        .map(|key| row[*key].clone())
        .collect()
    }

    fn numbers(values: &[u64]) -> Vec<Value> {
        values.iter().map(|&value| Value::from(value)).collect()
    }

    #[test]
    fn receipts_succeed_with_cores_counts_at_one_and_eight_workers() -> Checked {
        let model = Model::new("receipts-success", "Receipts", RECEIPTS)?;
        model.configure(&format!("{RECEIPTS_BASE}NEXT Next\n"))?;
        let ordinary = model.core()?;
        assert_eq!(counts(&ordinary["statistics"]), numbers(&[1, 8, 33, 4, 0]));
        for workers in [1, 8] {
            let (status, row) = model.check(workers)?;
            assert_eq!(status, Status::Success);
            assert_eq!(row["verdict"], "success");
            assert_eq!(row["workers_requested"], u64::from(workers));
            assert_eq!(counts(&row), counts(&ordinary["statistics"]));
            assert_eq!(row["strategy"], "compiled");
            assert_eq!(row["format"], "dive-symbolic-report-v1");
        }
        // compiled.py's key order: the worker's counts, the program, the
        // envelope. The row's JSON keeps it (pyjson); serde sorts it here,
        // so the order is read from the row itself.
        let mut order = Vec::new();
        check(&model.request(1), &mut |row| {
            order = row.iter().map(|(key, _)| key.to_owned()).collect();
        })?;
        assert_eq!(
            order,
            [
                "verdict",
                "left_on_queue",
                "generated",
                "distinct",
                "depth",
                "initial_generated",
                "workers_used",
                "workers_requested",
                "state_bits",
                "membership_bits",
                "compile_seconds",
                "search_seconds",
                "format",
                "strategy",
                "module",
                "config",
                "seconds",
                "profile",
            ]
        );
        Ok(())
    }

    #[test]
    fn repeated_actions_count_before_constraints_and_replay_in_order() -> Checked {
        let source = r"---- MODULE Repeats ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..2
Init == x = 0
Next == (\E i \in 1..513 : x = 0 /\ x' = 1) \/ x' = 2 \/ UNCHANGED x
Zero == x = 0
====
";
        let model = Model::new("repeats", "Repeats", source)?;
        let base = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n";
        for (extra, expected) in [
            ("", [1, 3, 520, 2, 0]),
            ("CONSTRAINT Zero\n", [1, 1, 516, 1, 0]),
        ] {
            model.configure(&format!("{base}{extra}"))?;
            let (status, row) = model.check(1)?;
            assert_eq!(status, Status::Success, "{row}");
            assert_eq!(counts(&row), numbers(&expected));
        }
        model.configure(&format!("{base}CONSTRAINT Zero\nINVARIANT Zero\n"))?;
        let (status, row) = model.check(1)?;
        assert_eq!(status, Status::Violation, "{row}");
        assert_eq!(row["ending"]["name"], "Zero");
        assert_eq!(row["trace_validated"], true);
        assert_eq!(row["witness_strategy"], "compiled");
        assert_eq!(row["trace"]["states"][1]["values"]["x"], 1);
        Ok(())
    }

    #[test]
    fn a_compiled_witness_is_published_and_replays() -> Checked {
        let model = Model::new("receipts-witness", "Receipts", RECEIPTS)?;
        model.configure(&format!("{RECEIPTS_BASE}NEXT Next\nINVARIANT Empty\n"))?;
        let trace = model.folder.join("witness.json");
        let mut request = model.request(1);
        request.trace = Some(trace.clone());
        let (status, row) = Model::run(&request)?;
        assert_eq!(status, Status::Violation);
        assert_eq!(row["trace_validated"], true);
        assert_eq!(row["verdict"], "invariant-violation");
        assert_eq!(
            (row["depth"].as_u64(), row["ending"]["name"].as_str()),
            (Some(2), Some("Empty"))
        );
        assert_eq!(row["witness_strategy"], "compiled");
        assert_eq!(row["trace_file"], trace.to_string_lossy().as_ref());
        assert!(row.get("trace").is_none());
        let text = std::fs::read_to_string(&trace)?;
        assert!(text.ends_with("}\n"), "{text}");
        let mut written: Value = serde_json::from_str(&text)?;
        assert_eq!(
            validate::replay_value(&model.revision, &written, Replay::Default),
            Ok(())
        );
        if let Some(states) = written["states"].as_array_mut() {
            states.remove(0);
        }
        assert!(validate::replay_value(&model.revision, &written, Replay::Default).is_err());

        let mut order = Vec::new();
        check(&request, &mut |row| {
            order = row.iter().map(|(key, _)| key.to_owned()).collect();
        })?;
        assert_eq!(
            order.get(..7),
            Some(
                &[
                    "verdict",
                    "depth",
                    "ending",
                    "trace_validated",
                    "trace_file",
                    "witness_strategy",
                    "witness_seconds",
                ]
                .map(str::to_owned)[..]
            )
        );
        Ok(())
    }

    #[test]
    fn a_deadlock_gets_cores_word() -> Checked {
        let model = Model::new("receipts-deadlock", "Receipts", RECEIPTS)?;
        model.configure(&format!("{RECEIPTS_BASE}NEXT DeadEnd\n"))?;
        let (status, row) = model.check(8)?;
        assert_eq!(status, Status::Violation);
        assert_eq!(
            (row["verdict"].as_str(), row["depth"].as_u64()),
            (Some("deadlock"), Some(4))
        );
        assert_eq!(row["trace_validated"], true);
        assert_eq!(row["witness_strategy"], "core");
        assert_eq!(row["trace"]["ending"], row["ending"]);
        assert_eq!(row["trace"]["states"].as_array().map(Vec::len), Some(4));
        Ok(())
    }

    #[test]
    fn cancellation_after_staging_preserves_the_trace_destination() -> Checked {
        let model = Model::new("receipts-staged-stop", "Receipts", RECEIPTS)?;
        model.configure(&format!("{RECEIPTS_BASE}NEXT DeadEnd\n"))?;
        check_staged_cancellation(&model)
    }

    #[test]
    fn cancellation_after_confirming_a_partial_preserves_the_trace_destination() -> Checked {
        let model = Model::new(
            "error-staged-stop",
            "Late",
            r"---- MODULE Late ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..1
Init == x=0
Next == x'=1-x
Safe == 1 \div (1-x) = 1
====
",
        )?;
        model.configure("INIT Init\nNEXT Next\nINVARIANT TypeInvariant Safe\n")?;
        let (status, row) = model.check(1)?;
        assert_eq!(status, Status::Violation);
        assert_eq!(row["verdict"], "evaluation-error");
        assert_eq!(row["tlc_exit_status"], 76);
        check_staged_cancellation(&model)
    }

    fn check_staged_cancellation(model: &Model) -> Checked {
        let mut inline = None;
        let outcome = check(&model.request(1), &mut |row| {
            inline = row.get("trace").cloned();
        })?;
        assert_eq!(outcome, Outcome::Done(Status::Violation));
        let raw = pyjson::dumps(&inline.ok_or("the failure has no inline word")?)? + "\n";

        for (name, previous) in [
            ("absent.json", None),
            ("existing.json", Some(b"old trace\n".as_slice())),
        ] {
            let trace = model.folder.join(name);
            if let Some(bytes) = previous {
                std::fs::write(&trace, bytes)?;
            }
            let mut request = model.request(1);
            request.trace = Some(trace.clone());
            let cancel = Arc::new(AtomicBool::new(false));
            request.budget.cancel = Some(Arc::clone(&cancel));
            let staged_destination = trace.clone();
            let mut rows = Vec::new();
            let stopped = budget::supervise(
                &request,
                &mut |row| rows.push(row.clone()),
                None,
                move |job, _| {
                    let completion = super::run(job)?;
                    assert_eq!(completion.status, Status::Violation);
                    assert!(completion.trace.is_some());
                    assert_eq!(std::fs::read(&staged_destination).as_deref().ok(), previous);
                    // The worker has synced the independently validated word, and
                    // the supervisor has yet to accept its terminal message.
                    cancel.store(true, Ordering::Relaxed);
                    Ok(completion)
                },
            );
            assert!(matches!(stopped, Err(Error::Stopped(StopReason::Canceled))));
            assert_eq!(rows, [] as [dive_symbolic::Row; 0]);
            assert_eq!(std::fs::read(&trace).as_deref().ok(), previous);

            request.budget.cancel = None;
            let (status, row) = Model::run(&request)?;
            assert_eq!(status, Status::Violation);
            assert_eq!(row["witness_strategy"], "core");
            assert_eq!(row["trace_validated"], true);
            assert_eq!(row["trace_file"], trace.to_string_lossy().as_ref());
            let published = std::fs::read_to_string(&trace)?;
            assert_eq!(published, raw);
            let word = serde_json::from_str(&published)?;
            assert_eq!(
                validate::replay_value(&model.revision, &word, Replay::Default),
                Ok(())
            );
        }
        Ok(())
    }

    #[test]
    fn a_trace_commit_error_keeps_the_compiled_error_envelope() -> Checked {
        let model = Model::new("receipts-commit-error", "Receipts", RECEIPTS)?;
        model.configure(&format!("{RECEIPTS_BASE}NEXT DeadEnd\n"))?;
        let mut request = model.request(1);
        let destination = model.folder.join("already-a-directory");
        std::fs::create_dir(&destination)?;
        request.trace = Some(destination.clone());
        let mut rows = Vec::new();
        let outcome = check(&request, &mut |row| rows.push(row.clone()))?;
        assert_eq!(outcome, Outcome::Done(Status::Error));
        assert_eq!(rows.len(), 1);
        let row = rows.pop().ok_or("missing compiled error row")?;
        assert_eq!(row.get("verdict"), Some(&Json::from("error")));
        assert!(
            matches!(row.get("reason"), Some(Json::Str(reason)) if reason.starts_with("OSError:"))
        );
        let names: Vec<_> = row.iter().map(|(key, _)| key).collect();
        assert_eq!(
            names,
            [
                "verdict", "reason", "format", "strategy", "module", "config", "seconds", "profile"
            ]
        );
        assert!(destination.is_dir());
        Ok(())
    }

    const BOUNDED: &str = r"---- MODULE Bounded ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..5
Below2 == x < 2
Above0 == x > 0
Not2 == x # 2
Not0 == x # 0
Init == x = 0
Next == x < 5 /\ x' = x + 1
====
";

    #[test]
    fn a_constraint_excludes_states_as_in_core() -> Checked {
        let model = Model::new("bounded-constraint", "Bounded", BOUNDED)?;
        let base = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n";
        // Deadlock stays checked: an excluded successor is still a successor.
        for (constraint, expected) in [("Below2", [1, 2, 3, 2, 0]), ("Above0", [1, 0, 1, 1, 0])] {
            model.configure(&format!("{base}CONSTRAINT {constraint}\n"))?;
            let ordinary = model.core()?;
            assert_eq!(counts(&ordinary["statistics"]), numbers(&expected));
            let (status, row) = model.check(1)?;
            assert_eq!(status, Status::Success, "{constraint}");
            assert_eq!(counts(&row), numbers(&expected), "{constraint}");
        }
        // The invariants of an excluded state are still checked.
        for (constraint, invariant, depth) in [("Below2", "Not2", 3), ("Above0", "Not0", 1)] {
            model.configure(&format!(
                "{base}CONSTRAINT {constraint}\nINVARIANT {invariant}\n"
            ))?;
            let (status, row) = model.check(1)?;
            assert_eq!(status, Status::Violation, "{constraint}");
            assert_eq!(row["depth"], depth, "{constraint}");
            assert_eq!(row["witness_strategy"], "compiled");
            assert_eq!(row["ending"]["name"], invariant);
        }
        // On a ranked 64-bit program an excluded row needs no orbit rank.
        let wide = Model::new("wide-constraint", "WideReceipts", WIDE)?;
        wide.configure(&format!("{WIDE_BASE}NEXT Next\nCONSTRAINT SomeEmpty\n"))?;
        let ordinary = wide.core()?;
        let (status, row) = wide.check(1)?;
        assert_eq!(status, Status::Success);
        assert_eq!(counts(&row), counts(&ordinary["statistics"]));
        Ok(())
    }

    #[test]
    fn refusals_and_stops_keep_the_workers_rows() -> Checked {
        let model = Model::new("receipts-refusals", "Receipts", RECEIPTS)?;
        // The supervisor's deadline: the bare row, no counts.
        model.configure(&format!("{RECEIPTS_BASE}NEXT Next\n"))?;
        let mut request = model.request(1);
        request.budget.time_limit = Some(Duration::ZERO);
        let (status, row) = Model::run(&request)?;
        assert_eq!(status, Status::Stopped);
        assert_eq!(
            row,
            serde_json::json!({"verdict": "stopped", "reason": "time limit", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"})
        );

        // An exporter refusal is the worker's row.
        std::fs::remove_file(&model.revision.module)?;
        let (status, row) = model.check(1)?;
        assert_eq!(status, Status::Unsupported);
        let reason = row["reason"].as_str().unwrap_or_default();
        assert!(reason.starts_with("Dive frontend: "), "{reason}");
        assert_eq!(row["strategy"], "compiled");
        Ok(())
    }

    #[test]
    fn wide_receipts_rank_their_lanes_and_keep_cores_counts() -> Checked {
        let model = Model::new("wide-success", "WideReceipts", WIDE)?;
        model.configure(&format!("{WIDE_BASE}NEXT Next\nINVARIANT OnlyRed\n"))?;
        let (status, row) = model.check(8)?;
        assert_eq!(status, Status::Success);
        assert_eq!(
            (row["state_bits"].as_u64(), row["membership_bits"].as_u64()),
            (Some(36), Some(4))
        );
        let ordinary = model.core()?;
        assert_eq!(counts(&row), counts(&ordinary["statistics"]));
        assert_eq!(counts(&row), numbers(&[1, 4, 17, 4, 0]));
        Ok(())
    }

    #[test]
    fn wide_findings_survive_ranking() -> Checked {
        let model = Model::new("wide-findings", "WideReceipts", WIDE)?;
        // Blue is excluded by the lane projection, as is the initial row if
        // the invariant is identically false.
        for (next, invariant, depth, ranks) in [
            ("NextBad", "OnlyRed", 2, 4),
            ("Next", "OnlyBlue", 2, 4),
            ("Next", "Never", 1, 0),
        ] {
            model.configure(&format!("{WIDE_BASE}NEXT {next}\nINVARIANT {invariant}\n"))?;
            let (status, row) = model.check(1)?;
            assert_eq!(status, Status::Violation, "{next} {invariant}");
            assert_eq!(row["trace_validated"], true);
            assert_eq!(row["ending"]["name"], invariant);
            assert_eq!(row["witness_strategy"], "compiled");
            assert_eq!(
                (row["depth"].as_u64(), row["membership_bits"].as_u64()),
                (Some(depth), Some(ranks))
            );
        }

        // Each lane of the final row has a rank, but the combination still
        // violates the cross-lane predicate; the word does not depend on
        // the worker count.
        model.configure(&format!(
            "{WIDE_BASE}NEXT Next\nINVARIANT OnlyRed\nINVARIANT SomeEmpty\n"
        ))?;
        let (status, row) = model.check(1)?;
        assert_eq!(status, Status::Violation);
        assert_eq!(
            (row["ending"]["name"].as_str(), row["depth"].as_u64()),
            (Some("SomeEmpty"), Some(4))
        );
        assert_eq!(row["witness_strategy"], "compiled");
        let (_, parallel) = model.check(8)?;
        assert_eq!(row["trace"], parallel["trace"]);
        Ok(())
    }

    #[test]
    fn competing_findings_get_cores_word() -> Checked {
        let model = Model::new("wide-competing", "WideReceipts", WIDE)?;
        // Two different invariants fail first on the same layer.
        model.configure(&format!(
            "{WIDE_BASE}NEXT NextBad\nINVARIANT OnlyRed\nINVARIANT OnlyBlue\n"
        ))?;
        let (status, row) = model.check(1)?;
        assert_eq!(status, Status::Violation);
        assert_eq!(row["trace_validated"], true);
        assert_eq!(
            (row["witness_strategy"].as_str(), row["depth"].as_u64()),
            (Some("core"), Some(2))
        );
        let ordinary = core_search::search(&model.revision, dive_symbolic::Profile::Default)?;
        assert_eq!(ordinary.status, 10);
        assert_eq!(
            row["ending"],
            ordinary.report["counterexample"]["trace"]["ending"]
        );

        // The same expansion wave exposes a deadlock and a bad successor.
        model.configure(&format!("{WIDE_BASE}NEXT Mixed\nINVARIANT OnlyColors\n"))?;
        let (status, row) = model.check(1)?;
        assert_eq!(status, Status::Violation);
        assert_eq!(row["trace_validated"], true);
        assert_eq!(row["witness_strategy"], "core");
        let found = (row["verdict"].as_str(), row["depth"].as_u64());
        assert!(
            [
                (Some("deadlock"), Some(2)),
                (Some("invariant-violation"), Some(3))
            ]
            .contains(&found),
            "{found:?}"
        );

        // Without the symmetry a 64-bit program has no orbit ranks.
        model.configure(&format!(
            "{}NEXT Next\nINVARIANT OnlyRed\n",
            WIDE_BASE.replace("SYMMETRY Symmetric\n", "")
        ))?;
        let (status, row) = model.check(1)?;
        assert_eq!(status, Status::Success, "{row}");
        assert_eq!(
            (row["distinct"].as_u64(), row["membership_bits"].as_u64()),
            (Some(8), Some(0)),
            "{row}"
        );
        // Its rows share the bitset's half of the memory budget.
        let mut budgeted = model.request(1);
        budgeted.budget.max_memory = Some(2 * 32 * 7);
        let watch = budget::limits(&budgeted.budget)?;
        assert_eq!(watch.sparse_rows(8), 7);
        Ok(())
    }

    /// `--max-memory` gives the packed bitset half of the budget, as
    /// `docs/user/symbolic.md` says. A larger one gives way to rows.
    #[test]
    fn the_bitset_gets_half_of_the_memory_budget() -> Checked {
        let ids = (1..=22).map(|i| format!("i{i}")).collect::<Vec<_>>();
        let model = Model::new("bitset-share", "Receipts", RECEIPTS)?;
        model.configure(&format!(
            "CONSTANT IDs = {{{}}}\nINIT Init\nNEXT Still\nINVARIANT TypeInvariant\n",
            ids.join(", ")
        ))?;
        std::fs::write(
            &model.revision.module,
            RECEIPTS.replace("====", "Still == UNCHANGED got\n===="),
        )?;
        let (status, row) = model.check(1)?;
        assert_eq!(status, Status::Success, "{row}");
        let bits = row["membership_bits"].as_u64().ok_or("membership_bits")?;
        assert_eq!(bits, 1 << 22, "{row}");
        let bytes = bits.div_ceil(64) * 8;
        let request = model.request(1);
        for (max_memory, fits) in [(2 * bytes - 1, false), (2 * bytes, true)] {
            let mut budgeted = request.clone();
            budgeted.budget.max_memory = Some(max_memory);
            let watch = budget::limits(&budgeted.budget)?;
            let (row, status, _) =
                on_engine_stack(|| super::check(&budgeted, &model.revision, 1, &watch))
                    .and_then(|checked| checked)?;
            assert_eq!(status, Status::Success, "{max_memory}: {row:?}");
            let kept = if fits { bits } else { 0 };
            assert_eq!(
                row.get("membership_bits"),
                Some(&Json::from(kept)),
                "{max_memory}: {row:?}"
            );
        }
        Ok(())
    }

    #[test]
    fn compiled_py_errors_keep_their_text() {
        assert_eq!(
            finding("deadlock", &Json::Null, 1, false)
                .err()
                .map(|error| (error.status(), error.to_string())),
            Some((
                Status::Error,
                "RuntimeError: independent trace replay did not validate the compiled finding"
                    .to_owned()
            ))
        );
        assert!(NOT_VALIDATED.starts_with("RuntimeError: "));
        assert_eq!(
            same_layer(&[0, 1], 3).err().map(|error| error.to_string()),
            Some(
                "RuntimeError: compiled witness search returned a path at a different layer"
                    .to_owned()
            )
        );
        assert_eq!(same_layer(&[0, 1], 2).ok(), Some(()));
        assert!(OTHER_LAYER.starts_with("RuntimeError: "));
    }
}
