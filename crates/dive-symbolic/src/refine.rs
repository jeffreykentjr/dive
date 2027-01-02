//! Set-domain refinement.
//!
//! A set field wider than 256 members starts with only the members it is
//! known to need ([`narrow`]). A search that emits another member reports it
//! ([`Error::Grow`]) and the revision is bound again with the larger
//! domain, until a pass closes. The Python engine runs each pass in a
//! child process; here the passes are a loop around [`Session::attempt`]
//! ([`step`]):
//!
//! - a pass that closes or ends in a counterexample is the revision's row,
//!   with `refinement_rounds`, `learned_members` and
//!   `initial_hint_members` after the tail;
//! - a pass that needs more members is followed by one with them added
//!   (`grow`): in the same manager from the layers this one closed, when it
//!   keeps only admitted states, else in a fresh manager from
//!   `Init`;
//! - a pass whose relation changed under a resident manager starts again in
//!   a fresh manager with the same members (`changed-relation`);
//! - a pass that is refused or runs out of nodes after it started from the
//!   previous revision's members or manager starts once more from nothing
//!   (`restart`);
//! - any other refusal or stop is the revision's row, with the refinement
//!   fields, and ends the session.
//!
//! The first pass of a revision starts from the members the previous
//! revision kept, in the manager that revision left when it succeeded. A
//! counterexample ends the pass's manager, as the Python worker exits.
//!
//! A pass ([`recheck()`]) keeps only admitted states when it needs no layers
//! (`refined_reachability`), reuses the previous closure when the
//! edit changes no shortest distance (`recheck_effects`), and otherwise runs
//! the layered search, so that a counterexample is a shortest one.
//!
//! Ported from `scripts/symbolic/engine.py` (`refined_search`, `refine_one`,
//! `recheck_refined`, `check_refined_layers`, `refined_reachability`,
//! `recheck_effects`, and the refinement block of `SourceModel.__init__`).
//! The worker protocol's own failures (a signal, a malformed reply, CUDD's
//! `exit(1)`) have no counterpart in process.

use std::collections::HashSet;

use num_bigint::{BigInt, BigUint};

use crate::bdd::Bdd;
use crate::count;
use crate::dialect;
use crate::error::{Coord, Error, StopReason, require, require_index_permutation};
use crate::input::SymbolicInput;
use crate::model::{Bound, Complete, Counts, Cx, Effect, Leaf, Model, Path, Refined, Types};
use crate::ordered::OrderedMap;
use crate::pyjson::Json;
use crate::pyrepr::{self, Key};
use crate::recheck;
use crate::report::{Count, Row};
use crate::schedule::Forward;
use crate::search;
use crate::session::{Flow, Mode, Options, Session, Step};
use crate::value::{Members, Value};
use crate::witness::Trace;

/// The refusal of `refined_search` for an option set-domain refinement
/// does not combine with.
pub const REFINE_ONLY: &str = "set-domain refinement supports reachability and validated traces";

/// The refusal of a growth that adds no member the pass did not have.
pub const NO_PROGRESS: &str = "no progress refining finite set domains";

/// The refusal of a growth past [`MEMBER_LIMIT`] members.
pub const TOO_WIDE: &str = "refined set domains exceed 512 state bits";

/// The refusal of a wide set field under index symmetry; binding answers it
/// with value-permutation symmetry.
pub const WITH_SYMMETRY: &str = "wide set-domain refinement with symmetry";

/// A set field with more members than this is narrowed.
pub const WIDE: usize = 256;

/// The most members refinement learns across all narrowed fields.
pub const MEMBER_LIMIT: usize = 512;

/// What refinement carries from one revision to the next.
#[derive(Clone, Debug, Default)]
pub struct State {
    /// The members the last successful revision kept: the next one's hints.
    pub hints: Vec<Coord>,
    /// How many passes of the last revision started from the layers of the
    /// pass before.
    pub resumed: usize,
    /// The layers the last pass closed before it needed more members.
    pub(crate) resume: Option<Resume>,
}

/// What [`refined_reachability`] had closed when a layer emitted a member
/// outside a narrowed field, over the layout of that pass. No state of an
/// earlier layer emits one, so a wider layout gives those states the same
/// successors and the same verdicts.
#[derive(Clone, Debug)]
pub(crate) struct Resume {
    reached: Bdd,
    frontier: Bdd,
    /// The layers expanded before `frontier`.
    depth: usize,
    layout: OrderedMap<Path, Leaf>,
}

impl Resume {
    /// `reached` and `frontier` over `cx`'s wider layout: each old bit at its
    /// new place and each new member absent. `None`, so that the pass starts
    /// from `Init`, when the new layout is not the old one with members of
    /// narrowed fields inserted between its bits.
    fn lift(&self, cx: &mut Cx<'_>) -> Result<Option<(Bdd, Bdd)>, Error> {
        let mut moved = Vec::new();
        for (path, old) in self.layout.iter() {
            match cx.model.layout.get(path) {
                Some(new) if new.choices == old.choices && new.bits.len() == old.bits.len() => {
                    moved.extend(old.bits.iter().copied().zip(new.bits.iter().copied()));
                }
                _ => return Ok(None),
            }
        }
        moved.sort_unstable_by_key(|&(old, _)| old.0);
        if !moved
            .windows(2)
            .all(|pair| matches!(pair, [a, b] if a.1.0 < b.1.0))
        {
            return Ok(None);
        }
        let mut added = Vec::new();
        for (path, leaf) in cx.model.layout.iter() {
            if self.layout.get(path).is_some() {
                continue;
            }
            let member = leaf.choices.is_none()
                && path
                    .split_last()
                    .is_some_and(|(_, field)| cx.model.whole_domains.contains_key(&field.to_vec()));
            if !member {
                return Ok(None);
            }
            added.extend(leaf.bits.iter().copied());
        }
        // From the last bit up, so that each conjunction only adds a node.
        added.sort_unstable_by_key(|bit| std::cmp::Reverse(bit.0));
        let mut absent = cx.manager.constant(true);
        for bit in added {
            let present = cx.manager.current(bit)?;
            let missing = cx.manager.not(&present)?;
            absent = cx.manager.and(&missing, &absent)?;
        }
        let pairs: Vec<_> = moved
            .iter()
            .filter(|(old, new)| old != new)
            .map(|(old, new)| (old.current(), new.current()))
            .collect();
        let reached = cx.manager.rename(&self.reached, &pairs)?;
        let frontier = cx.manager.rename(&self.frontier, &pairs)?;
        Ok(Some((
            cx.manager.and(&reached, &absent)?,
            cx.manager.and(&frontier, &absent)?,
        )))
    }
}

/// The `type(value).__name__` Python's `len()` names when it refuses.
fn python_type(value: &Value) -> &'static str {
    match value {
        Value::Bool(_) | Value::Function(_) | Value::Sparse(_) => "Function",
        Value::Atom(_) => "Atom",
        Value::Members(_) => "Members",
        Value::SparseSpace(_) => "SparseSpace",
        Value::FunctionSpace(_) => "FunctionSpace",
        Value::Functions(_) => "Functions",
        Value::PowerSet(_) => "PowerSet",
        Value::RecordSpace(_) => "RecordSpace",
        Value::IntegerUpdate(_) => "IntegerUpdate",
        Value::Sequence(_) => "Sequence",
        Value::SeqSpace(_) => "SeqSpace",
    }
}

/// Narrows every set bound of more than 256 members to the members in
/// `learned`, and records the full domain in the model's `whole_domains`:
/// the refinement block of `SourceModel.__init__`.
///
/// # Errors
///
/// [`WITH_SYMMETRY`] as [`Error::NeedsValuePermutation`] for a wide field
/// under index symmetry; Python's `len()` refusal for a set bound whose
/// domain has no size; a refusal for a wide domain that is a scalar or a
/// function rather than a finite set (the Python engine narrows it as one).
pub fn narrow(cx: &mut Cx<'_>, types: &mut Types, learned: &[Coord]) -> Result<(), Error> {
    let learned: HashSet<&Coord> = learned.iter().collect();
    let vars: Vec<_> = types.keys().copied().collect();
    for var in vars {
        let Some(Value::PowerSet(set)) = types.get(&var) else {
            continue;
        };
        let size = match &set.domain {
            Value::Members(members) => members.items.len(),
            Value::Atom(atom) => atom.0.len(),
            Value::Function(function) => function.0.len(),
            other => {
                return Err(Error::refusal(format!(
                    "object of type '{}' has no len()",
                    python_type(other)
                )));
            }
        };
        if size <= WIDE {
            continue;
        }
        require_index_permutation(!cx.model.symmetry, WITH_SYMMETRY)?;
        let Value::Members(domain) = &set.domain else {
            return Err(Error::refusal(
                "wide set-domain refinement needs a finite set domain",
            ));
        };
        let name = cx.model.names.get(var.index()).cloned().ok_or_else(|| {
            Error::Bug(format!("state variable {} is outside the document", var.0))
        })?;
        let path = vec![Key::Model(name)];
        let kept: Members = domain
            .items
            .iter()
            .filter(|(key, _)| {
                learned.contains(&Coord {
                    path: path.clone(),
                    key: (*key).clone(),
                })
            })
            .map(|(key, bit)| (key.clone(), bit.clone()))
            .collect();
        cx.model.whole_domains.insert(path, set.domain.clone());
        types.insert(var, Value::powerset(kept.into()));
    }
    Ok(())
}

/// Adds the members of `grown` that `learned` lacks, in `repr` order, and
/// says whether there was one.
///
/// # Errors
///
/// A refusal when a key has a character `repr` does not write.
pub fn absorb(learned: &mut Vec<Coord>, grown: &[Coord]) -> Result<bool, Error> {
    let grown = pyrepr::sort_by_repr(grown.iter(), |coord| {
        pyrepr::coord_repr(&coord.path, &coord.key)
    })?;
    let mut added = false;
    for coord in grown {
        if !learned.contains(coord) {
            learned.push(coord.clone());
            added = true;
        }
    }
    Ok(added)
}

/// The members each narrowed field of `model` kept, in `repr` order.
///
/// # Errors
///
/// A refusal when a key has a character `repr` does not write, or
/// [`Error::Bug`] for a narrowed field that is not a set.
pub fn kept(model: &Model) -> Result<Vec<Coord>, Error> {
    let mut members = Vec::new();
    for path in model.whole_domains.keys() {
        let bound = match path.first() {
            Some(Key::Model(name)) => model
                .names
                .iter()
                .position(|known| known == name)
                .and_then(|index| model.types.iter().find(|(var, _)| var.index() == index))
                .map(|(_, bound)| bound),
            _ => None,
        };
        let Some(Value::PowerSet(set)) = bound else {
            return Err(Error::Bug(
                "a narrowed field without a set bound".to_owned(),
            ));
        };
        let Value::Members(domain) = &set.domain else {
            return Err(Error::Bug("a narrowed field without members".to_owned()));
        };
        for key in domain.items.keys() {
            members.push(Coord {
                path: path.clone(),
                key: key.clone(),
            });
        }
    }
    pyrepr::sort_by_repr(members, |coord| pyrepr::coord_repr(&coord.path, &coord.key))
}

/// Whether a refusal or a stop of a pass that started from hints or a
/// resident manager is retried once from nothing: the worker's exits 2
/// and 4. A cancellation stops the whole check, as the Python supervisor
/// does.
fn restartable(error: &Error) -> bool {
    match error {
        refusal if refusal.is_unsupported() => true,
        Error::Stopped(reason) => !matches!(reason, StopReason::Canceled),
        _ => false,
    }
}

/// Checks one revision under refinement: the growth passes around
/// [`Session::attempt`], and the row with its refinement fields.
///
/// # Errors
///
/// [`REFINE_ONLY`] with a predicate or induction option; [`NO_PROGRESS`] and
/// [`TOO_WIDE`]; a cancellation; or a bug. A refusal
/// or a stop of the revision's model is the step's row, with
/// [`Flow::Stop`].
pub fn step(
    session: &mut Session,
    input: &SymbolicInput,
    options: &Options,
) -> Result<Step, Error> {
    require(
        options.verify_predicate.is_none()
            && options.mode != Mode::ProveInductive
            && !options.write_predicate,
        REFINE_ONLY,
    )?;
    let hints = session.refine.hints.clone();
    let mut learned = hints.clone();
    let mut discarded = false;
    let mut round = 0_usize;
    session.refine.resume = None;
    session.refine.resumed = 0;
    loop {
        round += 1;
        if round > 1 {
            // Each pass reads the document again.
        }
        let carried = session.refine.resume.is_some();
        let resident = session.manager.is_some() && !carried;
        let error = match session.attempt(input, options, Some(&learned), None) {
            Ok(step) => return finish(session, options, step, round, &hints, discarded),
            Err(error) => error,
        };
        // Only a completed successful pass keeps its manager, and one that
        // grows keeps it for the layers it closed.
        if matches!(error, Error::Grow(_)) && session.refine.resume.is_some() {
            session.unbind();
        } else {
            session.reset();
        }
        // Whatever else stops a pass that started from such layers is
        // judged again by a pass from `Init`.
        if carried && !matches!(error, Error::Grow(_) | Error::Stopped(StopReason::Canceled)) {
            round -= 1;
            continue;
        }
        match error {
            Error::ChangedRelation if resident => {}
            Error::ChangedRelation => {
                return Err(Error::Bug(
                    "refinement worker ended without a result (exit 7)".to_owned(),
                ));
            }
            Error::Grow(grown) => {
                require(absorb(&mut learned, &grown)?, NO_PROGRESS)?;
                if learned.len() > MEMBER_LIMIT && !hints.is_empty() && !discarded {
                    session.reset();
                    learned.clear();
                    discarded = true;
                    continue;
                }
                require(learned.len() <= MEMBER_LIMIT, TOO_WIDE)?;
            }
            error if restartable(&error) && (!hints.is_empty() || resident) && !discarded => {
                learned.clear();
                discarded = true;
            }
            error @ Error::Stopped(StopReason::Canceled) => {
                return Err(error);
            }
            error => {
                session.refine.hints.clear();
                // A layout escape may be the violation of the invariant that
                // declares the layout: an inferred layout decides (#2024).
                // Its row has no refined domains.
                let error = match error {
                    escape @ Error::LeavesLayout(_) => {
                        match session.inferred(input, options, escape) {
                            Ok(step) => return Ok(step),
                            Err(error @ Error::Stopped(StopReason::Canceled)) => return Err(error),
                            Err(error) => error,
                        }
                    }
                    other => other,
                };
                let mut row = Row::terminal(&error);
                row.reserve("module")
                    .reserve("config")
                    .insert("refinement_rounds", round)
                    .insert("learned_members", learned.len())
                    .insert("initial_hint_members", 0_u64)
                    .reserve("seconds");
                if let Some(progress) = &session.limits.search_progress
                    && let Some(sample) = progress.latest()
                {
                    row.insert("progress", sample);
                }
                return Ok(Step {
                    row,
                    finding: None,
                    induction: None,
                    predicate: None,
                    flow: Flow::Stop(error.status()),
                });
            }
        }
    }
}

/// The row of a pass that closed or ended in a counterexample: the pass's
/// row without `domain_members`, its tail reserved, then the refinement
/// fields.
fn finish(
    session: &mut Session,
    options: &Options,
    step: Step,
    round: usize,
    hints: &[Coord],
    discarded: bool,
) -> Result<Step, Error> {
    let Step {
        mut row,
        finding,
        predicate,
        ..
    } = step;
    row.remove("domain_members");
    let current = match &session.previous {
        Some(bound) => kept(&bound.model)?,
        None => return Err(Error::Bug("a refined pass without its model".to_owned())),
    };
    if let Some(finding) = &finding {
        // The worker validated the trace and the parent moved the first
        // one to the trace file after the worker's tail.
        let to_file = options.trace_file && finding.first;
        row.reserve("trace_validated");
        if !to_file {
            row.reserve("trace");
        }
        for key in ["format", "module", "config", "seconds"] {
            row.reserve(key);
        }
        if to_file {
            row.reserve("trace_file");
        }
    } else {
        for key in ["format", "module", "config", "seconds"] {
            row.reserve(key);
        }
    }
    let initial = if discarded {
        0
    } else {
        current.iter().filter(|coord| hints.contains(coord)).count()
    };
    row.insert("refinement_rounds", round)
        .insert("learned_members", current.len())
        .insert("initial_hint_members", initial);
    if finding.is_some() {
        // The worker that found a counterexample has exited.
        session.reset();
        session.refine.hints.clear();
    } else {
        session.refine.hints = current;
    }
    Ok(Step {
        row,
        finding,
        induction: None,
        predicate,
        flow: Flow::Continue,
    })
}

/// One refined pass over the model, after `previous` when there is one:
/// `engine.py`'s `recheck_refined`.
///
/// # Errors
///
/// [`Error::Grow`] when a reachable state emits a member outside a narrowed
/// field, [`Error::ChangedRelation`] when `previous` cannot answer for this
/// relation, a refusal, a stop, or the witness reconstruction's error.
pub fn recheck(
    cx: &mut Cx<'_>,
    previous: Option<&Bound>,
    keep_layers: bool,
) -> Result<(Row, Option<Trace>), Error> {
    cx.model.doc.require_unconstrained_actions()?;
    // Rejected emissions in an earlier search contribute to its counts
    // even when both revisions agree on every accepted transition.
    let Some(previous) = previous.filter(|prior| prior.model.doc.action_constraints.is_empty())
    else {
        return if keep_layers {
            refined_layers(cx, None)
        } else {
            refined_reachability(cx)
        };
    };
    let Some(refined) = previous.model.refined_result.clone() else {
        // Release the old closure before exploring a different relation.
        return Err(Error::ChangedRelation);
    };
    if !dialect::same_encoding_and_admission(cx, previous)?
        || cx.model.whole_domains != previous.model.whole_domains
        || cx.model.missing != previous.model.missing
    {
        return Err(Error::ChangedRelation);
    }
    let reached = refined.reached;
    let generated = match recheck_effects(cx, previous, &reached, &refined.counts.generated) {
        Ok(generated) => generated,
        Err(Error::ChangedRelation) if keep_layers && previous.model.complete.is_some() => {
            return refined_layers(cx, Some(previous));
        }
        Err(error) => return Err(error),
    };

    let proved: Vec<&Bdd> = previous.model.properties.iter().map(|(_, p)| p).collect();
    let added: Vec<Bdd> = cx
        .model
        .properties
        .iter()
        .filter(|(_, property)| !proved.contains(&property))
        .map(|(_, property)| property.clone())
        .collect();
    // Core reads the invariants of Init, the reached states and every
    // emission, excluded ones too, where a recorded partial operator can
    // fail; the layered search refuses or reports in its order.
    if !cx.model.invariant_partials.is_empty() {
        let start = cx.manager.or(&cx.model.initial, &reached)?;
        if cx.model.meets_invariant_partials(cx.manager, &start)? {
            return search::step(cx);
        }
        for (guard, parts) in crate::schedule::expansion(cx)? {
            let image = search::image(cx, &reached, &guard, &parts)?;
            if cx.model.meets_invariant_partials(cx.manager, &image)? {
                return search::step(cx);
            }
        }
    }
    if !added.is_empty() {
        // Excluded Init and emissions are subject to invariants, even though
        // they do not enter the reached set or contribute outgoing actions.
        let holds = cx.manager.conjunction(&added)?;
        let bad = cx.manager.not(&holds)?;
        let start = cx.manager.or(&cx.model.initial, &reached)?;
        let shown = cx.manager.and(&start, &bad)?;
        if !cx.manager.is_false(&shown) {
            return search::step(cx);
        }
        for (guard, parts) in crate::schedule::expansion(cx)? {
            let image = search::image(cx, &reached, &guard, &parts)?;
            let shown = cx.manager.and(&image, &bad)?;
            if !cx.manager.is_false(&shown) {
                return search::step(cx);
            }
        }
    }
    if cx.model.doc.check_deadlock
        && (!previous.model.doc.check_deadlock || cx.model.effects != previous.model.effects)
    {
        let actions = crate::schedule::expansion(cx)?;
        let enabled = cx.manager.any(actions.iter().map(|(guard, _)| guard))?;
        let disabled = cx.manager.not(&enabled)?;
        let stuck = cx.manager.and(&reached, &disabled)?;
        if !cx.manager.is_false(&stuck) {
            return search::step(cx);
        }
    }
    let counts = Counts {
        distinct: refined.counts.distinct,
        generated,
    };
    cx.model.refined_result = Some(Refined {
        reached: reached.clone(),
        depth: refined.depth,
        counts: counts.clone(),
    });
    if keep_layers && let Some(complete) = &previous.model.complete {
        cx.model.complete = Some(Complete {
            reached: complete.reached.clone(),
            layers: complete.layers.clone(),
            counts: counts.clone(),
        });
    }
    let row = search::success(
        cx,
        refined.depth,
        &reached,
        Count(counts.distinct),
        Count(counts.generated),
        true,
    )?;
    Ok((row, None))
}

/// The layered search after `previous`, keeping the admitted closure for
/// the next revision: `check_refined_layers`.
fn refined_layers(
    cx: &mut Cx<'_>,
    previous: Option<&Bound>,
) -> Result<(Row, Option<Trace>), Error> {
    let (row, trace) = match previous {
        Some(previous) => recheck::step(cx, previous)?,
        None => search::step(cx)?,
    };
    if trace.is_none() {
        let Some(complete) = cx.model.complete.clone() else {
            return Err(Error::Bug("a closed search without a result".to_owned()));
        };
        let reached = cx.manager.and(&complete.reached, &cx.model.constraint)?;
        let depth = search::depth(cx, &complete.layers)?;
        cx.model.refined_result = Some(Refined {
            reached,
            depth,
            counts: complete.counts,
        });
    }
    Ok((row, trace))
}

/// Checks every emission, keeping only admitted states during the pass:
/// `refined_reachability`. A violation repeats the check with ordered
/// layers, for an independently replayed shortest witness.
fn refined_reachability(cx: &mut Cx<'_>) -> Result<(Row, Option<Trace>), Error> {
    let constraint = cx.model.constraint.clone();
    let initial = cx.model.initial.clone();
    let mut reached = cx.manager.and(&initial, &constraint)?;
    let mut frontier = reached.clone();
    if search::first_violation(cx, &initial)?.is_some() {
        return search::step(cx);
    }
    let terms: Vec<Bdd> = cx
        .model
        .properties
        .iter()
        .map(|(_, property)| property.clone())
        .collect();
    let invariant = cx.manager.conjunction(&terms)?;
    let violating = cx.manager.not(&invariant)?;
    let mut depth = 0_usize;
    if let Some(resume) = cx.resume.take()
        && let Some((closed, open)) = resume.lift(cx)?
    {
        (reached, frontier, depth) = (closed, open, resume.depth);
        cx.resumed = true;
    }
    let mut forward = Some(Forward::default());
    let mut last = None;
    while !cx.manager.is_false(&frontier) {
        let states = Layer {
            depth: depth + 1,
            reached: &reached,
            frontier: &frontier,
        };
        match layer(cx, forward.as_mut(), &states, &violating, &mut last) {
            Ok(Some((closed, open))) => {
                reached = closed;
                frontier = open;
                depth += 1;
            }
            Ok(None) => {
                drop(forward);
                return search::step(cx);
            }
            Err(Error::Stopped(StopReason::NodeBudget { .. })) if forward.is_some() => {
                // The schedule holds relations between layers. Release
                // them and retry the same frontier one action at a time.
                forward = None;
                cx.manager.collect_garbage();
            }
            Err(error) => {
                if matches!(error, Error::Grow(_)) {
                    cx.resume = Some(Resume {
                        reached,
                        frontier,
                        depth,
                        layout: cx.model.layout.clone(),
                    });
                } else if error.is_unsupported()
                    && let Some(progress) = &cx.limits.search_progress
                    && let Some((depth, admitted)) = last
                {
                    // As in the layered search, a refusal counts its last
                    // layer; a stop has no budget left for that.
                    progress.sample(cx, depth, &admitted, false)?;
                }
                return Err(error);
            }
        }
    }
    drop(forward);
    let symmetry = cx.model.symmetry;
    let initial_generated = cx.model.initial_generated.clone();
    let counts = dialect::counts(cx, &reached, symmetry, &initial_generated)?;
    // The constraint may exclude every initial state, which still makes one
    // layer. An empty Init makes none.
    let depth = depth.max(usize::from(!cx.manager.is_false(&initial)));
    cx.model.refined_result = Some(Refined {
        reached: reached.clone(),
        depth,
        counts: counts.clone(),
    });
    let row = search::success(
        cx,
        depth,
        &reached,
        Count(counts.distinct),
        Count(counts.generated),
        false,
    )?;
    Ok((row, None))
}

/// Check *all* emissions before applying the state constraint. A
/// violation or a possible evaluation error needs the ordered search.
fn admit(cx: &mut Cx<'_>, emitted: &Bdd, violating: &Bdd) -> Result<Option<Bdd>, Error> {
    let bad = cx.manager.and(emitted, violating)?;
    if !cx.manager.is_false(&bad) || cx.model.meets_invariant_partials(cx.manager, emitted)? {
        return Ok(None);
    }
    Ok(Some(cx.manager.and(emitted, &cx.model.constraint)?))
}

/// The states a refined pass is about to expand.
struct Layer<'a> {
    /// The one-based layer of `frontier`.
    depth: usize,
    reached: &'a Bdd,
    frontier: &'a Bdd,
}

/// Intersection distributes over union. Check and constrain one image
/// per layer using the same schedule as exhaustive search. Without a
/// schedule, filter each action separately before taking the union.
fn layer(
    cx: &mut Cx<'_>,
    forward: Option<&mut Forward>,
    states: &Layer<'_>,
    violating: &Bdd,
    last: &mut Option<(usize, Bdd)>,
) -> Result<Option<(Bdd, Bdd)>, Error> {
    let Layer {
        depth,
        reached,
        frontier,
    } = *states;
    if search::first_violation(cx, frontier)?.is_some() {
        return Ok(None);
    }
    search::observe_progress(cx, depth, reached, false, last)?;
    let successors = if let Some(plan) = forward {
        let emitted = plan.image(cx, frontier)?;
        let Some(admitted) = admit(cx, &emitted, violating)? else {
            return Ok(None);
        };
        admitted
    } else {
        let mut joined = cx.manager.constant(false);
        for (guard, parts) in crate::schedule::expansion(cx)? {
            let emitted = search::image(cx, frontier, &guard, &parts)?;
            let Some(admitted) = admit(cx, &emitted, violating)? else {
                return Ok(None);
            };
            joined = cx.manager.or(&joined, &admitted)?;
        }
        joined
    };
    let unseen = cx.manager.not(reached)?;
    let next = cx.manager.and(&successors, &unseen)?;
    Ok(Some((cx.manager.or(reached, &next)?, next)))
}

/// The guarded effects of `left` that `right` does not cover, with the
/// multiplicity left over: Python's `Counter` difference.
fn difference(
    left: &OrderedMap<(Bdd, Effect), u64>,
    right: &OrderedMap<(Bdd, Effect), u64>,
) -> Vec<((Bdd, Effect), u64)> {
    left.iter()
        .filter_map(|(key, &count)| {
            let over = count.saturating_sub(right.get(key).copied().unwrap_or(0));
            (over > 0).then(|| (key.clone(), over))
        })
        .collect()
}

/// Whether some state of `states` changes a bit under `update`.
fn moves(cx: &mut Cx<'_>, states: &Bdd, update: &Effect) -> Result<bool, Error> {
    for (bit, value) in update.iter() {
        let current = cx.manager.current(*bit)?;
        let same = cx.manager.equiv(&current, value)?;
        let differs = cx.manager.not(&same)?;
        let moved = cx.manager.and(states, &differs)?;
        if !cx.manager.is_false(&moved) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The generated count of the previous closure under this revision's
/// witnesses: `recheck_effects`. Distances are preserved when every changed
/// edge from a reachable source stutters or lands in an admitted root.
/// Under symmetry the count is of representative outdegrees, so it is
/// counted again.
///
/// # Errors
///
/// [`Error::ChangedRelation`] when a changed edge may shorten or lengthen a
/// path; a stop.
fn recheck_effects(
    cx: &mut Cx<'_>,
    previous: &Bound,
    reached: &Bdd,
    generated: &BigUint,
) -> Result<BigUint, Error> {
    let mut total = BigInt::from(generated.clone())
        + BigInt::from(cx.model.initial_generated.clone())
        - BigInt::from(previous.model.initial_generated.clone());
    if cx.model.effects == previous.model.effects {
        return unsigned(&total);
    }

    // An effect is a deterministic simultaneous assignment. For each edited
    // assignment, compare the union of enabling guards on reachable sources.
    // Self-loops and edges into Init never precede a shortest path to a new
    // state.
    let removed = difference(&previous.model.effects, &cx.model.effects);
    let added = difference(&cx.model.effects, &previous.model.effects);
    for (update, removed_guard, added_guard) in recheck::changed_guards(cx, previous)? {
        let either = cx.manager.or(&removed_guard, &added_guard)?;
        let changed = cx.manager.and(reached, &either)?;
        if cx.manager.is_false(&changed) || !moves(cx, &changed, &update)? {
            continue;
        }
        // Substitute simultaneously into the root predicate. Every changed
        // edge from the remaining sources must leave its own source fixed.
        let roots = cx.manager.and(&cx.model.initial, &cx.model.constraint)?;
        let entered = cx.manager.compose(&roots, &update)?;
        let outside = cx.manager.not(&entered)?;
        let nonroot = cx.manager.and(&changed, &outside)?;
        if moves(cx, &nonroot, &update)? {
            return Err(Error::ChangedRelation);
        }
    }

    // Duplicate witnesses can change the generated count even when every
    // destination is identical. Symmetry counts representative outdegrees.
    if cx.model.symmetry {
        let initial_generated = cx.model.initial_generated.clone();
        return Ok(dialect::counts(cx, reached, true, &initial_generated)?.generated);
    }
    for (negative, effects) in [(true, removed), (false, added)] {
        for ((guard, _), multiplicity) in effects {
            let sources = cx.manager.and(reached, &guard)?;
            let edges = BigInt::from(count::state_count(cx, &sources)?) * multiplicity;
            if negative {
                total -= edges;
            } else {
                total += edges;
            }
        }
    }
    unsigned(&total)
}

/// A count that must not be negative.
fn unsigned(total: &BigInt) -> Result<BigUint, Error> {
    total
        .to_biguint()
        .ok_or_else(|| Error::Bug("a negative generated count".to_owned()))
}

/// The members each narrowed field kept, in `repr` order, as `json.dumps`
/// sees the `(path, member)` pairs.
///
/// # Errors
///
/// As [`kept`].
pub fn domain_members(cx: &mut Cx<'_>) -> Result<Json, Error> {
    Ok(Json::Array(
        kept(cx.model)?
            .iter()
            .map(|coord| pyrepr::coord_json(&coord.path, &coord.key))
            .collect(),
    ))
}

#[cfg(test)]
mod tests {
    use super::{NO_PROGRESS, TOO_WIDE, absorb, restartable};
    use crate::error::{Coord, Error, StopReason};
    use crate::pyrepr::Key;

    fn member(key: i64) -> Coord {
        Coord {
            path: vec![Key::Model("mail".into())],
            key: Key::Int(key),
        }
    }

    #[test]
    fn growth_adds_new_members_in_repr_order() -> Result<(), Error> {
        let mut learned = vec![member(5)];
        assert!(absorb(&mut learned, &[member(2), member(10), member(5)])?);
        assert_eq!(learned, [member(5), member(10), member(2)]);
        assert!(!absorb(&mut learned, &[member(2)])?);
        assert_eq!(NO_PROGRESS, "no progress refining finite set domains");
        assert_eq!(TOO_WIDE, "refined set domains exceed 512 state bits");
        Ok(())
    }

    #[test]
    fn only_refusals_and_budgets_restart() {
        assert!(restartable(&Error::refusal("outside finite layout")));
        assert!(restartable(&Error::Stopped(StopReason::NodeBudget {
            budget: 1
        })));
        assert!(!restartable(&Error::Stopped(StopReason::Canceled)));
        assert!(!restartable(&Error::Bug("missing predecessor".into())));
    }
}
