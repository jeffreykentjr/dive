//! Layered breadth-first search.
//!
//! A fresh search: one layer per depth, each checked for violations before
//! it is expanded, then exact counts over the admitted states. The row and
//! its key order are built here.
//!
//! Each layer expands the admitted part of the frontier, or every admitted
//! state reached so far when that diagram has strictly fewer nodes: the
//! successors of earlier layers are already reached, so both give the same
//! next frontier. Excluded emissions (states outside the `CONSTRAINT`) stay
//! in the layers for witnesses and are never expanded.
//!
//! Ported from `scripts/symbolic/engine.py` (`violations`, `image`, the
//! fresh path of `check`, `depth`, `failure`, `success`). Slice K6a fills
//! the search and its counts; witness decoding is slice K6b's.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use crate::bdd::{Bdd, Manager};
use crate::dialect;
use crate::error::{Coord, Error, LayoutExit};
use crate::input::VIEW_OBLIGATION;
use crate::model::{Complete, Counts, Cx, Parts};
use crate::partition;
use crate::pyjson::Json;
use crate::report::{Count, Ending, Row};
use crate::schedule;
use crate::step_box;
use crate::witness::Trace;

mod quotient;

/// Which set a layer expanded.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Source {
    /// The admitted part of the new frontier.
    Frontier,
    /// Every admitted state reached so far, because its diagram is strictly
    /// smaller.
    Reached,
}

impl Source {
    /// The name the replay fixtures use: `frontier` or `reached`.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Frontier => "frontier",
            Self::Reached => "reached",
        }
    }
}

/// One expansion of the layered search, as it begins.
#[derive(Clone, Copy, Debug)]
pub struct Expansion<'a> {
    /// The layer being expanded, counted from 1 for the initial states.
    pub depth: usize,
    /// The layer: the states first reached at this depth.
    pub frontier: &'a Bdd,
    /// Every state reached so far, the layer included.
    pub reached: &'a Bdd,
    /// The set chosen for expansion.
    pub source: Source,
    /// The nodes of the chosen set's diagram.
    pub source_nodes: usize,
}

/// How a layered search ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// A layer holds a violation.
    Violation {
        /// The layers up to and including the violating one.
        layers: Vec<Bdd>,
        /// The violating states of the last layer.
        target: Bdd,
        /// What they violate.
        ending: Ending,
    },
    /// The search closed without a violation. The model's
    /// [`complete`](crate::model::Model::complete) holds the result.
    Closed,
}

/// Every action of the model: the guard of each merged witness with its
/// effect's partitions, the Python engine's `self.actions`. The partitions
/// are built on first use ([`partition::actions`]).
///
/// # Errors
///
/// [`partition::actions`]'s error.
pub fn actions(cx: &mut Cx<'_>) -> Result<Vec<(Bdd, Parts)>, Error> {
    partition::actions(cx)
}

/// The violations among `states`, in report order: each invariant, then
/// deadlock. Each comes with the states that show it.
///
/// # Errors
///
/// [`Error::Grow`] when an admitted state emits a member outside a narrowed
/// field, the refusal `reachable source emits an assignment outside finite
/// layout`, or a stop.
pub fn violations(cx: &mut Cx<'_>, states: &Bdd) -> Result<Vec<(Ending, Bdd)>, Error> {
    scan(cx, states, false, None)
}

/// The first of [`violations`], computing no further: Python's
/// `next(self.violations(states), None)`.
///
/// # Errors
///
/// As [`violations`].
pub fn first_violation(cx: &mut Cx<'_>, states: &Bdd) -> Result<Option<(Ending, Bdd)>, Error> {
    Ok(scan(cx, states, true, None)?.into_iter().next())
}

/// Check a single exact breadth-first layer. The depth lets the source
/// evaluator confirm a partial operator on this revision's own frontier.
pub(crate) fn first_at_layer(
    cx: &mut Cx<'_>,
    states: &Bdd,
    depth: usize,
) -> Result<Option<(Ending, Bdd)>, Error> {
    Ok(scan(cx, states, true, Some(depth))?.into_iter().next())
}

/// The body of `violations`, a generator in Python: the admission checks
/// run first, then each violation as it is asked for.
fn scan(
    cx: &mut Cx<'_>,
    states: &Bdd,
    first: bool,
    layer: Option<usize>,
) -> Result<Vec<(Ending, Bdd)>, Error> {
    let constraint = cx.model.constraint.clone();
    let admitted = cx.manager.and(states, &constraint)?;
    let at_layer = |error: Error| match layer {
        Some(depth) => error.at_layer(depth),
        None => error,
    };
    let missing = emitted_members(cx, &admitted)?;
    if !missing.is_empty() {
        return Err(Error::Grow(missing));
    }
    if crate::path::leaves_layout(cx, &admitted)? {
        return Err(Error::LeavesLayout(LayoutExit::Reached));
    }

    // TLC reads the invariants of a state as it adds it, and fails on a
    // partial operator there before any of them is judged.
    cx.model
        .check_state_partials(cx.manager, states, &admitted)
        .map_err(at_layer)?;
    let mut found = Vec::new();
    for (name, property) in &cx.model.properties {
        let bad = cx.manager.not(property)?;
        let shown = cx.manager.and(states, &bad)?;
        if !cx.manager.is_false(&shown) {
            found.push((Ending::Invariant { name: name.clone() }, bad));
            if first {
                return Ok(found);
            }
        }
    }
    // An invariant violation of these states is found before their actions
    // are evaluated; the actions come before a deadlock.
    if found.is_empty() {
        cx.model
            .check_action_partials(cx.manager, &admitted)
            .map_err(at_layer)?;
    }
    if cx.model.doc.check_deadlock {
        // A state whose every step an `ACTION_CONSTRAINT` rejects has
        // successors, as TLC counts them.
        let mut guards = actions(cx)?;
        guards.extend(partition::excluded(cx)?);
        let enabled = cx.manager.any(guards.iter().map(|(guard, _)| guard))?;
        let disabled = cx.manager.not(&enabled)?;
        let bad = cx.manager.and(&constraint, &disabled)?;
        let shown = cx.manager.and(states, &bad)?;
        if !cx.manager.is_false(&shown) {
            // TLC reads a successor's invariants while it still expands
            // these states, so an evaluation error there and the deadlock
            // come in its search order, which is not ported.
            if !cx.model.invariant_partials.is_empty() {
                let successors = crate::schedule::forward(cx, &admitted)?;
                let inside = cx.manager.and(&successors, &constraint)?;
                cx.model
                    .check_state_partials(cx.manager, &successors, &inside)?;
            }
            found.push((Ending::Deadlock, bad));
        }
    }
    Ok(found)
}

/// The members outside their narrowed fields that one of `admitted` emits,
/// in the order of [`Model::missing`](crate::model::Model::missing). A
/// refined model can know hundreds of them and a layer emits few or none, so
/// the search goes down a tree of their unions instead of walking `admitted`
/// once for each member.
fn emitted_members(cx: &mut Cx<'_>, admitted: &Bdd) -> Result<Vec<Coord>, Error> {
    // The tree is kept for the next layer while its leaves are still the
    // members' sources.
    if !cx
        .model
        .missing_unions
        .first()
        .map_or(cx.model.missing.is_empty(), |leaves| {
            leaves.iter().eq(cx.model.missing.values())
        })
    {
        // A failed `or` must leave no partial tree behind: its leaves would
        // still match, and only the subtree under its first node be read.
        let mut tree = Vec::new();
        let mut level: Vec<Bdd> = cx.model.missing.values().cloned().collect();
        while level.len() > 1 {
            let mut joined = Vec::with_capacity(level.len().div_ceil(2));
            for pair in level.chunks(2) {
                joined.push(match pair {
                    [left, right] => cx.manager.or(left, right)?,
                    _ => pair[0].clone(),
                });
            }
            tree.push(std::mem::replace(&mut level, joined));
        }
        if !level.is_empty() {
            tree.push(level);
        }
        cx.model.missing_unions = tree;
    }
    let unions = &cx.model.missing_unions;
    let mut emitted = Vec::new();
    // Each child's source set is contained in the parent union. Test
    // both children on their parent's hit. That gives exactly admitted
    // AND child, even when siblings overlap.
    // Leftmost last keeps the original order of the missing members.
    let mut pending = Vec::new();
    if let Some(top) = unions.len().checked_sub(1) {
        pending.push((top, 0, admitted.clone()));
    }
    while let Some((level, index, candidates)) = pending.pop() {
        let Some(union) = unions.get(level).and_then(|nodes| nodes.get(index)) else {
            continue;
        };
        let hit = cx.manager.and(&candidates, union)?;
        if cx.manager.is_false(&hit) {
            continue;
        }
        if let Some(below) = level.checked_sub(1) {
            pending.push((below, 2 * index + 1, hit.clone()));
            pending.push((below, 2 * index, hit));
        } else if let Some((coord, _)) = cx.model.missing.get_index(index) {
            emitted.push(coord.clone());
        }
    }
    Ok(emitted)
}

/// The image of `states` under one action: the guard, then each partition's
/// relation with its current bits quantified away and its next bits renamed
/// back, in order.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for an undeclared variable.
pub fn image(cx: &mut Cx<'_>, states: &Bdd, guard: &Bdd, parts: &Parts) -> Result<Bdd, Error> {
    let mut result = cx.manager.and(states, guard)?;
    for part in parts.iter() {
        let quantified = cx
            .manager
            .and_exists(&result, &part.relation, &part.quantify)?;
        result = cx.manager.rename(&quantified, &part.rename)?;
    }
    Ok(result)
}

/// The depth TLC reports for these layers: their number, less one when the
/// last holds only excluded emissions. The depth is zero for an empty
/// initial predicate and one if the constraint excludes all initial states.
///
/// # Errors
///
/// A stop.
pub fn depth(cx: &mut Cx<'_>, layers: &[Bdd]) -> Result<usize, Error> {
    let Some(last) = layers.last() else {
        return Ok(0);
    };
    let admitted = cx.manager.and(last, &cx.model.constraint)?;
    let excluded = usize::from(cx.manager.is_false(&admitted));
    Ok((layers.len() - excluded).max(1))
}

/// Runs the layered search from the initial states. `observe` sees each
/// expansion before its images are taken.
///
/// On [`Outcome::Closed`] the model's `complete` holds every state reached,
/// the layers and the counts of the admitted states.
///
/// # Errors
///
/// A violation scan's error, a stop, or `observe`'s error.
pub fn layered(
    cx: &mut Cx<'_>,
    observe: &mut dyn FnMut(&Manager, &Expansion<'_>) -> Result<(), Error>,
) -> Result<Outcome, Error> {
    cx.model.complete = None;
    match walk(
        cx,
        &mut schedule::Forward::default(),
        observe,
        None,
        None,
        None,
    )? {
        Walk::Violation {
            layers,
            target,
            ending,
            ..
        } => Ok(Outcome::Violation {
            layers: retained(layers)?,
            target,
            ending,
        }),
        Walk::Closed {
            reached, layers, ..
        } => {
            let (_, counts) = closure_counts(cx, &reached)?;
            cx.model.complete = Some(Complete {
                reached,
                layers: retained(layers)?,
                counts,
            });
            Ok(Outcome::Closed)
        }
    }
}

enum Walk {
    Violation {
        layers: Option<Vec<Bdd>>,
        depth: usize,
        target: Bdd,
        ending: Ending,
    },
    Closed {
        layers: Option<Vec<Bdd>>,
        depth: usize,
        reached: Bdd,
    },
}

fn retained(layers: Option<Vec<Bdd>>) -> Result<Vec<Bdd>, Error> {
    layers.ok_or_else(|| Error::Bug("a retained search without its layers".to_owned()))
}

/// Maps a set of labeled states to class representatives. A reduced
/// walk never retains its layers for reuse or witness reconstruction.
type Reduce<'a> = dyn Fn(&mut Manager, Bdd) -> Result<Bdd, Error> + 'a;

/// The latest sampled layer of a forward search, shared with its supervisor.
/// Each sample contains exact assignment counts for one layout. It makes
/// no claim about layers the worker has yet to check.
///
/// ~~~
/// use dive_symbolic::search::Progress;
/// let progress = Progress::default();
/// progress.request();
/// assert!(progress.latest().is_none());
/// ~~~
#[derive(Clone, Debug, Default)]
pub struct Progress(Arc<Samples>);

/// What a sample counts under symmetry, where the final `distinct` counts one
/// state for each class.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Unit {
    States,
    Classes,
}

impl Unit {
    const fn name(self) -> &'static str {
        match self {
            Self::States => "states",
            Self::Classes => "classes",
        }
    }
}

#[derive(Debug, Default)]
struct Samples {
    requested: AtomicBool,
    latest: Mutex<Option<Json>>,
}

impl Progress {
    /// Ask the worker to count the next layer it expands.
    pub fn request(&self) {
        self.0.requested.store(true, Ordering::Relaxed);
    }

    /// The depth, admitted state assignments and decision nodes of the
    /// last sample; the compiled search gives no nodes. No BDD handle leaves the search thread.
    #[must_use]
    pub fn latest(&self) -> Option<Json> {
        self.slot().clone()
    }

    /// Forget a previous revision or a layout the search has discarded.
    pub fn clear(&self) {
        *self.slot() = None;
    }

    fn slot(&self) -> std::sync::MutexGuard<'_, Option<Json>> {
        self.0
            .latest
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    pub(crate) fn path_layer(&self, depth: u32, manager: &Manager) {
        if self.0.requested.swap(false, Ordering::Relaxed) || depth == 0 {
            let mut row = Row::new();
            row.insert("path_depth", u64::from(depth))
                .insert("nodes", manager.stats().nodes);
            *self.slot() = Some(row.to_json());
        }
    }

    /// The compiled search has no decision nodes to count. `unit` is what
    /// `admitted` counts, given under symmetry.
    pub(crate) fn packed_layer(&self, depth: u64, admitted: u64, unit: Option<Unit>) {
        if self.0.requested.swap(false, Ordering::Relaxed) || depth == 1 {
            let mut row = Row::new();
            row.insert("depth", depth)
                .insert("admitted_states", admitted);
            if let Some(unit) = unit {
                row.insert("unit", unit.name());
            }
            *self.slot() = Some(row.to_json());
        }
    }

    /// Counts `admitted`, the states a search reached: one of each class when
    /// it is `reduced`.
    pub(crate) fn sample(
        &self,
        cx: &Cx<'_>,
        depth: usize,
        admitted: &Bdd,
        reduced: bool,
    ) -> Result<(), Error> {
        let bits: Vec<_> = cx.model.variables().collect();
        let states = cx.manager.sat_count(admitted, &bits)?;
        let mut row = Row::new();
        row.insert("depth", depth)
            .insert("admitted_states", states)
            .insert("nodes", cx.manager.stats().nodes);
        if cx.model.symmetry {
            let unit = if reduced { Unit::Classes } else { Unit::States };
            row.insert("unit", unit.name());
        }
        *self.slot() = Some(row.to_json());
        Ok(())
    }
}

fn walk(
    cx: &mut Cx<'_>,
    forward: &mut schedule::Forward,
    observe: &mut dyn FnMut(&Manager, &Expansion<'_>) -> Result<(), Error>,
    history_budget: Option<usize>,
    stop_at: Option<usize>,
    reduce: Option<&Reduce<'_>>,
) -> Result<Walk, Error> {
    // Reconstructing a witness must not roll the progress report back.
    let mut last = None;
    let result = walk_layers(
        cx,
        forward,
        observe,
        history_budget,
        stop_at,
        reduce,
        &mut last,
    );
    if let Some(progress) = &cx.limits.search_progress
        && let Err(error) = &result
    {
        if matches!(
            error,
            Error::LeavesLayout(_)
                | Error::Grow(_)
                | Error::NeedsValuePermutation(_)
                | Error::ChangedRelation
        ) {
            progress.clear();
        } else if error.is_unsupported()
            && let Some((depth, admitted)) = last
        {
            // On a refusal, update even between supervisor polls. A stop
            // has no budget left for counting, so it uses the last sample.
            progress.sample(cx, depth, &admitted, reduce.is_some())?;
        }
    }
    result
}

/// At depth one an initial property comes after invariants, before deadlock.
pub(crate) fn layer_violation(
    cx: &mut Cx<'_>,
    depth: usize,
    frontier: &Bdd,
) -> Result<Option<(Ending, Bdd)>, Error> {
    let violated = first_at_layer(cx, frontier, depth)?;
    if depth == 1
        && !matches!(violated, Some((Ending::Invariant { .. }, _)))
        && let Some(found) = broken_initially(cx, frontier)?
    {
        return Ok(Some(found));
    }
    Ok(violated)
}

pub(crate) fn observe_progress(
    cx: &Cx<'_>,
    depth: usize,
    admitted: &Bdd,
    reduced: bool,
    last: &mut Option<(usize, Bdd)>,
) -> Result<(), Error> {
    if let Some(progress) = &cx.limits.search_progress {
        if progress.0.requested.swap(false, Ordering::Relaxed) || last.is_none() {
            progress.sample(cx, depth, admitted, reduced)?;
        }
        *last = Some((depth, admitted.clone()));
    }
    Ok(())
}

fn walk_layers(
    cx: &mut Cx<'_>,
    forward: &mut schedule::Forward,
    observe: &mut dyn FnMut(&Manager, &Expansion<'_>) -> Result<(), Error>,
    history_budget: Option<usize>,
    stop_at: Option<usize>,
    reduce: Option<&Reduce<'_>>,
    last: &mut Option<(usize, Bdd)>,
) -> Result<Walk, Error> {
    let constraint = cx.model.constraint.clone();
    let mut reached = cx.model.initial.clone();
    if let Some(reduce) = reduce {
        reached = reduce(cx.manager, reached)?;
    }
    let mut frontier = reached.clone();
    let mut layers = reduce.is_none().then(Vec::new);
    let mut depth = 0;
    let mut admitted_depth = 0;
    while !cx.manager.is_false(&frontier) {
        depth += 1;
        if let Some(retained) = &mut layers {
            retained.push(frontier.clone());
        }
        if let Some((ending, bad)) = layer_violation(cx, depth, &frontier)? {
            let target = cx.manager.and(&frontier, &bad)?;
            return Ok(Walk::Violation {
                layers,
                depth,
                target,
                ending,
            });
        }
        if stop_at == Some(depth) {
            break;
        }
        let mut sources = cx.manager.and(&frontier, &constraint)?;
        admitted_depth = (depth - usize::from(cx.manager.is_false(&sources))).max(1);
        let admitted = cx.manager.and(&reached, &constraint)?;
        let mut source = Source::Frontier;
        let mut source_nodes = cx.manager.dag_size(&sources)?;
        let admitted_nodes = cx.manager.dag_size(&admitted)?;
        if stop_at.is_none() {
            observe_progress(cx, admitted_depth, &admitted, reduce.is_some(), last)?;
        }
        if admitted_nodes < source_nodes {
            sources = admitted;
            source = Source::Reached;
            source_nodes = admitted_nodes;
        }
        observe(
            cx.manager,
            &Expansion {
                depth,
                frontier: &frontier,
                reached: &reached,
                source,
                source_nodes,
            },
        )?;
        if let Some((ending, target, beyond)) =
            rejected_violation(cx, &sources, &reached, depth + 1)?
        {
            if let Some(retained) = &mut layers {
                retained.push(beyond);
            }
            return Ok(Walk::Violation {
                layers,
                depth: depth + 1,
                target,
                ending,
            });
        }
        let expanded = cx.manager.and(&frontier, &constraint)?;
        let mut successors = forward.image(cx, &sources)?;
        if let Some(reduce) = reduce {
            successors = reduce(cx.manager, successors)?;
        }
        let unseen = cx.manager.not(&reached)?;
        frontier = cx.manager.and(&successors, &unseen)?;
        reached = cx.manager.or(&reached, &frontier)?;
        if let Some((ending, target)) = broken_step(cx, &expanded, &frontier)? {
            if let Some(retained) = &mut layers {
                retained.push(target.clone());
            }
            return Ok(Walk::Violation {
                layers,
                depth: depth + 1,
                target,
                ending,
            });
        }
        if layers.is_some() && history_budget.is_some_and(|cap| cx.manager.stats().nodes >= cap) {
            layers = None;
            drop((sources, successors, unseen));
            cx.manager.collect_garbage();
        }
    }
    if stop_at.is_some() {
        return Err(Error::Bug(
            "the bounded rerun did not reproduce the finding".to_owned(),
        ));
    }
    Ok(Walk::Closed {
        layers,
        depth: admitted_depth,
        reached,
    })
}

/// The first property, in configured order, that a state of `initial`
/// breaks: its ending and the states that break it. TLC reads these after
/// each initial state's invariants and before its successors.
pub(crate) fn broken_initially(
    cx: &mut Cx<'_>,
    initial: &Bdd,
) -> Result<Option<(Ending, Bdd)>, Error> {
    for (name, holds) in &cx.model.init_properties {
        let fails = cx.manager.not(holds)?;
        let shown = cx.manager.and(initial, &fails)?;
        if !cx.manager.is_false(&shown) {
            let ending = Ending::Initial { name: name.clone() };
            return Ok(Some((ending, shown)));
        }
    }
    Ok(None)
}

/// The action property a step from `expanded` breaks, with the successors
/// of those steps, unless a state of `frontier` fails an invariant: TLC
/// reads that before the step. Earlier layers' steps passed when they were
/// expanded.
fn broken_step(
    cx: &mut Cx<'_>,
    expanded: &Bdd,
    frontier: &Bdd,
) -> Result<Option<(Ending, Bdd)>, Error> {
    let Some(broken) = step_box::violation(cx, expanded)? else {
        return Ok(None);
    };
    let first = first_violation(cx, frontier)?;
    Ok((!matches!(first, Some((Ending::Invariant { .. }, _)))).then_some(broken))
}

/// The successors of `sources` by the steps an `ACTION_CONSTRAINT`
/// rejects, or `None` when it rejects no step.
pub(crate) fn rejected_successors(cx: &mut Cx<'_>, sources: &Bdd) -> Result<Option<Bdd>, Error> {
    let rejected = partition::excluded(cx)?;
    if rejected.is_empty() {
        return Ok(None);
    }
    let mut successors = cx.manager.constant(false);
    for (guard, parts) in rejected {
        let emitted = image(cx, sources, &guard, &parts)?;
        successors = cx.manager.or(&successors, &emitted)?;
    }
    Ok(Some(successors))
}

/// TLC checks the invariants of a successor its `ACTION_CONSTRAINT`
/// rejects, without going on from it. The first invariant such a successor
/// of `sources` fails, the failing states, and every state looked at.
fn rejected_violation(
    cx: &mut Cx<'_>,
    sources: &Bdd,
    reached: &Bdd,
    depth: usize,
) -> Result<Option<(Ending, Bdd, Bdd)>, Error> {
    let Some(beyond) = rejected_successors(cx, sources)? else {
        return Ok(None);
    };
    // A state already reached has passed.
    let unseen = cx.manager.not(reached)?;
    let beyond = cx.manager.and(&beyond, &unseen)?;
    cx.model
        .check_unviewed_partials(cx.manager, &beyond)
        .map_err(|error| error.at_layer(depth))?;
    for (name, property) in &cx.model.properties {
        if name == VIEW_OBLIGATION {
            continue;
        }
        let bad = cx.manager.not(property)?;
        let target = cx.manager.and(&beyond, &bad)?;
        if !cx.manager.is_false(&target) {
            let ending = Ending::Invariant { name: name.clone() };
            return Ok(Some((ending, target, beyond)));
        }
    }
    Ok(None)
}

/// Whether a step from `sources` ends the check: a successor, also one an
/// `ACTION_CONSTRAINT` rejects, fails an invariant, or the step breaks an
/// action property.
pub(crate) fn unsafe_step(cx: &mut Cx<'_>, sources: &Bdd) -> Result<bool, Error> {
    let mut successors = cx.manager.constant(false);
    for (guard, parts) in actions(cx)? {
        let emitted = image(cx, sources, &guard, &parts)?;
        successors = cx.manager.or(&successors, &emitted)?;
    }
    if let Some(rejected) = rejected_successors(cx, sources)? {
        successors = cx.manager.or(&successors, &rejected)?;
    }
    let inside = cx.manager.and(&successors, &cx.model.constraint)?;
    cx.model
        .check_state_partials(cx.manager, &successors, &inside)?;
    for (name, property) in &cx.model.properties {
        if name == VIEW_OBLIGATION {
            continue;
        }
        let bad = cx.manager.not(property)?;
        let shown = cx.manager.and(&successors, &bad)?;
        if !cx.manager.is_false(&shown) {
            return Ok(true);
        }
    }
    Ok(step_box::violation(cx, sources)?.is_some())
}

fn closure_counts(cx: &mut Cx<'_>, reached: &Bdd) -> Result<(Bdd, Counts), Error> {
    let admitted = cx.manager.and(reached, &cx.model.constraint)?;
    let symmetry = cx.model.symmetry;
    let initial_generated = cx.model.initial_generated.clone();
    let counts = dialect::counts(cx, &admitted, symmetry, &initial_generated)?;
    Ok((admitted, counts))
}

/// The row of a counterexample and its candidate trace.
///
/// # Errors
///
/// The witness reconstruction's error.
pub fn failure(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    target: &Bdd,
    ending: &Ending,
    reused: bool,
) -> Result<(Row, Option<Trace>), Error> {
    let mut row = Row::new();
    row.insert("verdict", ending.verdict())
        .insert("depth", layers.len())
        .insert("ending", ending.to_json())
        .insert("reused", reused);
    let trace = dialect::witness(cx, layers, target, ending)?;
    Ok((row, Some(trace)))
}

/// The row of a search that found no violation, over the admitted
/// `reached` states.
///
/// # Errors
///
/// [`Error::Bug`] for a handle of another manager.
pub fn success(
    cx: &mut Cx<'_>,
    depth: usize,
    reached: &Bdd,
    distinct: Count,
    generated: Count,
    reused: bool,
) -> Result<Row, Error> {
    let nodes = cx.manager.dag_size(reached)?;
    let invariants: Vec<Json> = cx
        .model
        .properties
        .iter()
        .map(|(name, _)| Json::from(name.as_str()))
        .collect();
    let mut row = Row::new();
    row.insert("verdict", "success")
        .insert("distinct", distinct)
        .insert("generated", generated)
        .insert("depth", depth)
        .insert("reused", reused)
        .insert("reachable_bdd_nodes", nodes)
        .insert("invariants", Json::Array(invariants));
    Ok(row)
}

/// Checks the model from scratch: the row, and a counterexample candidate
/// when there is one.
///
/// # Errors
///
/// A violation scan's error, a stop, or the witness reconstruction's error.
pub fn step(cx: &mut Cx<'_>) -> Result<(Row, Option<Trace>), Error> {
    quotient::step(cx)
}

/// [`step`], with `observe` seeing each expansion as [`layered`] does.
///
/// # Errors
///
/// As [`step`], or `observe`'s error.
pub fn step_observed(
    cx: &mut Cx<'_>,
    observe: &mut dyn FnMut(&Manager, &Expansion<'_>) -> Result<(), Error>,
) -> Result<(Row, Option<Trace>), Error> {
    cx.model.complete = None;
    let mut forward = schedule::Forward::default();
    // The fair-cycle search reads every reached state, which a search that
    // drops its layers does not keep.
    let history_budget = if cx.model.doc.temporal.is_empty() {
        schedule::history_budget(cx)
    } else {
        None
    };
    match walk(cx, &mut forward, observe, history_budget, None, None)? {
        Walk::Violation {
            layers,
            depth,
            target,
            ending,
        } => {
            let layers = match layers {
                Some(layers) => layers,
                None => replay_layers(cx, &mut forward, depth, &target, &ending)?,
            };
            drop(forward);
            let result = failure(cx, &layers, &target, &ending, false)?;
            Ok(result)
        }
        Walk::Closed {
            layers,
            depth,
            reached,
        } => {
            drop(forward);
            let (admitted, counts) = closure_counts(cx, &reached)?;
            let row = success(
                cx,
                depth,
                &admitted,
                Count(counts.distinct.clone()),
                Count(counts.generated.clone()),
                false,
            )?;
            if let Some(layers) = layers {
                cx.model.complete = Some(Complete {
                    reached,
                    layers,
                    counts,
                });
            }
            Ok((row, None))
        }
    }
}

fn replay_layers(
    cx: &mut Cx<'_>,
    forward: &mut schedule::Forward,
    depth: usize,
    target: &Bdd,
    ending: &Ending,
) -> Result<Vec<Bdd>, Error> {
    cx.manager.collect_garbage();
    match walk(cx, forward, &mut |_, _| Ok(()), None, Some(depth), None)? {
        Walk::Violation {
            layers,
            depth: replayed,
            target: found,
            ending: property,
        } if replayed == depth && &found == target && &property == ending => retained(layers),
        _ => Err(Error::Bug(
            "the bounded rerun found a different violation".to_owned(),
        )),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use crate::Limits;
    use crate::bind;
    use crate::input::{InputFormat, NamedExpr, SymbolicInput};

    use super::{Cx, Manager, Walk, failure, replay_layers, schedule, walk};

    #[test]
    fn discarding_history_keeps_the_first_witness_reproducible()
    -> Result<(), Box<dyn std::error::Error>> {
        let analysis = dive_sema::analyze_source(
            "Flag.tla",
            "---- MODULE Flag ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nTypeInvariant == x \\in 0..1\nSafe == x = 0\n====\n",
            &dive_sema::Options::default(),
        );
        let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
        let expr = |name: &str| {
            ir.root_def(name)
                .map(|id| ir.def(id).body)
                .ok_or("missing definition")
        };
        let input = SymbolicInput {
            format: InputFormat::Safety,
            ir: Arc::clone(&ir),
            init: expr("Init")?,
            next: expr("Next")?,
            invariants: vec![
                NamedExpr {
                    name: "TypeInvariant".to_owned(),
                    expr: expr("TypeInvariant")?,
                },
                NamedExpr {
                    name: "Safe".to_owned(),
                    expr: expr("Safe")?,
                },
            ],
            assumptions: Vec::new(),
            check_deadlock: true,
            constants: Vec::new(),
            action_constraints: Vec::new(),
            constraints: Vec::new(),
            explicit_deadlock: false,
            overrides: BTreeMap::new(),
            profile: crate::input::Profile::Tlc,
            specification: None,
            init_properties: Vec::new(),
            step_properties: None,
            temporal: Vec::new(),
            symmetry: None,
        };
        let limits = Limits::default();
        let mut manager = Manager::new(&limits)?;
        let request = bind::Request {
            input: &input,
            type_invariant: Some("TypeInvariant"),
            order_by_path: false,
            single_partition: false,
            learned: None,
            direct_induction: false,
            defer_escapes: false,
        };
        let mut bound = bind::step(&mut manager, &request, &limits)?;
        let mut cx = Cx::new(
            &ir,
            &mut manager,
            &mut bound.model,
            &*bound.dialect,
            &limits,
        );
        let mut forward = schedule::Forward::default();
        let Walk::Violation {
            layers: None,
            depth,
            target,
            ending,
        } = walk(
            &mut cx,
            &mut forward,
            &mut |_, _| Ok(()),
            Some(0),
            None,
            None,
        )?
        else {
            return Err("expected a finding after releasing the first layer".into());
        };
        assert_eq!(depth, 2);
        let retained = replay_layers(&mut cx, &mut forward, depth, &target, &ending)?;
        let (_, trace) = failure(&mut cx, &retained, &target, &ending, false)?;
        assert_eq!(trace.ok_or("expected a candidate trace")?.states.len(), 2);
        Ok(())
    }
}
