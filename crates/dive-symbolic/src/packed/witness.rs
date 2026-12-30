//! Witnesses of a packed search.
//!
//! [`search`](super::search::search) proves the layer of a violation without
//! storing predecessors. On demand, [`witness`] runs a second, serial
//! breadth-first pass that visits each orbit again but expands the concrete
//! row that discovered it, so each step of the path it returns is an actual
//! transition of the program, also under symmetry; the orbit rank is used
//! only for membership. The pass is serial and visits rows in action order,
//! so the path is the same whatever worker count the search used.
//!
//! Ported from `witness` of `scripts/symbolic/packed_worker.rs.in`.

use super::checked::Checks;
use super::permutation;
use super::program::{Action, Program};
use super::search::{Seen, out_of_memory, push, rank_missing};
use super::word::Packed;
use crate::error::Error;
use crate::limits::Limits;

/// The worker's error (exit 7) when no state of the layer violates the
/// invariant.
pub const NOT_REPRODUCED: &str = "compiled witness search did not reproduce its finding layer";

/// Parents expanded between two polls of the cancel hook.
const CHUNK: usize = 1024;

/// What the last row of a path shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// It fails an invariant.
    Invariant,
    /// It is an initial row that fails an implied initial predicate.
    Initial,
    /// The step to it breaks an action property.
    Step,
    /// It has no successor.
    Deadlock,
}

/// The first path of `depth` rows to a finding of the kind `target`, and the
/// position of the property it breaks.
pub(super) fn find<W: Packed>(
    program: &Program<W>,
    checks: &Checks<W>,
    depth: usize,
    target: Target,
    limits: &Limits,
) -> Result<(Vec<W>, usize), Error> {
    let shows = |row: W| match target {
        Target::Invariant => program.failed_property(row),
        Target::Initial => checks
            .initial
            .iter()
            .find(|property| !property.dag.holds(property.holds, row))
            .map(|property| property.index),
        Target::Step => None,
        Target::Deadlock => {
            let mut enabled = false;
            program.successors(row, |_| enabled = true);
            enabled |= rejected(program, checks, row).next().is_some();
            (program.admits(row) && !enabled).then_some(0)
        }
    };
    let breaks = |row: W| {
        checks.breaking.iter().find_map(|(property, action)| {
            let next = action.successor(row, program.word)?;
            Some((next, *property))
        })
    };
    let step: Option<&Breaks<'_, W>> = (target == Target::Step).then_some(&breaks);
    // An invariant is checked on a row that only a rejected step reaches. A
    // deadlock is not: the search does not expand that row.
    let past = target == Target::Invariant;
    search(program, checks, depth, &shows, step, past, limits)
}

/// The successors of `row` by the steps an `ACTION_CONSTRAINT` rejects.
fn rejected<W: Packed>(
    program: &Program<W>,
    checks: &Checks<W>,
    row: W,
) -> impl Iterator<Item = W> {
    let word = program.word;
    checks
        .excluded
        .iter()
        .filter_map(move |action| action.successor(row, word))
}

/// A step from a row that breaks an action property: the row it leads to and
/// the property.
type Breaks<'a, W> = dyn Fn(W) -> Option<(W, usize)> + 'a;

/// The parent of an initial row.
const ROOT: usize = usize::MAX;

/// The first path of `depth` rows, from an initial row through enabled
/// actions, whose last row fails the invariant at index `property` of the
/// model's `properties` first ([`Program::failed_property`]).
///
/// Rows of a layer are visited parent by parent in discovery order and each
/// parent's successors in action order; the path ends in the first violating
/// row found on layer `depth`. Rows before the last are deduplicated by
/// orbit rank.
///
/// ```
/// use dive_symbolic::Limits;
/// use dive_symbolic::packed::program::{Action, Dag, Edge, Node, Program, Property};
/// use dive_symbolic::packed::witness::witness;
///
/// // A one-bit counter that sets bit 0; the invariant is "bit 0 clear".
/// let set = Action {
///     dag: Dag::default(), guard_nodes: 0, guard: Edge::Const(true),
///     keep: !1, set: 1, copies: Vec::new(), compute: Vec::new(),
/// };
/// let clear = Dag {
///     nodes: vec![Node { position: 0, low: Edge::Const(true), high: Edge::Const(false) }],
/// };
/// let program = Program {
///     bits: Vec::new(), word: 32, fixed: 0, roles: 0, lane: 0, check_deadlock: true, constraint: None, escape: Vec::new(),
///     initial_generated: 1, initials: vec![0], actions: vec![set],
///     properties: vec![Property { index: 1, dag: clear, holds: Edge::Node { index: 0, negated: false } }],
///     ranks: None, membership_bits: 2, decision_nodes: 1,
/// };
/// assert_eq!(witness(&program, 2, 1, &Limits::default())?, [0, 1]);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// - [`Error::Bug`] with `RuntimeError: ` and [`NOT_REPRODUCED`] (as
///   `compiled.py` words the worker's exit 7) when layer `depth` has no such
///   row, or `depth` is 0.
/// - [`Error::Bug`] with `RuntimeError: ` and
///   [`RANK_MISSING`](super::rank::RANK_MISSING) when a row before the last
///   layer has no orbit rank.
/// - [`Error::Stopped`] when the bitset or the visited rows cannot be
///   allocated, or the cancel hook fires.
pub fn witness(
    program: &Program,
    depth: usize,
    property: usize,
    limits: &Limits,
) -> Result<Vec<u64>, Error> {
    with_checks(program, &Checks::default(), depth, property, limits)
}

/// Use the same orbit identity as the search. Retain each original
/// predecessor so a trace never jumps between equivalent states.
pub(super) fn with_checks<W: Packed>(
    program: &Program<W>,
    checks: &Checks<W>,
    depth: usize,
    property: usize,
    limits: &Limits,
) -> Result<Vec<W>, Error> {
    let shows = |row| (program.failed_property(row) == Some(property)).then_some(property);
    let (rows, _) = search(program, checks, depth, &shows, None, true, limits)?;
    Ok(rows)
}

/// The first path of `depth` rows whose last one `shows` a finding, or whose
/// last step is one that `step` gives. With `past` the last step can be one an
/// `ACTION_CONSTRAINT` rejects.
fn search<W: Packed>(
    program: &Program<W>,
    checks: &Checks<W>,
    depth: usize,
    shows: &dyn Fn(W) -> Option<usize>,
    step: Option<&Breaks<'_, W>>,
    past: bool,
    limits: &Limits,
) -> Result<(Vec<W>, usize), Error> {
    // The pass visits no row the search did not, so the search's row limit
    // already bounds it.
    let seen = Seen::new(program, u64::MAX).map_err(|_| out_of_memory())?;
    let mut nodes: Vec<(W, usize)> = Vec::new();
    let (mut start, mut end) = (0, 0);
    for layer in 1..=depth {
        limits.check()?;
        let mut visit = Visit {
            program,
            permutations: &checks.permutations,
            seen: &seen,
            nodes: &mut nodes,
            terminal: layer == depth,
            shows,
        };
        let found = if layer == 1 {
            visit.layer(program.initials.iter().map(|&row| (row, ROOT)))?
        } else {
            let mut found = None;
            let mut successors = Vec::new();
            for parent in start..end {
                if (parent - start) % CHUNK == CHUNK - 1 {
                    limits.check()?;
                }
                let Some(&(row, _)) = visit.nodes.get(parent) else {
                    return Err(Error::Bug(
                        "a packed witness parent is outside the visited rows".to_owned(),
                    ));
                };
                if layer == depth
                    && let Some(step) = step
                {
                    if let Some((next, property)) = step(row) {
                        found = Some((next, parent, property));
                        break;
                    }
                    continue;
                }
                let mut failure = Ok(());
                program.successors(row, |next| {
                    if failure.is_ok() {
                        failure = push(&mut successors, (next, parent));
                    }
                });
                failure?;
                if past && layer == depth {
                    for next in rejected(program, checks, row) {
                        push(&mut successors, (next, parent))?;
                    }
                }
                found = visit.layer(successors.drain(..))?;
                if found.is_some() {
                    break;
                }
            }
            found
        };
        if let Some((row, parent, property)) = found {
            return Ok((path(&nodes, row, parent)?, property));
        }
        start = end;
        end = nodes.len();
        if start == end {
            // No row to expand: no later layer has rows either.
            break;
        }
    }
    Err(Error::Bug(format!("RuntimeError: {NOT_REPRODUCED}")))
}

/// The visit of one layer's rows.
struct Visit<'a, W> {
    program: &'a Program<W>,
    permutations: &'a [Action<W>],
    seen: &'a Seen<W>,
    nodes: &'a mut Vec<(W, usize)>,
    terminal: bool,
    shows: &'a dyn Fn(W) -> Option<usize>,
}

impl<W: Packed> Visit<'_, W> {
    /// Visits `rows` with their parents: on the last layer, the first that
    /// shows the finding; before it, admits each new orbit.
    fn layer(
        &mut self,
        rows: impl IntoIterator<Item = (W, usize)>,
    ) -> Result<Option<(W, usize, usize)>, Error> {
        for (row, parent) in rows {
            if self.terminal {
                if let Some(property) = (self.shows)(row) {
                    return Ok(Some((row, parent, property)));
                }
                continue;
            }
            if !self.program.admits(row) {
                continue;
            }
            let Some((_, rank)) = permutation::identity(self.program, self.permutations, row)
            else {
                return Err(rank_missing());
            };
            if self.seen.mark(rank)? {
                push(self.nodes, (row, parent))?;
            }
        }
        Ok(None)
    }
}

/// The rows from an initial row to `row`.
fn path<W: Packed>(nodes: &[(W, usize)], row: W, mut parent: usize) -> Result<Vec<W>, Error> {
    let mut rows = vec![row];
    while parent != ROOT {
        let &(row, predecessor) = nodes.get(parent).ok_or_else(|| {
            Error::Bug("a packed witness parent is outside the visited rows".to_owned())
        })?;
        push(&mut rows, row)?;
        parent = predecessor;
    }
    rows.reverse();
    Ok(rows)
}
