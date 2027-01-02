//! Temporal properties within a path bound.
//!
//! The graph is the one the states of the layers induce: every state that at
//! most the bound's steps reach inside the `CONSTRAINT`, the steps between two
//! of them, and stuttering. TLC searches the same graph when a `CONSTRAINT`
//! admits these states only. (One on `TLCGet("level")` also drops the steps
//! from the last level back to an earlier one.) The fair-cycle search is the
//! exhaustive one's ([`crate::temporal`]).
//!
//! A violating behavior found here is one of the whole model: the steps of
//! the graph are steps of the model, and `ENABLED` is read on the model, not
//! on the graph, so a behavior that must leave the bound to stay fair is not
//! mistaken for one that stops. It can be longer than the bound, since it can
//! pass through the layers more than once. Finding none says nothing about
//! behaviors that leave the bound.

use num_bigint::BigUint;

use super::{found, is_answer, leaves_layout};
use crate::bdd::Bdd;
use crate::count;
use crate::error::{Error, LayoutExit};
use crate::model::{Complete, Counts, Cx};
use crate::pyjson::Json;
use crate::report::{Ending, Row};
use crate::step_box;
use crate::temporal::{self, Property};
use crate::witness::Trace;

/// The member of a completed bound that says whether its temporal question
/// was answered.
const ANSWER: &str = "temporal_violation";

/// Marks `bound` of a model with temporal properties: the layers alone do not
/// answer them.
pub(super) fn unchecked(bound: Json, properties: &[Property]) -> Json {
    if properties.is_empty() {
        return bound;
    }
    marked(bound, "unchecked")
}

fn marked(mut bound: Json, answer: &str) -> Json {
    if let Json::Object(members) = &mut bound {
        members.insert(ANSWER.to_owned(), Json::from(answer));
    }
    bound
}

/// The configured names of `properties`, each once: one refinement property
/// can have several temporal conjuncts.
pub(super) fn names(properties: &[Property]) -> Json {
    let mut listed = std::collections::BTreeSet::new();
    Json::Array(
        properties
            .iter()
            .filter(|property| listed.insert(&property.name))
            .map(|property| Json::from(property.name.as_str()))
            .collect(),
    )
}

/// The completed bounds, and the temporal question of each.
///
/// A violation within a bound is one within every larger bound, and a bound
/// without one answers every smaller bound. So a bound waits until the layers
/// hold [`GROWTH`] times its states, no layer adds a state, or the last bound
/// is there. One search then answers every bound that waits. If it finds a
/// violation, the smallest bound with one is looked for among them. The
/// answers are those of a search at each bound.
///
/// The layers of an induction step can go beyond the largest bound. They are
/// searched too, once they are all there.
#[derive(Default)]
pub(super) struct Bounds {
    /// The answer of each bound so far.
    pub(super) completed: Vec<Json>,
    /// The bounds not answered yet, in increasing order.
    waiting: Vec<Waiting>,
    /// The number of states of the first bound that waits.
    first: BigUint,
    /// The union of the first `joined` layers.
    states: Option<Bdd>,
    joined: usize,
    /// The states of the last search without a violation, and its number of
    /// layers.
    answered: Option<(Bdd, usize)>,
}

/// How many times the states of a bound the layers hold before it is
/// searched on its own. The searches before the last one stay small beside
/// it, and a bound does not wait for layers that grow far beyond it.
const GROWTH: u32 = 4;

/// A bound whose temporal question is open.
#[derive(Clone)]
struct Waiting {
    /// Its place in the completed bounds. `None` for the layers beyond the
    /// largest bound.
    index: Option<usize>,
    /// Its number of layers.
    layers: usize,
    /// Their union.
    states: Bdd,
}

impl Bounds {
    /// Takes the last of `layers`, and `bound` if it completes one. Gives the
    /// violation of the smallest bound that has one, if the question is asked
    /// now. With `ask` it always is, for the states of all `layers`.
    ///
    /// # Errors
    ///
    /// Those of [`violation`].
    pub(super) fn add(
        &mut self,
        cx: &mut Cx<'_>,
        layers: &[Bdd],
        bound: Option<Json>,
        ask: bool,
    ) -> Result<Option<(Row, Option<Trace>)>, Error> {
        let completes = bound.is_some();
        let opens = completes || ask;
        self.completed.extend(bound);
        if cx.model.doc.temporal.is_empty() || (!opens && self.waiting.is_empty()) {
            return Ok(None);
        }
        let mut states = cx.manager.any(&layers[self.joined..])?;
        if let Some(before) = &self.states {
            states = cx.manager.or(before, &states)?;
        }
        let closed = self.states.as_ref() == Some(&states);
        self.joined = layers.len();
        self.states = Some(states.clone());
        let constraint = cx.model.constraint.clone();
        let admitted = cx.manager.and(&states, &constraint)?;
        // Without an admitted initial state there is no behavior to look for.
        if cx.manager.is_false(&admitted) {
            return Ok(None);
        }
        let count = count::state_count(cx, &admitted)?;
        if (closed || count >= &self.first * GROWTH)
            && let Some(found) = self.settle(cx, layers)?
        {
            return Ok(Some(found));
        }
        if !opens {
            return Ok(None);
        }
        if self.waiting.is_empty() {
            self.first = count;
        }
        self.waiting.push(Waiting {
            index: completes.then(|| self.completed.len() - 1),
            layers: layers.len(),
            states,
        });
        if ask {
            return self.settle(cx, layers);
        }
        Ok(None)
    }

    /// The depth to which no behavior violates a temporal property: that of
    /// the last search.
    pub(super) fn searched(&self) -> Option<usize> {
        self.answered
            .as_ref()
            .and_then(|(_, layers)| layers.checked_sub(1))
    }

    /// Answers the bounds that wait: the violation of the smallest one that
    /// has one, with the answers up to it, or none.
    ///
    /// # Errors
    ///
    /// Those of [`violation`].
    pub(super) fn settle(
        &mut self,
        cx: &mut Cx<'_>,
        layers: &[Bdd],
    ) -> Result<Option<(Row, Option<Trace>)>, Error> {
        let Some(largest) = self.waiting.last().cloned() else {
            return Ok(None);
        };
        if let Some((states, layers)) = &mut self.answered
            && *states == largest.states
        {
            *layers = largest.layers;
            self.unviolated(cx);
            return Ok(None);
        }
        let (found, high) = match violation(cx, &layers[..largest.layers], &largest.states) {
            Ok(None) => {
                self.unviolated(cx);
                self.answered = Some((largest.states, largest.layers));
                return Ok(None);
            }
            Ok(Some(found)) => self.smallest(cx, layers, found)?,
            Err(error) if is_answer(&error) => self.before(cx, layers, error)?,
            Err(error) => return Err(error),
        };
        // The caller has the violation now.
        if let Some(progress) = &cx.limits.path_progress {
            drop(progress.take_held());
        }
        let index = self.waiting[high].index;
        self.waiting.truncate(high);
        self.unviolated(cx);
        // Beyond the largest bound, each completed one has its answer.
        if let Some(index) = index {
            self.completed.truncate(index + 1);
            if let Some(bound) = self.completed.pop() {
                self.completed.push(marked(bound, "sat"));
            }
        }
        let (mut row, trace) = found;
        row.insert("completed_bounds", Json::Array(self.completed.clone()))
            .insert("model_proved", false);
        Ok(Some((row, trace)))
    }

    /// The violation of the smallest bound that has one, and its place among
    /// those that wait. The largest of them has the violation `found`.
    fn smallest(
        &self,
        cx: &mut Cx<'_>,
        layers: &[Bdd],
        mut found: (Row, Option<Trace>),
    ) -> Result<((Row, Option<Trace>), usize), Error> {
        // The bounds before `low` have no violation, the one at `high` does.
        let (mut low, mut high) = (0, self.waiting.len() - 1);
        while low < high {
            let middle = low.midpoint(high);
            cx.limits.check()?;
            let bound = self.waiting[middle].clone();
            match violation(cx, &layers[..bound.layers], &bound.states)? {
                Some(smaller) => (found, high) = (smaller, middle),
                None => low = middle + 1,
            }
        }
        Ok((found, high))
    }

    /// As [`Self::smallest`], where the largest bound gives `error`: a
    /// property is undefined in one of its states. A smaller bound can lack
    /// that state, so each is asked in turn, up to the first error.
    fn before(
        &mut self,
        cx: &mut Cx<'_>,
        layers: &[Bdd],
        error: Error,
    ) -> Result<((Row, Option<Trace>), usize), Error> {
        for at in 0..self.waiting.len() - 1 {
            let bound = self.waiting[at].clone();
            match violation(cx, &layers[..bound.layers], &bound.states) {
                Ok(Some(found)) => return Ok((found, at)),
                Ok(None) => {}
                Err(error) => {
                    self.waiting.truncate(at);
                    self.unviolated(cx);
                    return Err(error);
                }
            }
        }
        self.waiting.pop();
        self.unviolated(cx);
        Err(error)
    }

    /// Records that no bound that waits has a violation.
    fn unviolated(&mut self, cx: &Cx<'_>) {
        for waiting in self.waiting.drain(..) {
            if let Some(bound) = waiting
                .index
                .and_then(|index| self.completed.get_mut(index))
            {
                *bound = marked(bound.clone(), "unsat");
            }
        }
        if let Some(progress) = &cx.limits.path_progress {
            progress.replace(&self.completed);
        }
    }
}

/// A behavior through `within`, the states of `layers`, that violates a
/// temporal property, with the row that reports it.
///
/// Each layer but the last has been expanded, so each of their steps stays in
/// the layout. A step from the last one can leave it. Its encoding is then no
/// step of the model, and the check goes on over a wider layout.
///
/// # Errors
///
/// [`LayoutExit::PathSource`], a refusal of a property, or a stop.
fn violation(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    within: &Bdd,
) -> Result<Option<(Row, Option<Trace>)>, Error> {
    let constraint = cx.model.constraint.clone();
    if let Some(last) = layers.last() {
        let admitted = cx.manager.and(last, &constraint)?;
        if leaves_layout(cx, &admitted)? {
            return Err(Error::LeavesLayout(LayoutExit::PathSource));
        }
    }
    let properties = cx.model.doc.temporal.clone();
    let deferring = cx.model.deferring;
    // The search reads its graph from here. The set is not closed, so it must
    // not outlive the search.
    let before = cx.model.complete.replace(Complete {
        reached: within.clone(),
        layers: layers.to_vec(),
        counts: Counts {
            distinct: BigUint::ZERO,
            generated: BigUint::ZERO,
        },
    });
    let mut found = Row::new();
    let trace = temporal::finish(cx, &properties, &mut found, None);
    cx.model.complete = before;
    cx.model.deferring = deferring;
    // The strategy itself walks the initial states before any finding.
    let Some((trace, _)) = trace? else {
        return Ok(None);
    };
    // The counts of a finite refutation are those of a breadth-first search.
    // A path row has none.
    let mut row = Row::new();
    row.insert("verdict", trace.ending.verdict())
        .insert("ending", trace.ending.to_json());
    if matches!(trace.ending, Ending::BadPrefix { .. }) {
        row.insert("path_depth", trace.states.len().saturating_sub(1));
    }
    let progress = cx.limits.path_progress.clone();
    if let Some(progress) = &progress {
        progress.hold(&row, &trace, false);
    }
    let (row, trace) = match broken_step(cx, layers, within, &trace)? {
        Some((row, Some(trace))) => (row, trace),
        Some(other) => return Ok(Some(other)),
        None => (row, trace),
    };
    if let Some(progress) = &progress {
        progress.hold(&row, &trace, true);
    }
    Ok(Some((row, Some(trace))))
}

/// The action property that a step from the last of `layers` back to `within`
/// breaks, where `trace` violates a temporal property there. The layers check
/// the other steps of the graph, but a loop can close with this one. TLC checks
/// it before it looks for a loop, and only a finite prefix that is no longer
/// than the path to the last layer ends its search earlier.
fn broken_step(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    within: &Bdd,
    trace: &Trace,
) -> Result<Option<(Row, Option<Trace>)>, Error> {
    let Some(last) = layers.last() else {
        return Ok(None);
    };
    if matches!(trace.ending, Ending::BadPrefix { .. }) && trace.states.len() <= layers.len() {
        return Ok(None);
    }
    cx.limits.check()?;
    let constraint = cx.model.constraint.clone();
    let sources = cx.manager.and(last, &constraint)?;
    let Some((ending, target)) = step_box::violation_at(cx, &sources, Some(within))? else {
        return Ok(None);
    };
    let mut path = layers.to_vec();
    path.push(target.clone());
    found(cx, &path, &target, &ending).map(Some)
}

/// `completed` for a model without a behavior: none violates a property.
pub(super) fn answered(completed: Vec<Json>) -> Vec<Json> {
    completed
        .into_iter()
        .map(|bound| marked(bound, "unsat"))
        .collect()
}

/// What the row says of `properties` when none was violated within `bound`.
pub(super) fn bounded(properties: &[Property], bound: usize) -> Json {
    Json::object([
        ("path_bound", Json::from(bound)),
        // Not a bound on the length of a behavior: it can visit these states
        // any number of times.
        ("scope", Json::from("states-within-bound")),
        ("properties", names(properties)),
    ])
}
