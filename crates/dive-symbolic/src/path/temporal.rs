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

use super::leaves_layout;
use crate::bdd::Bdd;
use crate::error::{Error, LayoutExit};
use crate::model::{Complete, Counts, Cx};
use crate::pyjson::Json;
use crate::report::{Ending, Row};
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

/// A behavior through the states of `layers` that violates a temporal
/// property, with the row that reports it.
///
/// Each layer but the last has been expanded, so each of their steps stays in
/// the layout. A step from the last one can leave it. Its encoding is then no
/// step of the model, and the check goes on over a wider layout.
///
/// # Errors
///
/// [`LayoutExit::PathSource`], a refusal of a property, or a stop.
pub(super) fn violation(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
) -> Result<Option<(Row, Option<Trace>)>, Error> {
    let constraint = cx.model.constraint.clone();
    if let Some(last) = layers.last() {
        let admitted = cx.manager.and(last, &constraint)?;
        if leaves_layout(cx, &admitted)? {
            return Err(Error::LeavesLayout(LayoutExit::PathSource));
        }
    }
    let within = cx.manager.any(layers)?;
    let properties = cx.model.doc.temporal.clone();
    let deferring = cx.model.deferring;
    // The search reads its graph from here. The set is not closed, so it must
    // not outlive the search.
    let before = cx.model.complete.replace(Complete {
        reached: within,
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
    Ok(Some((row, Some(trace))))
}

/// `completed` once no behavior within `bound` violates a temporal property.
/// A smaller bound's graph is part of this one, so its answer is the same.
pub(super) fn answered(completed: Vec<Json>) -> Vec<Json> {
    completed
        .into_iter()
        .map(|bound| marked(bound, "unsat"))
        .collect()
}

/// What the row says of `properties` when none was violated within `bound`.
pub(super) fn bounded(properties: &[Property], bound: u32) -> Json {
    Json::object([
        ("path_bound", Json::from(u64::from(bound))),
        // Not a bound on the length of a behavior: it can visit these states
        // any number of times.
        ("scope", Json::from("states-within-bound")),
        ("properties", names(properties)),
    ])
}
