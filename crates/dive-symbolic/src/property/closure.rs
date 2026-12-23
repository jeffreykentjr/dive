//! Projected closure.
//!
//! The initial states are closed under the actions with every bit outside
//! the property's support ([`super::certify::support`]) existentially
//! forgotten after each image. The result is a cylinder, which
//! [`super::certify::certify`] then checks against every full action. When
//! a sweep meets a violation, a concrete path is rebuilt on the original
//! `Init`, guards and assignments: a projected cube is never decoded.
//!
//! Ported from `scripts/symbolic/property_proof.py` (`closure`).

use std::collections::BTreeSet;

use dive_bdd::Var;

use crate::bdd::Bdd;
use crate::dialect;
use crate::error::Error;
use crate::model::Cx;
use crate::probe;
use crate::report::Ending;
use crate::search;
use crate::witness::Trace;

/// Refusal: a sweep met a violation that the unprojected relation does not
/// reach.
pub const NO_WITNESS: &str = "projected violation has no reachable witness";

/// The outcome of a projected closure.
#[derive(Clone, Debug, PartialEq)]
pub enum Closure {
    /// The closed set and the number of sweeps it took.
    Closed {
        /// The closed set.
        states: Bdd,
        /// The sweeps.
        sweeps: u64,
    },
    /// A counterexample candidate, rebuilt on the unprojected relation.
    Violated {
        /// The candidate.
        trace: Trace,
        /// The sweeps before it was found.
        sweeps: u64,
    },
}

/// `closure(model, relevant)`: the closure of the initial states over the
/// bits in `relevant`. Each sweep (`sweep[n]` on the probe) first looks for
/// a violation among the states reached, then applies every action in
/// order to the states reached so far; the closure ends with the sweep
/// that adds nothing. On a violation the probe gets the witness's layers.
///
/// # Errors
///
/// [`NO_WITNESS`], the admission refusal of [`search::first_violation`],
/// the witness's refusal, or a stop.
pub fn closure(cx: &mut Cx<'_>, relevant: &BTreeSet<Var>) -> Result<Closure, Error> {
    let omitted: Vec<Var> = cx
        .model
        .variables()
        .map(crate::bdd::Bit::current)
        .filter(|var| !relevant.contains(var))
        .collect();
    let project = |cx: &mut Cx<'_>, states: &Bdd| -> Result<Bdd, Error> {
        if omitted.is_empty() {
            Ok(states.clone())
        } else {
            cx.manager.exist(states, &omitted)
        }
    };
    let actions = search::actions(cx)?;
    let constraint = cx.model.constraint.clone();
    let initial = cx.model.initial.clone();
    let mut reached = project(cx, &initial)?;
    let mut sweeps = 0_u64;
    loop {
        cx.limits.check()?;
        probe::property::sweep(cx, &reached)?;
        if search::first_violation(cx, &reached)?.is_some() {
            let trace = witness(cx, &actions, &constraint, &initial)?;
            return Ok(Closure::Violated { trace, sweeps });
        }
        let before = reached.clone();
        for (guard, parts) in &actions {
            let admitted = cx.manager.and(&reached, &constraint)?;
            let image = search::image(cx, &admitted, guard, parts)?;
            let image = project(cx, &image)?;
            reached = cx.manager.or(&reached, &image)?;
        }
        sweeps += 1;
        if reached == before {
            return Ok(Closure::Closed {
                states: reached,
                sweeps,
            });
        }
    }
}

/// A path to a reachable state that satisfies the constraint and enables no
/// action, or `None` when no reachable state does. The search follows the
/// unprojected relation, so both answers are exact: a stuck state that only
/// the proved set holds is not a deadlock.
///
/// # Errors
///
/// The admission refusal of [`search::first_violation`], the witness's
/// refusal, or a stop.
pub fn deadlock(cx: &mut Cx<'_>) -> Result<Option<Trace>, Error> {
    let actions = search::actions(cx)?;
    let enabled = cx.manager.any(actions.iter().map(|(guard, _)| guard))?;
    let disabled = cx.manager.not(&enabled)?;
    let constraint = cx.model.constraint.clone();
    let initial = cx.model.initial.clone();
    let stuck = cx.manager.and(&constraint, &disabled)?;
    breadth_first(cx, &actions, &constraint, &initial, |cx, frontier| {
        let target = cx.manager.and(frontier, &stuck)?;
        Ok((!cx.manager.is_false(&target)).then_some((Ending::Deadlock, target)))
    })
}

/// A concrete path to a violation: breadth-first layers of the original
/// relation from `Init` until one shows a violation.
fn witness(
    cx: &mut Cx<'_>,
    actions: &[(Bdd, crate::model::Parts)],
    constraint: &Bdd,
    initial: &Bdd,
) -> Result<Trace, Error> {
    breadth_first(cx, actions, constraint, initial, |_, _| Ok(None))?
        .ok_or_else(|| Error::refusal(NO_WITNESS))
}

/// Breadth-first layers of the original relation from `Init` until a layer
/// violates the property or `wanted` picks states of it, and the path to
/// one of them.
fn breadth_first(
    cx: &mut Cx<'_>,
    actions: &[(Bdd, crate::model::Parts)],
    constraint: &Bdd,
    initial: &Bdd,
    mut wanted: impl FnMut(&mut Cx<'_>, &Bdd) -> Result<Option<(Ending, Bdd)>, Error>,
) -> Result<Option<Trace>, Error> {
    let mut layers = Vec::new();
    let mut seen = initial.clone();
    let mut frontier = initial.clone();
    while !cx.manager.is_false(&frontier) {
        cx.limits.check()?;
        layers.push(frontier.clone());
        let mut found = search::first_violation(cx, &frontier)?;
        if found.is_none() {
            found = wanted(cx, &frontier)?;
        }
        if let Some((ending, bad)) = found {
            let target = cx.manager.and(&bad, &frontier)?;
            let trace = dialect::witness(cx, &layers, &target, &ending)?;
            probe::search::layers(cx, &layers)?;
            return Ok(Some(trace));
        }
        let admitted = cx.manager.and(&frontier, constraint)?;
        let mut images = Vec::with_capacity(actions.len());
        for (guard, parts) in actions {
            images.push(search::image(cx, &admitted, guard, parts)?);
        }
        let following = cx.manager.any(images.iter())?;
        let unseen = cx.manager.not(&seen)?;
        frontier = cx.manager.and(&following, &unseen)?;
        seen = cx.manager.or(&seen, &frontier)?;
    }
    Ok(None)
}
