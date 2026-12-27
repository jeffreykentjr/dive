//! The induction check.
//!
//! `Init => P`, `P /\ Constraint /\ Next => P'`, and `P` implies each
//! requested safety obligation. The receiver of a predicate file trusts
//! nothing in it: every obligation is discharged against its own relation.
//!
//! Ported from `scripts/symbolic/induction.py` (`verify`).

use crate::bdd::Bdd;
use crate::dialect;
use crate::error::Error;
use crate::model::Cx;
use crate::named;
use crate::report::Ending;
use crate::search;
use crate::witness::Trace;

/// The failed obligation of a predicate that does not contain `Init`.
pub const INIT_INCLUSION: &str = "Init inclusion";

/// The failed obligation of a predicate that an action leaves.
pub const NEXT_CLOSURE: &str = "Next closure";

/// A failed obligation and the state or step that shows it.
#[derive(Clone, Debug, PartialEq)]
pub struct Failure {
    /// The obligation, as [`verify`] names it.
    pub obligation: String,
    /// The failing state, or a step out of the predicate. Its first state
    /// need not be reachable, and the caller must check it independently.
    /// The error says why there is none; the obligation fails all the same.
    pub witness: Result<Trace, Error>,
}

/// The state in `target`, after a step from `sources` when there are any.
fn witness(
    cx: &mut Cx<'_>,
    sources: Option<&Bdd>,
    target: &Bdd,
    ending: &Ending,
) -> Result<Trace, Error> {
    // A layout can have bit patterns that encode no value.
    let domain = named::encoded(cx)?;
    let target = cx.manager.and(target, &domain)?;
    let mut layers = Vec::new();
    if let Some(sources) = sources {
        layers.push(cx.manager.and(sources, &domain)?);
    }
    layers.push(target.clone());
    dialect::witness(cx, &layers, &target, ending)
}

/// The obligation `states` fails, if any, in Python's order: `Init
/// inclusion`; then the first violation among `states` (an invariant's
/// name, or `deadlock`), after the admission checks of
/// [`search::violations`]; then `Next closure`, action by action, on the
/// admitted states.
///
/// # Errors
///
/// [`search::violations`]' refusal for an admitted state that emits an
/// assignment outside the finite layout, [`Error::Grow`] during
/// refinement, or a stop.
pub fn verify(cx: &mut Cx<'_>, states: &Bdd) -> Result<Option<String>, Error> {
    Ok(failing(cx, states)?.map(|found| found.obligation))
}

/// As [`verify`], with the state or step that shows the failure.
///
/// # Errors
///
/// As [`verify`].
pub fn diagnose(cx: &mut Cx<'_>, states: &Bdd) -> Result<Option<Failure>, Error> {
    let Some(found) = failing(cx, states)? else {
        return Ok(None);
    };
    let sources = found.step.then_some(states);
    Ok(Some(Failure {
        witness: witness(cx, sources, &found.target, &found.ending),
        obligation: found.obligation,
    }))
}

/// What fails, before a state of it is picked.
struct Failing {
    obligation: String,
    ending: Ending,
    /// The states that show the failure.
    target: Bdd,
    /// Whether `target` holds destinations of a step from the predicate.
    step: bool,
}

fn failing(cx: &mut Cx<'_>, states: &Bdd) -> Result<Option<Failing>, Error> {
    let unnamed = |obligation: &str, target, step| Failing {
        obligation: obligation.to_owned(),
        ending: Ending::Invariant {
            name: obligation.to_owned(),
        },
        target,
        step,
    };
    cx.model.doc.require_unconstrained_actions()?;
    let outside = cx.manager.not(states)?;
    let initial = cx.model.initial.clone();
    let missed = cx.manager.and(&initial, &outside)?;
    if !cx.manager.is_false(&missed) {
        return Ok(Some(unnamed(INIT_INCLUSION, missed, false)));
    }
    if let Some((ending, target)) = search::first_violation(cx, states)? {
        let obligation = match &ending {
            Ending::Invariant { name } | Ending::Property { name } | Ending::Initial { name } => {
                name.clone()
            }
            Ending::Deadlock => "deadlock".to_owned(),
            Ending::Lasso { .. } | Ending::Stuttering { .. } | Ending::BadPrefix { .. } => {
                "temporal".to_owned()
            }
        };
        return Ok(Some(Failing {
            obligation,
            ending,
            // The search names every such state, in the predicate or not.
            target: cx.manager.and(states, &target)?,
            step: false,
        }));
    }
    let constraint = cx.model.constraint.clone();
    let admitted = cx.manager.and(states, &constraint)?;
    for (guard, parts) in crate::schedule::expansion(cx)? {
        let image = search::image(cx, &admitted, &guard, &parts)?;
        let escaped = cx.manager.and(&image, &outside)?;
        if !cx.manager.is_false(&escaped) {
            return Ok(Some(unnamed(NEXT_CLOSURE, escaped, true)));
        }
    }
    Ok(None)
}
