//! The induction check.
//!
//! `Init => P`, `P /\ Constraint /\ Next => P'`, and `P` implies each
//! requested safety obligation. The receiver of a predicate file trusts
//! nothing in it: every obligation is discharged against its own relation.
//!
//! Ported from `scripts/symbolic/induction.py` (`verify`).

use crate::bdd::Bdd;
use crate::error::Error;
use crate::model::Cx;
use crate::report::Ending;
use crate::search;

/// The failed obligation of a predicate that does not contain `Init`.
pub const INIT_INCLUSION: &str = "Init inclusion";

/// The failed obligation of a predicate that an action leaves.
pub const NEXT_CLOSURE: &str = "Next closure";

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
    cx.model.doc.require_unconstrained_actions()?;
    let outside = cx.manager.not(states)?;
    let initial = cx.model.initial.clone();
    let missed = cx.manager.and(&initial, &outside)?;
    if !cx.manager.is_false(&missed) {
        return Ok(Some(INIT_INCLUSION.to_owned()));
    }
    if let Some((ending, _)) = search::first_violation(cx, states)? {
        return Ok(Some(match ending {
            Ending::Invariant { name } | Ending::Property { name } | Ending::Initial { name } => {
                name
            }
            Ending::Deadlock => "deadlock".to_owned(),
            Ending::Lasso { .. } | Ending::Stuttering { .. } | Ending::BadPrefix { .. } => {
                "temporal".to_owned()
            }
        }));
    }
    let constraint = cx.model.constraint.clone();
    let admitted = cx.manager.and(states, &constraint)?;
    for (guard, parts) in crate::schedule::expansion(cx)? {
        let image = search::image(cx, &admitted, &guard, &parts)?;
        let escaped = cx.manager.and(&image, &outside)?;
        if !cx.manager.is_false(&escaped) {
            return Ok(Some(NEXT_CLOSURE.to_owned()));
        }
    }
    Ok(None)
}
