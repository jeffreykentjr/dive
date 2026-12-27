//! Certifying a candidate predicate, and the property's cone of influence.
//!
//! [`certify`] checks one candidate: `Init` inclusion, the property, and
//! the weakest precondition of the candidate under each action that is not
//! already known to keep it ([`Checked`]). [`support`] closes the bits the
//! constraint and the property read under the guards and assignments that
//! write them; [`super::closure`] forgets every other bit.
//!
//! Ported from `scripts/symbolic/property_proof.py` (`certify`, `support`).

#![allow(
    clippy::mutable_key_type,
    reason = "a diagram handle hashes by its node, which never changes; the interior mutability is the manager's root table"
)]

use std::collections::{BTreeSet, HashSet};

use dive_bdd::Var;

use crate::bdd::{Bdd, Bit};
use crate::error::Error;
use crate::induction::{INIT_INCLUSION, NEXT_CLOSURE};
use crate::model::{Cx, Effect};
use crate::report::Ending;
use crate::search;

/// One transition obligation: a guarded effect of the model, the key of
/// [`Model::effects`](crate::model::Model::effects).
pub type Obligation = (Bdd, Effect);

/// The obligations already discharged for the candidate: by the previous
/// revision of the session or by an authentic closure receipt.
pub type Checked = HashSet<Obligation>;

/// What [`certify`] found.
#[derive(Clone, Debug, PartialEq)]
pub struct Certified {
    /// The obligation the candidate fails: `Init inclusion`, the property's
    /// name, or `Next closure`.
    pub failed: Option<String>,
    /// When it fails none, every obligation of the model, in the model's
    /// order: the candidate is inductive for each.
    pub actions: Option<Vec<Obligation>>,
}

/// `certify(model, states, checked)`: whether `states` contains `Init`,
/// satisfies the property, and is closed under every effect of the model
/// outside `checked`, in that order.
///
/// An effect is checked on its weakest precondition: the candidate with
/// the effect's assignments to the bits it reads substituted at once. An
/// effect that writes no bit the candidate reads keeps it.
///
/// # Errors
///
/// The refusal `reachable source emits an assignment outside finite
/// layout` of [`search::first_violation`], a stop, or [`Error::Bug`] for a
/// deadlock ending (a property proof never checks deadlock).
pub fn certify(cx: &mut Cx<'_>, states: &Bdd, checked: &Checked) -> Result<Certified, Error> {
    cx.model.doc.require_unconstrained_actions()?;
    let failed = |name: &str| Certified {
        failed: Some(name.to_owned()),
        actions: None,
    };
    let outside = cx.manager.not(states)?;
    let initial = cx.model.initial.clone();
    let missed = cx.manager.and(&initial, &outside)?;
    if !cx.manager.is_false(&missed) {
        return Ok(failed(INIT_INCLUSION));
    }
    if let Some((ending, _)) = search::first_violation(cx, states)? {
        return match ending {
            Ending::Invariant { name } => Ok(failed(&name)),
            Ending::Lasso { .. } | Ending::Stuttering { .. } | Ending::BadPrefix { .. } => {
                Err(Error::Bug("temporal".to_owned()))
            }
            Ending::Deadlock => Err(Error::Bug("a property proof checked deadlock".to_owned())),
            Ending::Property { .. } | Ending::Initial { .. } => {
                Err(Error::Bug("a property proof checked a step".to_owned()))
            }
        };
    }
    let constraint = cx.model.constraint.clone();
    let admitted = cx.manager.and(states, &constraint)?;
    let reads: HashSet<Var> = cx.manager.support(states)?.into_iter().collect();
    let effects: Vec<Obligation> = cx.model.effects.keys().cloned().collect();
    for key in &effects {
        if checked.contains(key) {
            continue;
        }
        let (guard, updates) = key;
        // Simultaneous substitution preserves reads of the old state.
        // Omitting an assignment outside the predicate's support leaves its
        // guard intact.
        let changes: Vec<(Bit, Bdd)> = updates
            .iter()
            .filter(|(bit, _)| reads.contains(&bit.current()))
            .cloned()
            .collect();
        if changes.is_empty() {
            continue;
        }
        let before = cx.manager.compose(states, &changes)?;
        let leaves = cx.manager.not(&before)?;
        let enabled = cx.manager.and(&admitted, guard)?;
        let escaped = cx.manager.and(&enabled, &leaves)?;
        if !cx.manager.is_false(&escaped) {
            return Ok(failed(NEXT_CLOSURE));
        }
    }
    Ok(Certified {
        failed: None,
        actions: Some(effects),
    })
}

/// `support(model)`: the bits of the constraint and the property, closed
/// under each effect that writes one of them: its guard's bits and the
/// bits of every assignment to a relevant bit.
///
/// # Errors
///
/// [`Error::Bug`] for a diagram of another manager.
pub fn support(cx: &mut Cx<'_>) -> Result<BTreeSet<Var>, Error> {
    let mut relevant: BTreeSet<Var> = cx
        .manager
        .support(&cx.model.constraint)?
        .into_iter()
        .collect();
    for (_, predicate) in &cx.model.properties {
        relevant.extend(cx.manager.support(predicate)?);
    }
    loop {
        let before = relevant.len();
        for (guard, changes) in cx.model.effects.keys() {
            if !changes
                .iter()
                .any(|(bit, _)| relevant.contains(&bit.current()))
            {
                continue;
            }
            relevant.extend(cx.manager.support(guard)?);
            for (bit, expr) in changes.iter() {
                if relevant.contains(&bit.current()) {
                    relevant.extend(cx.manager.support(expr)?);
                }
            }
        }
        if relevant.len() == before {
            return Ok(relevant);
        }
    }
}
