//! Index symmetry: equivariance of the bound model.
//!
//! When every permuted atom only indexes functions, symmetry is a swap of
//! bit roles. Adjacent transpositions generate the full group, so the check
//! proves `Init`, the constraint, the invariants and the multiset of action
//! witnesses invariant under the swap of each pair of neighboring roles.
//!
//! Ported from `scripts/symbolic/engine.py` (`check_equivariance`).

#![allow(
    clippy::mutable_key_type,
    reason = "a diagram handle hashes by its node, which never changes; the interior mutability is the manager's root table"
)]

use std::collections::HashMap;

use dive_bdd::Var;

use crate::bdd::{Bdd, Bit};
use crate::error::{Error, require};
use crate::model::Cx;
use crate::partition::Update;

/// A witness as a multiset element: its guard and its change in bit order.
type Witness = (Bdd, Vec<(Bit, Bdd)>);

/// The refusal of a property that a permutation does not preserve.
pub(crate) const ASYMMETRIC_PROPERTY: &str = "asymmetric property";

/// How often each witness occurs: Python's `Counter` of
/// `(guard, frozenset(change.items()))`.
fn multiset(witnesses: impl IntoIterator<Item = (Witness, u64)>) -> HashMap<Witness, u64> {
    let mut counts = HashMap::new();
    for ((guard, mut change), copies) in witnesses {
        change.sort_by_key(|(bit, _)| *bit);
        *counts.entry((guard, change)).or_insert(0) += copies;
    }
    counts
}

/// Refuses a model that is not equivariant under the swap of each pair of
/// neighboring roles.
///
/// # Errors
///
/// The refusals `asymmetric Init, constraint or invariant`, `asymmetric
/// property` and `asymmetric action witnesses`, or a stop.
pub fn check_equivariance(cx: &mut Cx<'_>, updates: &[Update]) -> Result<(), Error> {
    // The swaps are proved on every legal state, where a recorded partial
    // operator leaves the relation undefined.
    cx.model.require_no_partials(cx.manager, "symmetry")?;
    let before = multiset(updates.iter().map(|update| {
        let items = update
            .change
            .iter()
            .map(|(bit, value)| (*bit, value.clone()))
            .collect();
        ((update.guard.clone(), items), update.copies)
    }));
    let roles = cx.model.roles.clone();
    for pair in roles.windows(2) {
        let [left, right] = pair else { continue };
        let mut swap: HashMap<Bit, Bit> = HashMap::new();
        for (from, to) in left.iter().chain(right).zip(right.iter().chain(left)) {
            swap.insert(*from, *to);
        }
        let mut renaming: Vec<(Var, Var)> = Vec::with_capacity(swap.len());
        for from in left.iter().chain(right) {
            if let Some(to) = swap.get(from)
                && !renaming.iter().any(|(var, _)| *var == from.current())
            {
                renaming.push((from.current(), to.current()));
            }
        }
        let initial = cx.model.initial.clone();
        let constraint = cx.model.constraint.clone();
        let mut symmetric = cx.manager.rename(&initial, &renaming)? == initial
            && cx.manager.rename(&constraint, &renaming)? == constraint;
        if symmetric {
            let properties: Vec<Bdd> = cx.model.properties.iter().map(|(_, p)| p.clone()).collect();
            for property in properties {
                if cx.manager.rename(&property, &renaming)? != property {
                    symmetric = false;
                    break;
                }
            }
        }
        require(symmetric, "asymmetric Init, constraint or invariant")?;
        for states in cx.model.property_states(cx.manager)? {
            require(
                cx.manager.rename(&states, &renaming)? == states,
                ASYMMETRIC_PROPERTY,
            )?;
        }
        let mut permuted = Vec::with_capacity(updates.len());
        for update in updates {
            let guard = cx.manager.rename(&update.guard, &renaming)?;
            let mut items = Vec::with_capacity(update.change.len());
            for (bit, value) in update.change.iter() {
                let target = swap.get(bit).copied().unwrap_or(*bit);
                items.push((target, cx.manager.rename(value, &renaming)?));
            }
            permuted.push(((guard, items), update.copies));
        }
        require(multiset(permuted) == before, "asymmetric action witnesses")?;
    }
    Ok(())
}
