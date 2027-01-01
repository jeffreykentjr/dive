//! Merged action witnesses and the relation partitions of their effects.
//!
//! [`merge`] groups the enumerated witnesses by effect. Witnesses with the
//! same effect and disjoint guards share one image while every concrete
//! source keeps its exact generated multiplicity.
//!
//! [`partitions`] splits an effect's assignments by ordering group and
//! schedules the groups so that a group is applied before any bit it reads
//! is overwritten; when no order exists the rest is one partition. The
//! partitions of every effect are built once, when a search first asks for
//! them ([`effect_parts`], [`actions`]).
//!
//! Ported from `scripts/symbolic/engine.py` (the merge in
//! `SourceModel.__init__`, `partitions`, `effect_parts`, `actions`) and
//! `finite_relation.py` (`assignment`).

use std::collections::HashSet;
use std::rc::Rc;

use dive_bdd::Var;

use crate::bdd::{Bdd, Bit};
use crate::error::Error;
use crate::model::{Bits, Cx, Effect, Parts, Witnesses};
use crate::ordered::OrderedMap;
use crate::symmetry::permuted;

/// The name of `bit` as the Python engine spells it.
fn bit_name(bit: Bit) -> String {
    format!("b{}", bit.0)
}

/// The assignments of `change` in the string order of the bit names (`b10`
/// before `b2`): the identity of an effect.
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::model::Bits;
/// use dive_symbolic::{Error, Limits, partition};
///
/// # fn main() -> Result<(), Error> {
/// let m = Manager::new(&Limits::default())?;
/// let mut change = Bits::new();
/// change.insert(Bit(2), m.constant(true));
/// change.insert(Bit(10), m.constant(false));
/// let effect = partition::effect(&change);
/// assert_eq!(effect.iter().map(|(bit, _)| bit.0).collect::<Vec<_>>(), [10, 2]);
/// # Ok(())
/// # }
/// ```
#[must_use]
pub fn effect(change: &Bits) -> Effect {
    let mut items: Vec<(String, Bit, Bdd)> = change
        .iter()
        .map(|(bit, value)| (bit_name(*bit), *bit, value.clone()))
        .collect();
    items.sort_by(|left, right| left.0.cmp(&right.0));
    items
        .into_iter()
        .map(|(_, bit, value)| (bit, value))
        .collect::<Vec<_>>()
        .into()
}

/// Equal enumerated witnesses of `Next`: a guard with its bits' changes, and
/// how many there are.
pub struct Update {
    /// The states that take the step.
    pub guard: Bdd,
    /// The new value of each bit the step changes.
    pub change: Bits,
    /// The number of equal witnesses.
    pub copies: u64,
}

/// Merges the enumerated witnesses into the model's `action_effects` and
/// `effects`: witnesses with the same change, keyed by its bits in the
/// string order of their names, share a guard when their guards are
/// disjoint, first fit first. A model whose permutations are to be proved also
/// keeps them as they are.
///
/// # Errors
///
/// A stop.
pub fn merge(cx: &mut Cx<'_>, updates: Vec<Update>) -> Result<(), Error> {
    // Each group holds runs of equal guards, so that equal witnesses are
    // placed together, where one at a time would put them.
    let mut merged: OrderedMap<Effect, Vec<(Bdd, u64)>> = OrderedMap::new();
    let mut witnesses = permuted::proves(cx.dialect).then(Witnesses::new);
    for Update {
        guard,
        change,
        copies,
    } in updates
    {
        cx.manager.check()?;
        let key = effect(&change);
        if let Some(witnesses) = &mut witnesses {
            add_witnesses(witnesses, &key, guard.clone(), copies);
        }
        let group = merged.get_or_insert_with(key, Vec::new);
        // A new guard is appended only when it overlaps every earlier
        // guard. Unions can only grow them, so any two entries still
        // overlap, and with at least two the last is nonempty. More copies
        // of it therefore have no disjoint fit.
        if let Some((last, count)) = group.last_mut()
            && *last == guard
            && !cx.manager.is_false(&guard)
        {
            *count += copies;
            continue;
        }
        // A guard no state meets fits anywhere, however many copies of it.
        let mut left = if cx.manager.is_false(&guard) {
            copies.min(1)
        } else {
            copies
        };
        let mut placed = Vec::with_capacity(group.len() + 2);
        for (other, count) in group.drain(..) {
            if left > 0 {
                let overlap = cx.manager.and(&guard, &other)?;
                if cx.manager.is_false(&overlap) {
                    let joined = left.min(count);
                    placed.push((cx.manager.or(&other, &guard)?, joined));
                    left -= joined;
                    if count > joined {
                        placed.push((other, count - joined));
                    }
                    continue;
                }
            }
            placed.push((other, count));
        }
        if left > 0 {
            placed.push((guard, left));
        }
        *group = placed;
    }
    let mut action_effects = Vec::new();
    for (change, guards) in merged.iter() {
        for (guard, count) in guards {
            for _ in 0..*count {
                action_effects.push((guard.clone(), Rc::clone(change)));
            }
        }
    }
    let mut effects: OrderedMap<(Bdd, Effect), u64> = OrderedMap::new();
    for entry in &action_effects {
        *effects.get_or_insert_with(entry.clone(), || 0) += 1;
    }
    cx.model.action_effects = action_effects;
    cx.model.effects = effects;
    cx.model.witnesses = witnesses;
    Ok(())
}

/// Adds `copies` witnesses with this `guard` and `effect`.
pub(crate) fn add_witnesses(witnesses: &mut Witnesses, effect: &Effect, guard: Bdd, copies: u64) {
    let count = witnesses
        .get_or_insert_with(Rc::clone(effect), OrderedMap::new)
        .get_or_insert_with(guard, || 0);
    *count = count.saturating_add(copies);
}

/// The partitions of one effect, in image order. Each groups the
/// assignments of one ordering group (all of them under `single_partition`)
/// and comes before any group that overwrites a bit it reads; when no group
/// is ready, the remaining assignments form the last partition.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for a bit without an ordering group.
pub fn partitions(
    cx: &mut Cx<'_>,
    effect: &Effect,
    single_partition: bool,
) -> Result<Parts, Error> {
    let mut groups: OrderedMap<i64, Vec<(Bit, Bdd)>> = OrderedMap::new();
    for (bit, value) in effect.iter() {
        let group = if single_partition {
            0
        } else {
            *cx.model
                .groups
                .get(usize::try_from(bit.0).unwrap_or(usize::MAX))
                .ok_or_else(|| Error::Bug(format!("bit {} has no ordering group", bit.0)))?
        };
        groups
            .get_or_insert_with(group, Vec::new)
            .push((*bit, value.clone()));
    }
    let mut result = Vec::new();
    while !groups.is_empty() {
        // Consume readers before overwriting any bit they still need.
        let mut readers: Vec<(i64, HashSet<Var>)> = Vec::with_capacity(groups.len());
        for (group, part) in groups.iter() {
            let mut read = HashSet::new();
            for (_, value) in part {
                read.extend(cx.manager.support(value)?);
            }
            readers.push((*group, read));
        }
        let ready = groups
            .iter()
            .find(|(group, part)| {
                readers.iter().all(|(other, read)| {
                    other == *group || part.iter().all(|(bit, _)| !read.contains(&bit.current()))
                })
            })
            .map(|(group, _)| *group);
        let part = if let Some(group) = ready {
            groups.remove(&group).unwrap_or_default()
        } else {
            let all: Vec<(Bit, Bdd)> = groups.values().flatten().cloned().collect();
            groups = OrderedMap::new();
            all
        };
        result.push(cx.manager.assignment(&part)?);
    }
    Ok(result.into())
}

/// Builds the partitions of every distinct effect, in the order the effects
/// first occur, unless the model has them already.
fn build(cx: &mut Cx<'_>) -> Result<(), Error> {
    if cx.model.effect_parts.is_some() {
        return Ok(());
    }
    let order: Vec<Effect> = cx
        .model
        .effects
        .keys()
        .map(|(_, effect)| Rc::clone(effect))
        .collect();
    let single = cx.model.single_partition;
    let mut parts = OrderedMap::new();
    for effect in order {
        if !parts.contains_key(&effect) {
            let built = partitions(cx, &effect, single)?;
            parts.insert(effect, built);
        }
    }
    cx.model.effect_parts = Some(parts);
    Ok(())
}

/// The partitions of `effect`, built once per model.
///
/// # Errors
///
/// A stop, or [`Error::Bug`] for an effect the model does not have.
pub fn effect_parts(cx: &mut Cx<'_>, effect: &Effect) -> Result<Parts, Error> {
    build(cx)?;
    cx.model
        .effect_parts
        .as_ref()
        .and_then(|parts| parts.get(effect))
        .cloned()
        .ok_or_else(|| Error::Bug("an effect without partitions".to_owned()))
}

/// Keeps the steps an `ACTION_CONSTRAINT` rejects, as [`merge`] keeps the
/// others.
pub fn exclude(cx: &mut Cx<'_>, updates: Vec<Update>) {
    let mut excluded = Vec::with_capacity(updates.len());
    for update in updates {
        let change = effect(&update.change);
        for _ in 0..update.copies {
            excluded.push((update.guard.clone(), Rc::clone(&change)));
        }
    }
    cx.model.excluded_effects = excluded;
}

/// Every rejected step: its guard with its effect's partitions.
///
/// # Errors
///
/// A stop.
pub fn excluded(cx: &mut Cx<'_>) -> Result<Vec<(Bdd, Parts)>, Error> {
    let effects = cx.model.excluded_effects.clone();
    let single = cx.model.single_partition;
    effects
        .iter()
        .map(|(guard, effect)| Ok((guard.clone(), partitions(cx, effect, single)?)))
        .collect()
}

/// Every action: the guard of each merged witness with its effect's
/// partitions, which are built on first use.
///
/// # Errors
///
/// A stop.
pub fn actions(cx: &mut Cx<'_>) -> Result<Vec<(Bdd, Parts)>, Error> {
    build(cx)?;
    let Some(parts) = &cx.model.effect_parts else {
        return Err(Error::Bug("partitions were not built".to_owned()));
    };
    cx.model
        .action_effects
        .iter()
        .map(|(guard, effect)| {
            parts
                .get(effect)
                .map(|parts| (guard.clone(), Rc::clone(parts)))
                .ok_or_else(|| Error::Bug("an effect without partitions".to_owned()))
        })
        .collect()
}
