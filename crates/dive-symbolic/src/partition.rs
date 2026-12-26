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
use crate::model::{Bits, Cx, Effect, Parts};
use crate::ordered::OrderedMap;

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

/// Merges the enumerated witnesses into the model's `action_effects` and
/// `effects`: witnesses with the same change, keyed by its bits in the
/// string order of their names, share a guard when their guards are
/// disjoint, first fit first.
///
/// # Errors
///
/// A stop.
pub fn merge(cx: &mut Cx<'_>, updates: Vec<(Bdd, Bits)>) -> Result<(), Error> {
    let mut merged: OrderedMap<Effect, Vec<Bdd>> = OrderedMap::new();
    for (guard, change) in updates {
        let key = effect(&change);
        let group = merged.get_or_insert_with(key, Vec::new);
        // A new guard is appended only when it overlaps every earlier
        // guard. Unions can only grow them, so any two entries still
        // overlap. With at least two entries the last is also nonempty.
        // Another copy therefore has no disjoint fit. Keep the witness
        // (and its multiplicity) without repeating the entire scan.
        if group.len() >= 2 && group.last() == Some(&guard) {
            cx.manager.check()?;
            group.push(guard);
            continue;
        }
        let mut placed = false;
        for other in group.iter_mut() {
            let overlap = cx.manager.and(&guard, other)?;
            if cx.manager.is_false(&overlap) {
                *other = cx.manager.or(other, &guard)?;
                placed = true;
                break;
            }
        }
        if !placed {
            group.push(guard);
        }
    }
    let mut action_effects = Vec::new();
    for (change, guards) in merged.iter() {
        for guard in guards {
            action_effects.push((guard.clone(), Rc::clone(change)));
        }
    }
    let mut effects: OrderedMap<(Bdd, Effect), u64> = OrderedMap::new();
    for entry in &action_effects {
        *effects.get_or_insert_with(entry.clone(), || 0) += 1;
    }
    cx.model.action_effects = action_effects;
    cx.model.effects = effects;
    Ok(())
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
pub fn exclude(cx: &mut Cx<'_>, updates: Vec<(Bdd, Bits)>) {
    cx.model.excluded_effects = updates
        .into_iter()
        .map(|(guard, change)| (guard, effect(&change)))
        .collect();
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
