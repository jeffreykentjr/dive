//! Reuse of the previous revision's search.
//!
//! A revision bound in the same manager can reuse the previous closure
//! outright when the relation is unchanged, or its layers when only some
//! guards changed, falling back to a fresh search otherwise.
//!
//! The reuse tiers, in the order [`step`] tries them:
//!
//! 1. **Same relation** ([`same_relation`]): the encoding, the admitted
//!    states, the initial witness count and the effect multiset are all the
//!    previous revision's. The previous closure, layers and counts are the
//!    answer (`reused: true`); a new invariant is checked layer by layer on
//!    the kept layers, so its counterexample is still a shortest one.
//! 2. **Same encoding and admission** ([`same_encoding_and_admission`]):
//!    only action guards changed. Each layer whose admitted sources reach
//!    nothing new under the removed guards ([`layer_delta`]) is the old next
//!    layer plus the images under the added guards; with nothing removed,
//!    states that arrive earlier than before are expanded in full (the
//!    `early` expansion). Each such layer counts one
//!    `reused_layer_images`. With removed edges and none added, a
//!    forward-closed region that holds every removed edge's target
//!    ([`deletion_region`]) is searched afresh while the old layers outside
//!    it are kept.
//! 3. Otherwise the layered search of [`crate::search`] from scratch.
//!
//! [`same_encoding_and_admission`] is also the reuse test of a property
//! proof session (`property_proof.py`'s `compatible`, slice R2b): two
//! models pass it exactly when they were bound in the same manager with
//! equal types, layout, variable names, invalid sources, constraint,
//! initial states, symmetry roles and symmetry flag. A permuted model adds
//! its permutations through its dialect hook.
//!
//! Ported from `scripts/symbolic/engine.py` (`same_encoding_and_admission`,
//! `same_relation`, `changed_guards`, `layer_delta`, `deletion_region`, and
//! the reuse paths of `check`).

use std::collections::{BTreeMap, BTreeSet};

use dive_bdd::{BddManager, Var};

use crate::bdd::{Bdd, Bit};
use crate::dialect;
use crate::error::Error;
use crate::model::{Bound, Complete, Cx, Effect, Parts};
use crate::ordered::OrderedMap;
use crate::partition;
use crate::report::{Count, Row};
use crate::schedule;
use crate::search;
use crate::witness::Trace;

/// Whether the model has the encoding and admitted states of `other`.
/// Base body of the
/// [`same_encoding_and_admission`](crate::dialect::Dialect::same_encoding_and_admission)
/// hook.
///
/// A handle of one manager never equals a handle of another, so a model
/// bound in another manager fails on its initial states: the Python
/// engine's `self.b is other.b`.
///
/// # Errors
///
/// None today; the signature leaves room for a dialect that needs the
/// manager.
pub fn same_encoding_and_admission(cx: &mut Cx<'_>, other: &Bound) -> Result<bool, Error> {
    let (model, other) = (&*cx.model, &other.model);
    Ok(model.types == other.types
        && model.layout == other.layout
        && model.names == other.names
        && model.same_invalid(other)
        && model.invariant_partials == other.invariant_partials
        && model.ordered_partials == other.ordered_partials
        && model.action_partials == other.action_partials
        && model.constraint == other.constraint
        && model.initial == other.initial
        && model.roles == other.roles
        && model.symmetry == other.symmetry)
}

/// Whether the model also has the witnesses of `other`: the same encoding
/// and admission ([`dialect::same_encoding_and_admission`]), the same
/// initial witness count, the same multiset of accepted guarded effects,
/// and the same rejected steps in order.
///
/// # Errors
///
/// The dialect hook's refusal.
pub fn same_relation(cx: &mut Cx<'_>, other: &Bound) -> Result<bool, Error> {
    Ok(dialect::same_encoding_and_admission(cx, other)?
        && cx.model.initial_generated == other.model.initial_generated
        && cx.model.effects == other.model.effects
        && cx.model.excluded_effects == other.model.excluded_effects)
}

/// One effect whose enabling set changed: the effect, the states only the
/// previous revision enables it in, and those only this one does.
pub(crate) type Changed = (Effect, Bdd, Bdd);

/// Guarded images: each guard with the partitions of its effect.
pub type Images = Vec<(Bdd, Parts)>;

/// The enabling set of each deterministic effect that a guarded effect of
/// one revision but not the other carries, compared between the revisions
/// independently of witness count: this revision's new effects first, then
/// the previous one's, each in witness order.
pub(crate) fn changed_guards(cx: &mut Cx<'_>, previous: &Bound) -> Result<Vec<Changed>, Error> {
    let mut affected: OrderedMap<Effect, ()> = OrderedMap::new();
    for (effects, other) in [
        (&cx.model.effects, &previous.model.effects),
        (&previous.model.effects, &cx.model.effects),
    ] {
        for key in effects.keys() {
            if !other.contains_key(key) {
                affected.get_or_insert_with(key.1.clone(), || ());
            }
        }
    }
    let before = enabled(cx, &affected, &previous.model.effects)?;
    let after = enabled(cx, &affected, &cx.model.effects.clone())?;
    let mut changed = Vec::with_capacity(affected.len());
    for (update, ()) in affected.iter() {
        let (Some(old), Some(new)) = (before.get(update), after.get(update)) else {
            return Err(Error::Bug("an affected effect without a guard".to_owned()));
        };
        let not_new = cx.manager.not(new)?;
        let not_old = cx.manager.not(old)?;
        let removed = cx.manager.and(old, &not_new)?;
        let added = cx.manager.and(new, &not_old)?;
        changed.push((update.clone(), removed, added));
    }
    Ok(changed)
}

/// The union of the guards under which `effects` carry each affected
/// effect.
fn enabled(
    cx: &mut Cx<'_>,
    affected: &OrderedMap<Effect, ()>,
    effects: &OrderedMap<(Bdd, Effect), u64>,
) -> Result<OrderedMap<Effect, Bdd>, Error> {
    let mut guards: OrderedMap<Effect, Bdd> = OrderedMap::new();
    for (update, ()) in affected.iter() {
        guards.insert(update.clone(), cx.manager.constant(false));
    }
    for (guard, update) in effects.keys() {
        if let Some(union) = guards.get(update) {
            let joined = cx.manager.or(union, guard)?;
            guards.insert(update.clone(), joined);
        }
    }
    Ok(guards)
}

/// The partitions the previous revision has for `update`: its own when it
/// built them, or the same construction over its ordering groups.
fn previous_parts(cx: &mut Cx<'_>, previous: &Bound, update: &Effect) -> Result<Parts, Error> {
    if let Some(parts) = previous
        .model
        .effect_parts
        .as_ref()
        .and_then(|parts| parts.get(update))
    {
        return Ok(parts.clone());
    }
    let groups = std::mem::replace(&mut cx.model.groups, previous.model.groups.clone());
    let built = partition::partitions(cx, update, previous.model.single_partition);
    cx.model.groups = groups;
    built
}

/// The guarded images an edit removed and added: for each changed effect,
/// the states only the previous revision enables it in, with the previous
/// revision's partitions, and those only this one does, with this one's.
///
/// # Errors
///
/// A stop.
pub fn layer_delta(cx: &mut Cx<'_>, previous: &Bound) -> Result<(Images, Images), Error> {
    let (mut removed, mut added) = (Vec::new(), Vec::new());
    for (update, old, new) in changed_guards(cx, previous)? {
        if !cx.manager.is_false(&old) {
            let parts = previous_parts(cx, previous, &update)?;
            removed.push((old, parts));
        }
        if !cx.manager.is_false(&new) {
            let parts = partition::effect_parts(cx, &update)?;
            added.push((new, parts));
        }
    }
    Ok((removed, added))
}

/// The function of `var`: a current-state bit or its next-state twin.
fn variable(cx: &mut Cx<'_>, var: Var) -> Result<Bdd, Error> {
    match Bit::of(var) {
        (bit, false) => cx.manager.current(bit),
        (bit, true) => cx.manager.next(bit),
    }
}

/// A forward-closed region containing every removed transition's target,
/// with the guarded images of this revision that enter it from outside.
///
/// The region is the cube of the bits that every removed edge sets to one
/// value and that no previous edge from inside the region changes. When no
/// such bit is left, the region is every state and there is nothing to
/// keep.
///
/// # Errors
///
/// A stop.
pub fn deletion_region(cx: &mut Cx<'_>, previous: &Bound) -> Result<(Bdd, Images), Error> {
    // Each bit has one value after every removed edge, for the guard's
    // support and the assigned bits of the first edge, then for the bits
    // still common.
    let mut fixed: Option<BTreeMap<Var, bool>> = None;
    for (update, guard, _) in changed_guards(cx, previous)? {
        if cx.manager.is_false(&guard) {
            continue;
        }
        let assignment: BTreeMap<Var, Bdd> = update
            .iter()
            .map(|(bit, value)| (bit.current(), value.clone()))
            .collect();
        let candidates: BTreeSet<Var> = match &fixed {
            None => cx
                .manager
                .support(&guard)?
                .into_iter()
                .chain(assignment.keys().copied())
                .collect(),
            Some(fixed) => fixed.keys().copied().collect(),
        };
        let mut common = BTreeMap::new();
        for var in candidates {
            let after = match assignment.get(&var) {
                Some(value) => value.clone(),
                None => variable(cx, var)?,
            };
            let not_after = cx.manager.not(&after)?;
            let off = cx.manager.and(&guard, &not_after)?;
            let value = cx.manager.is_false(&off);
            let on = cx.manager.and(&guard, &after)?;
            let constant = value || cx.manager.is_false(&on);
            if constant
                && fixed
                    .as_ref()
                    .is_none_or(|fixed| fixed.get(&var) == Some(&value))
            {
                common.insert(var, value);
            }
        }
        let empty = common.is_empty();
        fixed = Some(common);
        if empty {
            break;
        }
    }
    let mut fixed = fixed.unwrap_or_default();
    while !fixed.is_empty() {
        let literals: Vec<(Var, bool)> = fixed.iter().map(|(&var, &value)| (var, value)).collect();
        let region = cx.manager.native_mut().cube(&literals)?;
        let mut unstable = BTreeSet::new();
        for (guard, update) in previous.model.effects.keys() {
            let changed: Vec<(Var, bool, &Bdd)> = update
                .iter()
                .filter_map(|(bit, value)| {
                    let var = bit.current();
                    match fixed.get(&var) {
                        Some(&kept) if !unstable.contains(&var) => Some((var, kept, value)),
                        _ => None,
                    }
                })
                .collect();
            if changed.is_empty() {
                continue;
            }
            let active = cx.manager.and(&region, guard)?;
            for (var, kept, value) in changed {
                let leaves = if kept {
                    cx.manager.not(value)?
                } else {
                    value.clone()
                };
                let leaving = cx.manager.and(&active, &leaves)?;
                if !cx.manager.is_false(&leaving) {
                    unstable.insert(var);
                }
            }
        }
        if unstable.is_empty() {
            // Only these retained action guards can carry an unaffected
            // source across the boundary. The assignments are simultaneous.
            let mut incoming = Vec::new();
            let outside = cx.manager.not(&region)?;
            for (guard, update) in cx.model.effects.keys().cloned().collect::<Vec<_>>() {
                if !update
                    .iter()
                    .any(|(bit, _)| fixed.contains_key(&bit.current()))
                {
                    continue;
                }
                let entered = cx.manager.compose(&region, &update)?;
                let from_outside = cx.manager.and(&outside, &guard)?;
                let crossing = cx.manager.and(&from_outside, &entered)?;
                if !cx.manager.is_false(&crossing) {
                    let parts = partition::effect_parts(cx, &update)?;
                    incoming.push((crossing, parts));
                }
            }
            return Ok((region, incoming));
        }
        for var in unstable {
            fixed.remove(&var);
        }
    }
    Ok((cx.manager.constant(true), Vec::new()))
}

/// The union of the images of `states` under each guarded image.
fn images(cx: &mut Cx<'_>, states: &Bdd, actions: &[(Bdd, Parts)]) -> Result<Bdd, Error> {
    let mut union = cx.manager.constant(false);
    for (guard, parts) in actions {
        let image = search::image(cx, states, guard, parts)?;
        union = cx.manager.or(&union, &image)?;
    }
    Ok(union)
}

/// The previous revision's layer at `index`, or no states past its end.
fn old_layer(cx: &Cx<'_>, old_layers: &[Bdd], index: usize) -> Bdd {
    old_layers
        .get(index)
        .cloned()
        .unwrap_or_else(|| cx.manager.constant(false))
}

/// Adds `reused_layer_images` to a row when any layer reused an image.
fn count_reused(row: &mut Row, reused_images: usize) {
    if reused_images > 0 {
        row.insert("reused_layer_images", reused_images);
    }
}

/// The answer of a revision with the previous relation: the kept closure,
/// or the first kept layer that violates a configured property.
fn reuse_closure(cx: &mut Cx<'_>, complete: &Complete) -> Result<(Row, Option<Trace>), Error> {
    if search::first_violation(cx, &complete.reached)?.is_some() {
        for (index, layer) in complete.layers.iter().enumerate() {
            if let Some((ending, bad)) = search::first_at_layer(cx, layer, index + 1)? {
                let target = cx.manager.and(layer, &bad)?;
                let layers = &complete.layers[..=index];
                let result = search::failure(cx, layers, &target, &ending, true)?;
                return Ok(result);
            }
        }
    }
    cx.model.complete = Some(complete.clone());
    let depth = search::depth(cx, &complete.layers)?;
    let admitted = cx.manager.and(&complete.reached, &cx.model.constraint)?;
    let row = search::success(
        cx,
        depth,
        &admitted,
        Count(complete.counts.distinct.clone()),
        Count(complete.counts.generated.clone()),
        true,
    )?;
    Ok((row, None))
}

/// Checks the model after `previous`, reusing what still holds: the
/// Python engine's `check(previous)`.
///
/// # Errors
///
/// A violation scan's error, a stop, or the witness reconstruction's error.
#[allow(
    clippy::too_many_lines,
    reason = "one loop, branch for branch with engine.py's check"
)]
pub fn step(cx: &mut Cx<'_>, previous: &Bound) -> Result<(Row, Option<Trace>), Error> {
    cx.model.complete = None;
    // The accepted relation alone does not identify which rejected
    // steps to count or check, even when the accepted effects agree.
    if !cx.model.doc.action_constraints.is_empty()
        || !previous.model.doc.action_constraints.is_empty()
    {
        return search::step(cx);
    }
    let Some(old) = previous.model.complete.as_ref() else {
        return search::step(cx);
    };
    if same_relation(cx, previous)? {
        return reuse_closure(cx, old);
    }

    let mut old_layers: &[Bdd] = &[];
    let mut region = cx.manager.constant(true);
    let mut incoming: Vec<(Bdd, Parts)> = Vec::new();
    let (mut removed, mut added) = (Vec::new(), Vec::new());
    if dialect::same_encoding_and_admission(cx, previous)? {
        old_layers = &old.layers;
        (removed, added) = layer_delta(cx, previous)?;
    }

    let constraint = cx.model.constraint.clone();
    let mut reached = cx.model.initial.clone();
    let mut frontier = reached.clone();
    let mut layers: Vec<Bdd> = Vec::new();
    let mut reused_images = 0usize;
    let mut forward = schedule::Forward::default();
    while !cx.manager.is_false(&frontier) {
        layers.push(frontier.clone());
        if let Some((ending, bad)) = search::first_at_layer(cx, &frontier, layers.len())? {
            let target = cx.manager.and(&frontier, &bad)?;
            let (mut row, trace) = search::failure(cx, &layers, &target, &ending, false)?;
            count_reused(&mut row, reused_images);
            return Ok((row, trace));
        }
        // Include excluded emissions in the witness layers but never expand
        // them.
        let mut sources = cx.manager.and(&frontier, &constraint)?;
        if !old_layers.is_empty() && cx.manager.is_true(&region) {
            // A deleted edge into an earlier layer cannot remove a shortest
            // path.
            let mut kept = true;
            for (guard, parts) in &removed {
                let image = search::image(cx, &sources, guard, parts)?;
                let unseen = cx.manager.not(&reached)?;
                let new = cx.manager.and(&image, &unseen)?;
                if !cx.manager.is_false(&new) {
                    kept = false;
                    break;
                }
            }
            if kept {
                let next_old = old_layer(cx, old_layers, layers.len());
                let mut extra = images(cx, &sources, &added)?;
                if removed.is_empty() {
                    // Every old layer is reachable by its old depth. Earlier
                    // arrivals and new states need their full outgoing
                    // image; the other old edges already lead into reached
                    // or next_old.
                    let current = old_layers.get(layers.len() - 1).ok_or_else(|| {
                        Error::Bug("a reused layer past the previous search".to_owned())
                    })?;
                    let not_current = cx.manager.not(current)?;
                    let early = cx.manager.and(&sources, &not_current)?;
                    if !cx.manager.is_false(&early) {
                        let expanded = forward.image(cx, &early)?;
                        extra = cx.manager.or(&extra, &expanded)?;
                    }
                }
                let next = cx.manager.or(&next_old, &extra)?;
                let unseen = cx.manager.not(&reached)?;
                frontier = cx.manager.and(&next, &unseen)?;
                reached = cx.manager.or(&reached, &frontier)?;
                reused_images += 1;
                if layers.len() == old_layers.len() || (!removed.is_empty() && frontier != next_old)
                {
                    old_layers = &[];
                }
                continue;
            }
            if !removed.is_empty() && added.is_empty() {
                (region, incoming) = deletion_region(cx, previous)?;
                let outside = cx.manager.not(&region)?;
                let escaped = cx.manager.and(&old.reached, &outside)?;
                if cx.manager.is_false(&escaped) {
                    region = cx.manager.constant(true);
                }
            }
            if cx.manager.is_true(&region) {
                old_layers = &[];
            }
        }
        if !cx.manager.is_true(&region) {
            // No changed edge can enter the complement and neither old nor
            // surviving paths can leave the region. Consequently the old
            // shortest layers outside the region are still exact.
            let outside = cx.manager.not(&region)?;
            let next_old = old_layer(cx, old_layers, layers.len());
            let outside_next = cx.manager.and(&next_old, &outside)?;
            let inside = cx.manager.and(&sources, &region)?;
            let mut successors = if cx.manager.is_false(&inside) {
                cx.manager.constant(false)
            } else {
                forward.image(cx, &inside)?
            };
            let entering = images(cx, &sources, &incoming)?;
            successors = cx.manager.or(&successors, &entering)?;
            let next = cx.manager.or(&outside_next, &successors)?;
            let unseen = cx.manager.not(&reached)?;
            frontier = cx.manager.and(&next, &unseen)?;
            reached = cx.manager.or(&reached, &frontier)?;
            if !cx.manager.is_false(&outside_next) {
                reused_images += 1;
            }
            continue;
        }
        // All earlier admitted layers have been expanded under this
        // relation. Their successors are already in reached. Either diagram
        // therefore yields exactly the same next frontier after subtracting
        // reached.
        let admitted = cx.manager.and(&reached, &constraint)?;
        if cx.manager.dag_size(&admitted)? < cx.manager.dag_size(&sources)? {
            sources = admitted;
        }
        let successors = forward.image(cx, &sources)?;
        let unseen = cx.manager.not(&reached)?;
        frontier = cx.manager.and(&successors, &unseen)?;
        reached = cx.manager.or(&reached, &frontier)?;
    }
    let admitted = cx.manager.and(&reached, &constraint)?;
    let symmetry = cx.model.symmetry;
    let initial_generated = cx.model.initial_generated.clone();
    let counts = dialect::counts(cx, &admitted, symmetry, &initial_generated)?;
    let depth = search::depth(cx, &layers)?;
    let mut row = search::success(
        cx,
        depth,
        &admitted,
        Count(counts.distinct.clone()),
        Count(counts.generated.clone()),
        false,
    )?;
    count_reused(&mut row, reused_images);
    cx.model.complete = Some(Complete {
        reached,
        layers,
        counts,
    });
    Ok((row, None))
}
