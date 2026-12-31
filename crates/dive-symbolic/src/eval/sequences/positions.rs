//! `SubSeq`, `SelectSeq` and `\o` on the positions of a sequence.
//!
//! A sequence read from a layout holds its length and one value for each
//! position ([`structural`]). The number of whole tuples it can be is the
//! product over its positions, so a queue of eight elements over eight values
//! has millions. The operators here build each output position from the input
//! positions that supply it, and never a whole tuple. A value that holds tuple
//! alternatives instead is read as those, which a later operator can keep and
//! read again ([`super::Slices`]).

use std::rc::Rc;

use crate::bdd::Bdd;
use crate::error::Error;
use crate::limits::Held;
use crate::model::Cx;
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Sequence, Value};

use super::structural::{self, component, length_key, lengths};
use super::{OUTSIDE, join, range, scalars};

/// A sequence under construction.
#[derive(Default)]
struct Output {
    len: OrderedMap<Key, Bdd>,
    slots: Vec<OrderedMap<Key, Bdd>>,
    held: Held,
}

impl Output {
    /// The sequence has `length` elements where `guard` holds.
    fn length(&mut self, cx: &mut Cx<'_>, length: usize, guard: &Bdd) -> Result<(), Error> {
        join(
            cx,
            &mut self.len,
            &mut self.held,
            length_key(length)?,
            guard,
        )
    }

    /// Position `index` (from 0) is `item` where `guard` holds.
    fn item(
        &mut self,
        cx: &mut Cx<'_>,
        index: usize,
        item: &Key,
        guard: &Bdd,
    ) -> Result<(), Error> {
        if self.slots.len() <= index {
            self.slots.resize_with(index + 1, OrderedMap::new);
        }
        join(
            cx,
            &mut self.slots[index],
            &mut self.held,
            item.clone(),
            guard,
        )
    }

    /// Position `index` is what `position` is, where `guard` holds.
    fn copy(
        &mut self,
        cx: &mut Cx<'_>,
        index: usize,
        position: &Atom,
        guard: &Bdd,
    ) -> Result<(), Error> {
        for (item, when) in position.0.iter() {
            if item.is_padding() {
                continue;
            }
            let both = cx.manager.and(guard, when)?;
            if !cx.manager.is_false(&both) {
                self.item(cx, index, item, &both)?;
            }
        }
        Ok(())
    }

    fn value(self) -> Value {
        let slots = self.slots.into_iter().map(|slot| Atom(slot).into());
        Sequence {
            len: Atom(self.len),
            slots: slots.collect(),
        }
        .into()
    }
}

/// The positions of `sequence` as scalars.
fn positions(cx: &mut Cx<'_>, sequence: &Sequence) -> Result<Vec<Rc<Atom>>, Error> {
    sequence
        .slots
        .iter()
        .map(|slot| component(cx, slot))
        .collect()
}

/// `SubSeq(sequence, lower, upper)`.
///
/// # Errors
///
/// A refusal of bounds that are not integers and of a slice outside a live
/// sequence; the size refusal; a stop.
pub(super) fn sub_seq(
    cx: &mut Cx<'_>,
    name: &str,
    sequence: &Sequence,
    lower: &Value,
    upper: &Value,
) -> Result<Value, Error> {
    let (from, to) = (scalars(cx, lower, name)?, scalars(cx, upper, name)?);
    let lengths = lengths(cx, sequence)?;
    let bounds = from.len().saturating_mul(to.len());
    cx.limits
        .combinations(lengths.len(), bounds, structural::SIZE)?;
    let positions = positions(cx, sequence)?;
    let mut out = Output::default();
    // Where each output position is read from each input position.
    let mut moved: OrderedMap<(usize, usize), Bdd> = OrderedMap::new();
    for (length, guard) in &lengths {
        for (first, start) in &from {
            let at = cx.manager.and(guard, start)?;
            for (last, end) in &to {
                let live = cx.manager.and(&at, end)?;
                if cx.manager.is_false(&live) {
                    continue;
                }
                let Some(range) = range(name, *length, first, last)? else {
                    ops::partial(cx, &live, OUTSIDE)?;
                    continue;
                };
                out.length(cx, range.len(), &live)?;
                for (index, source) in range.enumerate() {
                    let joined = match moved.get(&(index, source)) {
                        Some(before) => cx.manager.or(before, &live)?,
                        None => live.clone(),
                    };
                    moved.insert((index, source), joined);
                }
            }
        }
    }
    for ((index, source), guard) in moved.iter() {
        let position = positions
            .get(*source)
            .ok_or_else(|| Error::Bug("a sequence shorter than its length".to_owned()))?;
        out.copy(cx, *index, position, guard)?;
    }
    Ok(out.value())
}

/// `left \o right`.
///
/// # Errors
///
/// The size refusal, or a stop.
pub(super) fn concat(cx: &mut Cx<'_>, left: &Sequence, right: &Sequence) -> Result<Value, Error> {
    let (before, after) = (lengths(cx, left)?, lengths(cx, right)?);
    cx.limits
        .combinations(before.len(), after.len(), structural::SIZE)?;
    let (first, second) = (positions(cx, left)?, positions(cx, right)?);
    let mut out = Output::default();
    for (length, guard) in &before {
        for (more, when) in &after {
            let both = cx.manager.and(guard, when)?;
            if cx.manager.is_false(&both) {
                continue;
            }
            out.length(cx, length + more, &both)?;
            let items = first.iter().take(*length).chain(second.iter().take(*more));
            for (index, position) in items.enumerate() {
                out.copy(cx, index, position, &both)?;
            }
        }
    }
    Ok(out.value())
}

/// The elements of `sequence` that `keep` holds of, in their order. `keep`
/// gives where the test holds of an element, among the states where that
/// element is read.
///
/// The tests are read from the first position on, and then the positions are
/// joined from the last one back: `rest[k]` is the element kept after `k`
/// others from a position on, and `count[k]` is where `k` are kept from there
/// on. Each position decides between two values of the ones after it, so what
/// was built for those is shared instead of read again.
///
/// Only the count reads the length. Where more than `k` elements of the
/// sequence are kept, the one after `k` others is the same when the positions
/// past the end are read too, and elsewhere nothing reads it, as in a sequence
/// read from a layout. Its condition is then not built again for each length.
///
/// # Errors
///
/// Those of `keep`, the size refusal, or a stop.
pub(super) fn filter<'a>(
    cx: &mut Cx<'a>,
    sequence: &Sequence,
    keep: &mut dyn FnMut(&mut Cx<'a>, &Key) -> Result<Bdd, Error>,
) -> Result<Value, Error> {
    let lengths = lengths(cx, sequence)?;
    let mut items: OrderedMap<Key, ()> = OrderedMap::new();
    // For each position, where it is read and where it keeps each element.
    let mut kept: Vec<(Bdd, OrderedMap<Key, Bdd>)> = Vec::new();
    // Where every position of the sequence holds an element.
    let mut whole = cx.manager.any(lengths.iter().map(|(_, guard)| guard))?;
    for (index, position) in positions(cx, sequence)?.iter().enumerate() {
        let reach = lengths.iter().filter(|(length, _)| *length > index);
        let live = cx.manager.any(reach.map(|(_, guard)| guard))?;
        if cx.manager.is_false(&live) {
            break;
        }
        let mut here = OrderedMap::new();
        let mut read = cx.manager.not(&live)?;
        for (item, guard) in position.0.iter() {
            if item.is_padding() {
                continue;
            }
            let active = cx.manager.and(&live, guard)?;
            if cx.manager.is_false(&active) {
                continue;
            }
            read = cx.manager.or(&read, &active)?;
            let held = ops::narrowed(cx, &active, |cx| keep(cx, item))?;
            let both = cx.manager.and(guard, &held)?;
            if !cx.manager.is_false(&both) {
                items.insert(item.clone(), ());
                here.insert(item.clone(), both);
            }
        }
        whole = cx.manager.and(&whole, &read)?;
        if !here.is_empty() {
            kept.push((live, here));
        }
    }

    let never = cx.manager.constant(false);
    let mut count = vec![whole];
    let mut rest: Vec<OrderedMap<Key, Bdd>> = Vec::new();
    for (live, here) in kept.iter().rev() {
        let any = cx.manager.any(here.values())?;
        let counted = cx.manager.and(live, &any)?;
        count.push(never.clone());
        for k in (0..count.len()).rev() {
            let before = if k > 0 { &count[k - 1] } else { &never };
            count[k] = cx.manager.ite(&counted, before, &count[k])?;
        }
        rest.push(OrderedMap::new());
        for k in (0..rest.len()).rev() {
            let taken = if k > 0 { &rest[k - 1] } else { here };
            let mut joined = OrderedMap::new();
            for item in items.keys() {
                let (then, otherwise) = (taken.get(item), rest[k].get(item));
                if then.is_none() && otherwise.is_none() {
                    continue;
                }
                let (then, otherwise) = (then.unwrap_or(&never), otherwise.unwrap_or(&never));
                let guard = cx.manager.ite(&any, then, otherwise)?;
                if !cx.manager.is_false(&guard) {
                    joined.insert(item.clone(), guard);
                }
            }
            rest[k] = joined;
        }
    }

    let mut out = Output::default();
    let mut longest = 0;
    for (length, guard) in count.iter().enumerate() {
        if !cx.manager.is_false(guard) {
            out.length(cx, length, guard)?;
            longest = length;
        }
    }
    for (index, slot) in rest.iter().take(longest).enumerate() {
        for (item, guard) in slot.iter() {
            out.item(cx, index, item, guard)?;
        }
    }
    Ok(out.value())
}
