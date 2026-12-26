//! Structural slicing and filtering. Every output position is guarded by the
//! input states that supply it. No cross product of position values is needed.

use crate::bdd::Bdd;
use crate::error::Error;
use crate::eval::structural::{length_key, lengths, scalar};
use crate::model::Cx;
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Sequence, Value};

use super::{join, scalars, slice};

#[derive(Default)]
struct Output {
    len: OrderedMap<Key, Bdd>,
    slots: Vec<OrderedMap<Key, Bdd>>,
}

impl Output {
    fn slot(&mut self, index: usize) -> &mut OrderedMap<Key, Bdd> {
        while self.slots.len() <= index {
            self.slots.push(OrderedMap::new());
        }
        &mut self.slots[index]
    }

    fn value(self) -> Value {
        Sequence {
            len: Atom(self.len),
            slots: self
                .slots
                .into_iter()
                .map(|slot| Atom(slot).into())
                .collect(),
        }
        .into()
    }
}

pub(super) fn subseq(
    cx: &mut Cx<'_>,
    name: &str,
    sequence: &Sequence,
    lower: &Value,
    upper: &Value,
) -> Result<Value, Error> {
    let (from, to) = (scalars(cx, lower, name)?, scalars(cx, upper, name)?);
    let mut out = Output::default();
    for (length, guard) in lengths(cx, sequence)? {
        for (first, start) in &from {
            let at = cx.manager.and(&guard, start)?;
            if cx.manager.is_false(&at) {
                continue;
            }
            for (last, end) in &to {
                let live = cx.manager.and(&at, end)?;
                if cx.manager.is_false(&live) {
                    continue;
                }
                let Some(range) = slice(cx, name, length, first, last, &live)? else {
                    continue;
                };
                join(cx, &mut out.len, length_key(range.len())?, &live)?;
                let slots = sequence
                    .slots
                    .get(range)
                    .ok_or_else(|| Error::Bug("a sequence shorter than its length".to_owned()))?;
                for (index, slot) in slots.iter().enumerate() {
                    let output = out.slot(index);
                    for (item, when) in scalar(cx, slot)?.0.iter() {
                        if !item.is_padding() {
                            let both = cx.manager.and(&live, when)?;
                            if !cx.manager.is_false(&both) {
                                join(cx, output, item.clone(), &both)?;
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(out.value())
}

// After each input position, count[k] denotes exactly the states in
// which k elements have survived so far. The next retained item is
// written into output slot k, even when it repeats an earlier item.
pub(super) fn filter(
    cx: &mut Cx<'_>,
    sequence: &Sequence,
    keep: impl Fn(&mut Cx<'_>, &Key) -> Result<bool, Error>,
) -> Result<Value, Error> {
    let lengths = lengths(cx, sequence)?;
    let mut count = vec![cx.manager.any(lengths.iter().map(|(_, guard)| guard))?];
    let mut out = Output::default();
    for (index, slot) in sequence.slots.iter().enumerate() {
        let live = cx.manager.any(
            lengths
                .iter()
                .filter(|(n, _)| *n > index)
                .map(|(_, guard)| guard),
        )?;
        if cx.manager.is_false(&live) {
            break;
        }
        let mut skip = cx.manager.not(&live)?;
        let mut next = vec![cx.manager.constant(false); count.len() + 1];
        for (item, guard) in scalar(cx, slot)?.0.iter() {
            if item.is_padding() {
                continue;
            }
            let active = cx.manager.and(&live, guard)?;
            if cx.manager.is_false(&active) {
                continue;
            }
            if !ops::narrowed(cx, &active, |cx| keep(cx, item))? {
                skip = cx.manager.or(&skip, &active)?;
                continue;
            }
            for (k, before) in count.iter().enumerate() {
                let take = cx.manager.and(before, &active)?;
                next[k + 1] = cx.manager.or(&next[k + 1], &take)?;
                if !cx.manager.is_false(&take) {
                    join(cx, out.slot(k), item.clone(), &take)?;
                }
            }
        }
        for (k, before) in count.iter().enumerate() {
            let stay = cx.manager.and(before, &skip)?;
            next[k] = cx.manager.or(&next[k], &stay)?;
        }
        while next.last().is_some_and(|guard| cx.manager.is_false(guard)) {
            next.pop();
        }
        count = next;
    }
    for (length, guard) in count.into_iter().enumerate() {
        if !cx.manager.is_false(&guard) {
            join(cx, &mut out.len, length_key(length)?, &guard)?;
        }
    }
    Ok(out.value())
}
