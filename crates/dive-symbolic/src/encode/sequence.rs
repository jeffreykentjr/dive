//! The bits of a structural sequence field.

use super::{require_total, write_scalar};
use crate::allocate::sequence_path;
use crate::bdd::Bdd;
use crate::dialect;
use crate::error::Error;
use crate::eval::structural;
use crate::model::{Bits, Cx, Path};
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Sequence};

/// The bits of the structural sequence field at `path`: its length, and
/// each position up to the length. A position past the length holds the
/// first alternative, so a sequence has one encoding. A longer sequence or
/// an element outside the layout escapes it, as its tuple alternatives or
/// as the one-element sequence of the element.
pub(super) fn sequence_field(
    cx: &mut Cx<'_>,
    layout: &Sequence,
    sequence: &Sequence,
    path: &Path,
    guard: Option<&Bdd>,
    out: &mut Bits,
) -> Result<(), Error> {
    let capacity = layout.slots.len();
    let mut within = OrderedMap::new();
    let mut beyond = OrderedMap::new();
    for (key, condition) in sequence.len.0.iter() {
        let fits = match key {
            Key::Int(length) => usize::try_from(*length).is_ok_and(|length| length <= capacity),
            // A spare length code of the layout, copied from a state.
            Key::Padding(_) => true,
            _ => {
                return Err(Error::Bug(
                    "a sequence length that is not an integer".to_owned(),
                ));
            }
        };
        if fits {
            within.insert(key.clone(), condition.clone());
        } else {
            beyond.insert(key.clone(), condition.clone());
        }
    }
    let outside = longer_escapes(cx, &beyond, sequence)?;
    dialect::layout_escape(
        cx,
        path,
        &outside,
        guard,
        "scalar assignment outside finite layout",
    )?;
    let covered = cx.manager.any(sequence.len.0.values())?;
    require_total(cx, &covered, path, guard)?;
    let length = Atom(within.clone());
    write_scalar(cx, &length, &sequence_path(path, 0)?, guard, out)?;
    for position in 0..capacity {
        // The lengths that reach this position and those that do not.
        let mut reach = Vec::new();
        let mut short = Vec::new();
        for (key, condition) in within.iter() {
            let Key::Int(length) = key else {
                continue;
            };
            if usize::try_from(*length).is_ok_and(|length| length > position) {
                reach.push(condition.clone());
            } else {
                short.push(condition.clone());
            }
        }
        let reach = cx.manager.any(&reach)?;
        let short = cx.manager.any(&short)?;
        let field = sequence_path(path, position + 1)?;
        let alphabet = cx
            .model
            .layout
            .get(&field)
            .and_then(|leaf| leaf.choices.clone())
            .ok_or_else(|| Error::Bug("a sequence position outside the layout".to_owned()))?;
        let mut value = Atom::default();
        let mut escaped = OrderedMap::new();
        let mut covered = cx.manager.not(&reach)?;
        if let Some(slot) = sequence.slots.get(position) {
            let slot = structural::component(cx, slot)?;
            let any = cx.manager.any(slot.0.values())?;
            covered = cx.manager.or(&covered, &any)?;
            for (key, condition) in slot.0.iter() {
                let holds = cx.manager.and(condition, &reach)?;
                if alphabet.contains(key) {
                    value.0.insert(key.clone(), holds);
                } else if !cx.manager.is_false(&holds) {
                    escaped.insert(Key::Tuple(vec![key.clone()]), holds);
                }
            }
        }
        dialect::layout_escape(
            cx,
            path,
            &escaped,
            guard,
            "scalar assignment outside finite layout",
        )?;
        let first = alphabet
            .first()
            .ok_or_else(|| Error::Bug("a sequence position without choices".to_owned()))?;
        let pinned = match value.0.get(first) {
            Some(before) => cx.manager.or(before, &short)?,
            None => short,
        };
        value.0.insert(first.clone(), pinned);
        require_total(cx, &covered, &field, guard)?;
        write_scalar(cx, &value, &field, guard, out)?;
    }
    Ok(())
}

/// The escapes of the lengths in `beyond`, past the layout: for each length
/// `l` and each element `e` at a position, the sequence of `l` copies of
/// `e`, where the length is `l` and the position holds `e`. Growing by
/// them gives the layout the length and every element, as the sequences
/// themselves would, without enumerating them.
pub(super) fn longer_escapes(
    cx: &mut Cx<'_>,
    beyond: &OrderedMap<Key, Bdd>,
    sequence: &Sequence,
) -> Result<OrderedMap<Key, Bdd>, Error> {
    let mut outside: OrderedMap<Key, Bdd> = OrderedMap::new();
    for (key, condition) in beyond.iter() {
        let Key::Int(length) = key else {
            return Err(Error::Bug(
                "a sequence length that is not an integer".to_owned(),
            ));
        };
        if cx.manager.is_false(condition) {
            continue;
        }
        let length = usize::try_from(*length)
            .map_err(|_| Error::Bug("a negative sequence length".to_owned()))?;
        for position in 0..length {
            let slot = sequence
                .slots
                .get(position)
                .ok_or_else(|| Error::Bug("a sequence shorter than its length".to_owned()))?;
            let slot = structural::component(cx, slot)?;
            for (element, holds) in slot.0.iter() {
                if element.is_padding() {
                    continue;
                }
                let both = cx.manager.and(condition, holds)?;
                if cx.manager.is_false(&both) {
                    continue;
                }
                let escape = Key::Tuple(vec![element.clone(); length]);
                let joined = match outside.get(&escape) {
                    Some(before) => cx.manager.or(before, &both)?,
                    None => both,
                };
                outside.insert(escape, joined);
            }
        }
    }
    Ok(outside)
}
