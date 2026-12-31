//! Sequences read from a structural layout ([`SeqSpace`]).
//!
//! A sequence field of an inferred layout holds a length and one scalar
//! per position, so its value is a [`Sequence`]: the length, and the value
//! at each position, which counts where the length reaches it. `Len`,
//! `Head`, `Tail`, `Append`, `s[i]`, equality and `IF` work on the
//! positions. A sequence of tuple alternatives (a literal, or what another
//! operator built) converts to positions exactly, because the alternatives
//! of a scalar hold on disjoint states. `SubSeq`, `SelectSeq` and `\o` work on
//! the positions too ([`super::sequences`]). The other operators convert a
//! structural sequence back to its alternatives ([`to_atom`]), up to
//! [`ALTERNATIVES`] of them, or more within the check's
//! [`Limits::large_values`](crate::limits::Limits::large_values).
//!
//! Ported from `scripts/symbolic/engine.py` (`as_sequence`, `sequence_atom`,
//! `same_sequence`, `select_sequence` and the structural branch of
//! `sequence`).
//!
//! [`SeqSpace`]: crate::value::SeqSpace

use std::rc::Rc;

use num_bigint::BigInt;

use crate::bdd::Bdd;
use crate::dialect;
use crate::error::Error;
use crate::limits::{ALTERNATIVES, Held};
use crate::model::Cx;
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Enumeration, Function, Members, Sequence, Value};

pub(crate) const SIZE: &str = "sequence operator exceeds 16384 alternatives";
const ELEMENT: &str = "structural sequence element that is not a scalar";

pub(super) fn length_key(length: usize) -> Result<Key, Error> {
    i64::try_from(length)
        .map(Key::Int)
        .map_err(|_| Error::Bug("a sequence length beyond 2^63".to_owned()))
}

fn length_of(key: &Key) -> Result<usize, Error> {
    match key {
        Key::Int(length) => usize::try_from(*length)
            .map_err(|_| Error::Bug("a negative sequence length".to_owned())),
        _ => Err(Error::Bug(
            "a sequence length that is not an integer".to_owned(),
        )),
    }
}

/// Adds `guard` to the condition of `key` in `out`.
fn add(
    cx: &mut Cx<'_>,
    out: &mut OrderedMap<Key, Bdd>,
    key: Key,
    guard: &Bdd,
) -> Result<(), Error> {
    let joined = match out.get(&key) {
        Some(before) => cx.manager.or(before, guard)?,
        None => guard.clone(),
    };
    out.insert(key, joined);
    Ok(())
}

/// The live, non-padding lengths of `sequence`.
pub(super) fn lengths(cx: &Cx<'_>, sequence: &Sequence) -> Result<Vec<(usize, Bdd)>, Error> {
    let mut out = Vec::new();
    for (key, guard) in sequence.len.0.iter() {
        if key.is_padding() || cx.manager.is_false(guard) {
            continue;
        }
        out.push((length_of(key)?, guard.clone()));
    }
    Ok(out)
}

/// The value at position `index` (from 0) of `sequence`.
fn slot(sequence: &Sequence, index: usize) -> Result<&Value, Error> {
    sequence
        .slots
        .get(index)
        .ok_or_else(|| Error::Bug("a sequence shorter than its length".to_owned()))
}

/// A position's value as a scalar; a Boolean is a Boolean-valued scalar.
///
/// # Errors
///
/// The refusal `structural sequence element that is not a scalar`, or a
/// stop.
pub fn scalar(cx: &mut Cx<'_>, value: &Value) -> Result<Rc<Atom>, Error> {
    let value = match value {
        Value::Bool(function) => ops::boolean_atom(cx, function)?,
        other => other.clone(),
    };
    match value {
        Value::Atom(atom) => Ok(atom),
        _ => Err(Error::refusal(ELEMENT)),
    }
}

/// A position's value as [`scalar`] reads it, where a set is one alternative
/// for each set it can be, and so is a function or record that holds one.
pub(crate) fn component(cx: &mut Cx<'_>, value: &Value) -> Result<Rc<Atom>, Error> {
    if matches!(value, Value::Members(_) | Value::Function(_)) && cx.model.doc.symmetry.is_none() {
        let element = ops::element(cx, value.clone())?;
        return scalar(cx, &element);
    }
    scalar(cx, value)
}

/// `value` as a structural sequence: itself, or the positions of a scalar
/// whose live alternatives are all tuples; `None` for any other value.
///
/// # Errors
///
/// A stop.
pub fn as_sequence(cx: &mut Cx<'_>, value: &Value) -> Result<Option<Rc<Sequence>>, Error> {
    as_sequence_where(cx, value, None)
}

/// A sequence assignment only needs tuple alternatives where the action
/// fires. For example, a snapshot read may return a sentinel on the
/// branch where the writer leaves its sequence unchanged. Keep every
/// tuple guard so the encoder still checks totality under the action.
pub(crate) fn as_sequence_where(
    cx: &mut Cx<'_>,
    value: &Value,
    action: Option<&Bdd>,
) -> Result<Option<Rc<Sequence>>, Error> {
    match value {
        Value::Sequence(sequence) => Ok(Some(Rc::clone(sequence))),
        Value::Sparse(map) => {
            let values = map
                .0
                .iter()
                .map(|(k, (_, v))| (k.clone(), v.clone()))
                .collect();
            let guards = map
                .0
                .iter()
                .map(|(k, (g, _))| (k.clone(), g.clone()))
                .collect();
            Ok(from_positions(cx, &values, &guards)?.map(Rc::new))
        }
        Value::Atom(atom) => {
            let mut len = OrderedMap::new();
            let mut slots: Vec<OrderedMap<Key, Bdd>> = Vec::new();
            for (key, guard) in atom.0.iter() {
                if key.is_padding() || cx.manager.is_false(guard) {
                    continue;
                }
                let Key::Tuple(items) = key else {
                    if let Some(action) = action {
                        let emitted = cx.manager.and(action, guard)?;
                        if cx.manager.is_false(&emitted) {
                            continue;
                        }
                        let legal = crate::branches::legal_codes(cx)?;
                        let live = cx.manager.and(&emitted, &legal)?;
                        if cx.manager.is_false(&live) {
                            continue;
                        }
                    }
                    return Ok(None);
                };
                add(cx, &mut len, length_key(items.len())?, guard)?;
                for (index, item) in items.iter().enumerate() {
                    if slots.len() <= index {
                        slots.push(OrderedMap::new());
                    }
                    add(cx, &mut slots[index], item.clone(), guard)?;
                }
            }
            Ok(Some(Rc::new(Sequence {
                len: Atom(len),
                slots: slots.into_iter().map(|slot| Atom(slot).into()).collect(),
            })))
        }
        _ => Ok(None),
    }
}

/// A function whose domain varies with the state can be represented
/// as a sequence exactly when position i+1 always implies position i.
/// The length is i where i holds but i+1 does not. Position 0 stands
/// for the start of the sequence and is always present.
pub(super) fn from_positions(
    cx: &mut Cx<'_>,
    values: &OrderedMap<Key, Value>,
    conditional: &OrderedMap<Key, Bdd>,
) -> Result<Option<Sequence>, Error> {
    let mut len = OrderedMap::new();
    let mut slots = Vec::with_capacity(values.len());
    let truth = cx.manager.constant(true);
    let mut previous = &truth;
    for index in 1..=values.len() {
        let key = length_key(index)?;
        let Some(slot) = values.get(&key) else {
            return Ok(None);
        };
        // An integer map can store a finite set with all its guards.
        // Leave it there instead of forcing a scalar sequence slot.
        if matches!(slot, Value::Members(_)) {
            return Ok(None);
        }
        let present = conditional.get(&key).unwrap_or(&truth);
        let missing = cx.manager.not(previous)?;
        let gap = cx.manager.and(present, &missing)?;
        if !cx.manager.is_false(&gap) {
            return Ok(None);
        }
        let absent = cx.manager.not(present)?;
        let last = cx.manager.and(previous, &absent)?;
        if !cx.manager.is_false(&last) {
            len.insert(length_key(index - 1)?, last);
        }
        slots.push(Value::Atom(component(cx, slot)?));
        previous = present;
    }
    len.insert(length_key(values.len())?, previous.clone());
    Ok(Some(Sequence {
        len: Atom(len),
        slots,
    }))
}

/// A tuple of known length, including a set in one or more positions.
pub(super) fn fixed(cx: &Cx<'_>, slots: Vec<Value>) -> Result<Value, Error> {
    let mut lengths = OrderedMap::new();
    lengths.insert(length_key(slots.len())?, cx.manager.constant(true));
    Ok(Sequence {
        len: Atom(lengths),
        slots,
    }
    .into())
}

/// `DOMAIN sequence`: the indices `1..n` of the longest length `n`, each
/// under the condition that the length is at least the index.
///
/// # Errors
///
/// A stop.
pub fn domain(cx: &mut Cx<'_>, sequence: &Sequence) -> Result<Value, Error> {
    let lengths = lengths(cx, sequence)?;
    let longest = lengths.iter().map(|(length, _)| *length).max().unwrap_or(0);
    let mut items = Vec::with_capacity(longest);
    for index in 1..=longest {
        let mut reaches = cx.manager.constant(false);
        for (length, guard) in &lengths {
            if *length >= index {
                reaches = cx.manager.or(&reaches, guard)?;
            }
        }
        items.push((
            ops::integer(&BigInt::from(index), cx.model.doc.profile)?,
            reaches,
        ));
    }
    Ok(Members::new(items, Enumeration::Unique).into())
}

/// The tuple alternatives of `sequence`, by length and then position.
///
/// # Errors
///
/// The refusals `structural sequence element that is not a scalar` and
/// `sequence operator exceeds 16384 alternatives`, or a stop.
pub fn to_atom(cx: &mut Cx<'_>, sequence: &Sequence) -> Result<Atom, Error> {
    let mut out = OrderedMap::new();
    let mut held = Held::default();
    for (length, guard) in lengths(cx, sequence)? {
        let mut partial: Vec<(Vec<Key>, Bdd)> = vec![(Vec::new(), guard)];
        for index in 0..length {
            let position = component(cx, slot(sequence, index)?)?;
            let mut next = Vec::new();
            let mut held = Held::default();
            for (items, condition) in &partial {
                let size = Key::whole(items);
                for (key, holds) in position.0.iter() {
                    if key.is_padding() {
                        continue;
                    }
                    if partial.len().max(position.0.len()) > ALTERNATIVES {
                        cx.limits.large_value(1, SIZE)?;
                    }
                    let both = cx.manager.and(condition, holds)?;
                    if cx.manager.is_false(&both) {
                        continue;
                    }
                    let size = size.saturating_add(key.components());
                    cx.limits.keep(&mut held, size, SIZE)?;
                    let mut longer = items.clone();
                    longer.push(key.clone());
                    next.push((longer, both));
                }
            }
            partial = next;
        }
        for (items, condition) in partial {
            let key = Key::Tuple(items);
            if !out.contains_key(&key) {
                cx.limits.keep(&mut held, key.components(), SIZE)?;
            }
            add(cx, &mut out, key, &condition)?;
        }
    }
    Ok(Atom(out))
}

/// `value`, a structural sequence as its tuple alternatives.
///
/// # Errors
///
/// Those of [`to_atom`].
pub fn whole(cx: &mut Cx<'_>, value: &Value) -> Result<Value, Error> {
    match value {
        Value::Sequence(sequence) => Ok(to_atom(cx, sequence)?.into()),
        other => Ok(other.clone()),
    }
}

/// `left = right`: equal lengths and equal positions up to the length.
///
/// # Errors
///
/// The refusals of comparing positions, or a stop.
pub fn same(cx: &mut Cx<'_>, left: &Sequence, right: &Sequence) -> Result<Bdd, Error> {
    let mut equal = cx.manager.constant(false);
    for (length, guard) in lengths(cx, left)? {
        let Some(other) = right.len.0.get(&length_key(length)?) else {
            continue;
        };
        let mut both = cx.manager.and(&guard, other)?;
        for index in 0..length {
            if cx.manager.is_false(&both) {
                break;
            }
            let (a, b) = (slot(left, index)?.clone(), slot(right, index)?.clone());
            let term = cx.nested(|cx| dialect::same(cx, &a, &b))?;
            both = cx.manager.and(&both, &term)?;
        }
        equal = cx.manager.or(&equal, &both)?;
    }
    Ok(equal)
}

/// `left = right` for a function on `1..n`: the length is `n` and every
/// position equal.
///
/// # Errors
///
/// The refusals of comparing positions, or a stop.
pub(super) fn same_function(
    cx: &mut Cx<'_>,
    left: &Sequence,
    right: &Function,
) -> Result<Bdd, Error> {
    let length = right.0.len();
    let Some(when) = left.len.0.get(&length_key(length)?) else {
        return Ok(cx.manager.constant(false));
    };
    let mut equal = when.clone();
    for index in 0..length {
        if cx.manager.is_false(&equal) {
            break;
        }
        let a = slot(left, index)?.clone();
        let b = right
            .0
            .get(&length_key(index + 1)?)
            .ok_or_else(|| Error::Bug("a function on 1..n lost an index".to_owned()))?
            .clone();
        let term = cx.nested(|cx| dialect::same(cx, &a, &b))?;
        equal = cx.manager.and(&equal, &term)?;
    }
    Ok(equal)
}

/// `IF cond THEN then ELSE other` on sequences. A position only one of them
/// has counts only where that one is chosen.
///
/// # Errors
///
/// The refusals of choosing positions, or a stop.
pub fn select(
    cx: &mut Cx<'_>,
    cond: &Bdd,
    then: &Sequence,
    other: &Sequence,
) -> Result<Sequence, Error> {
    let len = ops::select(
        cx,
        cond,
        &then.len.clone().into(),
        &other.len.clone().into(),
    )?;
    let Value::Atom(len) = len else {
        return Err(Error::Bug(
            "a chosen length that is not a scalar".to_owned(),
        ));
    };
    let mut slots = Vec::new();
    for index in 0..then.slots.len().max(other.slots.len()) {
        slots.push(match (then.slots.get(index), other.slots.get(index)) {
            (Some(a), Some(b)) => cx.nested(|cx| ops::select(cx, cond, a, b))?,
            (Some(only), None) | (None, Some(only)) => only.clone(),
            (None, None) => return Err(Error::Bug("a position neither sequence has".to_owned())),
        });
    }
    Ok(Sequence {
        len: (*len).clone(),
        slots,
    })
}

/// `Len(s)`.
#[must_use]
pub fn len(sequence: &Sequence) -> Value {
    sequence.len.clone().into()
}

/// The condition that `sequence` is empty.
fn empty(cx: &Cx<'_>, sequence: &Sequence) -> Result<Bdd, Error> {
    Ok(match sequence.len.0.get(&length_key(0)?) {
        Some(guard) => guard.clone(),
        None => cx.manager.constant(false),
    })
}

/// `Head(s)`: refuses by name where an empty sequence is live.
///
/// # Errors
///
/// The refusal `{name} of the empty sequence`, or a stop.
pub fn head(cx: &mut Cx<'_>, sequence: &Sequence, name: &str) -> Result<Value, Error> {
    let none = empty(cx, sequence)?;
    ops::partial(cx, &none, &format!("{name} of the empty sequence"))?;
    Ok(match sequence.slots.first() {
        Some(first) => first.clone(),
        None => Atom::default().into(),
    })
}

/// `Tail(s)`: refuses by name where an empty sequence is live.
///
/// # Errors
///
/// The refusal `{name} of the empty sequence`, or a stop.
pub fn tail(cx: &mut Cx<'_>, sequence: &Sequence, name: &str) -> Result<Value, Error> {
    let none = empty(cx, sequence)?;
    ops::partial(cx, &none, &format!("{name} of the empty sequence"))?;
    let mut len = OrderedMap::new();
    for (length, guard) in lengths(cx, sequence)? {
        if length > 0 {
            add(cx, &mut len, length_key(length - 1)?, &guard)?;
        }
    }
    Ok(Sequence {
        len: Atom(len),
        slots: sequence.slots.iter().skip(1).cloned().collect(),
    }
    .into())
}

/// `Append(s, e)`: one position longer, `e` at the new last position.
///
/// # Errors
///
/// The refusal `structural sequence element that is not a scalar`, or a
/// stop.
pub fn append(cx: &mut Cx<'_>, sequence: &Sequence, element: &Value) -> Result<Value, Error> {
    // A transient set-valued position can be projected directly.
    let element = match element {
        Value::Members(_) if cx.model.doc.symmetry.is_none() => element.clone(),
        _ => Value::Atom(component(cx, element)?),
    };
    let mut len = OrderedMap::new();
    let mut at = OrderedMap::new();
    for (length, guard) in lengths(cx, sequence)? {
        add(cx, &mut len, length_key(length + 1)?, &guard)?;
        at.insert(length, guard);
    }
    let longest = at.keys().copied().max().map_or(0, |length| length + 1);
    let mut slots = Vec::new();
    for index in 0..sequence.slots.len().max(longest) {
        let old = sequence.slots.get(index);
        slots.push(match (at.get(&index), old) {
            (None, Some(old)) => old.clone(),
            (Some(cond), Some(old)) => cx.nested(|cx| ops::select(cx, cond, &element, old))?,
            (_, None) => element.clone(),
        });
    }
    Ok(Sequence {
        len: Atom(len),
        slots,
    }
    .into())
}

/// The position (from 0) that the ground index `key` names, with the
/// condition that the length reaches it. `None` when no length does.
///
/// # Errors
///
/// A stop.
pub fn reaching(
    cx: &mut Cx<'_>,
    sequence: &Sequence,
    key: &Key,
) -> Result<Option<(usize, Bdd)>, Error> {
    let Key::Int(position) = key else {
        return Ok(None);
    };
    let Some(position) = usize::try_from(*position).ok().filter(|&p| p >= 1) else {
        return Ok(None);
    };
    let mut inside = cx.manager.constant(false);
    let mut outside = cx.manager.constant(false);
    for (length, guard) in lengths(cx, sequence)? {
        if position <= length {
            inside = cx.manager.or(&inside, &guard)?;
        } else {
            outside = cx.manager.or(&outside, &guard)?;
        }
    }
    if cx.manager.is_false(&inside) {
        return Ok(None);
    }
    // True where every length reaches it, so the position needs no choice.
    if cx.manager.is_false(&outside) {
        inside = cx.manager.constant(true);
    }
    Ok(Some((position - 1, inside)))
}

/// The position (from 0) that the ground index `key` names, after refusing
/// by name where it is past a live length. A position no sequence has is
/// past every length.
///
/// # Errors
///
/// The refusal `index outside finite function domain`, or a stop.
pub fn position(cx: &mut Cx<'_>, sequence: &Sequence, key: &Key) -> Result<usize, Error> {
    let position = match key {
        Key::Int(position) => usize::try_from(*position).ok().filter(|&p| p >= 1),
        _ => None,
    };
    let mut outside = cx.manager.constant(false);
    for (length, guard) in lengths(cx, sequence)? {
        if position.is_none_or(|p| p > length) {
            outside = cx.manager.or(&outside, &guard)?;
        }
    }
    ops::partial(cx, &outside, "index outside finite function domain")?;
    Ok(position.map_or(usize::MAX, |p| p - 1))
}

/// `s[i]` for a ground `i`: refuses by name where `i` is past a live length.
///
/// # Errors
///
/// The refusal `index outside finite function domain`, or a stop.
pub fn apply(cx: &mut Cx<'_>, sequence: &Sequence, key: &Key) -> Result<Value, Error> {
    let position = position(cx, sequence, key)?;
    Ok(match sequence.slots.get(position) {
        Some(value) => value.clone(),
        None => Atom::default().into(),
    })
}

/// The states each structural sequence field of which holds its one
/// encoding: every position past the length holds the first alternative.
/// True without such fields.
///
/// # Errors
///
/// A stop.
pub fn canonical(cx: &mut Cx<'_>) -> Result<Bdd, Error> {
    let state: Vec<Value> = cx.model.state.values().cloned().collect();
    let mut domain = cx.manager.constant(true);
    for value in &state {
        domain = pinned(cx, value, domain)?;
    }
    Ok(domain)
}

/// [`canonical`] for the fields of one layout value, conjoined to `domain`.
pub(crate) fn pinned(cx: &mut Cx<'_>, value: &Value, mut domain: Bdd) -> Result<Bdd, Error> {
    match value {
        Value::Function(function) => {
            for member in function.0.values() {
                domain = pinned(cx, member, domain)?;
            }
            Ok(domain)
        }
        Value::Sequence(sequence) => {
            for (index, slot) in sequence.slots.iter().enumerate() {
                let Value::Atom(slot) = slot else {
                    return Err(Error::Bug(
                        "a sequence position that is not a scalar".to_owned(),
                    ));
                };
                let Some((_, first)) = slot.0.iter().next() else {
                    return Err(Error::Bug("a sequence position without choices".to_owned()));
                };
                let mut short = Vec::new();
                for (key, guard) in sequence.len.0.iter() {
                    if let Key::Int(length) = key
                        && usize::try_from(*length).is_ok_and(|length| length <= index)
                    {
                        short.push(guard.clone());
                    }
                }
                let short = cx.manager.any(&short)?;
                let long = cx.manager.not(&short)?;
                let term = cx.manager.or(&long, first)?;
                domain = cx.manager.and(&domain, &term)?;
            }
            Ok(domain)
        }
        _ => Ok(domain),
    }
}
