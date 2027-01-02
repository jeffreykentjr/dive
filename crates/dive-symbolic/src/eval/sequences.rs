//! The `Sequences` operators on finite sequences.
//!
//! A sequence is a tuple: the scalar [`Key::Tuple`] of its elements' keys.
//! Each operator works on every live alternative of its operands, under
//! the conjunction of their conditions, as the arithmetic operators do.
//! A partial operator refuses by name when an alternative it cannot apply
//! to is live, whatever guards the expression: `Head` and `Tail` of the
//! empty sequence, and `SubSeq` outside the sequence. `SequencesExt`'s
//! `IsPrefix` gives what its definition gives. `Seq(S)` is an
//! unbounded set: membership in it is decided element by element
//! ([`membership`]), and any other use of it is refused.
//!
//! Ported in step with `scripts/symbolic/engine.py` (`sequence` and the
//! `SelectSeq` arm of `eval`).

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::rc::Rc;

use dive_ir::{Arg, OpRef, StdOp};
use num_bigint::BigInt;

use crate::bdd::Bdd;
use crate::error::{Error, require};
use crate::eval;
use crate::eval::choose;
use crate::input::Profile;
use crate::limits::Held;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Value};

use super::structural;

mod positions;

/// The most positions a sequence search may visit.
pub const SEQUENCE_LIMIT: usize = 16_384;

/// Whether `op` is one of the operators here.
#[must_use]
pub fn handles(op: StdOp) -> bool {
    matches!(
        op,
        StdOp::SequencesLen
            | StdOp::SequencesHead
            | StdOp::SequencesTail
            | StdOp::SequencesAppend
            | StdOp::SequencesConcat
            | StdOp::SequencesSubSeq
            | StdOp::SequencesExtSetToSeq
    )
}

/// The refusal of a value TLC cannot test for membership in `Seq(S)`.
const NOT_A_SEQUENCE: &str = "Seq membership of a value that is not a sequence";

/// Whether `value` is in `Seq(S)`, `element` deciding membership of one
/// element in `S`. As TLC does, the elements are read in order and only
/// while the earlier ones are in `S`. A model value is no sequence; a typed
/// model value and any other value that is not a sequence fail as TLC fails.
///
/// # Errors
///
/// A refusal where TLC reaches such a value, those of `element`,
/// and a stop.
pub fn membership<'a>(
    cx: &mut Cx<'a>,
    value: &Value,
    arity: Option<usize>,
    element: &mut dyn FnMut(&mut Cx<'a>, usize, &Value) -> Result<Bdd, Error>,
) -> Result<Bdd, Error> {
    let value = super::records::tuple_of(cx, value.clone())?;
    let mut inside = cx.manager.constant(false);
    match &value {
        Value::Atom(atom) => {
            for (key, guard) in atom.0.iter() {
                if key.is_padding() || cx.manager.is_false(guard) {
                    continue;
                }
                match key {
                    Key::Tuple(items) if arity.is_some_and(|arity| arity != items.len()) => {}
                    Key::Tuple(items) => {
                        let mut holds = guard.clone();
                        for (index, item) in items.iter().enumerate() {
                            if cx.manager.is_false(&holds) {
                                break;
                            }
                            let item = ops::bound_value(cx, item)?;
                            let term = ops::narrowed(cx, &holds, |cx| element(cx, index, &item))?;
                            holds = cx.manager.and(&holds, &term)?;
                        }
                        inside = cx.manager.or(&inside, &holds)?;
                    }
                    Key::Model(name) if ops::model_type(name).is_none() => {}
                    _ => ops::partial(cx, guard, NOT_A_SEQUENCE)?,
                }
            }
        }
        Value::Sequence(sequence) => {
            for (length, guard) in sequence.len.0.iter() {
                let Key::Int(length) = length else {
                    continue;
                };
                let length = usize::try_from(*length)
                    .map_err(|_| Error::Bug("a negative sequence length".to_owned()))?;
                if arity.is_some_and(|arity| arity != length) {
                    continue;
                }
                let mut holds = guard.clone();
                for (index, slot) in sequence.slots.iter().take(length).enumerate() {
                    if cx.manager.is_false(&holds) {
                        break;
                    }
                    let term = ops::narrowed(cx, &holds, |cx| element(cx, index, slot))?;
                    holds = cx.manager.and(&holds, &term)?;
                }
                inside = cx.manager.or(&inside, &holds)?;
            }
        }
        Value::Sparse(map) => {
            // Where its keys are `1..n` it is a sequence of that length.
            let mut outside = cx.manager.constant(true);
            for length in 0..=map.0.len() {
                let Some(mut holds) = super::sparse::on_positions(cx, map, length)? else {
                    break;
                };
                let absent = cx.manager.not(&holds)?;
                outside = cx.manager.and(&outside, &absent)?;
                if arity.is_some_and(|arity| arity != length) {
                    continue;
                }
                for index in 0..length {
                    if cx.manager.is_false(&holds) {
                        break;
                    }
                    let Some((_, item)) = map.0.get(&super::sparse::position(index + 1)?) else {
                        return Err(Error::Bug("a position without its entry".to_owned()));
                    };
                    let term = ops::narrowed(cx, &holds, |cx| element(cx, index, item))?;
                    holds = cx.manager.and(&holds, &term)?;
                }
                inside = cx.manager.or(&inside, &holds)?;
            }
            ops::partial(cx, &outside, NOT_A_SEQUENCE)?;
        }
        _ => {
            let anywhere = cx.manager.constant(true);
            ops::partial(cx, &anywhere, NOT_A_SEQUENCE)?;
        }
    }
    Ok(inside)
}

/// The empty tuple is a string without having to represent characters.
/// Other tuples need a character value model and remain unsupported.
pub(super) fn string_member(cx: &mut Cx<'_>, value: &Value) -> Result<Bdd, Error> {
    let value = super::records::tuple_of(cx, value.clone())?;
    let mut inside = cx.manager.constant(false);
    for (key, guard) in scalars(cx, &value, "STRING membership")? {
        match key {
            Key::Str(_) => {}
            Key::Tuple(items) if items.is_empty() => {
                if cx.model.doc.profile == Profile::Tlc {
                    ops::partial(cx, &guard, "tuple in STRING")?;
                    continue;
                }
            }
            _ => return Err(Error::refusal("STRING membership of a non-string value")),
        }
        inside = cx.manager.or(&inside, &guard)?;
    }
    Ok(inside)
}

/// Append reads the empty string as the empty sequence in the default profile.
fn append(cx: &mut Cx<'_>, s: &Value, e: &Value, name: &str) -> Result<Value, Error> {
    if matches!(e, Value::Members(_))
        && cx.model.doc.symmetry.is_none()
        && let Some(sequence) = structural::as_sequence(cx, s)?
    {
        return structural::append(cx, &sequence, e);
    }
    let mut out = OrderedMap::new();
    let mut held = Held::default();
    let elements = scalars(cx, e, name)?;
    let Value::Atom(atom) = s else {
        return Err(Error::refusal(format!("sequence operand for {name}")));
    };
    let wholes = live(cx, atom);
    cx.limits
        .combinations(wholes.len(), elements.len(), structural::SIZE)?;
    for (key, guard) in wholes {
        let items = match key {
            Key::Tuple(items) => items.as_slice(),
            Key::Str(text) if text.is_empty() => {
                if cx.model.doc.profile == Profile::Tlc {
                    ops::partial(cx, guard, "Append of a string")?;
                    continue;
                }
                &[]
            }
            _ => return Err(Error::refusal(format!("sequence operand for {name}"))),
        };
        for (element, condition) in &elements {
            let both = cx.manager.and(guard, condition)?;
            if cx.manager.is_false(&both) {
                continue;
            }
            let mut longer = items.to_vec();
            longer.push(element.clone());
            join(cx, &mut out, &mut held, Key::Tuple(longer), &both)?;
        }
    }
    Ok(Atom(out).into())
}

/// An empty operand is an identity only when the other is a sequence.
fn concat(cx: &mut Cx<'_>, left: &Value, right: &Value, name: &str) -> Result<Value, Error> {
    let (Value::Atom(left), Value::Atom(right)) = (left, right) else {
        return Err(Error::refusal(format!("sequence operand for {name}")));
    };
    let mut out = OrderedMap::new();
    let mut held = Held::default();
    let (left, right) = (live(cx, left), live(cx, right));
    cx.limits
        .combinations(left.len(), right.len(), structural::SIZE)?;
    for &(a, guard) in &left {
        for &(b, condition) in &right {
            let both = cx.manager.and(guard, condition)?;
            if cx.manager.is_false(&both) {
                continue;
            }
            let key = match (a, b) {
                (Key::Str(x), Key::Str(_)) if x.is_empty() => b.clone(),
                (Key::Str(_), Key::Str(y)) if y.is_empty() => a.clone(),
                (Key::Tuple(x), Key::Tuple(y)) => Key::Tuple(x.iter().chain(y).cloned().collect()),
                (Key::Tuple(items), Key::Str(text)) | (Key::Str(text), Key::Tuple(items))
                    if items.is_empty() || text.is_empty() =>
                {
                    if cx.model.doc.profile == Profile::Tlc {
                        ops::partial(cx, &both, "mixed string and tuple concatenation")?;
                        continue;
                    }
                    if items.is_empty() {
                        Key::Str(text.clone())
                    } else {
                        Key::Tuple(items.clone())
                    }
                }
                _ => return Err(Error::refusal(format!("sequence operand for {name}"))),
            };
            join(cx, &mut out, &mut held, key, &both)?;
        }
    }
    Ok(Atom(out).into())
}

/// The live, non-padding alternatives of `atom`.
fn live<'a>(cx: &Cx<'_>, atom: &'a Atom) -> Vec<(&'a Key, &'a Bdd)> {
    atom.0
        .iter()
        .filter(|(key, guard)| !key.is_padding() && !cx.manager.is_false(guard))
        .collect()
}

/// The live, non-padding alternatives of a sequence operand.
pub(super) fn sequences<'a>(
    cx: &Cx<'_>,
    value: &'a Value,
    name: &str,
) -> Result<Vec<(&'a [Key], &'a Bdd)>, Error> {
    let Value::Atom(atom) = value else {
        return Err(Error::refusal(format!("sequence operand for {name}")));
    };
    let mut out = Vec::new();
    for (key, guard) in atom.0.iter() {
        if key.is_padding() || cx.manager.is_false(guard) {
            continue;
        }
        let Key::Tuple(items) = key else {
            return Err(Error::refusal(format!("sequence operand for {name}")));
        };
        out.push((items.as_slice(), guard));
    }
    Ok(out)
}

/// The live, non-padding alternatives of a scalar operand; a Boolean is a
/// Boolean-valued scalar.
fn scalars(cx: &mut Cx<'_>, value: &Value, name: &str) -> Result<Vec<(Key, Bdd)>, Error> {
    let value = match value {
        Value::Bool(function) => ops::boolean_atom(cx, function)?,
        other => other.clone(),
    };
    let Value::Atom(atom) = value else {
        return Err(Error::refusal(format!("scalar operand for {name}")));
    };
    Ok(atom
        .0
        .iter()
        .filter(|(key, guard)| !key.is_padding() && !cx.manager.is_false(guard))
        .map(|(key, guard)| (key.clone(), guard.clone()))
        .collect())
}

/// Adds `guard` to the condition of `key` in `out`.
fn join(
    cx: &mut Cx<'_>,
    out: &mut OrderedMap<Key, Bdd>,
    held: &mut Held,
    key: Key,
    guard: &Bdd,
) -> Result<(), Error> {
    let joined = if let Some(before) = out.get(&key) {
        cx.manager.or(before, guard)?
    } else {
        cx.limits.keep(held, key.components(), structural::SIZE)?;
        guard.clone()
    };
    out.insert(key, joined);
    Ok(())
}

/// `SetToSeq(S)`: the members of `S` in Core's value order, the order
/// `CHOOSE` takes them in ([`choose`](super::choose)). Each candidate member
/// splits every alternative by whether it is in `S`.
///
/// # Errors
///
/// A refusal of a set without finite scalar members, of members whose order
/// compares two kinds of value, of an order that depends on names under the
/// TLC profile (it is TLC's intern order there) and of more
/// alternatives than the check has memory for; a stop.
fn set_to_seq(cx: &mut Cx<'_>, set: &Value) -> Result<Value, Error> {
    let Value::Members(members) = set else {
        return Err(Error::refusal(
            "SetToSeq of a set without finite scalar members",
        ));
    };
    let mut candidates: Vec<(&Key, &Bdd)> = members
        .items
        .iter()
        .filter(|(key, present)| !key.is_padding() && !cx.manager.is_false(present))
        .collect();
    if candidates.iter().any(|(key, _)| ops::typed_model(key)) {
        ops::comparable([candidates.iter().map(|(key, _)| *key)])?;
    }
    let mut met = choose::Met::default();
    candidates.sort_by(|(left, _), (right, _)| choose::compare(left, right, &mut met));
    require(
        !met.kinds,
        "SetToSeq of members of more than one scalar kind",
    )?;
    require(
        cx.model.doc.profile != Profile::Tlc || !met.names,
        "SetToSeq over names in TLC's intern order",
    )?;
    let mut partial: Vec<(Vec<Key>, Bdd)> = vec![(Vec::new(), cx.manager.constant(true))];
    for (key, present) in candidates {
        let absent = cx.manager.not(present)?;
        let mut next = Vec::with_capacity(partial.len());
        let mut held = Held::default();
        for (items, guard) in partial {
            let size = Key::whole(&items);
            let without = cx.manager.and(&guard, &absent)?;
            let with = cx.manager.and(&guard, present)?;
            if !cx.manager.is_false(&without) {
                cx.limits.keep(&mut held, size, structural::SIZE)?;
                next.push((items.clone(), without));
            }
            if !cx.manager.is_false(&with) {
                let size = size.saturating_add(key.components());
                cx.limits.keep(&mut held, size, structural::SIZE)?;
                let mut items = items;
                items.push(key.clone());
                next.push((items, with));
            }
        }
        partial = next;
    }
    let out: OrderedMap<Key, Bdd> = partial
        .into_iter()
        .map(|(items, guard)| (Key::Tuple(items), guard))
        .collect();
    Ok(Atom(out).into())
}

/// Turn positional functions into tuples and appended messages into
/// their record keys before choosing a sequence representation.
fn sequence_args(cx: &mut Cx<'_>, op: StdOp, args: &[Value]) -> Result<Vec<Value>, Error> {
    // A function on `1..n` is the tuple of its values.
    let mut read = Vec::with_capacity(args.len());
    for (index, arg) in args.iter().enumerate() {
        let value = super::records::tuple_of(cx, arg.clone())?;
        read.push(if op == StdOp::SequencesAppend && index == 1 {
            super::records::message_item(cx, value)?
        } else {
            value
        });
    }
    Ok(read)
}

/// The alternatives from which the slices of a sequence are kept.
const KEPT_SLICES_FROM: usize = 64;

/// The slices last read of sequences with many alternatives. `SubSeq` tries
/// every alternative with every length, and a quantifier reads the same
/// slices again in each step of `Next`, as those of
/// `Drop(s, i) == SubSeq(s, 1, i - 1) \o SubSeq(s, i + 1, Len(s))`.
#[derive(Clone, Debug, Default)]
pub struct Slices(VecDeque<(Vec<Value>, Slice)>);

/// A slice as it was read.
#[derive(Clone, Debug)]
struct Slice {
    value: Value,
    /// The states where an index is outside the sequence. Whether one of them
    /// is reached depends on the context, so each reading tests them.
    outside: Rc<[Bdd]>,
    /// The alternatives of the sequence and of the bounds, which count toward
    /// the limits at each reading.
    combinations: (usize, usize),
}

const OUTSIDE: &str = "SubSeq index outside the sequence";

impl Slices {
    /// The most slices kept.
    const MOST: usize = 32;

    /// The slice of the operands `args`, if it is kept.
    fn find(&self, args: &[Value]) -> Option<Slice> {
        // The bounds are small and differ more often than the sequence.
        self.0
            .iter()
            .find(|(kept, _)| kept.iter().rev().eq(args.iter().rev()))
            .map(|(_, slice)| slice.clone())
    }

    fn keep(&mut self, args: &[Value], slice: Slice) {
        if self.0.len() == Self::MOST {
            self.0.pop_front();
        }
        self.0.push_back((args.to_vec(), slice));
    }
}

/// The positions, from 0, of the slice from `first` to `last` of a sequence of
/// `length` elements: none where `first > last`, whatever they are. `None` if
/// the slice is not inside the sequence.
fn range(
    name: &str,
    length: usize,
    first: &Key,
    last: &Key,
) -> Result<Option<std::ops::Range<usize>>, Error> {
    let (Key::Int(first), Key::Int(last)) = (first, last) else {
        return Err(Error::refusal(format!("integer operands for {name}")));
    };
    if first > last {
        return Ok(Some(0..0));
    }
    let start = usize::try_from(*first).ok().and_then(|i| i.checked_sub(1));
    let end = usize::try_from(*last).ok().filter(|&end| end <= length);
    Ok(start.zip(end).map(|(start, end)| start..end))
}

/// `SubSeq(s, lower, upper)`, or the slice kept from an earlier reading.
fn sub_seq(cx: &mut Cx<'_>, name: &str, args: &[Value]) -> Result<Value, Error> {
    if let Some(kept) = cx.model.slices.find(args) {
        let (left, right) = kept.combinations;
        cx.limits.combinations(left, right, structural::SIZE)?;
        for sources in &*kept.outside {
            ops::partial(cx, sources, OUTSIDE)?;
        }
        return Ok(kept.value);
    }
    let read = sequence_args(cx, StdOp::SequencesSubSeq, args)?;
    if let [Value::Sequence(sequence), lower, upper] = read.as_slice() {
        return positions::sub_seq(cx, name, sequence, lower, upper);
    }
    let read = read
        .iter()
        .map(|arg| structural::whole(cx, arg))
        .collect::<Result<Vec<_>, _>>()?;
    let [s, lower, upper] = read.as_slice() else {
        return Err(Error::Bug("SubSeq lost an operand".to_owned()));
    };
    let (from, to) = (scalars(cx, lower, name)?, scalars(cx, upper, name)?);
    let wholes = sequences(cx, s, name)?;
    let combinations = (wholes.len(), from.len().saturating_mul(to.len()));
    cx.limits
        .combinations(combinations.0, combinations.1, structural::SIZE)?;
    let mut out: OrderedMap<Key, Bdd> = OrderedMap::new();
    let mut held = Held::default();
    let mut outside = Vec::new();
    for (items, guard) in wholes {
        for (first, from_guard) in &from {
            for (last, to_guard) in &to {
                let both = cx.manager.and(guard, from_guard)?;
                let both = cx.manager.and(&both, to_guard)?;
                if cx.manager.is_false(&both) {
                    continue;
                }
                let Some(range) = range(name, items.len(), first, last)? else {
                    ops::partial(cx, &both, OUTSIDE)?;
                    outside.push(both);
                    continue;
                };
                let slice = Key::Tuple(items[range].to_vec());
                join(cx, &mut out, &mut held, slice, &both)?;
            }
        }
    }
    let slice = Value::from(Atom(out));
    if combinations.0 >= KEPT_SLICES_FROM {
        cx.model.slices.keep(
            args,
            Slice {
                value: slice.clone(),
                outside: outside.into(),
                combinations,
            },
        );
    }
    Ok(slice)
}

/// `Len`, `Head`, `Tail`, `Append`, `\o` and `SubSeq` on evaluated
/// operands, a function on `1..n` read as its tuples
/// ([`records::tuple_of`](super::records::tuple_of)).
///
/// # Errors
///
/// A refusal of an operand of the wrong kind, of `Head` or `Tail` of a live
/// empty sequence, of `SubSeq` outside a live sequence, and of more
/// alternatives than the check has memory for; a stop.
pub fn apply(cx: &mut Cx<'_>, op: StdOp, name: &str, args: &[Value]) -> Result<Value, Error> {
    if let (StdOp::SequencesSubSeq, [_, _, _]) = (op, args) {
        return sub_seq(cx, name, args);
    }
    let read = sequence_args(cx, op, args)?;
    let args = read.as_slice();
    if args.iter().any(|arg| matches!(arg, Value::Sequence(_))) {
        return on_positions(cx, op, name, args);
    }
    let mut out: OrderedMap<Key, Bdd> = OrderedMap::new();
    let mut held = Held::default();
    match (op, args) {
        (StdOp::SequencesExtSetToSeq, [set]) => return set_to_seq(cx, set),
        (StdOp::SequencesLen, [s]) => {
            for (items, guard) in sequences(cx, s, name)? {
                let length = ops::integer(&BigInt::from(items.len()), cx.model.doc.profile)?;
                join(cx, &mut out, &mut held, length, guard)?;
            }
        }
        (StdOp::SequencesHead | StdOp::SequencesTail, [s]) => {
            for (items, guard) in sequences(cx, s, name)? {
                let Some((first, rest)) = items.split_first() else {
                    ops::partial(cx, guard, &format!("{name} of the empty sequence"))?;
                    continue;
                };
                let key = if op == StdOp::SequencesHead {
                    first.clone()
                } else {
                    Key::Tuple(rest.to_vec())
                };
                join(cx, &mut out, &mut held, key, guard)?;
            }
        }
        (StdOp::SequencesAppend, [s, e]) => return append(cx, s, e, name),
        (StdOp::SequencesConcat, [s, t]) => return concat(cx, s, t, name),
        _ => {
            return Err(Error::refusal(format!("standard operator arity: {name}")));
        }
    }
    Ok(Atom(out).into())
}

/// A value occurs if it is not absent at every position. The membership
/// walk visits each next element only while every earlier one differs.
/// Unlike membership in `Seq(S)`, `Contains` requires an actual sequence
/// even when the first operand is an untyped model value.
pub(super) fn contains(cx: &mut Cx<'_>, name: &str, args: &[Value]) -> Result<Value, Error> {
    let [sequence, target] = args else {
        return Err(Error::refusal(format!("standard operator arity: {name}")));
    };
    let sequence = super::records::tuple_of(cx, sequence.clone())?;
    if !matches!(sequence, Value::Sequence(_)) {
        sequences(cx, &sequence, name)?;
    }
    let missing = membership(cx, &sequence, None, &mut |cx, _, item| {
        let equal = crate::dialect::same(cx, item, target)?;
        cx.manager.not(&equal)
    })?;
    Ok(Value::Bool(cx.manager.not(&missing)?))
}

/// `IsPrefix(s, t)` as `SequencesExt` defines it:
/// `Len(s) <= Len(t) /\ SubSeq(s, 1, Len(s)) = SubSeq(t, 1, Len(s))`.
/// `SubSeq(s, 1, Len(s))` is `s`, and the prefix of `t` is read only where
/// it fits, as the conjunction reads its right side only where the left
/// holds. The elements are compared by the evaluator's `=`. Operands that
/// list their tuples take `prefix_tree`, with the same result.
///
/// # Errors
///
/// A refusal of an operand that is not a sequence, the refusals of `=`, and
/// the size refusal; a stop.
pub fn is_prefix(cx: &mut Cx<'_>, name: &str, args: &[Value]) -> Result<Value, Error> {
    let [s, t] = args else {
        return Err(Error::refusal(format!("standard operator arity: {name}")));
    };
    if let Some(holds) = prefix_tree(cx, s, t)? {
        return Ok(Value::Bool(holds));
    }
    let short = apply(cx, StdOp::SequencesLen, name, std::slice::from_ref(s))?;
    let long = apply(cx, StdOp::SequencesLen, name, std::slice::from_ref(t))?;
    let Value::Bool(fits) =
        super::numeric::numeric(cx, StdOp::NaturalsLeq, &[short.clone(), long])?
    else {
        return Err(Error::Bug(
            "a comparison of lengths is not Boolean".to_owned(),
        ));
    };
    let mut first = OrderedMap::new();
    first.insert(
        ops::integer(&BigInt::from(1), cx.model.doc.profile)?,
        cx.manager.constant(true),
    );
    let first: Value = Atom(first).into();
    let prefix = ops::narrowed(cx, &fits, |cx| {
        apply(cx, StdOp::SequencesSubSeq, name, &[t.clone(), first, short])
    })?;
    let equal = crate::dialect::same(cx, s, &prefix)?;
    Ok(Value::Bool(cx.manager.and(&fits, &equal)?))
}

/// [`is_prefix`] of two values that list their tuples: where `s` is a tuple
/// that `t` starts with. The conditions of the alternatives of `t` are joined
/// from the longest tuple down to its prefixes, each once, so the work grows
/// with the number of alternatives and not with the pairs of them. `None` for
/// any other operands, and for tuples that `=` may not compare.
///
/// # Errors
///
/// The size refusal; a stop.
fn prefix_tree(cx: &mut Cx<'_>, s: &Value, t: &Value) -> Result<Option<Bdd>, Error> {
    let s = super::records::tuple_of(cx, s.clone())?;
    let t = super::records::tuple_of(cx, t.clone())?;
    let (Value::Atom(short), Value::Atom(long)) = (&s, &t) else {
        return Ok(None);
    };
    let tuples = |atom: &Atom| {
        atom.0
            .keys()
            .all(|key| key.is_padding() || matches!(key, Key::Tuple(_)))
    };
    if !tuples(short) || !tuples(long) {
        return Ok(None);
    }
    cx.limits.reading(&short.0)?;
    cx.limits.reading(&long.0)?;
    let mut wanted: BTreeMap<usize, Vec<(&[Key], &Bdd)>> = BTreeMap::new();
    for (key, guard) in live(cx, short) {
        if let Key::Tuple(items) = key {
            wanted.entry(items.len()).or_default().push((items, guard));
        }
    }
    let mut levels: BTreeMap<usize, OrderedMap<&[Key], Vec<Bdd>>> = BTreeMap::new();
    for (key, guard) in live(cx, long) {
        if let Key::Tuple(items) = key {
            let level = levels.entry(items.len()).or_default();
            level.insert(items.as_slice(), vec![guard.clone()]);
        }
    }
    let Some(&least) = wanted.keys().next() else {
        return Ok(Some(cx.manager.constant(false)));
    };
    let mut seen = ops::Comparison::default();
    if seen.admit(short.0.keys()).is_err() {
        return Ok(None);
    }
    let mut terms = Vec::new();
    while let Some((length, level)) = levels.pop_last() {
        if length < least {
            break;
        }
        let mut starts: HashMap<&[Key], Bdd> = HashMap::new();
        for (&items, guards) in level.iter() {
            cx.manager.check()?;
            if wanted.contains_key(&length) && seen.admit([&Key::Tuple(items.to_vec())]).is_err() {
                return Ok(None);
            }
            let guard = cx.manager.any(guards)?;
            if let Some((_, parent)) = items.split_last() {
                let above = levels.entry(length - 1).or_default();
                above
                    .get_or_insert_with(parent, Vec::new)
                    .push(guard.clone());
            }
            starts.insert(items, guard);
        }
        for (items, guard) in wanted.get(&length).into_iter().flatten() {
            if let Some(start) = starts.get(items) {
                terms.push(cx.manager.and(guard, start)?);
            }
        }
    }
    Ok(Some(cx.manager.any(&terms)?))
}

/// [`apply`] with a structural sequence operand: `Len`, `Head`, `Tail` and
/// `Append` work on its positions, as `\o` does if the other operand is a
/// sequence too. The other operators work on its tuple alternatives.
fn on_positions(cx: &mut Cx<'_>, op: StdOp, name: &str, args: &[Value]) -> Result<Value, Error> {
    match (op, args) {
        (StdOp::SequencesLen, [Value::Sequence(s)]) => Ok(structural::len(s)),
        (StdOp::SequencesHead, [Value::Sequence(s)]) => structural::head(cx, s, name),
        (StdOp::SequencesTail, [Value::Sequence(s)]) => structural::tail(cx, s, name),
        (StdOp::SequencesAppend, [Value::Sequence(s), e]) => {
            let element = structural::whole(cx, e)?;
            structural::append(cx, s, &element)
        }
        _ => {
            if let (StdOp::SequencesConcat, [left, right]) = (op, args)
                && let Some(left) = structural::as_sequence(cx, left)?
                && let Some(right) = structural::as_sequence(cx, right)?
            {
                return positions::concat(cx, &left, &right);
            }
            let whole = args
                .iter()
                .map(|arg| structural::whole(cx, arg))
                .collect::<Result<Vec<_>, _>>()?;
            apply(cx, op, name, &whole)
        }
    }
}

/// `SelectSeq(s, Test)`: the elements of each sequence alternative for
/// which the one-argument operator `Test` holds. Its lexical environment
/// is the caller's at definition time. A test that depends on the state
/// splits the alternative by whether it keeps the element.
///
/// # Errors
///
/// A refusal of a test that is not a user operator of one argument,
/// the sequence's and the test's refusals, or the size refusal. A resource stop propagates to the caller.
pub fn select_seq<'a>(
    cx: &mut Cx<'a>,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let [
        Arg::Expr { expr, .. },
        Arg::Op {
            op: test @ (OpRef::Def(_) | OpRef::Param(_)),
            ..
        },
    ] = args
    else {
        return Err(Error::refusal(
            "SelectSeq test that is not a defined operator",
        ));
    };
    let s = eval::eval(cx, *expr, env, assigned)?;
    // Where the test holds of an element.
    let mut test = |cx: &mut Cx<'a>, item: &Key| {
        let item = ops::bound_value(cx, item)?;
        let value = super::core::apply_values(cx, test, vec![item], env, assigned)?;
        crate::dialect::boolean(cx, &value)
    };
    if let Value::Sequence(sequence) = &s {
        return positions::filter(cx, sequence, &mut test);
    }
    let s = structural::whole(cx, &s)?;
    let mut out: OrderedMap<Key, Bdd> = OrderedMap::new();
    let mut held = Held::default();
    for (items, guard) in sequences(cx, &s, "SequencesSelectSeq")? {
        // The elements kept so far, and where exactly those are.
        let mut partial = vec![(Vec::new(), guard.clone())];
        for item in items {
            let keep = ops::narrowed(cx, guard, |cx| test(cx, item))?;
            let drop = cx.manager.not(&keep)?;
            let mut next = Vec::with_capacity(partial.len());
            let mut split = Held::default();
            for (kept, when) in partial {
                let without = cx.manager.and(&when, &drop)?;
                let with = cx.manager.and(&when, &keep)?;
                let size = Key::whole(&kept);
                if !cx.manager.is_false(&without) {
                    cx.limits.keep(&mut split, size, structural::SIZE)?;
                    next.push((kept.clone(), without));
                }
                if !cx.manager.is_false(&with) {
                    let size = size.saturating_add(item.components());
                    cx.limits.keep(&mut split, size, structural::SIZE)?;
                    let mut kept = kept;
                    kept.push(item.clone());
                    next.push((kept, with));
                }
            }
            partial = next;
        }
        for (kept, when) in partial {
            join(cx, &mut out, &mut held, Key::Tuple(kept), &when)?;
        }
    }
    Ok(Atom(out).into())
}
