//! Integer functions whose domains depend on the state. Missing keys
//! are distinct from any result the function can return.

use std::rc::Rc;

use crate::bdd::Bdd;
use crate::error::{Error, require};
use crate::model::Cx;
use crate::ops;
use crate::ordered::OrderedMap;
use crate::property::infer::FIELD_LIMIT;
use crate::pyrepr::Key;
use crate::value::{Atom, Members, SparseFunction, SparseSpace, Value};

use super::structural;

const NON_INTEGER: &str = "varying function domain with noninteger keys";

/// Whether a function operand needs to retain a condition per key.
pub(super) fn varies(value: &Value) -> bool {
    match value {
        Value::Sparse(_) => true,
        Value::Sequence(sequence) => sequence.len.0.len() > 1,
        Value::Atom(atom) => {
            let mut lengths = atom.0.keys().filter_map(|key| match key {
                Key::Tuple(items) => Some(items.len()),
                _ => None,
            });
            lengths
                .next()
                .is_some_and(|first| lengths.any(|len| len != first))
        }
        _ => false,
    }
}

/// Each alternative of the index gives a single present key.
pub(super) fn singleton(keys: Vec<(Key, Bdd)>, value: &Value) -> Result<Value, Error> {
    let mut entries = OrderedMap::new();
    for (key, when) in keys {
        require(key.as_integer().is_some(), NON_INTEGER)?;
        entries.insert(key, (when, value.clone()));
    }
    Ok(Value::Sparse(Rc::new(SparseFunction(entries))))
}

/// A read under the condition of one index. A value chosen for a
/// missing key can matter only where the partial operation fails.
pub(super) fn read(cx: &mut Cx<'_>, map: &SparseFunction, key: &Key) -> Result<Value, Error> {
    require(key.as_integer().is_some(), NON_INTEGER)?;
    let (missing, result) = match map.0.get(key) {
        Some((present, value)) => (cx.manager.not(present)?, value.clone()),
        // An absent index still records a partial read. Match the
        // position kind on the other branches so a guarded selection
        // like x > 0 => x \in [i \in 1..x |-> {i}][x] can join them.
        None if !map.0.is_empty()
            && map
                .0
                .values()
                .all(|(_, item)| matches!(item, Value::Members(_))) =>
        {
            (cx.manager.constant(true), Members::default().into())
        }
        None => (cx.manager.constant(true), Atom::default().into()),
    };
    ops::partial(cx, &missing, "index outside finite function domain")?;
    Ok(result)
}

/// The same representation for a fixed function or the positions of
/// a sequence. No expansion into all possible tuples is needed.
pub(crate) fn entries(cx: &mut Cx<'_>, value: &Value) -> Result<SparseFunction, Error> {
    if let Value::Sparse(map) = value {
        return Ok((**map).clone());
    }
    let mut out = SparseFunction::default();
    if let Value::Function(map) = value {
        for (key, item) in &map.0 {
            require(key.as_integer().is_some(), NON_INTEGER)?;
            out.0
                .insert(key.clone(), (cx.manager.constant(true), item.clone()));
        }
        return Ok(out);
    }
    let Some(sequence) = structural::as_sequence(cx, value)? else {
        return Err(Error::refusal(
            "a varying domain requires functions on integers",
        ));
    };
    let Value::Members(domain) = structural::domain(cx, &sequence)? else {
        return Err(Error::Bug("a sequence without a domain".to_owned()));
    };
    if domain.items.len() > sequence.slots.len() {
        return Err(Error::Bug(
            "sequence domain exceeds its positions".to_owned(),
        ));
    }
    for ((key, when), item) in domain.items.iter().zip(&sequence.slots) {
        out.0.insert(key.clone(), (when.clone(), item.clone()));
    }
    Ok(out)
}

/// The domain is the union. At a common candidate the left result
/// takes precedence precisely where its key is present.
pub(super) fn combine(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Value, Error> {
    let left = entries(cx, left)?;
    let right = entries(cx, right)?;
    merge(cx, left, right)
}

/// Select each domain first. A key present on both sides can now
/// belong to at most one side in any given state.
pub(crate) fn select(cx: &mut Cx<'_>, cond: &Bdd, yes: &Value, no: &Value) -> Result<Value, Error> {
    let mask = |cx: &mut Cx<'_>, value: &Value, guard: &Bdd| -> Result<SparseFunction, Error> {
        let mut chosen = SparseFunction::default();
        for (key, (present, item)) in entries(cx, value)?.0 {
            let holds = cx.manager.and(guard, &present)?;
            if !cx.manager.is_false(&holds) {
                chosen.0.insert(key, (holds, item));
            }
        }
        Ok(chosen)
    };
    let left = mask(cx, yes, cond)?;
    let other = cx.manager.not(cond)?;
    let right = mask(cx, no, &other)?;
    merge(cx, left, right)
}

fn merge(cx: &mut Cx<'_>, mut out: SparseFunction, right: SparseFunction) -> Result<Value, Error> {
    for (key, (also, item)) in right.0 {
        if let Some((present, old)) = out.0.get_mut(&key) {
            if !cx.manager.is_true(present) {
                *old = cx.nested(|cx| ops::select(cx, present, old, &item))?;
                *present = cx.manager.or(present, &also)?;
            }
        } else {
            out.0.insert(key, (also, item));
        }
    }
    Ok(Value::Sparse(Rc::new(out)))
}

/// Compare domains first. A slot absent from both functions has no
/// result to compare, and a slot present on only one side proves
/// inequality independently of its contents.
pub(crate) fn same(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Bdd, Error> {
    let left = entries(cx, left)?;
    let right = entries(cx, right)?;
    let domain = members(&right);
    test(cx, &left, &domain, |cx, key, item| {
        let Some((_, other)) = right.0.get(key) else {
            return Ok(cx.manager.constant(false));
        };
        crate::dialect::same(cx, item, other)
    })
}

fn members(map: &SparseFunction) -> Value {
    let keys = map
        .0
        .iter()
        .map(|(key, (present, _))| (key.clone(), present.clone()));
    crate::value::Members::new(keys, crate::value::Enumeration::Unique).into()
}

/// Test the domain and precisely the entries the function has there.
pub(crate) fn test(
    cx: &mut Cx<'_>,
    map: &SparseFunction,
    domain: &Value,
    mut check: impl FnMut(&mut Cx<'_>, &Key, &Value) -> Result<Bdd, Error>,
) -> Result<Bdd, Error> {
    let matches = crate::dialect::same(cx, &members(map), domain)?;
    let mut holds = matches.clone();
    for (key, (present, item)) in &map.0 {
        let live = cx.manager.and(&matches, present)?;
        if cx.manager.is_false(&live) {
            continue;
        }
        let member = ops::narrowed(cx, &live, |cx| cx.nested(|cx| check(cx, key, item)))?;
        let absent = cx.manager.not(present)?;
        let term = cx.manager.or(&absent, &member)?;
        holds = cx.manager.and(&holds, &term)?;
    }
    Ok(holds)
}

const FULL: &str = "inferred map exceeds 256 indices or alternatives at an index";

/// Initially use all existing choices at each position. Further trials
/// add only specific keys and results that previous assignments escaped to.
pub(crate) fn layout(cx: &mut Cx<'_>, source: &Value) -> Result<Value, Error> {
    let (domain, results): (Vec<Key>, _) = match source {
        Value::FunctionSpace(space) => (
            crate::dialect::static_set(cx, &space.domain)?,
            &space.codomain,
        ),
        Value::SeqSpace(space) => {
            let domain = (1..=space.capacity)
                .map(|i| {
                    i64::try_from(i)
                        .map(Key::Int)
                        .map_err(|_| Error::refusal(FULL))
                })
                .collect::<Result<_, _>>()?;
            (domain, &space.element)
        }
        _ => {
            return Err(Error::refusal(
                "changing function domain in inferred layout",
            ));
        }
    };
    require(domain.len() <= FIELD_LIMIT, FULL)?;
    let values = crate::dialect::static_set(cx, results)?;
    require(values.len() < FIELD_LIMIT, FULL)?;
    let mut space = SparseSpace::default();
    for key in domain {
        require(key.as_integer().is_some(), NON_INTEGER)?;
        space.0.insert(key, values.clone());
    }
    Ok(Value::SparseSpace(Rc::new(space)))
}

/// A slot has one absent code (the empty tuple) and one code per
/// possible result (a singleton tuple). In particular a stored empty
/// tuple never aliases absence.
pub(crate) fn grow(space: &SparseSpace, escapes: &[Key]) -> Result<Value, Error> {
    let mut next = space.clone();
    for tag in escapes {
        let Key::Tuple(pair) = tag else {
            return Err(Error::Bug("missing map index in layout growth".to_owned()));
        };
        let [key, Key::Tuple(slot)] = pair.as_slice() else {
            return Err(Error::Bug("invalid map index in layout growth".to_owned()));
        };
        let [item] = slot.as_slice() else {
            return Err(Error::Bug("missing map value in layout growth".to_owned()));
        };
        require(key.as_integer().is_some(), NON_INTEGER)?;
        let alphabet = next.0.get_or_insert_with(key.clone(), Vec::new);
        if !alphabet.contains(item) {
            alphabet.push(item.clone());
        }
        require(
            alphabet.len() < FIELD_LIMIT && next.0.len() <= FIELD_LIMIT,
            FULL,
        )?;
    }
    Ok(Value::SparseSpace(Rc::new(next)))
}

/// Each present code contributes its condition to exactly one value.
pub(crate) fn slot(cx: &mut Cx<'_>, codes: Atom) -> Result<(Bdd, Value), Error> {
    let mut values = Atom::default();
    for (key, when) in codes.0 {
        match key {
            Key::Padding(_) => (),
            Key::Tuple(items) if items.is_empty() => (),
            Key::Tuple(items) if items.len() == 1 => {
                values.0.insert(items[0].clone(), when);
            }
            _ => return Err(Error::Bug("invalid inferred map slot".to_owned())),
        }
    }
    Ok((cx.manager.any(values.0.values())?, values.into()))
}
