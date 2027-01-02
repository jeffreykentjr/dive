//! Functions whose domains depend on the state. Missing keys
//! are distinct from any result the function can return.

use std::rc::Rc;

use crate::bdd::Bdd;
use crate::error::{Error, require};
use crate::input::Profile;
use crate::model::Cx;
use crate::ops;
use crate::ordered::OrderedMap;
use crate::property::infer::FIELD_LIMIT;
use crate::pyrepr::Key;
use crate::value::{
    Atom, Enumeration, Function, FunctionSpace, Members, SparseFunction, SparseSpace, Value,
};

use super::{records, structural};

/// Whether a function operand needs to retain a condition per key.
pub(super) fn varies(value: &Value) -> bool {
    match value {
        Value::Sparse(_) => true,
        Value::Sequence(sequence) => sequence.len.0.len() > 1,
        Value::Atom(atom) => {
            let mut domains = atom.0.keys().filter_map(domain_of);
            domains
                .next()
                .is_some_and(|first| domains.any(|domain| domain != first))
        }
        _ => false,
    }
}

/// The entries of a tuple or a record; `None` for another key.
fn fields(key: &Key) -> Option<Vec<(Key, &Key)>> {
    match key {
        Key::Tuple(items) => items
            .iter()
            .enumerate()
            .map(|(index, item)| Some((Key::Int(i64::try_from(index + 1).ok()?), item)))
            .collect(),
        Key::Record(items) => Some(
            items
                .iter()
                .map(|(name, item)| (Key::Str(name.clone()), item))
                .collect(),
        ),
        _ => None,
    }
}

fn domain_of(key: &Key) -> Option<Vec<Key>> {
    Some(fields(key)?.into_iter().map(|(name, _)| name).collect())
}

/// Each alternative of the index gives a single present key.
pub(super) fn singleton(keys: Vec<(Key, Bdd)>, value: &Value) -> Value {
    let mut entries = OrderedMap::new();
    for (key, when) in keys {
        entries.insert(key, (when, value.clone()));
    }
    Value::Sparse(Rc::new(SparseFunction(entries)))
}

/// A read under the condition of one index. A value chosen for a
/// missing key can matter only where the partial operation fails.
pub(super) fn read(cx: &mut Cx<'_>, map: &SparseFunction, key: &Key) -> Result<Value, Error> {
    entry(cx, map, key, "index outside finite function domain")
}

/// [`read`] with the refusal `outside` where the key is missing.
pub(super) fn entry(
    cx: &mut Cx<'_>,
    map: &SparseFunction,
    key: &Key,
    outside: &str,
) -> Result<Value, Error> {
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
        None => {
            let any = super::core::any_of(map.0.values().next().map(|(_, value)| value));
            (cx.manager.constant(true), any)
        }
    };
    ops::partial(cx, &missing, outside)?;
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
            out.0
                .insert(key.clone(), (cx.manager.constant(true), item.clone()));
        }
        return Ok(out);
    }
    if let Value::Atom(atom) = value
        && atom.0.keys().any(|key| matches!(key, Key::Record(_)))
    {
        return of_records(cx, atom);
    }
    let Some(sequence) = structural::as_sequence(cx, value)? else {
        return Err(Error::refusal(
            "a varying domain requires functions, records or sequences",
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

/// The entries of a choice among records and tuples. A field is there under
/// the alternatives that have it.
fn of_records(cx: &mut Cx<'_>, atom: &Atom) -> Result<SparseFunction, Error> {
    let mut found: OrderedMap<Key, Atom> = OrderedMap::new();
    for (key, when) in &atom.0 {
        if key.is_padding() || cx.manager.is_false(when) {
            continue;
        }
        let entries = fields(key).ok_or_else(|| {
            Error::refusal("a varying domain requires functions, records or sequences")
        })?;
        for (name, item) in entries {
            let values = found.get_or_insert_with(name, Atom::default);
            let joined = match values.0.get(item) {
                Some(before) => cx.manager.or(before, when)?,
                None => when.clone(),
            };
            values.0.insert(item.clone(), joined);
        }
    }
    ops::comparable([found.keys()])?;
    let mut out = SparseFunction::default();
    for (name, values) in found {
        let present = cx.manager.any(values.0.values())?;
        out.0.insert(name, (present, values.into()));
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
                *old = cx.nested(|cx| select_entry(cx, present, old, &item))?;
                *present = cx.manager.or(present, &also)?;
            }
        } else {
            out.0.insert(key, (also, item));
        }
    }
    ops::comparable([out.0.keys()])?;
    Ok(Value::Sparse(Rc::new(out)))
}

pub(super) fn position(index: usize) -> Result<Key, Error> {
    i64::try_from(index)
        .map(Key::Int)
        .map_err(|_| Error::refusal(FULL))
}

/// Where the keys of `map` are exactly `1..length`. `None` when one of them
/// is never there, as then for every greater length.
pub(super) fn on_positions(
    cx: &mut Cx<'_>,
    map: &SparseFunction,
    length: usize,
) -> Result<Option<Bdd>, Error> {
    let mut wanted = Vec::with_capacity(length);
    for index in 1..=length {
        let key = position(index)?;
        if !map.0.contains_key(&key) {
            return Ok(None);
        }
        wanted.push(key);
    }
    let mut holds = cx.manager.constant(true);
    for (key, (present, _)) in &map.0 {
        let here = if wanted.contains(key) {
            present.clone()
        } else {
            cx.manager.not(present)?
        };
        holds = cx.manager.and(&holds, &here)?;
    }
    Ok(Some(holds))
}

/// `value` as a function on a fixed domain, when every key is always there.
pub(crate) fn fixed(cx: &Cx<'_>, value: Value) -> Value {
    let Value::Sparse(map) = &value else {
        return value;
    };
    for (_, (present, _)) in &map.0 {
        if !cx.manager.is_true(present) {
            return value;
        }
    }
    let entries = map
        .0
        .iter()
        .map(|(key, (_, item))| (key.clone(), item.clone()));
    Function(entries.collect()).into()
}

/// One side can hold a record as one scalar and the other field by field.
fn select_entry(cx: &mut Cx<'_>, present: &Bdd, old: &Value, item: &Value) -> Result<Value, Error> {
    if matches!(
        (old, item),
        (Value::Atom(_), Value::Function(_)) | (Value::Function(_), Value::Atom(_))
    ) {
        let old = Value::Atom(structural::component(cx, old)?);
        let item = Value::Atom(structural::component(cx, item)?);
        return ops::select(cx, present, &old, &item);
    }
    ops::select(cx, present, old, item)
}

/// Compare domains first. A slot absent from both functions has no
/// result to compare, and a slot present on only one side proves
/// inequality independently of its contents.
pub(crate) fn same(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Bdd, Error> {
    let left = entries(cx, left)?;
    let right = entries(cx, right)?;
    one_empty(cx, &left, &right)?;
    let domain = members(&right);
    test(cx, &left, &domain, |cx, key, item| {
        let Some((_, other)) = right.0.get(key) else {
            return Ok(cx.manager.constant(false));
        };
        crate::dialect::same(cx, item, other)
    })
}

/// TLC compares the tuple `<<>>` with a function on other keys than `1..n` by
/// failing. An empty function here may be that tuple.
fn one_empty(cx: &mut Cx<'_>, left: &SparseFunction, right: &SparseFunction) -> Result<(), Error> {
    let keys = || left.0.keys().chain(right.0.keys());
    if cx.model.doc.profile != Profile::Tlc || keys().all(|key| key.as_integer().is_some()) {
        return Ok(());
    }
    let present = |map: &SparseFunction| -> Vec<Bdd> {
        map.0.values().map(|(present, _)| present.clone()).collect()
    };
    let (left, right) = (present(left), present(right));
    let left = cx.manager.any(&left)?;
    let right = cx.manager.any(&right)?;
    let differ = cx.manager.xor(&left, &right)?;
    ops::partial(
        cx,
        &differ,
        "an equality between an empty function and one with entries under --compat=tlc",
    )
}

fn members(map: &SparseFunction) -> Value {
    let keys = map
        .0
        .iter()
        .map(|(key, (present, _))| (key.clone(), present.clone()));
    Members::new(keys, Enumeration::Unique).into()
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
    if let Value::SparseSpace(_) = source {
        return Ok(source.clone());
    }
    let (domain, results): (Vec<Key>, _) = match source {
        Value::FunctionSpace(space) => (
            crate::dialect::static_set(cx, &space.domain)?,
            &space.codomain,
        ),
        Value::SeqSpace(space) => {
            let domain = (1..=space.capacity)
                .map(position)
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
    let values = scalars(cx, results)?;
    let values = crate::dialect::static_set(cx, &values)?;
    require(values.len() < FIELD_LIMIT, FULL)?;
    let mut space = SparseSpace::default();
    for key in domain {
        space.0.insert(key, values.clone());
    }
    Ok(Value::SparseSpace(Rc::new(space)))
}

/// The values of a layout as scalars, which is how an entry is stored.
fn scalars(cx: &mut Cx<'_>, layout: &Value) -> Result<Value, Error> {
    cx.nested(|cx| match layout {
        Value::PowerSet(power) => {
            let small = matches!(&power.domain, Value::Members(set)
                if set.items.len() < FIELD_LIMIT.ilog2() as usize);
            require(small, FULL)?;
            ops::subset_choices(cx, &power.domain)
        }
        Value::RecordSpace(space) => {
            let mut names = Vec::with_capacity(space.0.len());
            let mut values = Vec::with_capacity(space.0.len());
            for (name, field) in &space.0 {
                let Key::Str(name) = name else {
                    return Err(Error::refusal(UNLISTED));
                };
                names.push(name.clone());
                values.push(scalars(cx, field)?);
            }
            records::combinations(cx, &names, &values)
        }
        Value::FunctionSpace(space) => {
            let values = scalars(cx, &space.codomain)?;
            let domain = crate::dialect::static_set(cx, &space.domain)?;
            let names: Option<Vec<String>> = domain
                .iter()
                .map(|key| match key {
                    Key::Str(name) => Some(name.clone()),
                    _ => None,
                })
                .collect();
            if let Some(mut names) = names
                && !names.is_empty()
            {
                names.sort();
                let values = vec![values; names.len()];
                return records::combinations(cx, &names, &values);
            }
            let space = FunctionSpace {
                domain: space.domain.clone(),
                codomain: values,
            };
            match records::function_tuples(cx, &space)? {
                Some(tuples) => Ok(tuples.into()),
                None => Err(Error::refusal(UNLISTED)),
            }
        }
        Value::SeqSpace(space) => {
            let element = scalars(cx, &space.element)?;
            let element = crate::dialect::static_set(cx, &element)?;
            let mut sequences = vec![Vec::new()];
            let mut listed = vec![Key::Tuple(Vec::new())];
            for _ in 0..space.capacity {
                let mut longer = Vec::new();
                for start in &sequences {
                    for item in &element {
                        let mut sequence = start.clone();
                        sequence.push(item.clone());
                        listed.push(Key::Tuple(sequence.clone()));
                        longer.push(sequence);
                    }
                    require(listed.len() < FIELD_LIMIT, FULL)?;
                }
                sequences = longer;
            }
            let always = cx.manager.constant(true);
            let listed = listed.into_iter().map(|key| (key, always.clone()));
            Ok(Members::new(listed, Enumeration::Unique).into())
        }
        Value::SparseSpace(_) => Err(Error::refusal(UNLISTED)),
        other => Ok(other.clone()),
    })
}

const UNLISTED: &str = "a function with a changing domain inside another";

/// The layout of the functions of both `left` and `right`, whose domains
/// differ.
pub(crate) fn join(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Value, Error> {
    let (left, right) = (layout(cx, left)?, layout(cx, right)?);
    let (Value::SparseSpace(left), Value::SparseSpace(right)) = (&left, &right) else {
        return Err(Error::Bug("a sparse layout changed shape".to_owned()));
    };
    let mut joined = (**left).clone();
    for (key, more) in &right.0 {
        let values = joined.0.get_or_insert_with(key.clone(), Vec::new);
        for value in more {
            if !values.contains(value) {
                values.push(value.clone());
            }
        }
        require(values.len() < FIELD_LIMIT, FULL)?;
    }
    require(joined.0.len() <= FIELD_LIMIT, FULL)?;
    Ok(Value::SparseSpace(Rc::new(joined)))
}

/// The layout of a value that `Init` gives in the states `within`.
pub(crate) fn value_layout(
    cx: &mut Cx<'_>,
    map: &SparseFunction,
    within: Option<&Bdd>,
) -> Result<Value, Error> {
    let mut space = SparseSpace::default();
    for (key, (present, value)) in &map.0 {
        let mut values = Vec::new();
        let whole = structural::whole(cx, value)?;
        for (item, when) in &structural::component(cx, &whole)?.0 {
            let mut when = cx.manager.and(present, when)?;
            if let Some(within) = within {
                when = cx.manager.and(&when, within)?;
            }
            if !item.is_padding() && !cx.manager.is_false(&when) {
                values.push(item.clone());
            }
        }
        require(values.len() < FIELD_LIMIT, FULL)?;
        if !values.is_empty() {
            space.0.insert(key.clone(), values);
        }
    }
    require(space.0.len() <= FIELD_LIMIT, FULL)?;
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
