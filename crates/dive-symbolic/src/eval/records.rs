//! Records, record sets and field selection.
//!
//! Ported from `scripts/symbolic/engine.py` (the `Record`, `RecordSet` and
//! `RecordSelect` arms of `eval`). A record is the key
//! [`Key::Record`]: its fields sorted by name, each with the key of its
//! value. Refusals carry the Python engine's text and come in its order:
//! the symmetry check, then duplicate fields, then every field value in
//! name order, then the kinds, then the size.
//!
//! A record with a function or set field is the function on its field names
//! ([`Key::Str`] keys in name order), and a record set with a set of
//! functions, sets or such records for a field is a [`RecordSpace`].

use dive_ir::{ExprId, Field};

use crate::bdd::Bdd;
use crate::error::{Error, require, require_index_permutation};
use crate::eval;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Enumeration, Function, Members, RecordSpace, Value};

/// The most alternatives a record or record set may have.
pub const RECORD_LIMIT: u128 = 16_384;

/// `[f |-> e, ...]` (`Record`): a scalar with one alternative per
/// combination of the fields' alternatives, a Boolean field contributing
/// FALSE and TRUE under its condition.
///
/// # Errors
///
/// [`Error::NeedsValuePermutation`] under a configured symmetry; a refusal
/// of a duplicate field, of a field whose value is not a scalar and of more
/// than [`RECORD_LIMIT`] alternatives; a field's refusal; a stop.
pub fn record(
    cx: &mut Cx<'_>,
    fields: &[Field],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let (names, mut values) = fields_of(cx, fields, env, assigned)?;
    let compound = |value: &Value| matches!(value, Value::Members(_) | Value::Function(_));
    if !values.iter().any(compound) {
        // Python's `boolean_atom`: a Boolean field of a scalar record is
        // the scalar with the alternatives FALSE and TRUE.
        for value in &mut values {
            if let Value::Bool(flag) = value {
                *value = ops::boolean_atom(cx, flag)?;
            }
        }
    }
    if !values.iter().all(|value| matches!(value, Value::Atom(_))) {
        require(
            values.iter().any(compound)
                && values.iter().all(|value| {
                    compound(value) || matches!(value, Value::Atom(_) | Value::Bool(_))
                }),
            NOT_SCALAR,
        )?;
        let mut function = Function::default();
        for (name, value) in names.into_iter().zip(values) {
            function.0.insert(Key::Str(name), value);
        }
        return Ok(function.into());
    }
    let mut factors = Vec::with_capacity(values.len());
    for value in &values {
        match value {
            Value::Atom(atom) => factors.push(&atom.0),
            _ => return Err(not_scalar()),
        }
    }
    let items = product(cx, &names, &factors)?;
    Ok(Atom(items).into())
}

/// `[f : S, ...]` (`RecordSet`): a set with one candidate per combination of
/// the fields' candidates. Its enumeration is unique when no field set's
/// enumeration is unproved.
///
/// # Errors
///
/// [`Error::NeedsValuePermutation`] under a configured symmetry; a refusal
/// of a duplicate field, of a field whose value is not a set and of more
/// than [`RECORD_LIMIT`] candidates; a field's refusal; a stop.
pub fn record_set(
    cx: &mut Cx<'_>,
    fields: &[Field],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let (names, values) = fields_of(cx, fields, env, assigned)?;
    if !values
        .iter()
        .all(|value| matches!(value, Value::Members(_)))
    {
        let compound = |value: &Value| {
            matches!(
                value,
                Value::FunctionSpace(_) | Value::PowerSet(_) | Value::RecordSpace(_)
            )
        };
        require(
            values.iter().any(compound)
                && values
                    .iter()
                    .all(|value| compound(value) || matches!(value, Value::Members(_))),
            NOT_SCALAR,
        )?;
        let fields = names.into_iter().map(Key::Str).zip(values).collect();
        return Ok(Value::RecordSpace(std::rc::Rc::new(RecordSpace(fields))));
    }
    let mut sets = Vec::with_capacity(values.len());
    for value in &values {
        match value {
            Value::Members(set) => sets.push(&**set),
            _ => return Err(not_scalar()),
        }
    }
    let factors: Vec<_> = sets.iter().map(|set| &set.items).collect();
    let items = product(cx, &names, &factors)?;
    let enumeration = if sets
        .iter()
        .all(|set| set.enumeration != Enumeration::Unproved)
    {
        Enumeration::Unique
    } else {
        Enumeration::Unproved
    };
    Ok(Members::new(items, enumeration).into())
}

/// `r.f` (`RecordSelect`): the field's alternatives, each under the
/// disjunction of the conditions of the records that give it. Padding
/// alternatives are skipped.
///
/// # Errors
///
/// A refusal of a value that is not a scalar, of an alternative that is not
/// a record and of a record without the field; the record's refusal; a
/// stop.
pub fn record_select(
    cx: &mut Cx<'_>,
    record: ExprId,
    field: &str,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let records = eval::eval(cx, record, env, assigned)?;
    if let Value::Function(function) = &records {
        return function
            .0
            .get(&Key::Str(field.to_owned()))
            .cloned()
            .ok_or_else(|| Error::refusal(format!("record lacks field {field}")));
    }
    let Value::Atom(records) = records else {
        return Err(Error::refusal("field selection on a non-record"));
    };
    let mut result: OrderedMap<Key, Bdd> = OrderedMap::new();
    for (key, guard) in records.0.iter() {
        if key.is_padding() {
            continue;
        }
        let Key::Record(fields) = key else {
            return Err(Error::refusal(
                "field selection outside a finite record domain",
            ));
        };
        // Python's `dict(record[1])[field]`: the last entry of the name wins.
        let Some((_, chosen)) = fields.iter().rev().find(|(name, _)| name == field) else {
            return Err(Error::refusal(format!("record lacks field {field}")));
        };
        // `result.get(key, false) | guard`; `false | guard` is `guard`.
        let joined = match result.get(chosen) {
            Some(before) => cx.manager.or(before, guard)?,
            None => guard.clone(),
        };
        result.insert(chosen.clone(), joined);
    }
    Ok(Atom(result).into())
}

/// The refusal text of a field value of the wrong kind.
const NOT_SCALAR: &str = "record fields must have finite scalar values";

/// The refusal of a field value of the wrong kind.
fn not_scalar() -> Error {
    Error::refusal(NOT_SCALAR)
}

/// The field names in sorted order and their values, evaluated in that
/// order, after the checks Python makes before evaluating them.
fn fields_of(
    cx: &mut Cx<'_>,
    fields: &[Field],
    env: &Env,
    assigned: &Assigned,
) -> Result<(Vec<String>, Vec<Value>), Error> {
    require_index_permutation(
        cx.model.doc.symmetry.is_none(),
        "symmetry on record-valued finite domains",
    )?;
    // Python's `sorted` by name: stable, and `str` order is code point
    // order, which is the byte order of UTF-8.
    let mut sorted: Vec<&Field> = fields.iter().collect();
    sorted.sort_by(|left, right| left.name.cmp(&right.name));
    let names: Vec<String> = sorted.iter().map(|field| field.name.to_string()).collect();
    // `names` is sorted, so a duplicate sits next to its twin.
    let distinct = names.windows(2).all(|pair| pair[0] != pair[1]);
    require(distinct, "duplicate record field")?;
    let mut values = Vec::with_capacity(sorted.len());
    for field in sorted {
        values.push(eval::eval(cx, field.value, env, assigned)?);
    }
    Ok((names, values))
}

/// Every combination of one alternative per factor, the last factor
/// varying fastest (`itertools.product`), under the conjunction of the
/// chosen conditions; combinations whose condition is false are left out.
fn product(
    cx: &mut Cx<'_>,
    names: &[String],
    factors: &[&OrderedMap<Key, Bdd>],
) -> Result<OrderedMap<Key, Bdd>, Error> {
    // `math.prod(len(v) for v in values)`, which counts false alternatives
    // too; saturation keeps the comparison exact.
    let total = factors.iter().fold(1_u128, |total, factor| {
        total.saturating_mul(u128::try_from(factor.len()).unwrap_or(u128::MAX))
    });
    require(
        total <= RECORD_LIMIT,
        "record domain exceeds 16384 alternatives",
    )?;
    let entries: Vec<Vec<(&Key, &Bdd)>> = factors
        .iter()
        .map(|factor| factor.iter().collect())
        .collect();
    let mut result = OrderedMap::new();
    if entries.iter().any(Vec::is_empty) {
        return Ok(result);
    }
    let mut digits = vec![0_usize; entries.len()];
    loop {
        let chosen: Vec<(&Key, &Bdd)> = entries
            .iter()
            .zip(&digits)
            .map(|(entry, &digit)| entry[digit])
            .collect();
        let guard = cx.manager.conjunction(chosen.iter().map(|(_, bit)| *bit))?;
        if !cx.manager.is_false(&guard) {
            let key = Key::Record(
                names
                    .iter()
                    .zip(&chosen)
                    .map(|(name, (key, _))| (name.clone(), (*key).clone()))
                    .collect(),
            );
            result.insert(key, guard);
        }
        // The next combination: the last factor advances first.
        let mut position = digits.len();
        loop {
            if position == 0 {
                return Ok(result);
            }
            position -= 1;
            digits[position] += 1;
            if digits[position] < entries[position].len() {
                break;
            }
            digits[position] = 0;
        }
    }
}
