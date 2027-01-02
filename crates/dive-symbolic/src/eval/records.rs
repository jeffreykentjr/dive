//! Records, tuples, their sets and component selection.
//!
//! Ported from `scripts/symbolic/engine.py` (the `Record`, `RecordSet`,
//! `RecordSelect`, `Tuple` and `Cartesian` arms of `eval`). A record is the
//! key [`Key::Record`]: its fields sorted by name, each with the key of its
//! value. A tuple is the key [`Key::Tuple`] of its components' keys, and
//! `t[i]` selects a component. Refusals carry the Python engine's text and
//! come in its order: the symmetry check, then duplicate fields, then every
//! field or component value in order, then the kinds, then the size.
//!
//! A record with a function or set field is the function on its field names
//! ([`Key::Str`] keys in name order), and a record set with a set of
//! functions, sets or such records for a field is a [`RecordSpace`].

use std::rc::Rc;

use dive_ir::{Expr, ExprId, Field};

use crate::bdd::Bdd;
use crate::dialect;
use crate::error::{Error, require, require_index_permutation};
use crate::eval::{self, families::set_shape};
use crate::input::Profile;
use crate::limits::{ALTERNATIVES, Held};
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::{self, Key};
use crate::value::{
    Atom, EmptyProduct, Enumeration, Function, FunctionSpace, Members, RecordSpace, Value,
};

/// `[f |-> e, ...]` (`Record`): a scalar with one alternative per
/// combination of the fields' alternatives, a Boolean field contributing
/// FALSE and TRUE under its condition.
///
/// # Errors
///
/// [`Error::NeedsValuePermutation`] under a configured symmetry; a refusal
/// of a duplicate field, of a field whose value is not a scalar and of more
/// than [`ALTERNATIVES`] alternatives; a field's refusal; a stop.
pub fn record(
    cx: &mut Cx<'_>,
    fields: &[Field],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    // Building a record evaluates every field as a value. Even when
    // a field guards an action, its disjunctions short-circuit.
    let action = std::mem::take(&mut cx.action_formula);
    let evaluated = fields_of(cx, fields, env, assigned);
    cx.action_formula = action;
    let (names, mut values) = evaluated?;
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
    let items = product(cx, &factors, RECORD_SIZE, |keys| {
        Key::Record(names.iter().cloned().zip(keys).collect())
    })?;
    Ok(Atom(items).into())
}

/// A wide field need only enumerate combinations that are possible
/// under the guard of the expression reading it. Keep the original
/// conditions for every remaining combination.
fn field_choice(cx: &mut Cx<'_>, condition: &Bdd, context: Option<&Bdd>) -> Result<bool, Error> {
    if cx.manager.is_false(condition) {
        return Ok(false);
    }
    let Some(guard) = context else {
        return Ok(true);
    };
    let both = cx.manager.and(condition, guard)?;
    Ok(!cx.manager.is_false(&both))
}

/// One key per distinct set value. Each branch fixes both presence
/// and absence, so a proper subset never names the same choice. Splitting
/// only the alternatives that can hold also handles correlated fields.
pub(crate) fn set_alternatives(cx: &mut Cx<'_>, set: &Members, limit: &str) -> Result<Atom, Error> {
    let live = set.items.iter().filter_map(|(key, when)| {
        if cx.manager.is_false(when) {
            None
        } else {
            Some(key.clone())
        }
    });
    let keys = pyrepr::sorted(live)?;
    ops::comparable([keys.iter()])?;
    // Below this width even the whole powerset fits the alternative limit.
    let context = cx
        .context
        .clone()
        .filter(|_| keys.len() > ops::SUBSET_ALPHABET);
    let mut choices = vec![(Vec::new(), cx.manager.constant(true))];
    for key in keys {
        let present = set
            .items
            .get(&key)
            .ok_or_else(|| Error::Bug("missing set member".to_owned()))?;
        if cx.manager.is_true(present) {
            for (elements, _) in &mut choices {
                elements.push(key.clone());
            }
            continue;
        }
        let absent = cx.manager.not(present)?;
        let mut next = Vec::new();
        let mut held = Held::default();
        for (mut elements, when) in choices {
            let size = Key::whole(&elements);
            let excluded = cx.manager.and(&when, &absent)?;
            let included = cx.manager.and(&when, present)?;
            if field_choice(cx, &excluded, context.as_ref())? {
                cx.limits.keep(&mut held, size, limit)?;
                next.push((elements.clone(), excluded));
            }
            if field_choice(cx, &included, context.as_ref())? {
                let size = size.saturating_add(key.components());
                cx.limits.keep(&mut held, size, limit)?;
                elements.push(key.clone());
                next.push((elements, included));
            }
            require(next.len() <= 1 << ops::SUBSET_ALPHABET, limit)?;
        }
        choices = next;
    }
    Ok(Atom::from_iter(
        choices
            .into_iter()
            .map(|(members, when)| (Key::Subset(members), when)),
    ))
}

/// A record containing a set or positional function, read as one member of a
/// family of messages. Keep each field's condition on the record so a
/// choice of sender cannot change which set that sender contributed.
pub(crate) fn record_element(cx: &mut Cx<'_>, function: &Function) -> Result<Option<Value>, Error> {
    if cx.model.doc.symmetry.is_some()
        || !function
            .0
            .values()
            .any(|v| matches!(v, Value::Members(_) | Value::Function(_)))
    {
        return Ok(None);
    }
    Ok(whole_record(cx, function)?.map(Value::from))
}

/// `index` as the key of a function: one on `1..n` is the tuple it equals and
/// one on strings the record, so a key is the same however it is written.
/// Any other value, and every value under a symmetry, stays as it is.
pub(crate) fn index(cx: &mut Cx<'_>, index: Value) -> Result<Value, Error> {
    let Value::Function(function) = &index else {
        return Ok(index);
    };
    if cx.model.doc.symmetry.is_some() {
        return Ok(index);
    }
    let scalar = match function_tuple(cx, function)? {
        None if !function.0.is_empty() => whole_record(cx, function)?,
        tuple => tuple,
    };
    Ok(scalar.map_or(index, Value::from))
}

/// The record `function` as one scalar, with the records in its fields.
fn whole_record(cx: &mut Cx<'_>, function: &Function) -> Result<Option<Atom>, Error> {
    let mut fields = Vec::with_capacity(function.0.len());
    for (key, value) in function.0.iter() {
        let Key::Str(name) = key else {
            return Ok(None);
        };
        let item = match value {
            Value::Members(set) => set_alternatives(cx, set, SET_FIELD)?.into(),
            Value::Function(function) => {
                let whole = match function_tuple(cx, function)? {
                    None if !function.0.is_empty() => cx.nested(|cx| whole_record(cx, function))?,
                    tuples => tuples,
                };
                let Some(whole) = whole else {
                    return Ok(None);
                };
                whole.into()
            }
            Value::Bool(flag) => ops::boolean_atom(cx, flag)?,
            Value::Atom(_) => value.clone(),
            _ => return Ok(None),
        };
        let Value::Atom(atom) = item else {
            return Ok(None);
        };
        fields.push((name.clone(), atom));
    }
    fields.sort_by(|a, b| a.0.cmp(&b.0));
    let factors: Vec<_> = fields.iter().map(|(_, item)| &item.0).collect();
    let items = product(cx, &factors, RECORD_SIZE, |keys| {
        Key::Record(
            fields
                .iter()
                .map(|(name, _)| name.clone())
                .zip(keys)
                .collect(),
        )
    })?;
    Ok(Some(Atom(items)))
}

/// `[f : S, ...]` (`RecordSet`): a set with one candidate per combination of
/// the fields' candidates. Its enumeration is unique when no field set's
/// enumeration is unproved.
///
/// # Errors
///
/// [`Error::NeedsValuePermutation`] under a configured symmetry; a refusal
/// of a duplicate field, of a field whose value is not a set and of more
/// than [`ALTERNATIVES`] candidates; a field's refusal; a stop.
pub fn record_set(
    cx: &mut Cx<'_>,
    fields: &[Field],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let sorted = ordered_fields(cx, fields)?;
    if empty_product(cx, sorted.iter().map(|field| field.value), env, assigned)? {
        return Ok(Members::new([], Enumeration::Unique).into());
    }
    let (names, values) = field_values(cx, &sorted, env, assigned)?;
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
        return Ok(Value::RecordSpace(Rc::new(RecordSpace(fields))));
    }
    combinations(cx, &names, &values)
}

/// Expand a record alphabet when an operation needs one key per record.
/// A variable holding one record keeps the fieldwise layout, including
/// large powersets that cannot be enumerated as individual records.
pub(crate) fn record_choices(cx: &mut Cx<'_>, space: &Value) -> Result<Option<Value>, Error> {
    let Value::RecordSpace(record) = space else {
        return Ok(None);
    };
    if !record.0.iter().all(|(_, value)| {
        matches!(
            value,
            Value::Members(_) | Value::PowerSet(_) | Value::FunctionSpace(_)
        )
    }) {
        return Ok(None);
    }
    let mut names = Vec::with_capacity(record.0.len());
    let mut values = Vec::with_capacity(record.0.len());
    for (name, field) in &record.0 {
        let Key::Str(name) = name else {
            return Ok(None);
        };
        names.push(name.clone());
        values.push(match field {
            Value::PowerSet(power) => ops::subset_choices(cx, &power.domain)?,
            Value::FunctionSpace(function) => {
                let Some(tuples) = function_choices(cx, function)? else {
                    return Ok(None);
                };
                tuples.into()
            }
            other => other.clone(),
        });
    }
    combinations(cx, &names, &values).map(Some)
}

pub(super) fn combinations(
    cx: &mut Cx<'_>,
    names: &[String],
    values: &[Value],
) -> Result<Value, Error> {
    let mut sets = Vec::with_capacity(values.len());
    for value in values {
        match value {
            Value::Members(set) => sets.push(set.clone()),
            _ => return Err(not_scalar()),
        }
    }
    let factors: Vec<_> = sets.iter().map(|set| &set.items).collect();
    let items = product(cx, &factors, RECORD_SIZE, |keys| {
        Key::Record(names.iter().cloned().zip(keys).collect())
    })?;
    let enumeration = if sets
        .iter()
        .all(|set| set.enumeration != Enumeration::Unproved)
    {
        Enumeration::Unique
    } else {
        Enumeration::Unproved
    };
    let mut result = Members::new(items, enumeration);
    if cx.model.doc.profile == Profile::Tlc && result.items.is_empty() {
        let empty = EmptyProduct {
            fields: Some(names.into()),
            factors: sets.into(),
        };
        result.empty_products = vec![(cx.manager.constant(true), empty)];
    }
    Ok(result.into())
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
    if let Value::Sparse(map) = &records {
        let lacks = format!("record lacks field {field}");
        return super::sparse::entry(cx, map, &Key::Str(field.to_owned()), &lacks);
    }
    let Value::Atom(records) = records else {
        return Err(Error::refusal("field selection on a non-record"));
    };
    let mut result: OrderedMap<Key, Bdd> = OrderedMap::new();
    cx.limits.reading(&records.0)?;
    for (key, guard) in records.0.iter() {
        if key.is_padding() {
            continue;
        }
        let Key::Record(fields) = key else {
            ops::partial(cx, guard, "field selection outside a finite record domain")?;
            continue;
        };
        // Python's `dict(record[1])[field]`: the last entry of the name wins.
        let Some((_, chosen)) = fields.iter().rev().find(|(name, _)| name == field) else {
            ops::partial(cx, guard, &format!("record lacks field {field}"))?;
            continue;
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

/// Use the same message keys in a tuple or an append as in a set.
/// Other functions keep their representation for the positional checks.
pub(super) fn message_item(cx: &mut Cx<'_>, value: Value) -> Result<Value, Error> {
    if let Value::Function(fields) = &value
        && let Some(record) = record_element(cx, fields)?
    {
        return Ok(record);
    }
    Ok(value)
}

/// `<<e, ...>>` (`Tuple`): a scalar with one alternative per combination
/// of the components' alternatives. A Boolean component is a
/// Boolean-valued scalar, as in a set. A tuple with a set component
/// keeps its positions instead of flattening that set into a scalar.
///
/// # Errors
///
/// [`Error::NeedsValuePermutation`] under a configured symmetry; a refusal
/// of a component that is not a scalar and of more than [`ALTERNATIVES`]
/// alternatives; a component's refusal; a stop.
pub fn tuple(
    cx: &mut Cx<'_>,
    items: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    require_index_permutation(
        cx.model.doc.symmetry.is_none(),
        "symmetry on tuple-valued finite domains",
    )?;
    let mut values = Vec::with_capacity(items.len());
    for &item in items {
        let value = eval::eval(cx, item, env, assigned)?;
        let mut value = message_item(cx, value)?;
        if let Value::Bool(function) = &value {
            value = ops::boolean_atom(cx, function)?;
        }
        // A nested function on 1..n denotes the tuple of its values.
        // Keep the same checks on domain, symmetry and product size as
        // a sequence operator applied to this component.
        let value = tuple_of(cx, value)?;
        values.push(super::structural::whole(cx, &value)?);
    }
    // Keep a set in its position, preserving membership conditions and
    // the TLC profile's Cartesian-product check through projection.
    if values
        .iter()
        .any(|value| matches!(value, Value::Members(_)))
        && values
            .iter()
            .all(|value| matches!(value, Value::Atom(_) | Value::Members(_)))
    {
        return super::structural::fixed(cx, values);
    }
    let mut factors = Vec::with_capacity(values.len());
    for value in &values {
        match value {
            Value::Atom(atom) => factors.push(&atom.0),
            _ => {
                return Err(Error::refusal(
                    "tuple components must have finite scalar values",
                ));
            }
        }
    }
    let items = product(cx, &factors, TUPLE_SIZE, Key::Tuple)?;
    Ok(Atom(items).into())
}

/// `S \X T \X ...` (`Cartesian`): the set of tuples with one candidate per
/// combination of the factors' candidates. Its enumeration is unique when
/// no factor's enumeration is unproved.
///
/// # Errors
///
/// [`Error::NeedsValuePermutation`] under a configured symmetry; a refusal
/// of a factor that is not a set and of more than [`ALTERNATIVES`]
/// candidates; a factor's refusal; a stop.
pub fn cartesian(
    cx: &mut Cx<'_>,
    items: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    require_index_permutation(
        cx.model.doc.symmetry.is_none(),
        "symmetry on tuple-valued finite domains",
    )?;
    if empty_product(cx, items.iter().copied(), env, assigned)? {
        return Ok(Members::new([], Enumeration::Unique).into());
    }
    let mut values = Vec::with_capacity(items.len());
    let mut deferred = None;
    for &item in items {
        if let Some(set) = super::core::local_literal(cx, item, env, assigned)? {
            if let Err(error) = ops::comparable_elements(&[&set.items]) {
                deferred = Some(error);
            }
            values.push(set.into());
        } else {
            values.push(eval::eval(cx, item, env, assigned)?);
        }
    }
    product_with_check(cx, &values, deferred)
}

/// Assemble a product after its operands have been evaluated.
pub(super) fn cartesian_values(cx: &mut Cx<'_>, values: &[Value]) -> Result<Value, Error> {
    product_with_check(cx, values, None)
}

fn product_with_check(
    cx: &mut Cx<'_>,
    values: &[Value],
    deferred: Option<Error>,
) -> Result<Value, Error> {
    let default = cx.model.doc.profile == Profile::Default;
    let mut sets = Vec::with_capacity(values.len());
    // Where every factor so far has a member.
    let mut open = cx.manager.constant(true);
    for value in values {
        if let Value::Members(set) = listed_factor(cx, value)? {
            let present = set_shape::present(cx, &set)?;
            open = cx.manager.and(&open, &present)?;
            sets.push(set);
        } else if default {
            // A factor after an empty one need not be a set (D-062), as TLC
            // stops at the first empty factor when it lists a product.
            ops::partial(cx, &open, NON_SET)?;
        } else {
            return Err(Error::refusal(NON_SET));
        }
    }
    if sets.len() < values.len() {
        return Ok(Members::new([], Enumeration::Unique).into());
    }
    if let Some(error) = deferred {
        // Only a proved empty product can ignore comparisons inside
        // a factor. The other factors have all been evaluated above.
        if default
            && sets
                .iter()
                .any(|set| set.items.values().all(|when| cx.manager.is_false(when)))
        {
            return Ok(Members::new([], Enumeration::Unique).into());
        }
        return Err(error);
    }
    let factors: Vec<_> = sets.iter().map(|set| &set.items).collect();
    let items = product(cx, &factors, TUPLE_SIZE, Key::Tuple)?;
    let enumeration = if sets
        .iter()
        .all(|set| set.enumeration != Enumeration::Unproved)
    {
        Enumeration::Unique
    } else {
        Enumeration::Unproved
    };
    let mut result = Members::new(items, enumeration);
    if cx.model.doc.profile == Profile::Tlc {
        let always = cx.manager.constant(true);
        if result.items.is_empty() {
            let empty = EmptyProduct {
                fields: None,
                factors: sets.into(),
            };
            result.empty_products = vec![(always.clone(), empty)];
        }
        result.tuple_required = Some(always);
    }
    Ok(result.into())
}

/// A factor by its members. A powerset, function set or set of compound
/// records is listed under the limit of a finite binder.
fn listed_factor(cx: &mut Cx<'_>, value: &Value) -> Result<Value, Error> {
    Ok(match value {
        Value::PowerSet(power) => ops::subset_choices(cx, &power.domain)?,
        Value::FunctionSpace(space) => match function_tuples(cx, space)? {
            Some(tuples) => tuples.into(),
            None => value.clone(),
        },
        Value::RecordSpace(_) => record_choices(cx, value)?.unwrap_or_else(|| value.clone()),
        _ => value.clone(),
    })
}

/// Where a selected set still requires a tuple for membership. A product
/// and an ordinary set can have identical members, including none.
pub(crate) fn selected_product(
    cx: &mut Cx<'_>,
    cond: &Bdd,
    a: &Members,
    b: &Members,
) -> Result<Option<Bdd>, Error> {
    if a.tuple_required.is_none() && b.tuple_required.is_none() {
        return Ok(None);
    }
    let absent = cx.manager.constant(false);
    let left = a.tuple_required.as_ref().unwrap_or(&absent);
    let right = b.tuple_required.as_ref().unwrap_or(&absent);
    let product = cx.manager.ite(cond, left, right)?;
    Ok((!cx.manager.is_false(&product)).then_some(product))
}

/// The products and record sets without a member that a selected set can be.
pub(crate) fn selected_empty_products(
    cx: &mut Cx<'_>,
    cond: &Bdd,
    a: &Members,
    b: &Members,
) -> Result<Vec<(Bdd, EmptyProduct)>, Error> {
    if a.empty_products.is_empty() && b.empty_products.is_empty() {
        return Ok(Vec::new());
    }
    let other = cx.manager.not(cond)?;
    let mut products = Vec::new();
    for (branch, set) in [(cond, a), (&other, b)] {
        for (when, product) in &set.empty_products {
            let when = cx.manager.and(branch, when)?;
            if !cx.manager.is_false(&when) {
                products.push((when, product.clone()));
            }
        }
    }
    Ok(products)
}

/// The comparisons TLC makes when it looks for each member of `set` in a
/// product or record set without a member.
pub(crate) fn check_empty_product_members(
    cx: &mut Cx<'_>,
    set: &Members,
    product: &Rc<Members>,
) -> Result<(), Error> {
    if product.empty_products.is_empty() {
        return Ok(());
    }
    let product = Value::Members(product.clone());
    for (key, when) in set.items.iter() {
        if key.is_padding() || cx.manager.is_false(when) {
            continue;
        }
        let member = ops::bound_value(cx, key)?;
        ops::narrowed(cx, when, |cx| check_product_member(cx, &member, &product))?;
    }
    Ok(())
}

/// Whether `item` is in one factor of an empty product. A comparison
/// without an answer refuses where TLC reaches it.
fn factor_member(cx: &mut Cx<'_>, item: &Value, factor: &Rc<Members>) -> Result<Bdd, Error> {
    let factor = Value::Members(factor.clone());
    match cx.nested(|cx| ops::contains(cx, item, &factor)) {
        Err(Error::Refusal(reason)) => {
            let here = cx.manager.constant(true);
            ops::partial(cx, &here, &reason)?;
            Ok(cx.manager.constant(false))
        }
        decided => decided,
    }
}

/// TLC compares a tuple with the factors of a product from the left, up to
/// the first component outside its factor, even when the product is empty.
fn check_components(cx: &mut Cx<'_>, value: &Value, factors: &[Rc<Members>]) -> Result<(), Error> {
    let tuples;
    let value = if let Value::Atom(atom) = value {
        tuples = Value::from(
            atom.0
                .iter()
                .filter(|(key, _)| matches!(key, Key::Tuple(_)))
                .map(|(key, when)| (key.clone(), when.clone()))
                .collect::<Atom>(),
        );
        &tuples
    } else {
        value
    };
    super::sequences::membership(cx, value, Some(factors.len()), &mut |cx, index, item| {
        let factor = factors
            .get(index)
            .ok_or_else(|| Error::Bug("a component past the product".to_owned()))?;
        factor_member(cx, item, factor)
    })?;
    Ok(())
}

/// TLC compares the fields of a record with an empty record set that has the
/// same fields. Its field order is its own, so every field is compared.
fn check_fields(
    cx: &mut Cx<'_>,
    value: &Value,
    names: &[String],
    factors: &[Rc<Members>],
) -> Result<(), Error> {
    match value {
        Value::Atom(atom) => {
            for (key, when) in atom.0.iter() {
                let Key::Record(fields) = key else {
                    continue;
                };
                if fields.len() != names.len()
                    || !fields.iter().all(|(name, _)| names.contains(name))
                {
                    continue;
                }
                for (name, factor) in names.iter().zip(factors) {
                    if let Some((_, item)) = fields.iter().find(|(field, _)| field == name) {
                        let item = ops::bound_value(cx, item)?;
                        ops::narrowed(cx, when, |cx| factor_member(cx, &item, factor))?;
                    }
                }
            }
        }
        Value::Function(function)
            if function.0.len() == names.len()
                && function
                    .0
                    .keys()
                    .all(|key| matches!(key, Key::Str(name) if names.contains(name))) =>
        {
            for (name, factor) in names.iter().zip(factors) {
                if let Some(item) = function.0.get(&Key::Str(name.clone())) {
                    factor_member(cx, item, factor)?;
                }
            }
        }
        _ => {}
    }
    Ok(())
}

/// TLC checks the candidate before looking at any member of a Cartesian
/// product. An untyped model value simply lies outside the product. It
/// compares the components with the factors even when there is no member.
pub(crate) fn check_product_member(
    cx: &mut Cx<'_>,
    value: &Value,
    space: &Value,
) -> Result<(), Error> {
    let Value::Members(set) = space else {
        return Ok(());
    };
    if let Some(product) = &set.tuple_required {
        check_tuple(cx, value, product)?;
    }
    for (when, empty) in &set.empty_products {
        ops::narrowed(cx, when, |cx| match &empty.fields {
            Some(names) => check_fields(cx, value, names, &empty.factors),
            None if matches!(
                value,
                Value::Atom(_) | Value::Sequence(_) | Value::Function(_)
            ) =>
            {
                check_components(cx, value, &empty.factors)
            }
            None => Ok(()),
        })?;
    }
    Ok(())
}

/// Refuses a candidate that is not a tuple where the set is a `product`.
fn check_tuple(cx: &mut Cx<'_>, value: &Value, product: &Bdd) -> Result<(), Error> {
    const NON_TUPLE: &str = "Cartesian product membership of a non-tuple";
    match value {
        Value::Atom(atom) => {
            for (key, when) in atom.0.iter() {
                if !matches!(key, Key::Tuple(_) | Key::Padding(_))
                    && !matches!(key, Key::Model(name) if ops::model_type(name).is_none())
                {
                    let bad = cx.manager.and(product, when)?;
                    ops::partial(cx, &bad, NON_TUPLE)?;
                }
            }
        }
        Value::Sequence(_) => {}
        Value::Function(f) if indices(f.0.keys()).is_some() => {}
        _ => ops::partial(cx, product, NON_TUPLE)?,
    }
    Ok(())
}

/// `t[i]` or `r["f"]` on a scalar (`FcnApply`): the `i`th component of each
/// tuple alternative, or the field of each record alternative, under the disjunction of the conditions of the tuples that
/// give it. Padding alternatives are skipped.
///
/// # Errors
///
/// A refusal of an alternative that is neither a tuple nor a record
/// (`function application`), and of an index outside an alternative's domain.
pub fn component(cx: &mut Cx<'_>, tuples: &Atom, index: &Key) -> Result<Value, Error> {
    let mut result: OrderedMap<Key, Bdd> = OrderedMap::new();
    cx.limits.reading(&tuples.0)?;
    for (key, guard) in tuples.0.iter() {
        if key.is_padding() {
            continue;
        }
        let chosen = match (key, index) {
            (Key::Tuple(components), Key::Int(position)) => usize::try_from(*position)
                .ok()
                .and_then(|position| position.checked_sub(1))
                .and_then(|position| components.get(position)),
            // A record is the function on its field names.
            (Key::Record(fields), Key::Str(name)) => fields
                .iter()
                .rev()
                .find(|(field, _)| field == name)
                .map(|(_, member)| member),
            (Key::Tuple(_) | Key::Record(_), _) => None,
            _ => {
                ops::partial(cx, guard, "function application")?;
                continue;
            }
        };
        let Some(chosen) = chosen else {
            ops::partial(cx, guard, "index outside finite function domain")?;
            continue;
        };
        let joined = match result.get(chosen) {
            Some(before) => cx.manager.or(before, guard)?,
            None => guard.clone(),
        };
        result.insert(chosen.clone(), joined);
    }
    Ok(Atom(result).into())
}

/// A message key stores a positional function as one tuple. Restore
/// its domain and members to check it against a function field without
/// enumerating the field's entire function space.
pub(crate) fn field_membership(
    cx: &mut Cx<'_>,
    member: &Value,
    field: &Value,
) -> Result<Bdd, Error> {
    if let (Value::Atom(atom), Value::FunctionSpace(_)) = (member, field) {
        let mut alternatives = atom.0.iter();
        if let (Some((Key::Tuple(items), guard)), None) = (alternatives.next(), alternatives.next())
            && cx.manager.is_true(guard)
        {
            let mut function = Function::default();
            for (index, key) in items.iter().enumerate() {
                let position = i64::try_from(index + 1)
                    .map_err(|_| Error::Bug("a tuple longer than the integer range".to_owned()))?;
                function.0.insert(Key::Int(position), ops::atom(cx, key)?);
            }
            return ops::contains(cx, &function.into(), field);
        }
    }
    ops::contains(cx, member, field)
}

/// Whether `function` is on integers other than `1..n`, as `[i \in 0..2 |->
/// 0]` is. It equals no tuple then, not even `<<>>`: their domains differ.
pub(crate) fn never_tuple(function: &Function) -> bool {
    function.0.keys().all(|key| matches!(key, Key::Int(_))) && indices(function.0.keys()).is_none()
}

/// The length `n` of a domain whose keys are exactly the integers `1..n`
/// (`0` for the empty domain), or `None`.
pub(crate) fn indices<'k>(keys: impl Iterator<Item = &'k Key>) -> Option<usize> {
    let mut seen = Vec::new();
    for key in keys {
        let Key::Int(index) = key else {
            return None;
        };
        seen.push(usize::try_from(*index).ok()?);
    }
    seen.sort_unstable();
    seen.iter()
        .enumerate()
        .all(|(position, &index)| index == position + 1)
        .then_some(seen.len())
}

/// A function on `1..n` as the scalar of its tuples, which is the same
/// TLA+ value: a tuple is a function on `1..n`, and the function with an
/// empty domain is `<<>>`. One alternative per combination of the values'
/// alternatives, as [`tuple()`] builds it. `None`, leaving the function as it
/// is, when the domain is not `1..n`, a value is not a scalar, or a
/// symmetry is configured.
///
/// # Errors
///
/// A refusal of more than [`ALTERNATIVES`] alternatives; a stop.
pub fn function_tuple(cx: &mut Cx<'_>, function: &Function) -> Result<Option<Atom>, Error> {
    if cx.model.doc.symmetry.is_some() {
        return Ok(None);
    }
    let Some(length) = indices(function.0.keys()) else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(length);
    for position in 1..=length {
        let index = Key::Int(
            i64::try_from(position)
                .map_err(|_| Error::Bug("a tuple longer than the integer range".to_owned()))?,
        );
        let Some(value) = function.0.get(&index) else {
            return Err(Error::Bug("a function on 1..n lost an index".to_owned()));
        };
        let value = match value {
            Value::Bool(truth) => ops::boolean_atom(cx, truth)?,
            other => super::structural::whole(cx, other)?,
        };
        let Value::Atom(atom) = value else {
            return Ok(None);
        };
        values.push(atom);
    }
    let factors: Vec<_> = values.iter().map(|atom| &atom.0).collect();
    Ok(Some(Atom(product(cx, &factors, TUPLE_SIZE, Key::Tuple)?)))
}

/// `value` with a function on `1..n` read as its tuples
/// ([`function_tuple`]); any other value as it is.
///
/// # Errors
///
/// Those of [`function_tuple`].
pub fn tuple_of(cx: &mut Cx<'_>, value: Value) -> Result<Value, Error> {
    let Value::Function(function) = &value else {
        return Ok(value);
    };
    Ok(match function_tuple(cx, function)? {
        Some(tuples) => tuples.into(),
        None => value,
    })
}

/// `value` as [`tuple_of`] reads it, with functions on `1..n` among its
/// values read as tuples first, so that it can be an element of a set.
///
/// # Errors
///
/// Those of [`function_tuple`].
pub(crate) fn tuple_element(cx: &mut Cx<'_>, value: Value) -> Result<Value, Error> {
    let Value::Function(function) = &value else {
        return Ok(value);
    };
    if indices(function.0.keys()).is_none()
        || !function
            .0
            .values()
            .any(|member| matches!(member, Value::Function(_)))
    {
        return tuple_of(cx, value);
    }
    let mut members = OrderedMap::new();
    for (key, member) in function.0.iter() {
        let member = cx.nested(|cx| tuple_element(cx, member.clone()))?;
        members.insert(key.clone(), member);
    }
    Ok(match function_tuple(cx, &Function(members))? {
        Some(tuples) => tuples.into(),
        None => value,
    })
}

/// Whether `function` equals the tuple `atom` holds, compared position by
/// position because some of its values are functions themselves. `None` when
/// none is, when the function is not on `1..n`, or when an alternative of
/// `atom` is not a tuple.
///
/// # Errors
///
/// The refusals of comparing positions, or a stop.
pub(crate) fn same_tuple(
    cx: &mut Cx<'_>,
    function: &Function,
    atom: &std::rc::Rc<Atom>,
) -> Result<Option<Bdd>, Error> {
    let nested = function
        .0
        .values()
        .any(|member| matches!(member, Value::Function(_)));
    if !nested || cx.model.doc.symmetry.is_some() || indices(function.0.keys()).is_none() {
        return Ok(None);
    }
    let Some(tuples) = super::structural::as_sequence(cx, &Value::Atom(atom.clone()))? else {
        return Ok(None);
    };
    super::structural::same_function(cx, &tuples, function).map(Some)
}

/// `[1..n -> S]` as the set of tuples of members of `S`, which are the
/// same TLA+ values: `None` unless the domain is exactly `1..n` under every
/// state, the codomain is a finite set and no symmetry is configured. A
/// member of `S` under a condition is a component under that condition.
/// The enumeration is unique unless the codomain's is unproved.
///
/// # Errors
///
/// A refusal of more than [`ALTERNATIVES`] tuples; a stop.
pub fn function_tuples(cx: &mut Cx<'_>, space: &FunctionSpace) -> Result<Option<Members>, Error> {
    if cx.model.doc.symmetry.is_some() {
        return Ok(None);
    }
    let (Value::Members(domain), Value::Members(codomain)) = (&space.domain, &space.codomain)
    else {
        return Ok(None);
    };
    if !domain.items.values().all(|when| cx.manager.is_true(when)) {
        return Ok(None);
    }
    let Some(length) = indices(domain.items.keys()) else {
        return Ok(None);
    };
    let factors = vec![&codomain.items; length];
    let items = product(cx, &factors, TUPLE_SIZE, Key::Tuple)?;
    let enumeration = if codomain.enumeration == Enumeration::Unproved {
        Enumeration::Unproved
    } else {
        Enumeration::Unique
    };
    Ok(Some(Members::new(items, enumeration)))
}

/// `set` without the spare layout codes among its candidates, which are
/// members only in states that no search reaches.
///
/// # Errors
///
/// A refusal of a spare code that is a member in a valid state; a stop.
pub(super) fn without_spares(cx: &mut Cx<'_>, set: &Members) -> Result<Members, Error> {
    let mut items = OrderedMap::new();
    for (key, when) in set.items.iter() {
        if !key.holds_padding() {
            items.insert(key.clone(), when.clone());
        } else if !cx.manager.is_false(when) {
            let legal = crate::branches::legal_codes(cx)?;
            let valid = cx.manager.and(when, &legal)?;
            require(
                cx.manager.is_false(&valid),
                "a set of functions over a spare layout code",
            )?;
        }
    }
    Ok(Members::new(items, set.enumeration))
}

/// The members of `[1..n -> S]` as [`function_tuples`] gives them, where `n`
/// and `S` can depend on the state: the tuples of each length that `n` can
/// have, in the states in which it has that length. `None` where some state
/// gives another domain than `1..n`, `S` has no finite list of members, or a
/// symmetry is configured.
///
/// # Errors
///
/// The refusals of listing `S` and of more than [`ALTERNATIVES`] tuples; a
/// stop.
pub(super) fn function_choices(
    cx: &mut Cx<'_>,
    space: &FunctionSpace,
) -> Result<Option<Members>, Error> {
    if cx.model.doc.symmetry.is_some() {
        return Ok(None);
    }
    let Value::Members(domain) = &space.domain else {
        return Ok(None);
    };
    let domain = without_spares(cx, domain)?;
    let Some(longest) = indices(domain.items.keys()) else {
        return Ok(None);
    };
    let mut present = Vec::with_capacity(longest);
    for index in 1..=longest {
        let index = i64::try_from(index).map_err(|_| Error::refusal(TUPLE_SIZE))?;
        let Some(when) = domain.items.get(&Key::Int(index)) else {
            return Ok(None);
        };
        present.push(when.clone());
    }
    let codomain = cx.nested(|cx| super::core::binder_domain(cx, space.codomain.clone()))?;
    let Value::Members(codomain) = codomain else {
        return Ok(None);
    };
    let codomain = without_spares(cx, &codomain)?;
    let mut items = OrderedMap::new();
    let mut held = Held::default();
    // Where the domain is 1..n for one of the lengths so far.
    let mut covered = cx.manager.constant(false);
    for length in 0..=longest {
        // 1..length and nothing after it.
        let mut exact = cx.manager.constant(true);
        for (position, when) in present.iter().enumerate() {
            exact = if position < length {
                cx.manager.and(&exact, when)?
            } else {
                let absent = cx.manager.not(when)?;
                cx.manager.and(&exact, &absent)?
            };
        }
        if cx.manager.is_false(&exact) {
            continue;
        }
        covered = cx.manager.or(&covered, &exact)?;
        let factors = vec![&codomain.items; length];
        for (key, member) in product(cx, &factors, TUPLE_SIZE, Key::Tuple)? {
            let guard = cx.manager.and(&member, &exact)?;
            if !cx.manager.is_false(&guard) {
                cx.limits.keep(&mut held, key.components(), TUPLE_SIZE)?;
                items.insert(key, guard);
            }
        }
    }
    if !cx.manager.is_true(&covered) {
        return Ok(None);
    }
    let enumeration = if codomain.enumeration == Enumeration::Unproved {
        Enumeration::Unproved
    } else {
        Enumeration::Unique
    };
    Ok(Some(Members::new(items, enumeration)))
}

/// The refusal of a product factor that is not a set.
const NON_SET: &str = "Cartesian product of a non-set";
/// The size refusals of records and tuples.
pub(crate) const RECORD_SIZE: &str = "record domain exceeds 16384 alternatives";
const SET_FIELD: &str = "set field exceeds 4096 alternatives";
pub(crate) const TUPLE_SIZE: &str = "tuple domain exceeds 16384 alternatives";
/// The refusal text of a field value of the wrong kind.
const NOT_SCALAR: &str = "record fields must have finite scalar values";

/// The refusal of a field value of the wrong kind.
fn not_scalar() -> Error {
    Error::refusal(NOT_SCALAR)
}

/// An empty axis rules out every initial candidate, regardless of equality
/// between members of the other axes. Every member expression still runs.
fn empty_product(
    cx: &mut Cx<'_>,
    axes: impl Iterator<Item = ExprId>,
    env: &Env,
    assigned: &Assigned,
) -> Result<bool, Error> {
    if !cx.model.reading_init || cx.model.doc.profile != Profile::Default {
        return Ok(false);
    }
    let mut factors = Vec::new();
    for axis in axes {
        let Expr::SetEnum(items) = &eval::node(cx.ir, axis)?.expr else {
            return Ok(false);
        };
        factors.push(items);
    }
    if !factors.iter().any(|items| items.is_empty()) {
        return Ok(false);
    }
    for items in factors {
        cx.nested(|cx| {
            for &item in items {
                eval::eval(cx, item, env, assigned)?;
            }
            Ok(())
        })?;
    }
    Ok(true)
}

/// Validate a record before reading any of its fields.
fn ordered_fields<'a>(cx: &Cx<'_>, fields: &'a [Field]) -> Result<Vec<&'a Field>, Error> {
    require_index_permutation(
        cx.model.doc.symmetry.is_none(),
        "symmetry on record-valued finite domains",
    )?;
    // Python's `sorted` by name: stable, and `str` order is code point
    // order, which is the byte order of UTF-8.
    let mut sorted: Vec<&Field> = fields.iter().collect();
    sorted.sort_by(|left, right| left.name.cmp(&right.name));
    require(
        sorted.windows(2).all(|pair| pair[0].name != pair[1].name),
        "duplicate record field",
    )?;
    Ok(sorted)
}

/// Select an inline function without evaluating its body at every key.
/// Constructing the surrounding records still evaluates their other fields.
pub(crate) fn inline_function(
    cx: &mut Cx<'_>,
    mut expr: ExprId,
    path: &[&str],
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<ExprId>, Error> {
    let ir = cx.ir;
    let mut others = Vec::new();
    for &name in path.iter().rev() {
        let Expr::Record(fields) = &eval::node(ir, expr)?.expr else {
            return Ok(None);
        };
        let mut selected = None;
        for field in ordered_fields(cx, fields)? {
            if field.name.as_ref() == name {
                selected = Some(field.value);
            } else {
                others.push(field.value);
            }
        }
        expr = selected.ok_or_else(|| Error::refusal(format!("record lacks field {name}")))?;
    }
    if !matches!(eval::node(ir, expr)?.expr, Expr::FcnCons { .. }) {
        return Ok(None);
    }
    for other in others {
        if let Expr::FcnCons { bounds, .. } = &eval::node(ir, other)?.expr {
            // An unselected function captures its domains here. Its body
            // would only run on application, even if a domain is nonempty.
            for bound in bounds {
                let domain = bound
                    .domain
                    .ok_or_else(|| Error::refusal("unbounded binder"))?;
                let value = dialect::member_domain(cx, domain, env, assigned)?;
                require(
                    matches!(value, Value::Members(_) | Value::PowerSet(_)),
                    "binder over a non-atomic set",
                )?;
            }
        } else {
            eval::eval(cx, other, env, assigned)?;
        }
    }
    Ok(Some(expr))
}

/// The field names in sorted order and their values, evaluated in that
/// order with a structural sequence read as its whole value, after the
/// checks Python makes before evaluating them.
fn fields_of(
    cx: &mut Cx<'_>,
    fields: &[Field],
    env: &Env,
    assigned: &Assigned,
) -> Result<(Vec<String>, Vec<Value>), Error> {
    let sorted = ordered_fields(cx, fields)?;
    field_values(cx, &sorted, env, assigned)
}

fn field_values(
    cx: &mut Cx<'_>,
    sorted: &[&Field],
    env: &Env,
    assigned: &Assigned,
) -> Result<(Vec<String>, Vec<Value>), Error> {
    let names = sorted.iter().map(|field| field.name.to_string()).collect();
    let mut values = Vec::with_capacity(sorted.len());
    for field in sorted {
        // Python's `whole_sequence` per field, so the first field to refuse
        // names the refusal.
        let value = eval::eval(cx, field.value, env, assigned)?;
        values.push(super::structural::whole(cx, &value)?);
    }
    Ok((names, values))
}

/// Every combination of one alternative per factor, the last factor
/// varying fastest (`itertools.product`), under the conjunction of the
/// chosen conditions and keyed by `make` of the chosen keys; combinations
/// whose condition is false are left out.
pub(crate) fn product(
    cx: &mut Cx<'_>,
    factors: &[&OrderedMap<Key, Bdd>],
    too_many: &str,
    make: impl Fn(Vec<Key>) -> Key,
) -> Result<OrderedMap<Key, Bdd>, Error> {
    // `math.prod(len(v) for v in values)`, which counts false alternatives
    // too; saturation keeps the comparison exact.
    let total = factors.iter().fold(1_u128, |total, factor| {
        total.saturating_mul(u128::try_from(factor.len()).unwrap_or(u128::MAX))
    });
    if total > ALTERNATIVES as u128 {
        return large_product(cx, factors, too_many, make);
    }
    let entries: Vec<Vec<(&Key, &Bdd)>> = factors
        .iter()
        .map(|factor| factor.iter().collect())
        .collect();
    let mut result = OrderedMap::new();
    if entries.iter().any(Vec::is_empty) {
        return Ok(result);
    }
    let sizes = sizes(&entries);
    let mut held = Held::default();
    let mut digits = vec![0_usize; entries.len()];
    loop {
        let chosen: Vec<(&Key, &Bdd)> = entries
            .iter()
            .zip(&digits)
            .map(|(entry, &digit)| entry[digit])
            .collect();
        let guard = cx.manager.conjunction(chosen.iter().map(|(_, bit)| *bit))?;
        if !cx.manager.is_false(&guard) {
            cx.limits
                .keep(&mut held, combined(&sizes, &digits), too_many)?;
            let key = make(chosen.iter().map(|(key, _)| (*key).clone()).collect());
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

/// The components of each alternative of each factor.
fn sizes(entries: &[Vec<(&Key, &Bdd)>]) -> Vec<Vec<usize>> {
    entries
        .iter()
        .map(|entry| entry.iter().map(|(key, _)| key.components()).collect())
        .collect()
}

/// The components of the combination `digits` choose, itself included.
fn combined(sizes: &[Vec<usize>], digits: &[usize]) -> usize {
    sizes
        .iter()
        .zip(digits)
        .fold(1, |sum: usize, (sizes, &digit)| {
            sum.saturating_add(sizes[digit])
        })
}

/// [`product`] of more than [`ALTERNATIVES`] combinations, in the same order.
/// It extends a combination only while its condition can hold, so the cost
/// counted is that of the combinations some state has, not of all there are.
fn large_product(
    cx: &mut Cx<'_>,
    factors: &[&OrderedMap<Key, Bdd>],
    too_many: &str,
    make: impl Fn(Vec<Key>) -> Key,
) -> Result<OrderedMap<Key, Bdd>, Error> {
    let mut entries: Vec<Vec<(&Key, &Bdd)>> = Vec::with_capacity(factors.len());
    for factor in factors {
        entries.push(
            factor
                .iter()
                .filter(|(_, when)| !cx.manager.is_false(when))
                .collect(),
        );
    }
    let sizes = sizes(&entries);
    let mut held = Held::large();
    let mut result = OrderedMap::new();
    // The chosen alternative of each factor so far, and the condition of the
    // combination before each.
    let mut digits = vec![0_usize];
    let mut guards = vec![cx.manager.constant(true)];
    while let Some(&digit) = digits.last() {
        let depth = digits.len() - 1;
        let Some(&(_, when)) = entries[depth].get(digit) else {
            digits.pop();
            guards.pop();
            if let Some(before) = digits.last_mut() {
                *before += 1;
            }
            continue;
        };
        cx.limits.large_value(1, too_many)?;
        let guard = cx.manager.and(&guards[depth], when)?;
        if cx.manager.is_false(&guard) {
            digits[depth] += 1;
        } else if depth + 1 < entries.len() {
            digits.push(0);
            guards.push(guard);
        } else {
            cx.limits
                .keep(&mut held, combined(&sizes, &digits), too_many)?;
            let keys = digits
                .iter()
                .zip(&entries)
                .map(|(&digit, entry)| entry[digit].0.clone())
                .collect();
            result.insert(make(keys), guard);
            digits[depth] += 1;
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::{Function, Key, Value, never_tuple};
    use crate::value::Atom;

    #[test]
    fn a_function_on_one_to_n_can_be_a_tuple() {
        let on = |keys: &[Key]| {
            let cells = keys.iter().cloned();
            Function(
                cells
                    .map(|key| (key, Value::from(Atom::default())))
                    .collect(),
            )
        };
        let integers = |keys: &[i64]| on(&keys.iter().copied().map(Key::Int).collect::<Vec<_>>());
        for tuple in [&[][..], &[1], &[2, 1]] {
            assert!(!never_tuple(&integers(tuple)), "{tuple:?}");
        }
        for other in [&[0][..], &[0, 1, 2], &[1, 3], &[2]] {
            assert!(never_tuple(&integers(other)), "{other:?}");
        }
        assert!(!never_tuple(&on(&[Key::Bool(true)])));
    }
}
