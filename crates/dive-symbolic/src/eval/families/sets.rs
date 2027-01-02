//! `UNION` and `IsFiniteSet`.
//!
//! `UNION {a, b}` and `UNION {e : x \in S}` are read as written, so their
//! sets may have members that depend on the state: the result is their
//! `\cup`. Any other operand is a set whose members are sets, each held by
//! the key of its members.

use std::rc::Rc;

use dive_ir::{Arg, BuiltinOp, Expr, ExprId, StdOp};

use super::Taken;
use crate::bdd::Bdd;
use crate::dialect::{self, Binder};
use crate::error::Error;
use crate::eval::{self, records};
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Atom, Enumeration, Members, Value};

/// The value of `op` applied to `args`, if it is one of this family's.
pub(super) fn builtin(
    cx: &mut Cx<'_>,
    op: BuiltinOp,
    args: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Taken {
    match (op, args) {
        (BuiltinOp::BigUnion, &[operand]) => Some(union(cx, operand, env, assigned)),
        _ => None,
    }
}

/// `UNION operand`.
fn union(cx: &mut Cx<'_>, operand: ExprId, env: &Env, assigned: &Assigned) -> Result<Value, Error> {
    let mut result: Option<Members> = None;
    match &eval::node(cx.ir, operand)?.expr {
        Expr::SetEnum(items) => {
            for &item in items {
                let part = eval::eval(cx, item, env, assigned)?;
                // `UNION {S}` is `S`, also where its members are not listed.
                if items.len() == 1
                    && match &part {
                        Value::FunctionSpace(space) => {
                            records::function_tuples(cx, space)?.is_none()
                        }
                        Value::RecordSpace(_) => true,
                        _ => false,
                    }
                {
                    return Ok(part);
                }
                let always = cx.manager.constant(true);
                add(cx, &mut result, part, &always)?;
            }
        }
        Expr::SetMap { expr, bounds } => {
            let element = *expr;
            let binder = Binder {
                bounds,
                multiple: true,
                known_domains: None,
                by_value: true,
            };
            dialect::bindings(cx, &binder, env, assigned, &mut |cx, _, active, scope| {
                if cx.manager.is_false(&active) {
                    return Ok(());
                }
                let part =
                    ops::narrowed(cx, &active, |cx| eval::eval(cx, element, scope, assigned))?;
                add(cx, &mut result, part, &active)
            })?;
        }
        _ => match eval::eval(cx, operand, env, assigned)? {
            // `UNION SUBSET S` is `S`.
            Value::PowerSet(set) => return Ok(set.domain.clone()),
            Value::Members(sets) => {
                for (key, present) in sets.items.iter() {
                    if cx.manager.is_false(present) {
                        continue;
                    }
                    let part = ops::atom(cx, key)?;
                    add(cx, &mut result, part, present)?;
                }
            }
            _ => return Err(Error::refusal(NOT_SETS)),
        },
    }
    let result = result.unwrap_or_else(|| Members::new([], Enumeration::Reducible));
    ops::comparable([result.items.keys()])?;
    Ok(Value::Members(Rc::new(result)))
}

/// The refusal of a `UNION` of something other than a set of finite sets.
const NOT_SETS: &str = "UNION of a value that is not a set of finite sets";

/// Joins the set `part`, there where `present` holds, to `result`, as `\cup`
/// does.
fn add(
    cx: &mut Cx<'_>,
    result: &mut Option<Members>,
    part: Value,
    present: &Bdd,
) -> Result<(), Error> {
    let part = members(cx, part, present)?;
    let mut items = OrderedMap::new();
    for (key, when) in part.items.iter() {
        items.insert(key.clone(), cx.manager.and(present, when)?);
    }
    let part = Members::new(items, part.enumeration);
    let Some(before) = result.take() else {
        *result = Some(part);
        return Ok(());
    };
    // TLC yields each member of a union of built sets once; a lazy part can
    // repeat its own.
    let enumeration = if [before.enumeration, part.enumeration].contains(&Enumeration::Unproved) {
        Enumeration::Unproved
    } else {
        Enumeration::Reducible
    };
    let mut items = before.items;
    for (key, when) in part.items.iter() {
        let joined = match items.get(key) {
            Some(earlier) => cx.manager.or(earlier, when)?,
            None => when.clone(),
        };
        items.insert(key.clone(), joined);
    }
    *result = Some(Members::new(items, enumeration));
    Ok(())
}

/// The members of one of the sets of a `UNION`, which is there where
/// `present` holds: a set, the subsets of a `SUBSET`, the tuples of a
/// function set on `1..n`, or a scalar whose alternatives are sets.
fn members(cx: &mut Cx<'_>, set: Value, present: &Bdd) -> Result<Rc<Members>, Error> {
    match set {
        Value::Members(set) => Ok(set),
        Value::PowerSet(power) => match ops::subset_choices(cx, &power.domain)? {
            Value::Members(set) => Ok(set),
            _ => Err(Error::Bug("subset choices that are no set".to_owned())),
        },
        Value::FunctionSpace(space) => records::function_tuples(cx, &space)?
            .map(Rc::new)
            .ok_or_else(|| Error::refusal(NOT_SETS)),
        Value::Atom(atom) => {
            let mut items: OrderedMap<Key, Bdd> = OrderedMap::new();
            for (key, taken) in atom.0.iter() {
                if key.is_padding() || cx.manager.is_false(taken) {
                    continue;
                }
                let Key::Subset(elements) = key else {
                    let bad = cx.manager.and(present, taken)?;
                    ops::partial(cx, &bad, NOT_SETS)?;
                    continue;
                };
                for element in elements {
                    let joined = match items.get(element) {
                        Some(earlier) => cx.manager.or(earlier, taken)?,
                        None => taken.clone(),
                    };
                    items.insert(element.clone(), joined);
                }
            }
            Ok(Rc::new(Members::new(items, Enumeration::Unique)))
        }
        _ => Err(Error::refusal(NOT_SETS)),
    }
}

/// The value of an application of `op`, if it is one of this family's.
pub(super) fn std_op(
    cx: &mut Cx<'_>,
    op: StdOp,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Taken {
    match (op, args) {
        (StdOp::FiniteSetsIsFiniteSet, [Arg::Expr { expr, .. }]) => {
            Some(is_finite_set(cx, *expr, env, assigned))
        }
        _ => None,
    }
}

/// `IsFiniteSet(S)`, as TLC answers it: FALSE for `Nat`, `Int` and `STRING`,
/// TRUE for every set the layout holds and for a function, tuple or record,
/// and no answer for a Boolean, number, string or model value, where TLC
/// stops.
fn is_finite_set(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    if infinite(cx, set)? {
        return Ok(Value::Bool(cx.manager.constant(false)));
    }
    if eval::core::local_product(cx, set, env, assigned)?.is_some() {
        return Ok(Value::Bool(cx.manager.constant(true)));
    }
    if let Some(finite) = super::set_shape::is_finite(cx, set, env, assigned)? {
        return Ok(Value::Bool(finite));
    }
    let finite = match eval::eval(cx, set, env, assigned)? {
        Value::Members(_)
        | Value::PowerSet(_)
        | Value::FunctionSpace(_)
        | Value::RecordSpace(_)
        | Value::Function(_)
        | Value::Sequence(_) => true,
        Value::Atom(atom) => atom.0.iter().all(|(key, when)| {
            key.is_padding()
                || cx.manager.is_false(when)
                || matches!(key, Key::Subset(_) | Key::Tuple(_) | Key::Record(_))
        }),
        _ => false,
    };
    if !finite {
        return Err(Error::refusal("IsFiniteSet of a value that is not a set"));
    }
    Ok(Value::Bool(cx.manager.constant(true)))
}

/// Whether `set` is written as `STRING`, or as `Nat` or `Int` where the
/// configuration does not give it a value.
fn infinite(cx: &Cx<'_>, set: ExprId) -> Result<bool, Error> {
    Ok(eval::core::integer_set(cx, set)?.is_some()
        || matches!(
            &eval::node(cx.ir, set)?.expr,
            Expr::Builtin {
                op: BuiltinOp::String,
                ..
            }
        ))
}

/// A scalar chosen from a finite family of sets, read as a set. Its
/// alternatives are disjoint, so a member is present on the union of
/// the choices containing it. Keep the key representation for uses such
/// as function indexing and building a set of sets.
pub(crate) fn set_operand(cx: &mut Cx<'_>, value: Value) -> Result<Value, Error> {
    let Value::Atom(atom) = &value else {
        return Ok(value);
    };
    // In a short inferred sequence the guarded read of a later position
    // can have no alternatives yet. In a dead context only, a set consumer
    // can use the empty set until the layout grows to include that read.
    if atom.0.is_empty()
        && cx
            .context
            .as_ref()
            .is_some_and(|guard| cx.manager.is_false(guard))
    {
        return Ok(Members::new([], Enumeration::Unique).into());
    }
    if !atom.0.keys().any(|key| matches!(key, Key::Subset(_)))
        || !atom
            .0
            .keys()
            .all(|key| matches!(key, Key::Subset(_) | Key::Padding(_)))
    {
        return Ok(value);
    }
    project_sets(cx, atom)
}

/// A temporary initialized to an untyped model value can later hold a
/// set. Comparing it with a set is defined in both states. Taking its
/// members is defined only after the assignment.
fn has_model(atom: &Atom) -> bool {
    if atom
        .0
        .keys()
        .any(|key| matches!(key, Key::Model(name) if ops::model_type(name).is_some()))
    {
        return false;
    }
    atom.0.keys().any(|key| matches!(key, Key::Model(_)))
        && atom
            .0
            .keys()
            .all(|key| matches!(key, Key::Model(_) | Key::Subset(_) | Key::Padding(_)))
}

/// A binder domain or operand of a set operation. Record each source
/// where the program tries to enumerate the placeholder itself.
pub(crate) fn required_set(cx: &mut Cx<'_>, value: Value) -> Result<Value, Error> {
    if let Value::Atom(atom) = &value
        && has_model(atom)
        && atom.0.keys().any(|key| matches!(key, Key::Subset(_)))
    {
        for (key, when) in atom.0.iter() {
            if matches!(key, Key::Model(_)) {
                ops::partial(cx, when, "expected a finite set")?;
            }
        }
        return project_sets(cx, atom);
    }
    set_operand(cx, value)
}

fn project_sets(cx: &mut Cx<'_>, atom: &Atom) -> Result<Value, Error> {
    let mut members: OrderedMap<Key, Bdd> = OrderedMap::new();
    for (key, taken) in atom.0.iter() {
        let Key::Subset(elements) = key else {
            continue;
        };
        for element in elements {
            let present = match members.get(element) {
                Some(before) => cx.manager.or(before, taken)?,
                None => taken.clone(),
            };
            members.insert(element.clone(), present);
        }
    }
    Ok(Members::new(members, Enumeration::Unique).into())
}

/// A set read by a subset comparison or a binary set operation. A
/// powerset is enumerated under the same bound as a finite binder.
pub(crate) fn subset_operand(cx: &mut Cx<'_>, value: &Value) -> Result<Value, Error> {
    match value {
        Value::PowerSet(power) => ops::subset_choices(cx, &power.domain),
        other => required_set(cx, other.clone()),
    }
}

/// A comparison or selection can combine an encoded family member
/// with a set represented directly by its membership conditions.
pub(crate) fn align_sets(cx: &mut Cx<'_>, a: Value, b: Value) -> Result<(Value, Value), Error> {
    match (&a, &b) {
        // Keep a model value distinct from the empty set in both
        // comparisons and selections. Only a ground set has one key.
        (Value::Atom(atom), Value::Members(_)) if has_model(atom) => Ok((a, ops::element(cx, b)?)),
        (Value::Members(_), Value::Atom(atom)) if has_model(atom) => Ok((ops::element(cx, a)?, b)),
        (Value::Atom(_), Value::Members(_)) => Ok((set_operand(cx, a)?, b)),
        (Value::Members(_), Value::Atom(_)) => Ok((a, set_operand(cx, b)?)),
        _ => Ok((a, b)),
    }
}
