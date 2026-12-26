//! The whole-values evaluator.
//!
//! An expression's value is a map from each whole value it can take to the
//! states in which it takes it ([`Choices`]), in the order the Python
//! engine's `dict` builds it; a predicate is a set of states. Operators are
//! lifted over guarded alternatives ([`combine`]): every combination of
//! operand values whose guards meet is computed once, and equal results
//! merge their guards.
//!
//! Ported from `scripts/symbolic/finite_values.py` (`node`, `variable`,
//! `ground`, `combine`, `bindings_for`, `value`, `equal_values`,
//! `total_value`, `predicate`).

use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;

use dive_ir::{Bound, BuiltinOp, DefScope, Expr, ExprId, Ir, JunctionKind, QuantKind, Slot};
use num_bigint::BigInt;

use super::branches::Assigned;
use super::search::State;
use super::value::{self, MAX_RECORDS, WValue};
use crate::bdd::Bdd;
use crate::error::{Error, require};
use crate::input::Profile;
use crate::ordered::OrderedMap;

/// The values an expression takes, each with the states that give it.
pub type Choices = OrderedMap<WValue, Bdd>;

/// The bound variables of an evaluation, by slot.
pub type Env = BTreeMap<Slot, WValue>;

/// Only the current action branch can supply a primed variable. A binder
/// changes local variables without changing which assignments it can read.
#[derive(Clone, Copy)]
pub(super) struct Scope<'a> {
    locals: &'a Env,
    assigned: Option<&'a Assigned>,
}

impl<'a> Scope<'a> {
    fn state(locals: &'a Env) -> Self {
        Self {
            locals,
            assigned: None,
        }
    }

    pub(super) fn action(locals: &'a Env, assigned: &'a Assigned) -> Self {
        Self {
            locals,
            assigned: Some(assigned),
        }
    }
}

/// The node of `expr`, after checking that a definition it uses is a plain
/// top-level one.
///
/// # Errors
///
/// The refusal `unsupported finite-value definition <name>`.
pub fn node(ir: &Ir, expr: ExprId) -> Result<&Expr, Error> {
    let node = ir.expr(expr);
    if let Expr::Def(def) = node {
        let definition = ir.def(*def);
        require(
            definition.scope == DefScope::TopLevel
                && definition.source.is_none()
                && !definition.recursive
                && definition.std.is_none()
                && definition.params.is_empty(),
            &format!("unsupported finite-value definition {}", definition.name),
        )?;
    }
    Ok(node)
}

/// The state variable an unprimed variable reference reads.
///
/// # Errors
///
/// The refusal `expected an unprimed variable`, or [`node`]'s.
pub fn variable(ir: &Ir, expr: ExprId) -> Result<usize, Error> {
    match node(ir, expr)? {
        Expr::Var { var, primed: false } => Ok(var.index()),
        _ => Err(Error::refusal("expected an unprimed variable")),
    }
}

/// The two operands of a binary operator.
///
/// # Errors
///
/// A refusal for any other number; Python fails to unpack them.
pub fn two(args: &[ExprId]) -> Result<(ExprId, ExprId), Error> {
    match args {
        &[left, right] => Ok((left, right)),
        _ => Err(Error::refusal(format!(
            "expected two operands, not {}",
            args.len()
        ))),
    }
}

/// The value of a numeral: Python's `int(digits)`. The TLC profile takes
/// only integers in TLC's range, -2^31 to 2^31 - 1.
///
/// # Errors
///
/// A refusal for text that is not a decimal numeral, and in the TLC profile
/// for a value outside TLC's range.
pub fn number(digits: &str, profile: Profile) -> Result<WValue, Error> {
    let value = digits
        .parse::<BigInt>()
        .map_err(|_| Error::refusal(format!("invalid numeral {digits}")))?;
    if profile == Profile::Tlc && i32::try_from(&value).is_err() {
        return Err(Error::refusal("integer outside the nominal TLC range"));
    }
    Ok(WValue::Int(value))
}

/// Runs `body` one nesting level deeper.
///
/// # Errors
///
/// A refusal when the nesting exceeds the depth limit or the stack the
/// thread allows, or `body`'s error.
pub fn nested<T>(
    model: &mut State,
    body: impl FnOnce(&mut State) -> Result<T, Error>,
) -> Result<T, Error> {
    if model.depth >= model.limits.depth_limit {
        return Err(Error::refusal("expression nesting exceeds the depth limit"));
    }
    let outermost = crate::limits::enter_stack()?;
    model.depth += 1;
    let result = body(model);
    model.depth -= 1;
    crate::limits::leave_stack(outermost);
    result
}

fn single(model: &State, value: WValue) -> Rc<Choices> {
    let mut choices = Choices::new();
    choices.insert(value, model.manager.constant(true));
    Rc::new(choices)
}

/// Lifts `operation` over guarded alternatives: one result per combination
/// of operand values whose guards meet, the last operand varying fastest,
/// equal results merged.
///
/// # Errors
///
/// A stop, or `operation`'s refusal.
pub fn combine(
    model: &mut State,
    operands: &[Rc<Choices>],
    mut operation: impl FnMut(&[&WValue]) -> Result<WValue, Error>,
) -> Result<Choices, Error> {
    let mut result = Choices::new();
    if operands.iter().any(|operand| operand.is_empty()) {
        return Ok(result);
    }
    let mut at = vec![0_usize; operands.len()];
    loop {
        model.manager.check()?;
        let mut guard = model.manager.constant(true);
        let mut values = Vec::with_capacity(operands.len());
        for (operand, &position) in operands.iter().zip(&at) {
            let (value, active) = operand
                .get_index(position)
                .ok_or_else(|| Error::Bug("a combination outside its operand".to_owned()))?;
            guard = model.manager.and(&guard, active)?;
            values.push(value);
        }
        if !model.manager.is_false(&guard) {
            let value = operation(&values)?;
            let merged = match result.get(&value) {
                Some(before) => model.manager.or(before, &guard)?,
                None => guard,
            };
            result.insert(value, merged);
        }
        // The next combination, as itertools.product counts.
        let mut digit = operands.len();
        loop {
            let Some(next) = digit.checked_sub(1) else {
                return Ok(result);
            };
            digit = next;
            at[digit] += 1;
            if at[digit] < operands[digit].len() {
                break;
            }
            at[digit] = 0;
        }
    }
}

/// The bindings of a one-variable existential's domain: each member, in
/// [`Ord`] order, with the states in which the domain holds it.
///
/// # Errors
///
/// The refusals `expected a single existential domain`, `expected a single
/// local variable`, `unbounded or tuple binder` and `quantifier over a
/// non-set`, or [`total_value`]'s.
pub fn bindings_for(
    model: &mut State,
    bounds: &[Bound],
    env: &Env,
) -> Result<Vec<(Bdd, Env)>, Error> {
    read_bindings(model, bounds, Scope::state(env))
}

pub(super) fn read_bindings(
    model: &mut State,
    bounds: &[Bound],
    env: Scope<'_>,
) -> Result<Vec<(Bdd, Env)>, Error> {
    let [bound] = bounds else {
        return Err(Error::refusal("expected a single existential domain"));
    };
    let &[slot] = &*bound.vars else {
        return Err(Error::refusal("expected a single local variable"));
    };
    // A tuple pattern binds the components of each member, not the member.
    if bound.tuple {
        return Err(Error::refusal("unbounded or tuple binder"));
    }
    let domain = bound
        .domain
        .ok_or_else(|| Error::refusal("quantifier without a domain"))?;
    let mut allowed: BTreeMap<WValue, Bdd> = BTreeMap::new();
    let choices = read_total(model, domain, env)?;
    for (set, guard) in choices.iter() {
        let members = set
            .members()
            .ok_or_else(|| Error::refusal("quantifier over a non-set"))?;
        for member in members {
            let merged = match allowed.get(member) {
                Some(before) => model.manager.or(before, guard)?,
                None => guard.clone(),
            };
            allowed.insert(member.clone(), merged);
        }
    }
    Ok(allowed
        .into_iter()
        .map(|(member, guard)| {
            let mut scope = env.locals.clone();
            scope.insert(slot, member);
            (guard, scope)
        })
        .collect())
}

/// The one value `expr` takes in every state.
///
/// # Errors
///
/// The refusal `expected ground value`, or [`value()`]'s.
pub fn ground(model: &mut State, expr: ExprId, env: &Env) -> Result<WValue, Error> {
    read_ground(model, expr, Scope::state(env))
}

pub(super) fn read_ground(
    model: &mut State,
    expr: ExprId,
    env: Scope<'_>,
) -> Result<WValue, Error> {
    let values = read_value(model, expr, env)?;
    match values.get_index(0) {
        Some((only, guard)) if values.len() == 1 && model.manager.is_true(guard) => {
            Ok(only.clone())
        }
        _ => Err(Error::refusal("expected ground value")),
    }
}

/// The value of `expr` under `env`.
///
/// # Errors
///
/// The refusals of `finite_values.py`'s `value`, a stop, or a nesting
/// refusal.
pub fn value(model: &mut State, expr: ExprId, env: &Env) -> Result<Rc<Choices>, Error> {
    read_value(model, expr, Scope::state(env))
}

#[allow(
    clippy::too_many_lines,
    reason = "one function, tag for tag with finite_values.py's value"
)]
pub(super) fn read_value(
    model: &mut State,
    expr: ExprId,
    env: Scope<'_>,
) -> Result<Rc<Choices>, Error> {
    let ir = Arc::clone(&model.ir);
    nested(model, |model| {
        Ok(match node(&ir, expr)? {
            Expr::Num(digits) => single(model, number(digits, model.doc.profile)?),
            Expr::Str(text) => single(model, WValue::from(&**text)),
            Expr::Local(local) => {
                require(local.up == 0, "captured local")?;
                let bound = env
                    .locals
                    .get(&local.slot)
                    .cloned()
                    .ok_or_else(|| Error::refusal("unbound local"))?;
                single(model, bound)
            }
            Expr::Var { var, primed: true } => {
                let index = var.index();
                let assigned = env
                    .assigned
                    .ok_or_else(|| Error::refusal("expected an unprimed variable"))?;
                match assigned.get(&index) {
                    Some(Some(choices)) => Rc::clone(choices),
                    Some(None) => model.values.get(&index).cloned().ok_or_else(|| {
                        Error::Bug("an unchanged variable without a layout value".to_owned())
                    })?,
                    None => {
                        let name = model.names.get(index).cloned().unwrap_or_default();
                        return Err(Error::refusal(format!(
                            "primed read before assignment: {name}"
                        )));
                    }
                }
            }
            Expr::Var { .. } => {
                let index = variable(&ir, expr)?;
                if let Some(reads) = &model.bound_reads {
                    let name = model.names.get(index).cloned().unwrap_or_default();
                    require(
                        reads.contains(&index),
                        &format!("Init reads unbound variable {name}"),
                    )?;
                }
                model
                    .values
                    .get(&index)
                    .cloned()
                    .ok_or_else(|| Error::refusal("nonconstant layout expression"))?
            }
            Expr::Def(def) => read_value(model, ir.def(*def).body, env)?,
            Expr::SetEnum(items) => {
                let operands = operands(model, items, env)?;
                let mut kinds = value::Comparison::default();
                for operand in &operands {
                    kinds.admit(operand.keys())?;
                }
                Rc::new(combine(model, &operands, |items| {
                    Ok(WValue::set(
                        items.iter().map(|&item| item.clone()).collect(),
                    ))
                })?)
            }
            Expr::Builtin { op, args } => {
                require(
                    matches!(
                        op,
                        BuiltinOp::PowerSet
                            | BuiltinOp::SetMinus
                            | BuiltinOp::Cap
                            | BuiltinOp::BigUnion
                    ),
                    &format!("unsupported finite-value operator {op:?}"),
                )?;
                let operands = operands(model, args, env)?;
                let op = *op;
                let result = combine(model, &operands, |values| match (op, values) {
                    (BuiltinOp::PowerSet, &[domain]) => value::powerset(domain),
                    (BuiltinOp::SetMinus, &[left, right]) => value::set_minus(left, right),
                    (BuiltinOp::Cap, &[left, right]) => value::cap(left, right),
                    (BuiltinOp::BigUnion, &[sets]) => value::union_members(sets),
                    _ => Err(Error::refusal(format!(
                        "{op:?} takes another number of operands"
                    ))),
                })?;
                if matches!(op, BuiltinOp::SetMinus | BuiltinOp::Cap) {
                    let mut kinds = value::Comparison::default();
                    for operand in &operands {
                        kinds.admit_members(operand.keys())?;
                    }
                }
                Rc::new(result)
            }
            Expr::Record(fields) | Expr::RecordSet(fields) => {
                let set = matches!(ir.expr(expr), Expr::RecordSet(_));
                let names: Vec<Rc<str>> =
                    fields.iter().map(|field| Rc::from(&*field.name)).collect();
                let values: Vec<ExprId> = fields.iter().map(|field| field.value).collect();
                let operands = operands(model, &values, env)?;
                Rc::new(combine(model, &operands, |values| {
                    if set {
                        space(&names, values)
                    } else {
                        Ok(WValue::record(
                            names
                                .iter()
                                .cloned()
                                .zip(values.iter().map(|&value| value.clone()))
                                .collect(),
                        ))
                    }
                })?)
            }
            Expr::RecordSelect { record, field } => {
                let operand = read_value(model, *record, env)?;
                Rc::new(combine(model, &[operand], |values| {
                    let [record] = values else {
                        return Err(Error::Bug("a selection of one record".to_owned()));
                    };
                    require(
                        matches!(record, WValue::Record(_)),
                        "field selection from a non-record",
                    )?;
                    record
                        .field(field)
                        .cloned()
                        .ok_or_else(|| Error::refusal("missing record field"))
                })?)
            }
            Expr::Except { base, updates } => {
                require(
                    updates.iter().all(|update| update.path.len() == 1),
                    "nested EXCEPT",
                )?;
                let mut fields = Vec::with_capacity(updates.len());
                for update in updates {
                    fields.push(read_ground(model, update.path[0], env)?);
                }
                let mut distinct = fields.clone();
                distinct.sort();
                distinct.dedup();
                require(distinct.len() == fields.len(), "overlapping EXCEPT paths")?;
                let mut operands = vec![read_value(model, *base, env)?];
                for update in updates {
                    operands.push(read_value(model, update.value, env)?);
                }
                Rc::new(combine(model, &operands, |values| {
                    let Some((record, replaced)) = values.split_first() else {
                        return Err(Error::Bug("an EXCEPT without a base".to_owned()));
                    };
                    replace(record, &fields, replaced)
                })?)
            }
            Expr::Case { arms, other } => {
                require(other.is_none(), "unrecognized CASE default")?;
                let mut result = Choices::new();
                let mut covered = model.manager.constant(false);
                for arm in arms {
                    let guard = read_predicate(model, arm.guard, env)?;
                    let overlap = model.manager.and(&guard, &covered)?;
                    require(model.manager.is_false(&overlap), "overlapping CASE guards")?;
                    covered = model.manager.or(&covered, &guard)?;
                    let choices = read_value(model, arm.value, env)?;
                    for (item, active) in choices.iter() {
                        let here = model.manager.and(&guard, active)?;
                        let merged = match result.get(item) {
                            Some(before) => model.manager.or(before, &here)?,
                            None => here,
                        };
                        result.insert(item.clone(), merged);
                    }
                }
                // Missing CASE coverage is a missing RHS value. The action
                // compiler checks that each reachable enabled source has a
                // valid destination.
                Rc::new(result)
            }
            other => {
                return Err(Error::refusal(format!(
                    "unsupported finite value {}",
                    other.tag()
                )));
            }
        })
    })
}

/// The values of `exprs`, in order.
fn operands(
    model: &mut State,
    exprs: &[ExprId],
    env: Scope<'_>,
) -> Result<Vec<Rc<Choices>>, Error> {
    exprs
        .iter()
        .map(|&expr| read_value(model, expr, env))
        .collect()
}

/// The record set with these field domains.
fn space(names: &[Rc<str>], domains: &[&WValue]) -> Result<WValue, Error> {
    let mut members = Vec::with_capacity(domains.len());
    for domain in domains {
        members.push(
            domain
                .members()
                .ok_or_else(|| Error::refusal("record field domain is not a set"))?,
        );
    }
    let size = members
        .iter()
        .try_fold(1_usize, |size, items| size.checked_mul(items.len()));
    require(
        size.is_some_and(|size| size <= MAX_RECORDS),
        "whole-value record domain exceeds 65536 members",
    )?;
    let mut records = Vec::new();
    if members.iter().all(|items| !items.is_empty()) {
        let mut at = vec![0_usize; members.len()];
        loop {
            records.push(WValue::record(
                names
                    .iter()
                    .cloned()
                    .zip(
                        at.iter()
                            .zip(&members)
                            .map(|(&position, items)| items[position].clone()),
                    )
                    .collect(),
            ));
            let mut digit = members.len();
            loop {
                let Some(next) = digit.checked_sub(1) else {
                    return Ok(WValue::set(records));
                };
                digit = next;
                at[digit] += 1;
                if at[digit] < members[digit].len() {
                    break;
                }
                at[digit] = 0;
            }
        }
    }
    Ok(WValue::set(records))
}

/// `record` with each of `fields` replaced by the value beside it.
fn replace(record: &WValue, fields: &[WValue], values: &[&WValue]) -> Result<WValue, Error> {
    let WValue::Record(original) = record else {
        return Err(Error::refusal("EXCEPT on a non-record"));
    };
    let mut names = Vec::with_capacity(fields.len());
    for field in fields {
        match field {
            WValue::Str(name) if original.iter().any(|(known, _)| known == name) => {
                names.push(Rc::clone(name));
            }
            _ => return Err(Error::refusal("missing EXCEPT field")),
        }
    }
    // Python's `dict(record) | dict(zip(fields, values))`: one entry per
    // field name.
    let mut merged: BTreeMap<Rc<str>, WValue> = BTreeMap::new();
    for (name, item) in original.iter() {
        merged.insert(Rc::clone(name), item.clone());
    }
    for (name, &item) in names.into_iter().zip(values) {
        merged.insert(name, item.clone());
    }
    Ok(WValue::record(merged.into_iter().collect()))
}

/// The states in which `left` and `right` take the same value.
///
/// # Errors
///
/// A stop.
pub fn equal_values(model: &mut State, left: &Choices, right: &Choices) -> Result<Bdd, Error> {
    let mut equal = model.manager.constant(false);
    for (item, guard) in left.iter() {
        if let Some(other) = right.get(item) {
            let both = model.manager.and(guard, other)?;
            equal = model.manager.or(&equal, &both)?;
        }
    }
    Ok(equal)
}

/// [`value()`], defined in every valid state.
///
/// # Errors
///
/// The refusal `partial finite value in predicate or quantifier domain`,
/// or [`value()`]'s.
pub fn total_value(model: &mut State, expr: ExprId, env: &Env) -> Result<Rc<Choices>, Error> {
    read_total(model, expr, Scope::state(env))
}

pub(super) fn read_total(
    model: &mut State,
    expr: ExprId,
    env: Scope<'_>,
) -> Result<Rc<Choices>, Error> {
    let choices = read_value(model, expr, env)?;
    let defined = model.manager.any(choices.values())?;
    let undefined = model.manager.not(&defined)?;
    let partial = model.manager.and(&model.valid, &undefined)?;
    require(
        model.manager.is_false(&partial),
        "partial finite value in predicate or quantifier domain",
    )?;
    Ok(choices)
}

/// The states that satisfy the state predicate `expr`.
///
/// # Errors
///
/// The refusals of `finite_values.py`'s `predicate`, a stop, or a
/// nesting refusal.
pub fn predicate(model: &mut State, expr: ExprId) -> Result<Bdd, Error> {
    predicate_in(model, expr, &Env::new())
}

/// [`predicate`] under `env`.
///
/// # Errors
///
/// As [`predicate`].
pub fn predicate_in(model: &mut State, expr: ExprId, env: &Env) -> Result<Bdd, Error> {
    read_predicate(model, expr, Scope::state(env))
}

pub(super) fn read_predicate(
    model: &mut State,
    expr: ExprId,
    env: Scope<'_>,
) -> Result<Bdd, Error> {
    let ir = Arc::clone(&model.ir);
    nested(model, |model| match node(&ir, expr)? {
        Expr::Bool(value) => Ok(model.manager.constant(*value)),
        Expr::Def(def) => read_predicate(model, ir.def(*def).body, env),
        Expr::Not(inner) => {
            let inner = read_predicate(model, *inner, env)?;
            model.manager.not(&inner)
        }
        Expr::Implies(left, right) => {
            let left = read_predicate(model, *left, env)?;
            let not_left = model.manager.not(&left)?;
            let right = read_predicate(model, *right, env)?;
            model.manager.or(&not_left, &right)
        }
        Expr::Junction { kind, items, .. } => {
            let and = *kind == JunctionKind::And;
            let mut result = model.manager.constant(and);
            for &item in items {
                let term = read_predicate(model, item, env)?;
                result = if and {
                    model.manager.and(&result, &term)?
                } else {
                    model.manager.or(&result, &term)?
                };
            }
            Ok(result)
        }
        Expr::Quant { kind, bounds, body } => {
            require(
                *kind == QuantKind::Exists,
                "unsupported predicate quantifier",
            )?;
            let mut result = model.manager.constant(false);
            for (guard, scope) in read_bindings(model, bounds, env)? {
                let holds = read_predicate(
                    model,
                    *body,
                    Scope {
                        locals: &scope,
                        ..env
                    },
                )?;
                let here = model.manager.and(&guard, &holds)?;
                result = model.manager.or(&result, &here)?;
            }
            Ok(result)
        }
        Expr::Builtin { op, args } => builtin(model, &ir, *op, args, env),
        other => Err(Error::refusal(format!(
            "unsupported predicate {}",
            other.tag()
        ))),
    })
}

/// A comparison, membership or subset predicate.
fn builtin(
    model: &mut State,
    ir: &Ir,
    op: BuiltinOp,
    args: &[ExprId],
    env: Scope<'_>,
) -> Result<Bdd, Error> {
    let (lhs, rhs) = two(args)?;
    let left = read_total(model, lhs, env)?;
    if matches!(op, BuiltinOp::Eq | BuiltinOp::Neq) {
        let right = read_total(model, rhs, env)?;
        let mut kinds = value::Comparison::default();
        kinds.admit(left.keys())?;
        kinds.admit(right.keys())?;
        let equal = equal_values(model, &left, &right)?;
        return if op == BuiltinOp::Eq {
            Ok(equal)
        } else {
            model.manager.not(&equal)
        };
    }
    if matches!(op, BuiltinOp::In | BuiltinOp::NotIn)
        && let Expr::SetEnum(items) = node(ir, rhs)?
    {
        // Avoid enumerating the product of several variable-valued members.
        let mut rights = Vec::with_capacity(items.len());
        for &item in items {
            rights.push(read_total(model, item, env)?);
        }
        let mut kinds = value::Comparison::default();
        kinds.admit(left.keys())?;
        for right in &rights {
            kinds.admit(right.keys())?;
        }
        let mut member = model.manager.constant(false);
        for right in &rights {
            let equal = equal_values(model, &left, right)?;
            member = model.manager.or(&member, &equal)?;
        }
        return if op == BuiltinOp::In {
            Ok(member)
        } else {
            model.manager.not(&member)
        };
    }
    require(
        matches!(op, BuiltinOp::In | BuiltinOp::NotIn | BuiltinOp::Subseteq),
        &format!("unrecognized predicate {op:?}"),
    )?;
    let right = read_total(model, rhs, env)?;
    require(
        right.keys().all(|set| set.members().is_some()),
        "membership or subset with a non-set",
    )?;
    let subseteq = op == BuiltinOp::Subseteq;
    if subseteq {
        require(
            left.keys().all(|set| set.members().is_some()),
            "subset with a non-set",
        )?;
    }
    let mut kinds = value::Comparison::default();
    if subseteq {
        kinds.admit_members(left.keys())?;
    } else {
        kinds.admit(left.keys())?;
    }
    kinds.admit_members(right.keys())?;
    let mut result = model.manager.constant(false);
    for (x, a) in left.iter() {
        for (y, b) in right.iter() {
            let holds = if subseteq {
                value::subset(x, y)
            } else {
                y.contains(x)
            };
            if holds {
                model.manager.check()?;
                let both = model.manager.and(a, b)?;
                result = model.manager.or(&result, &both)?;
            }
        }
    }
    if op == BuiltinOp::NotIn {
        model.manager.not(&result)
    } else {
        Ok(result)
    }
}
