//! The members of a set of functions, for a binder that takes them by value.
//!
//! A scalar alternative is a [`Key`], and a function has one only when its
//! domain is `1..n`. `\E`, `\A`, `CHOOSE` and the binders of a set map need no
//! key of a member, so here each function of `[S -> T]` is one value under the
//! condition that it is a member, as TLC lists it. `S` and `T` can depend on
//! the state: a function is then a member where `S` is exactly its domain.
//!
//! `{f \in [S -> T] : P}` is read where it is bound. A leading conjunct
//! `\A x \in S : Q` of `P` that reads `f` as `f[x]` only is decided for each
//! argument and result before the functions are put together, so a result that
//! no function can have there gives none. That is done only when `Q` has a
//! value for every one of them. At the first conjunct without one it stops:
//! a later conjunct would leave out functions for which that one fails.

use std::rc::Rc;

use dive_ir::{
    Arg, Bound, BuiltinOp, DefScope, Expr, ExprId, Ir, JunctionKind, OpRef, QuantKind, Slot,
};

use super::choose::{Met, compare};
use super::comprehension::Checkpoint;
use super::{core, records};
use crate::bdd::Bdd;
use crate::dialect;
use crate::error::{Error, require_index_permutation};
use crate::eval;
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::value::{Enumeration, Function, FunctionSpace, ListedFunction, Members, Value};

/// An argument a function of the set can have.
struct Argument {
    key: Key,
    /// Where it is in the domain; `None` when it always is.
    present: Option<Bdd>,
    /// The results it can have, and where each is one.
    results: Vec<(Key, Bdd)>,
}

/// The members of `{f \in S : P}`, where `domain` is the value of `S`. `None`
/// unless `S` is a set of functions without keys, or a filter of one.
///
/// # Errors
///
/// The refusals of `P`, and those of [`listed`].
pub(super) fn filtered(
    cx: &mut Cx<'_>,
    (bound, domain): (&Bound, &Value),
    pred: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Option<Value>, Error> {
    let Bound {
        vars,
        tuple: false,
        domain: Some(source),
    } = bound
    else {
        return Ok(None);
    };
    let [slot] = **vars else {
        return Ok(None);
    };
    let members = match domain {
        Value::Functions(members) => members.to_vec(),
        Value::FunctionSpace(space) => {
            let Some(mut arguments) = arguments(cx, space)? else {
                return Ok(None);
            };
            let mut tests = Vec::new();
            leading(cx.ir, pred, slot, *source, &mut tests)?;
            for (argument, test) in tests {
                if !narrow(cx, &mut arguments, (slot, argument, test), env, assigned)? {
                    break;
                }
            }
            combined(cx, &arguments)?
        }
        _ => return Ok(None),
    };
    let mut kept = Vec::with_capacity(members.len());
    for member in members {
        let mut scope = env.clone();
        scope.locals.insert(slot, member.value.clone());
        let holds = ops::narrowed(cx, &member.when, |cx| {
            let holds = eval::eval(cx, pred, &scope, assigned)?;
            dialect::boolean(cx, &holds)
        })?;
        let when = cx.manager.and(&member.when, &holds)?;
        if !cx.manager.is_false(&when) {
            kept.push(ListedFunction { when, ..member });
        }
    }
    Ok(Some(Value::Functions(kept.into())))
}

/// `members` as the candidates of a binder's domain, and their values in the
/// same order.
pub(super) fn split(members: &[ListedFunction]) -> (Rc<Members>, Rc<[Value]>) {
    let mut items = OrderedMap::new();
    let mut values = Vec::with_capacity(members.len());
    for member in members {
        items.insert(member.order.clone(), member.when.clone());
        values.push(member.value.clone());
    }
    (
        Rc::new(Members::new(items, Enumeration::Unique)),
        values.into(),
    )
}

/// `set` with one scalar for each member when it lists functions. That tells
/// them apart, so it is enough to count or compare them, not to read one.
pub(crate) fn told_apart(set: &Value) -> Option<Value> {
    match set {
        Value::Functions(members) => Some(Value::Members(split(members).0)),
        _ => None,
    }
}

/// Whether `left = right` where at least one of them lists functions. `None`
/// unless the other one does too, or has no member in any state.
pub(crate) fn same(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Option<Bdd>, Error> {
    let empty = |cx: &Cx<'_>, set: &Value| {
        matches!(set, Value::Members(set)
            if set.items.values().all(|when| cx.manager.is_false(when)))
    };
    let (left, right) = match (told_apart(left), told_apart(right)) {
        (Some(left), Some(right)) => (left, right),
        (Some(left), None) if empty(cx, right) => (left, right.clone()),
        (None, Some(right)) if empty(cx, left) => (left.clone(), right),
        _ => return Ok(None),
    };
    dialect::same(cx, &left, &right).map(Some)
}

/// Whether `value` is one of `members`.
pub(crate) fn contains(
    cx: &mut Cx<'_>,
    value: &Value,
    members: &[ListedFunction],
) -> Result<Bdd, Error> {
    let mut found = cx.manager.constant(false);
    for member in members {
        let equal = ops::narrowed(cx, &member.when, |cx| {
            cx.nested(|cx| dialect::same(cx, value, &member.value))
        })?;
        let equal = cx.manager.and(&member.when, &equal)?;
        found = cx.manager.or(&found, &equal)?;
    }
    Ok(found)
}

/// Whether `key` can be the [`ListedFunction::order`] of a function.
pub(super) fn is_place(key: &Key) -> bool {
    matches!(key, Key::Tuple(parts)
        if matches!(&**parts, [Key::Tuple(domain), Key::Tuple(results)]
            if domain.len() == results.len()))
}

/// The members of `space`. `None` when `T` has no finite list of scalars.
///
/// # Errors
///
/// A request for value permutation under a symmetry; the refusal of more
/// functions than a binder takes; a stop.
pub(super) fn listed(
    cx: &mut Cx<'_>,
    space: &FunctionSpace,
) -> Result<Option<Vec<ListedFunction>>, Error> {
    match arguments(cx, space)? {
        Some(arguments) => combined(cx, &arguments).map(Some),
        None => Ok(None),
    }
}

fn arguments(cx: &mut Cx<'_>, space: &FunctionSpace) -> Result<Option<Vec<Argument>>, Error> {
    let Value::Members(domain) = core::binder_domain(cx, space.domain.clone())? else {
        return Ok(None);
    };
    let Value::Members(range) = cx.nested(|cx| core::binder_domain(cx, space.codomain.clone()))?
    else {
        return Ok(None);
    };
    require_index_permutation(
        cx.model.doc.symmetry.is_none(),
        "symmetry on a set of functions in a binder",
    )?;
    let domain = records::without_spares(cx, &domain)?;
    let range = records::without_spares(cx, &range)?;
    ops::comparable([domain.items.keys()])?;
    ops::comparable([range.items.keys()])?;
    let mut arguments = Vec::with_capacity(domain.items.len());
    for (key, when) in domain.items.iter() {
        if cx.manager.is_false(when) {
            continue;
        }
        let always = cx.manager.is_true(when) || core::always_bound(cx, key, when)?;
        let present = (!always).then(|| when.clone());
        let mut results = Vec::with_capacity(range.items.len());
        for (result, member) in range.items.iter() {
            let when = match &present {
                Some(present) => cx.manager.and(present, member)?,
                None => member.clone(),
            };
            if !cx.manager.is_false(&when) {
                results.push((result.clone(), when));
            }
        }
        arguments.push(Argument {
            key: key.clone(),
            present,
            results,
        });
    }
    let mut met = Met::default();
    arguments.sort_by(|left, right| compare(&left.key, &right.key, &mut met));
    Ok(Some(arguments))
}

/// Every function that takes one result for each argument in its domain.
fn combined(cx: &mut Cx<'_>, arguments: &[Argument]) -> Result<Vec<ListedFunction>, Error> {
    let mut paid = core::BINDING_LIMIT;
    let mut partial: Vec<(Vec<(Key, Key)>, Bdd)> = vec![(Vec::new(), cx.manager.constant(true))];
    for argument in arguments {
        let mut longer = Vec::new();
        for (function, when) in partial {
            cx.manager.check()?;
            let built = longer.len() as u128;
            if built > paid {
                cx.limits.bindings(built)?;
                paid = built.saturating_mul(2);
            }
            if let Some(present) = &argument.present {
                let absent = cx.manager.not(present)?;
                let when = cx.manager.and(&when, &absent)?;
                if !cx.manager.is_false(&when) {
                    longer.push((function.clone(), when));
                }
            }
            for (result, member) in &argument.results {
                let when = cx.manager.and(&when, member)?;
                if !cx.manager.is_false(&when) {
                    let mut function = function.clone();
                    function.push((argument.key.clone(), result.clone()));
                    longer.push((function, when));
                }
            }
        }
        partial = longer;
    }
    let mut members = Vec::with_capacity(partial.len());
    for (function, when) in partial {
        let mut value = OrderedMap::new();
        for (key, result) in &function {
            value.insert(key.clone(), ops::bound_value(cx, result)?);
        }
        let (domain, results) = function.into_iter().unzip();
        members.push(ListedFunction {
            order: Key::Tuple(vec![Key::Tuple(domain), Key::Tuple(results)]),
            value: Function(value).into(),
            when,
        });
    }
    Ok(members)
}

/// The conjuncts `\A x \in S : Q` at the start of `pred` that read `function`
/// as `function[x]` only, where `S` is its domain: `x` and `Q`.
/// `false` once a conjunct of another form is met.
fn leading(
    ir: &Ir,
    pred: ExprId,
    function: Slot,
    space: ExprId,
    out: &mut Vec<(Slot, ExprId)>,
) -> Result<bool, Error> {
    match &eval::node(ir, pred)?.expr {
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => {
            for item in items {
                if !leading(ir, *item, function, space, out)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Expr::Quant {
            kind: QuantKind::Forall,
            bounds,
            body,
        } => {
            let [
                Bound {
                    vars,
                    tuple: false,
                    domain: Some(over),
                },
            ] = &**bounds
            else {
                return Ok(false);
            };
            let [argument] = **vars else {
                return Ok(false);
            };
            if !is_domain(ir, *over, function, space)? || !reads_at(ir, *body, function, argument)?
            {
                return Ok(false);
            }
            out.push((argument, *body));
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// Whether `over` is the domain of `function`, a member of `[S -> T]`: it is
/// `DOMAIN function`, or the same name as `S`.
fn is_domain(ir: &Ir, over: ExprId, function: Slot, space: ExprId) -> Result<bool, Error> {
    if let Expr::Builtin {
        op: BuiltinOp::Domain,
        args,
    } = &eval::node(ir, over)?.expr
        && let [argument] = **args
    {
        return is_local(ir, argument, function);
    }
    let Expr::FcnSet { domain, .. } = &eval::node(ir, space)?.expr else {
        return Ok(false);
    };
    Ok(
        match (&eval::node(ir, over)?.expr, &eval::node(ir, *domain)?.expr) {
            (Expr::Local(left), Expr::Local(right)) => left == right,
            (Expr::Const(left), Expr::Const(right)) => left == right,
            (Expr::Def(left), Expr::Def(right)) => left == right,
            _ => false,
        },
    )
}

fn is_local(ir: &Ir, expr: ExprId, slot: Slot) -> Result<bool, Error> {
    Ok(matches!(
        &eval::node(ir, expr)?.expr,
        Expr::Local(local) if local.up == 0 && local.slot == slot
    ))
}

/// Whether `expr` reads `function` as `function[argument]` only. A definition
/// or an operator that can see this frame counts as another reading.
fn reads_at(ir: &Ir, expr: ExprId, function: Slot, argument: Slot) -> Result<bool, Error> {
    let apart = |op: &OpRef| match op {
        OpRef::Def(def) => matches!(ir.def(*def).scope, DefScope::TopLevel),
        OpRef::Std(_) | OpRef::Builtin(_) | OpRef::Const(_) => true,
        OpRef::Param(_) | OpRef::Subst(_) | OpRef::Unbound(_) => false,
    };
    let node = &eval::node(ir, expr)?.expr;
    let other = match node {
        Expr::FcnApply { fcn, arg }
            if is_local(ir, *fcn, function)? && is_local(ir, *arg, argument)? =>
        {
            return Ok(true);
        }
        Expr::Local(local) => local.up == 0 && local.slot == function,
        Expr::Def(def) => !matches!(ir.def(*def).scope, DefScope::TopLevel),
        Expr::Apply { callee, args } => {
            !apart(callee)
                || args
                    .iter()
                    .any(|arg| matches!(arg, Arg::Op { op, .. } if !apart(op)))
        }
        Expr::Let { .. } | Expr::Subst { .. } | Expr::SubstRef { .. } => true,
        _ => false,
    };
    if other {
        return Ok(false);
    }
    for child in node.children() {
        if !reads_at(ir, child, function, argument)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Keeps of each argument's results those `test` holds of. `false`, with
/// `arguments` as they were, when `test` is refused or has no value for one.
fn narrow(
    cx: &mut Cx<'_>,
    arguments: &mut [Argument],
    (function, argument, test): (Slot, Slot, ExprId),
    env: &Env,
    assigned: &Assigned,
) -> Result<bool, Error> {
    let before = Checkpoint::new(cx);
    let stale = cx.model.stale_reads;
    let read = before.read(cx, |cx| {
        let mut kept = Vec::with_capacity(arguments.len());
        for at in arguments.iter() {
            let mut scope = env.clone();
            let key = ops::bound_value(cx, &at.key)?;
            scope.locals.insert(argument, key);
            let mut results = Vec::with_capacity(at.results.len());
            for (result, when) in &at.results {
                let value = ops::bound_value(cx, result)?;
                let only = Function([(at.key.clone(), value)].into_iter().collect());
                scope.locals.insert(function, only.into());
                let holds = ops::narrowed(cx, when, |cx| {
                    let holds = eval::eval(cx, test, &scope, assigned)?;
                    dialect::boolean(cx, &holds)
                })?;
                let when = cx.manager.and(when, &holds)?;
                if !cx.manager.is_false(&when) {
                    results.push((result.clone(), when));
                }
            }
            kept.push(results);
        }
        Ok(kept)
    });
    if before.rewind_if_partial(cx, &read) {
        cx.model.stale_reads = stale;
        return Ok(false);
    }
    match read {
        Ok(kept) => {
            for (at, results) in arguments.iter_mut().zip(kept) {
                at.results = results;
            }
            Ok(true)
        }
        Err(Error::Refusal(_)) => {
            cx.model.stale_reads = stale;
            Ok(false)
        }
        Err(error) => Err(error),
    }
}
