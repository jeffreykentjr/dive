//! The hook for expression forms the action walk has no arm for: support for
//! one is added here, not in [`super::base`].

use std::rc::Rc;

use dive_ir::{DefScope, Expr, ExprId, Level};

use super::composition::composition;
use super::guard::one_test;
use super::unchanged::unchanged;
use super::{Call, evaluated, names_state, yield_guard};
use crate::bdd::Bdd;
use crate::dialect::{self, Binder, EmitBranch};
use crate::error::{Error, require};
use crate::eval;
use crate::eval::families::recursion;
use crate::model::{Assigned, Cx, Env, Lazy};
use crate::ops;
use crate::value::Value;

/// Walks `expr` as an action, and says whether it did. A form not taken here
/// is read as a guard.
///
/// # Errors
///
/// The walk's errors.
pub(super) fn walk(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    expr: &Expr,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    match expr {
        Expr::Implies(premise, conclusion) => implication(cx, call, *premise, *conclusion, emit),
        Expr::FcnApply { fcn, arg } => application(cx, call, *fcn, *arg, emit),
        Expr::Cdot(first, second) => composition(cx, call, *first, *second, emit),
        Expr::StepBox { action, sub } if !call.init => {
            step_or_unchanged(cx, call, *action, *sub, emit)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// `[A]_v` as a conjunct or disjunct of an action: the witnesses of `A`, then
/// that of `UNCHANGED v`. TLC walks both, so a step that satisfies both counts
/// twice. Once every variable has a value the conjunct is one test, which
/// holds where either does.
fn step_or_unchanged(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    action: ExprId,
    sub: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    if call.action_conjunct && call.assigned.len() == cx.model.names.len() && cx.model.query == 0 {
        let tested = Call {
            expr: action,
            ..call.clone()
        };
        let mut holds = Vec::new();
        let mut test = |_: &mut Cx<'_>, guard, _: &Assigned| {
            holds.push(guard);
            Ok(())
        };
        cx.nested(|cx| dialect::branches(cx, &tested, &mut test))?;
        unchanged(cx, call, sub, &mut test)?;
        let holds = cx.manager.any(&holds)?;
        return emit(cx, holds, call.assigned);
    }
    let taken = Call {
        expr: action,
        action_conjunct: false,
        ..call.clone()
    };
    cx.nested(|cx| dialect::branches(cx, &taken, emit))?;
    unchanged(cx, call, sub, emit)
}

/// A constant definition can remain lazy if an entry of its function
/// is undefined. Probe the whole value with ordinary short-circuiting.
/// On a partial read, undo the probe and walk only the requested entry.
fn computed_value(cx: &mut Cx<'_>, call: &Call<'_>, body: ExprId) -> Result<bool, Error> {
    let saved = std::mem::replace(&mut cx.action_formula, false);
    let result = super::within(cx, call, |cx| {
        eval::comprehension::read_or_defer(cx, body, &Env::default(), call.assigned)
    });
    cx.action_formula = saved;
    Ok(result?.is_some())
}

/// Follow field selectors and lazy bindings to the scope that constructed
/// the function. Each lazy binding captures an earlier environment. Its
/// index expression still belongs to the caller.
fn function_target(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    mut expr: ExprId,
) -> Result<Option<(ExprId, Env, bool)>, Error> {
    let ir = cx.ir;
    let mut env = call.env.clone();
    let mut path = Vec::new();
    while ir.walked(expr).is_none() {
        match &eval::node(ir, expr)?.expr {
            Expr::RecordSelect { record, field } => {
                path.push(field.as_ref());
                expr = *record;
            }
            Expr::Local(local) => {
                let Some(lazy) = env
                    .frame(local.up)
                    .filter(|frame| !frame.locals.contains_key(&local.slot))
                    .and_then(|frame| frame.lazy(local.slot))
                else {
                    return Ok(None);
                };
                expr = lazy.body;
                env = lazy.env.clone();
            }
            _ => break,
        }
    }
    let replacement = ir.walked(expr);
    let def = match (replacement, &eval::node(ir, expr)?.expr) {
        (Some(def), _) => Some(def),
        (_, Expr::Def(def)) => Some(*def),
        _ => None,
    };
    let precomputed = if let Some(def) = def {
        let definition = ir.def(def);
        if definition.std.is_some()
            || !matches!(definition.scope, DefScope::TopLevel)
            || cx.model.overrides.contains_key(&def)
        {
            return Ok(None);
        }
        let precomputed = replacement.is_none()
            && (ir.is_precomputed_function(def)
                || (definition.level == Level::Constant
                    && !names_state(ir, def)
                    && matches!(
                        ir.expr(definition.body),
                        Expr::Record(_) | Expr::FcnCons { .. }
                    )
                    && computed_value(cx, call, definition.body)?));
        expr = definition.body;
        env = Env::default();
        precomputed
    } else {
        false
    };
    let Some(constructor) = super::within(cx, call, |cx| {
        eval::records::inline_function(cx, expr, &path, &env, call.assigned)
    })?
    else {
        return Ok(None);
    };
    Ok(Some((constructor, env, precomputed)))
}

/// `f[e]` for a top-level or inline function while a variable is
/// unassigned. A function computed at start-up is one test, including
/// when an operator argument returns before reading a variable. A name
/// replaced by the configuration gives the definition itself, so TLC
/// walks the body with the argument bound even for a constant function.
fn application(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    fcn: ExprId,
    arg: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    if let Some(function) = recursion::named(cx, fcn, call.env)?
        && matches!(cx.ir.expr(function.body), Expr::RecFcn { .. })
    {
        return recursive(cx, call, &function, arg, emit);
    }
    let ir = cx.ir;
    let replacement = ir.walked(fcn);
    if call.init {
        if replacement.is_none() {
            return Ok(false);
        }
        // Init tests the indexed value once, even when the function body
        // contains several alternatives that hold for this argument.
        return test_application(cx, call, emit);
    }
    let Some((constructor, env, precomputed)) = function_target(cx, call, fcn)? else {
        return Ok(false);
    };
    let Expr::FcnCons { bounds, body } = &eval::node(ir, constructor)?.expr else {
        return Ok(false);
    };
    // A tuple pattern binds several variables but takes one key.
    let arity: usize = bounds
        .iter()
        .map(|bound| if bound.tuple { 1 } else { bound.vars.len() })
        .sum();
    let args = match &eval::node(ir, arg)?.expr {
        _ if arity == 1 => std::slice::from_ref(&arg),
        Expr::Tuple(items) if items.len() == arity => items.as_ref(),
        _ => return Ok(false),
    };
    let mut values = Vec::with_capacity(args.len());
    for &item in args {
        values.push(evaluated(cx, call, item)?);
    }
    let members = matching_keys(cx, call, bounds, &env, &values)?;
    if precomputed {
        // The selected entry is already a Boolean. Its calculation uses
        // ordinary short-circuiting, not the action walk.
        return test_application(cx, call, emit);
    }
    if call.assigned.len() >= cx.model.names.len() {
        yield_guard(cx, call, emit)?;
        return Ok(true);
    }
    for (equal, scope) in &members {
        let walked = Call {
            expr: *body,
            env: scope,
            init: false,
            guard: cx.manager.and(&call.guard, equal)?,
            assigned: call.assigned,
            action_conjunct: call.action_conjunct,
        };
        cx.nested(|cx| dialect::branches(cx, &walked, emit))?;
    }
    Ok(true)
}

/// `f[e]` for a recursive function. TLC never turns one into a table of its
/// values, so in `Init` and `Next` alike it walks the body at the argument,
/// also that of a constant function computed at start-up.
fn recursive(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    function: &Rc<Lazy>,
    arg: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    if !call.init && call.assigned.len() >= cx.model.names.len() {
        yield_guard(cx, call, emit)?;
        return Ok(true);
    }
    let argument = evaluated(cx, call, arg)?;
    let entered = super::within(cx, call, |cx| {
        recursion::enter(cx, function, &argument, call.assigned)
    })?;
    let guard = cx.manager.and(&call.guard, &entered.present)?;
    if cx.manager.is_false(&guard) {
        return Ok(true);
    }
    let walked = Call {
        expr: entered.body,
        env: &entered.env,
        init: call.init,
        guard,
        assigned: call.assigned,
        action_conjunct: call.action_conjunct,
    };
    let result = cx.nested(|cx| dialect::branches(cx, &walked, emit));
    eval::core::named_recursion(cx, &entered.env, result)?;
    Ok(true)
}

/// A single read of an indexed Boolean in value position.
fn test_application(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    let value = evaluated(cx, call, call.expr)?;
    let holds = dialect::boolean(cx, &value)?;
    let active = cx.manager.and(&call.guard, &holds)?;
    emit(cx, active, call.assigned)?;
    Ok(true)
}

/// Each domain key together with its bindings and the states in which
/// it matches the argument. A tuple pattern consumes a single key.
fn matching_keys(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    bounds: &[dive_ir::Bound],
    env: &Env,
    values: &[Value],
) -> Result<Vec<(Bdd, Env)>, Error> {
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
        by_value: false,
    };
    let mut members: Vec<(_, Env)> = Vec::new();
    let mut covered = cx.manager.constant(false);
    super::within(cx, call, |cx| {
        dialect::bindings(
            cx,
            &binder,
            env,
            call.assigned,
            &mut |cx, keys, when, scope| {
                let mut equal = when;
                for (key, value) in keys.iter().zip(values) {
                    let member = ops::bound_value(cx, key)?;
                    let same = dialect::same(cx, &member, value)?;
                    equal = cx.manager.and(&equal, &same)?;
                }
                covered = cx.manager.or(&covered, &equal)?;
                members.push((equal, scope.clone()));
                Ok(())
            },
        )
    })?;
    let outside = cx.manager.not(&covered)?;
    let outside = cx.manager.and(&call.guard, &outside)?;
    let legal = super::legal_codes(cx)?;
    let outside = cx.manager.and(&outside, &legal)?;
    require(
        cx.manager.is_false(&outside),
        "function applied outside its domain",
    )?;
    Ok(members)
}

/// An implication contributes the current witness where the premise is
/// false. Where it holds, visit the conclusion in the original context.
/// In Init even an equality in the conclusion may bind a variable.
fn implication(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    premise: ExprId,
    conclusion: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    if !call.init
        && (call.assigned.len() >= cx.model.names.len()
            || !matches!(
                eval::node(cx.ir, call.expr)?.level,
                Level::Constant | Level::State
            )
            || (!cx.ir.walks_replacement(conclusion)
                && one_test(cx.ir, eval::node(cx.ir, conclusion)?)?))
    {
        return Ok(false);
    }
    let value = evaluated(cx, call, premise)?;
    let holds = dialect::boolean(cx, &value)?;
    let fails = cx.manager.not(&holds)?;
    let vacuous = cx.manager.and(&call.guard, &fails)?;
    if !cx.manager.is_false(&vacuous) {
        emit(cx, vacuous, call.assigned)?;
    }
    let taken = Call {
        expr: conclusion,
        env: call.env,
        init: call.init,
        guard: cx.manager.and(&call.guard, &holds)?,
        assigned: call.assigned,
        action_conjunct: call.action_conjunct,
    };
    if !cx.manager.is_false(&taken.guard) {
        cx.nested(|cx| dialect::branches(cx, &taken, emit))?;
    }
    Ok(true)
}
