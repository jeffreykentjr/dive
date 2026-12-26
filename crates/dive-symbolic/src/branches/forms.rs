//! The hook for expression forms the action walk has no arm for: support for
//! one is added here, not in [`super::base`].

use dive_ir::{DefScope, Expr, ExprId, Level};

use super::guard::one_test;
use super::{Call, evaluated, names_state, yield_guard};
use crate::bdd::Bdd;
use crate::dialect::{self, Binder, EmitBranch};
use crate::error::{Error, require};
use crate::eval;
use crate::model::{Cx, Env};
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
        _ => Ok(false),
    }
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
    let ir = cx.ir;
    let replacement = ir.walked(fcn);
    if call.init {
        if replacement.is_none() {
            return Ok(false);
        }
        // Init tests the indexed value once, even when the function body
        // contains several alternatives that hold for this argument.
        let value = evaluated(cx, call, call.expr)?;
        let holds = dialect::boolean(cx, &value)?;
        let active = cx.manager.and(&call.guard, &holds)?;
        emit(cx, active, call.assigned)?;
        return Ok(true);
    }
    let def = match (replacement, &eval::node(ir, fcn)?.expr) {
        (Some(def), _) => Some(def),
        (_, Expr::Def(def)) => Some(*def),
        _ => None,
    };
    let empty = Env::default();
    let (constructor, env, precomputed) = if let Some(def) = def {
        let definition = ir.def(def);
        if definition.std.is_some()
            || !matches!(definition.scope, DefScope::TopLevel)
            || cx.model.overrides.contains_key(&def)
        {
            return Ok(false);
        }
        let precomputed = replacement.is_none()
            && (ir.is_precomputed_function(def)
                || (definition.level == Level::Constant && !names_state(ir, def)));
        (definition.body, &empty, precomputed)
    } else {
        // The function can close over the surrounding LET, quantifier
        // or operator frame. Its application still reads the argument in
        // the caller's scope.
        let Some(id) = super::within(cx, call, |cx| {
            eval::records::inline_function(cx, fcn, call.env, call.assigned)
        })?
        else {
            return Ok(false);
        };
        (id, call.env, false)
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
    let members = matching_keys(cx, call, bounds, env, &values)?;
    if call.assigned.len() >= cx.model.names.len() || precomputed {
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
