//! The hook for expression forms the action walk has no arm for: support for
//! one is added here, not in [`super::base`].

use dive_ir::{DefScope, Expr, ExprId, Level, LocalRef};

use super::guard::one_test;
use super::{Call, evaluated, names_state, yield_guard};
use crate::dialect::{self, Binder, EmitBranch};
use crate::error::{Error, require};
use crate::eval;
use crate::model::{Cx, Env};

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

/// `f[e]` for a function `f` defined at the top level, while a variable is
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
        (Some(def), _) => def,
        (None, Expr::Def(def)) => *def,
        _ => return Ok(false),
    };
    let definition = ir.def(def);
    if definition.std.is_some()
        || !matches!(definition.scope, DefScope::TopLevel)
        || cx.model.overrides.contains_key(&def)
    {
        return Ok(false);
    }
    let Expr::FcnCons { bounds, body } = &eval::node(ir, definition.body)?.expr else {
        return Ok(false);
    };
    // `f[a, b]` applies a function of two bounds to a tuple.
    let slots: Vec<_> = bounds.iter().flat_map(|bound| bound.vars.iter()).collect();
    let args = match &eval::node(ir, arg)?.expr {
        _ if slots.len() == 1 => vec![arg],
        Expr::Tuple(items) if items.len() == slots.len() => items.to_vec(),
        _ => return Ok(false),
    };
    let mut values = Vec::with_capacity(args.len());
    for &arg in &args {
        let arg = Call {
            expr: arg,
            env: call.env,
            init: false,
            guard: call.guard.clone(),
            assigned: call.assigned,
            action_conjunct: call.action_conjunct,
        };
        values.push(evaluated(cx, &arg, arg.expr)?);
    }
    // The members of the domain the argument can be, each with when it is.
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
    };
    let mut members: Vec<(_, Env)> = Vec::new();
    let mut covered = cx.manager.constant(false);
    dialect::bindings(
        cx,
        &binder,
        &Env::default(),
        call.assigned,
        &mut |cx, _, when, scope| {
            let mut equal = when;
            for (&&slot, value) in slots.iter().zip(&values) {
                let local = LocalRef { up: 0, slot };
                let member = eval::core::local(cx, local, scope, call.assigned)?;
                let same = dialect::same(cx, &member, value)?;
                equal = cx.manager.and(&equal, &same)?;
            }
            covered = cx.manager.or(&covered, &equal)?;
            members.push((equal, scope.clone()));
            Ok(())
        },
    )?;
    let outside = cx.manager.not(&covered)?;
    let outside = cx.manager.and(&call.guard, &outside)?;
    let legal = super::legal_codes(cx)?;
    let outside = cx.manager.and(&outside, &legal)?;
    require(
        cx.manager.is_false(&outside),
        "function applied outside its domain",
    )?;
    if call.assigned.len() >= cx.model.names.len()
        || (replacement.is_none()
            && (ir.is_precomputed_function(def)
                || (definition.level == Level::Constant && !names_state(ir, def))))
    {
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
