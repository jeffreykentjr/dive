//! Quantifiers in the action walk.

use super::{Call, action_alternatives, guard_builtin, in_action, within, yield_guard};
use crate::bdd::Bdd;
use crate::bind::WITNESS_LIMIT;
use crate::dialect::{self, Binder, EmitBranch};
use crate::error::{Error, require};
use crate::eval::{self};
use crate::model::{Assigned, Cx, Env};
use dive_ir::{Expr, ExprId};

/// The witnesses of `\E bounds : body`. The domains are read under the
/// branch guard; each arm's walk sets its own.
#[inline(never)]
pub(super) fn exists(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    bounds: &[dive_ir::Bound],
    body: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let guard = call.init && eval::node(cx.ir, call.expr)?.level == dive_ir::Level::Constant;
    if guard && call.assigned.len() == cx.model.names.len() {
        return yield_guard(cx, call, emit);
    }
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
    };
    let outer = cx.context.clone();
    within(cx, call, |cx| {
        dialect::bindings(
            cx,
            &binder,
            call.env,
            call.assigned,
            &mut |cx, _, when, scope| {
                let active = cx.manager.and(&call.guard, &when)?;
                let arm = Call {
                    expr: body,
                    env: scope,
                    init: call.init,
                    guard: active,
                    assigned: call.assigned,
                    action_conjunct: false,
                };
                let inside = std::mem::replace(&mut cx.context, outer.clone());
                let result = cx.nested(|cx| {
                    if guard {
                        dialect::branches(cx, &arm, emit)
                    } else {
                        action_alternatives(cx, &arm, emit)
                    }
                });
                cx.context = inside;
                result
            },
        )
    })
}

/// A constant-level or state-level `\A` or `\E` in an action. While a variable is
/// unassigned, TLC's `getNextStates` walks it: `\E` as one arm per element,
/// as it walks `\/`, and `\A` as the conjunction of its bodies, so a
/// disjunction in a body is split there as anywhere else. Once every
/// variable is assigned it is one Boolean. The domain is read under the
/// branch guard; an element outside a state-dependent domain leaves `\A`
/// unconstrained.
#[inline(never)]
pub(super) fn state_quantifier(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    forall: bool,
    bounds: &[dive_ir::Bound],
    body: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    // A `\A` over one test, and either quantifier once every variable is
    // assigned, is one Boolean.
    let single = forall
        && matches!(
            &eval::node(cx.ir, body)?.expr,
            Expr::Builtin { op, .. } if guard_builtin(*op)
        );
    if single || call.assigned.len() >= cx.model.names.len() {
        return yield_guard(cx, call, emit);
    }
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
    };
    let mut arms: Vec<(Bdd, Env)> = Vec::new();
    in_action(cx, call, |cx| {
        dialect::bindings(
            cx,
            &binder,
            call.env,
            call.assigned,
            &mut |_, _, when, scope| {
                arms.push((when, scope.clone()));
                Ok(())
            },
        )
    })?;
    if forall {
        return every(
            cx,
            call,
            body,
            &arms,
            call.guard.clone(),
            call.assigned,
            emit,
        );
    }
    for (when, scope) in &arms {
        let arm = Call {
            expr: body,
            env: scope,
            init: false,
            guard: cx.manager.and(&call.guard, when)?,
            assigned: call.assigned,
            action_conjunct: call.action_conjunct,
        };
        cx.nested(|cx| dialect::branches(cx, &arm, emit))?;
    }
    Ok(())
}

/// The witnesses of `\A`'s bodies at `arms`: every combination of one
/// witness of each body, or of its absence outside a state-dependent
/// domain, in order. A state-level body assigns nothing, so each body is
/// walked once, under what the bodies before it have made TRUE, and the
/// combinations are built element by element; the nesting depth does not
/// grow with the number of elements.
pub(super) fn every(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    body: ExprId,
    arms: &[(Bdd, Env)],
    active: Bdd,
    assigned: &Assigned,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let mut partials = vec![active];
    for (when, scope) in arms {
        let mut prior = cx.manager.constant(false);
        for partial in &partials {
            prior = cx.manager.or(&prior, partial)?;
        }
        let arm = Call {
            expr: body,
            env: scope,
            init: false,
            guard: cx.manager.and(&prior, when)?,
            assigned,
            action_conjunct: call.action_conjunct,
        };
        let mut factors = Vec::new();
        cx.nested(|cx| {
            dialect::branches(cx, &arm, &mut |_, guard, values| {
                if values.len() != assigned.len() {
                    return Err(Error::Bug(
                        "a state-level universal body that assigns".to_owned(),
                    ));
                }
                factors.push(guard);
                Ok(())
            })
        })?;
        factors.push(cx.manager.not(when)?);
        let mut next = Vec::new();
        for partial in &partials {
            for factor in &factors {
                let both = cx.manager.and(partial, factor)?;
                if cx.manager.is_false(&both) {
                    continue;
                }
                require(
                    next.len() < WITNESS_LIMIT,
                    "transition exceeds 100000 expanded action witnesses",
                )?;
                next.push(both);
            }
        }
        partials = next;
    }
    for partial in partials {
        emit(cx, partial, assigned)?;
    }
    Ok(())
}
