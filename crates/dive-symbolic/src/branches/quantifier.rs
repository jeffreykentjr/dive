//! Quantifiers in the action walk.

use super::{Call, action_alternatives, guard_builtin, in_action, within, yield_guard};
use crate::bdd::Bdd;
use crate::bind::WITNESS_LIMIT;
use crate::dialect::{self, Binder, EmitBranch};
use crate::error::{Error, require};
use crate::eval::{self};
use crate::model::{Assigned, Cx, Env};
use dive_ir::{Expr, ExprId};
use std::collections::BTreeMap;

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
    // Without a domain there is nothing to walk: the quantifier has no value.
    let unbounded = bounds.iter().any(|bound| bound.domain.is_none());
    if unbounded || guard && call.assigned.len() == cx.model.names.len() {
        return yield_guard(cx, call, emit);
    }
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
        by_value: true,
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
    let unbounded = bounds.iter().any(|bound| bound.domain.is_none());
    if single || unbounded || call.assigned.len() >= cx.model.names.len() {
        return yield_guard(cx, call, emit);
    }
    let binder = Binder {
        bounds,
        multiple: true,
        known_domains: None,
        by_value: true,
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

/// The witnesses of `\A`'s bodies at `arms`. TLC finds one for every
/// combination of a witness of each body. A state-level body assigns
/// nothing, so they differ only in their guards, and all that matters is how
/// many of them a state has: the product of its witnesses of each body, where
/// a body outside a state-dependent domain has one. Each body is walked once,
/// under what the bodies before it have made TRUE. The states with at least
/// `n` witnesses are then given once for each `n`, a run of equal ones
/// together ([`repeated`]), so neither the guards nor the nesting depth grow
/// with the number of combinations.
pub(super) fn every(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    body: ExprId,
    arms: &[(Bdd, Env)],
    active: Bdd,
    assigned: &Assigned,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let mut exact = Tally::from([(1, active)]);
    for (when, scope) in arms {
        let prior = cx.manager.any(exact.values())?;
        let arm = Call {
            expr: body,
            env: scope,
            init: false,
            guard: cx.manager.and(&prior, when)?,
            assigned,
            action_conjunct: call.action_conjunct,
        };
        let mut factors: Vec<(Bdd, u64)> = Vec::new();
        counted(cx, Some(1), |cx| {
            cx.nested(|cx| {
                dialect::branches(cx, &arm, &mut |cx, guard, values| {
                    if values.len() != assigned.len() {
                        return Err(Error::Bug(
                            "a state-level universal body that assigns".to_owned(),
                        ));
                    }
                    factors.push((guard, cx.model.multiplicity.unwrap_or(1)));
                    Ok(())
                })
            })
        })?;
        // Outside the domain the element constrains nothing. That case is
        // disjoint from every witness of the body, so it can join one.
        let absent = cx.manager.not(when)?;
        match factors.first_mut() {
            Some((first, 1)) => *first = cx.manager.or(first, &absent)?,
            _ => factors.push((absent, 1)),
        }
        let counts = tally(cx, &prior, factors)?;
        let mut next = Tally::new();
        for (&before, states) in &exact {
            for (&count, holds) in &counts {
                let both = cx.manager.and(states, holds)?;
                if cx.manager.is_false(&both) {
                    continue;
                }
                let total = before.saturating_mul(count);
                require(
                    total <= WITNESS_LIMIT,
                    "transition exceeds 100000 expanded action witnesses",
                )?;
                add(cx, &mut next, total, &both)?;
            }
        }
        exact = next;
    }
    // The states with at least each count, from the largest down.
    let mut levels = Vec::with_capacity(exact.len());
    let mut above: Option<Bdd> = None;
    for (count, states) in exact.into_iter().rev() {
        let states = match &above {
            Some(more) => cx.manager.or(more, &states)?,
            None => states,
        };
        above = Some(states.clone());
        levels.push((count, states));
    }
    let mut below = 0;
    for (count, states) in levels.into_iter().rev() {
        repeated(cx, &states, count - below, assigned, emit)?;
        below = count;
    }
    Ok(())
}

/// Disjoint sets of states, by how many witnesses each of their states has.
type Tally = BTreeMap<u64, Bdd>;

/// Adds `states`, disjoint from the others, at `count`.
fn add(cx: &mut Cx<'_>, tally: &mut Tally, count: u64, states: &Bdd) -> Result<(), Error> {
    let joined = match tally.get(&count) {
        Some(known) => cx.manager.or(known, states)?,
        None => states.clone(),
    };
    tally.insert(count, joined);
    Ok(())
}

/// The states of `within` by how many of the weighted witnesses `factors`
/// hold there, without those where none does. `ENABLED` asks only whether
/// one does.
fn tally(cx: &mut Cx<'_>, within: &Bdd, factors: Vec<(Bdd, u64)>) -> Result<Tally, Error> {
    if cx.model.query > 0 {
        let any = cx.manager.any(factors.iter().map(|(guard, _)| guard))?;
        return Ok(Tally::from([(1, any)]));
    }
    if let [(only, weight)] = factors.as_slice() {
        return Ok(Tally::from([(*weight, only.clone())]));
    }
    let mut counts = Tally::from([(0, within.clone())]);
    for (guard, weight) in factors {
        let fails = cx.manager.not(&guard)?;
        let mut next = Tally::new();
        for (count, states) in counts {
            for (count, side) in [(count, &fails), (count.saturating_add(weight), &guard)] {
                let part = cx.manager.and(&states, side)?;
                if !cx.manager.is_false(&part) {
                    add(cx, &mut next, count, &part)?;
                }
            }
        }
        counts = next;
    }
    counts.remove(&0);
    Ok(counts)
}

/// Emits `times` equal witnesses: once with their number to a walk that
/// reads [`Model::multiplicity`](crate::model::Model::multiplicity), and one
/// by one to any other. `ENABLED` needs only one.
fn repeated(
    cx: &mut Cx<'_>,
    guard: &Bdd,
    times: u64,
    assigned: &Assigned,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    match cx.model.multiplicity {
        _ if cx.model.query > 0 => emit(cx, guard.clone(), assigned),
        Some(outer) => counted(cx, Some(outer.saturating_mul(times)), |cx| {
            emit(cx, guard.clone(), assigned)
        }),
        None => {
            for _ in 0..times {
                cx.manager.check()?;
                emit(cx, guard.clone(), assigned)?;
            }
            Ok(())
        }
    }
}

/// Runs `walk` with `multiplicity`, and restores the one before it even when
/// `walk` fails: a caller can recover from a refusal.
pub(crate) fn counted<T>(
    cx: &mut Cx<'_>,
    multiplicity: Option<u64>,
    walk: impl FnOnce(&mut Cx<'_>) -> Result<T, Error>,
) -> Result<T, Error> {
    let outer = std::mem::replace(&mut cx.model.multiplicity, multiplicity);
    let result = walk(cx);
    cx.model.multiplicity = outer;
    result
}
