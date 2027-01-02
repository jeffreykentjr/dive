//! Conjunctions and disjunctions in the action walk.

use super::{Call, action_alternatives, determined, evaluated, one_path, plain_guard, stacked};
use crate::bdd::Bdd;
use crate::dialect::{self, EmitBranch};
use crate::error::{Error, require};
use crate::eval::{self};
use crate::model::{Assigned, Cx};
use dive_ir::{Expr, ExprId, JunctionKind, Level};

/// The witnesses of a conjunction or disjunction.
pub(super) fn junction(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    level: Level,
    kind: JunctionKind,
    items: &[ExprId],
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    match kind {
        JunctionKind::Or if !call.init && matches!(level, Level::State | Level::Constant) => {
            boolean_alternatives(cx, call, level, items, emit)
        }
        JunctionKind::Or if call.init && level == Level::Constant => {
            if call.assigned.len() == cx.model.names.len() {
                return super::yield_guard(cx, call, emit);
            }
            // These arms need not bind a variable. Each true arm continues
            // the enclosing Init with the same partial assignment.
            for &item in items {
                super::recurse(cx, call, item, call.env, false, emit)?;
            }
            Ok(())
        }
        // After the final Init assignment this is a single predicate.
        // Several true arms still select the same initial witness once.
        JunctionKind::Or
            if call.init
                && level == Level::State
                && call.assigned.len() == cx.model.names.len() =>
        {
            super::yield_guard(cx, call, emit)
        }
        JunctionKind::Or => {
            for &item in items {
                let arm = Call {
                    expr: item,
                    env: call.env,
                    init: call.init,
                    guard: call.guard.clone(),
                    assigned: call.assigned,
                    action_conjunct: false,
                };
                action_alternatives(cx, &arm, emit)?;
            }
            Ok(())
        }
        // TLC walks a conjunction conjunct by conjunct whatever its level,
        // so a state-level one keeps the action position.
        JunctionKind::And => conjunction(
            cx,
            call,
            &parts(cx.ir, kind, items)?,
            call.action_conjunct || level == Level::Action,
            call.guard.clone(),
            call.assigned,
            emit,
        ),
    }
}

/// The witnesses of `items` from the first, each item's walked under every
/// witness of the ones before it.
pub(super) fn conjunction(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    items: &[ExprId],
    action_conjunct: bool,
    active: Bdd,
    values: &Assigned,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let Some((&first, rest)) = items.split_first() else {
        return emit(cx, active, values);
    };
    let item = Call {
        expr: first,
        env: call.env,
        init: call.init,
        guard: active,
        assigned: values,
        action_conjunct,
    };
    stacked(|| {
        if determined::conjunction(cx, &item, rest, emit)? {
            return Ok(());
        }
        dialect::branches(cx, &item, &mut |cx, guard, assigned| {
            conjunction(cx, call, rest, action_conjunct, guard, assigned, emit)
        })
    })
}

/// The items of a junction, with nested ones of its kind read as their items,
/// as TLC walks them: SANY parses `A \/ B \/ C` as `(A \/ B) \/ C`.
pub(super) fn parts(
    ir: &dive_ir::Ir,
    kind: JunctionKind,
    items: &[ExprId],
) -> Result<Vec<ExprId>, Error> {
    let mut out = Vec::with_capacity(items.len());
    let mut stack: Vec<ExprId> = items.iter().rev().copied().collect();
    while let Some(item) = stack.pop() {
        match &eval::node(ir, item)?.expr {
            Expr::Junction {
                kind: inner, items, ..
            } if *inner == kind => stack.extend(items.iter().rev().copied()),
            _ => out.push(item),
        }
    }
    Ok(out)
}

/// A state-level disjunction inside an action: the arms are read as Boolean
/// guards. Arms that overlap under the guard are enumerated one witness each,
/// which only an action conjunction that still has variables to assign
/// admits; otherwise their union is one witness.
pub(super) fn boolean_alternatives(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    level: Level,
    items: &[ExprId],
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    // A literal disjunction inside an action conjunction enumerates its arms
    // until all variables are bound. A completed assignment can instead
    // evaluate a pending state predicate as one Boolean. A constant-level
    // disjunction, as in an operator body over its parameters such as
    // `IsSafe(S) == \/ S \subseteq C \/ ...`, is walked the same way; only a
    // constant definition without arguments is read as one value, before
    // its body is reached.
    // `ENABLED` joins the arms' witnesses, so how many there are is no matter.
    let can_count_arms = cx.model.query > 0
        || (call.action_conjunct
            && call.assigned.len() < cx.model.names.len()
            && matches!(level, Level::State | Level::Constant));
    let mut alternatives = Vec::with_capacity(items.len());
    let mut overlapping = false;
    let mut combined = cx.manager.constant(false);
    let arms = parts(cx.ir, JunctionKind::Or, items)?;
    let mut branching = None;
    for &item in &arms {
        let node = eval::node(cx.ir, item)?;
        let one_test = match &node.expr {
            _ if can_count_arms && cx.ir.walks_replacement(item) => false,
            Expr::Const(_) | Expr::Bool(_) => true,
            _ => plain_guard(cx.ir, item)? || one_path(cx.ir, node, 0)?,
        };
        if !one_test {
            branching = Some(node.expr.tag());
            break;
        }
    }
    if let Some(tag) = branching {
        // TLC's walk takes each arm in turn, and an arm that branches gives
        // one witness for each path through it.
        require(can_count_arms, &format!("unsupported action guard: {tag}"))?;
        for item in arms {
            let arm = Call {
                expr: item,
                env: call.env,
                init: false,
                guard: call.guard.clone(),
                assigned: call.assigned,
                action_conjunct: call.action_conjunct,
            };
            cx.nested(|cx| dialect::branches(cx, &arm, emit))?;
        }
        return Ok(());
    }
    for item in arms {
        let value = evaluated(cx, call, item)?;
        let alternative = dialect::boolean(cx, &value)?;
        let shared = cx.manager.and(&alternative, &combined)?;
        let shared = cx.manager.and(&shared, &call.guard)?;
        if !cx.manager.is_false(&shared) {
            require(
                can_count_arms,
                "unsupported action guard: overlapping boolean alternatives",
            )?;
            overlapping = true;
        }
        combined = cx.manager.or(&combined, &alternative)?;
        alternatives.push(alternative);
    }
    if overlapping {
        for alternative in &alternatives {
            let active = cx.manager.and(&call.guard, alternative)?;
            if !cx.manager.is_false(&active) {
                emit(cx, active, call.assigned)?;
            }
        }
        Ok(())
    } else {
        let active = cx.manager.and(&call.guard, &combined)?;
        emit(cx, active, call.assigned)
    }
}
