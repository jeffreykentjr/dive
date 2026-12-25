//! The hook for expression forms the action walk has no arm for: support for
//! one is added here, not in [`super::base`].

use dive_ir::{Expr, ExprId, Level};

use super::guard::one_test;
use super::{Call, evaluated};
use crate::dialect::{self, EmitBranch};
use crate::error::Error;
use crate::eval;
use crate::model::Cx;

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
        _ => Ok(false),
    }
}

/// `A => B` with a `B` that may branch, while a variable is unassigned:
/// TLC's `getNextStates` takes one step where `A` is false and walks `B`
/// where it holds.
fn implication(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    premise: ExprId,
    conclusion: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    if call.init
        || call.assigned.len() >= cx.model.names.len()
        || !matches!(
            eval::node(cx.ir, call.expr)?.level,
            Level::Constant | Level::State
        )
        || one_test(cx.ir, eval::node(cx.ir, conclusion)?)?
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
        init: false,
        guard: cx.manager.and(&call.guard, &holds)?,
        assigned: call.assigned,
        action_conjunct: call.action_conjunct,
    };
    cx.nested(|cx| dialect::branches(cx, &taken, emit))?;
    Ok(true)
}
