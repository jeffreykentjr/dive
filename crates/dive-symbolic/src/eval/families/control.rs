//! `CASE` values, labels and `UNCHANGED` read as a value.

use dive_ir::{CaseArm, Expr, ExprId};

use super::Taken;
use crate::branches::legal_codes;
use crate::dialect;
use crate::error::Error;
use crate::eval::{self, core};
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::value::Value;

/// What TLC reports, as an error, when no guard holds and there is no `OTHER`.
const NO_ARM: &str = "CASE with no conditions true";

/// The value of `expr`, if it is one of this family's tags.
pub(super) fn expr(cx: &mut Cx<'_>, expr: &Expr, env: &Env, assigned: &Assigned) -> Taken {
    match expr {
        Expr::Label { body, .. } | Expr::Selected(body) => {
            Some(eval::eval(cx, *body, env, assigned))
        }
        Expr::Case { arms, other } => Some(case(cx, arms, *other, env, assigned)),
        Expr::Unchanged(operand) => Some(unchanged(cx, *operand, env, assigned)),
        _ => None,
    }
}

/// `CASE`, read as TLC reads it: the guards in order, each only where no
/// earlier one holds, and the value of the first that does.
fn case(
    cx: &mut Cx<'_>,
    arms: &[CaseArm],
    other: Option<ExprId>,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let mut rest = cx.manager.constant(true);
    let mut taken = Vec::new();
    for arm in arms {
        if cx.manager.is_false(&rest) {
            break;
        }
        let guard = ops::narrowed(cx, &rest, |cx| eval::eval(cx, arm.guard, env, assigned))?;
        let holds = dialect::boolean(cx, &guard)?;
        let mut here = cx.manager.and(&rest, &holds)?;
        let fails = cx.manager.not(&holds)?;
        rest = cx.manager.and(&rest, &fails)?;
        match core::decided(cx, env, &holds)? {
            Some(false) => here = cx.manager.constant(false),
            // No state goes on to a later guard.
            Some(true) => rest = cx.manager.constant(false),
            None => {}
        }
        if !cx.manager.is_false(&here) {
            let value = ops::narrowed(cx, &here, |cx| eval::eval(cx, arm.value, env, assigned))?;
            taken.push((here, value));
        }
    }
    if !cx.manager.is_false(&rest) {
        if let Some(other) = other {
            let value = ops::narrowed(cx, &rest, |cx| eval::eval(cx, other, env, assigned))?;
            taken.push((rest, value));
        } else {
            // No search reaches a padding code.
            let legal = legal_codes(cx)?;
            let uncovered = cx.manager.and(&rest, &legal)?;
            ops::partial(cx, &uncovered, NO_ARM)?;
        }
    }
    let mut taken = ops::valued_branches(cx, taken)?;
    let Some((_, mut result)) = taken.pop() else {
        return Err(Error::refusal(NO_ARM));
    };
    for (here, value) in taken.into_iter().rev() {
        let (value, earlier) = super::sets::align_sets(cx, value, result)?;
        result = ops::select_branch(cx, &here, &value, &earlier)?;
    }
    Ok(result)
}

/// `UNCHANGED e` where an action is read as a value, as in an
/// `ACTION_CONSTRAINT`: `e' = e`.
fn unchanged(
    cx: &mut Cx<'_>,
    operand: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let after = eval::core::prime(cx, operand, env, assigned)?;
    let before = eval::eval(cx, operand, env, assigned)?;
    Ok(Value::Bool(dialect::same(cx, &after, &before)?))
}
