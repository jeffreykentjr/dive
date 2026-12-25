//! `CASE` values, labels and `UNCHANGED` read as a value.

use dive_ir::{Expr, ExprId};

use super::Taken;
use crate::dialect;
use crate::error::Error;
use crate::eval;
use crate::model::{Assigned, Cx, Env};
use crate::value::Value;

/// The value of `expr`, if it is one of this family's tags.
pub(super) fn expr(cx: &mut Cx<'_>, expr: &Expr, env: &Env, assigned: &Assigned) -> Taken {
    match expr {
        Expr::Unchanged(operand) => Some(unchanged(cx, *operand, env, assigned)),
        _ => None,
    }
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
