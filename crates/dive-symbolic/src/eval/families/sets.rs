//! `UNION` and `IsFiniteSet`.

use dive_ir::{Arg, BuiltinOp, Expr, ExprId, StdOp};

use super::Taken;
use crate::error::Error;
use crate::eval;
use crate::model::{Assigned, Cx, Env};
use crate::pyrepr::Key;
use crate::value::Value;

/// The value of `op` applied to `args`, if it is one of this family's.
pub(super) fn builtin(
    _cx: &mut Cx<'_>,
    _op: BuiltinOp,
    _args: &[ExprId],
    _env: &Env,
    _assigned: &Assigned,
) -> Taken {
    None
}

/// The value of an application of `op`, if it is one of this family's.
pub(super) fn std_op(
    cx: &mut Cx<'_>,
    op: StdOp,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Taken {
    match (op, args) {
        (StdOp::FiniteSetsIsFiniteSet, [Arg::Expr { expr, .. }]) => {
            Some(is_finite_set(cx, *expr, env, assigned))
        }
        _ => None,
    }
}

/// `IsFiniteSet(S)`, as TLC answers it: FALSE for `Nat`, `Int` and `STRING`,
/// TRUE for every set the layout holds and for a function, tuple or record,
/// and no answer for a Boolean, number, string or model value, where TLC
/// stops.
fn is_finite_set(
    cx: &mut Cx<'_>,
    set: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    if infinite(cx, set)? {
        return Ok(Value::Bool(cx.manager.constant(false)));
    }
    let finite = match eval::eval(cx, set, env, assigned)? {
        Value::Members(_)
        | Value::PowerSet(_)
        | Value::FunctionSpace(_)
        | Value::RecordSpace(_)
        | Value::Function(_)
        | Value::Sequence(_) => true,
        Value::Atom(atom) => atom.0.iter().all(|(key, when)| {
            key.is_padding()
                || cx.manager.is_false(when)
                || matches!(key, Key::Subset(_) | Key::Tuple(_) | Key::Record(_))
        }),
        _ => false,
    };
    if !finite {
        return Err(Error::refusal("IsFiniteSet of a value that is not a set"));
    }
    Ok(Value::Bool(cx.manager.constant(true)))
}

/// Whether `set` is written as `STRING`, or as `Nat` or `Int` where the
/// configuration does not give it a value.
fn infinite(cx: &Cx<'_>, set: ExprId) -> Result<bool, Error> {
    Ok(eval::core::integer_set(cx, set)?.is_some()
        || matches!(
            &eval::node(cx.ir, set)?.expr,
            Expr::Builtin {
                op: BuiltinOp::String,
                ..
            }
        ))
}
