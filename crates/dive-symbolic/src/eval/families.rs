//! Dialect families: one file each, so that support for one is added without
//! touching another.
//!
//! A family answers `Some` for what it evaluates and `None` for the rest. A
//! tag or standard operator no family takes is evaluated, or refused by name,
//! as before.
//!
//! | File | Takes |
//! |---|---|
//! | [`control`] | `Case`, `Label` |
//! | [`enabled`] | `ENABLED` |
//! | [`folds`] | folds over sets, functions, sequences and bags |
//! | [`graphs`] | directed strong connectivity |
//! | [`node_connectivity`] | connectivity determined by the node set |
//! | [`instances`] | `Subst`, `SubstRef`, `Selected` (`INSTANCE`) |
//! | [`recursion`] | `RecFcn` |
//! | [`sets`] | `UNION`, `IsFiniteSet` |
//! | [`tlc`] | `TLC` operators: `:>`, `@@`, `Assert`, `Print`, `PrintT` |

mod control;
pub(crate) mod enabled;
mod folds;
mod graphs;
mod instances;
mod node_connectivity;
mod recursion;
pub(crate) mod set_shape;
pub(crate) mod sets;
mod tlc;

use dive_ir::{Arg, BuiltinOp, Expr, ExprId, StdOp};

use crate::error::Error;
use crate::model::{Assigned, Cx, Env};
use crate::value::Value;

/// What a family answers: `None` when the expression is not its own.
type Taken = Option<Result<Value, Error>>;

/// An expression tag the base evaluator has no arm for.
pub(super) fn expr(cx: &mut Cx<'_>, expr: &Expr, env: &Env, assigned: &Assigned) -> Taken {
    control::expr(cx, expr, env, assigned)
        .or_else(|| instances::expr(cx, expr, env, assigned))
        .or_else(|| recursion::expr(cx, expr, env, assigned))
        .or_else(|| enabled::expr(cx, expr, env, assigned))
}

/// A builtin operator, asked before [`super::core::builtin`].
pub(super) fn builtin(
    cx: &mut Cx<'_>,
    op: BuiltinOp,
    args: &[ExprId],
    env: &Env,
    assigned: &Assigned,
) -> Taken {
    sets::builtin(cx, op, args, env, assigned)
}

/// A standard-module operator, with its operands unevaluated, asked before
/// [`super::numeric::apply_std`].
pub(super) fn std_op(
    cx: &mut Cx<'_>,
    op: StdOp,
    args: &[Arg],
    env: &Env,
    assigned: &Assigned,
) -> Taken {
    folds::std_op(cx, op, args, env, assigned)
        .or_else(|| node_connectivity::std_op(cx, op, args, env, assigned))
        .or_else(|| graphs::std_op(cx, op, args, env, assigned))
        .or_else(|| sets::std_op(cx, op, args, env, assigned))
        .or_else(|| tlc::std_op(cx, op, args, env, assigned))
}
