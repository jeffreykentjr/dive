//! `UNION` and `IsFiniteSet`.

use dive_ir::{Arg, BuiltinOp, ExprId, StdOp};

use super::Taken;
use crate::model::{Assigned, Cx, Env};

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
    _cx: &mut Cx<'_>,
    _op: StdOp,
    _args: &[Arg],
    _env: &Env,
    _assigned: &Assigned,
) -> Taken {
    None
}
