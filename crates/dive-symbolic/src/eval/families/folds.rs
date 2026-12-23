//! Folds over sets, functions, sequences and bags.

use dive_ir::{Arg, StdOp};

use super::Taken;
use crate::model::{Assigned, Cx, Env};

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
