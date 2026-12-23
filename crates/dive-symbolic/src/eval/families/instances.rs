//! What `INSTANCE` leaves in an expression.

use dive_ir::Expr;

use super::Taken;
use crate::model::{Assigned, Cx, Env};

/// The value of `expr`, if it is one of this family's tags.
pub(super) fn expr(_cx: &mut Cx<'_>, _expr: &Expr, _env: &Env, _assigned: &Assigned) -> Taken {
    None
}
