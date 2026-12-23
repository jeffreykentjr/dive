//! The hook for expression forms the action walk has no arm for: support for
//! one is added here, not in [`super::base`].

use dive_ir::Expr;

use super::Call;
use crate::dialect::EmitBranch;
use crate::error::Error;
use crate::model::Cx;

/// Walks `expr` as an action, and says whether it did. A form not taken here
/// is read as a guard.
///
/// # Errors
///
/// The walk's errors.
#[allow(
    clippy::unnecessary_wraps,
    reason = "the forms added here evaluate, which can fail"
)]
pub(super) fn walk(
    _cx: &mut Cx<'_>,
    _call: &Call<'_>,
    _expr: &Expr,
    _emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    Ok(false)
}
