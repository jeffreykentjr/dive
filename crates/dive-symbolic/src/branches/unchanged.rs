//! `UNCHANGED`.

use super::{Call, name, variable};
use crate::dialect::EmitBranch;
use crate::error::{Error, require};
use crate::eval::{self, core};
use crate::model::Cx;
use dive_ir::{Expr, ExprId};

/// The leaves of `UNCHANGED` operand `expr`, in order: definitions that are
/// not replaced by a value are expanded and tuples flattened at every depth,
/// since `<<a, <<b, c>>>>' = <<a, <<b, c>>>>` holds exactly when each of `a`,
/// `b` and `c` is unchanged.
pub(super) fn unchanged_items(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    expr: ExprId,
    items: &mut Vec<ExprId>,
) -> Result<(), Error> {
    let ir = cx.ir;
    match &eval::node(ir, expr)?.expr {
        Expr::Def(def) if !cx.model.overrides.contains_key(def) => {
            let body = core::call(cx, *def, &[], call.env, call.assigned)?.0;
            cx.nested(|cx| unchanged_items(cx, call, body, items))
        }
        Expr::Tuple(elements) => {
            for &element in elements {
                unchanged_items(cx, call, element, items)?;
            }
            Ok(())
        }
        _ => {
            items.push(expr);
            Ok(())
        }
    }
}

/// `UNCHANGED v`: one witness that assigns each variable of `v` its current
/// value, the very value the layout holds, so the encoding skips it.
pub(super) fn unchanged(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    operand: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    require(!call.init, "UNCHANGED in Init")?;
    let mut items = Vec::new();
    unchanged_items(cx, call, operand, &mut items)?;
    let mut result = call.assigned.clone();
    for item in items {
        let Some((var, false)) = variable(cx, item)? else {
            return Err(Error::refusal("UNCHANGED of non-variable"));
        };
        require(
            !result.contains_key(&var),
            &format!("duplicate assignment {}", name(cx, var)?),
        )?;
        let current = cx.model.state.get(&var).cloned().ok_or_else(|| {
            Error::Bug(format!(
                "state variable {} has no layout value",
                name(cx, var).unwrap_or("?")
            ))
        })?;
        result.insert(var, current);
    }
    emit(cx, call.guard.clone(), &result)
}
