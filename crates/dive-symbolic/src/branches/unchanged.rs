//! `UNCHANGED`.

use super::{Call, name, variable};
use crate::dialect::{self, EmitBranch};
use crate::error::{Error, require};
use crate::eval::{self, core};
use crate::model::Cx;
use crate::ops;
use crate::value::Value;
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
/// value, the very value the layout holds, so the encoding skips it. A
/// variable already assigned on this branch is tested for that value instead.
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
    let mut guard = call.guard.clone();
    for item in items {
        let Some((var, false)) = variable(cx, item, call.env)? else {
            return Err(Error::refusal("UNCHANGED of non-variable"));
        };
        let current = cx.model.state.get(&var).cloned().ok_or_else(|| {
            if cx.model.init_query {
                let name = name(cx, var).unwrap_or("?");
                return Error::refusal(format!("{}: {name}", core::UNBOUND));
            }
            Error::Bug(format!(
                "state variable {} has no layout value",
                name(cx, var).unwrap_or("?")
            ))
        })?;
        let Some(assigned) = result.get(&var).cloned() else {
            result.insert(var, current);
            continue;
        };
        // A projected integer counter holds its update, which no test reads.
        require(
            !matches!(assigned, Value::IntegerUpdate(_)),
            &format!("duplicate assignment {}", name(cx, var)?),
        )?;
        let same = ops::narrowed(cx, &guard, |cx| dialect::same(cx, &assigned, &current))?;
        guard = cx.manager.and(&guard, &same)?;
    }
    if cx.manager.is_false(&guard) {
        return Ok(());
    }
    emit(cx, guard, &result)
}
