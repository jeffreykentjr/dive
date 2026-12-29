//! `UNCHANGED`.

use super::{Call, name, named_variable};
use crate::dialect::{self, EmitBranch};
use crate::error::{Error, require};
use crate::eval::{self, core};
use crate::model::{Cx, Env};
use crate::ops;
use crate::value::Value;
use dive_ir::{Expr, ExprId};

/// The refusal of `UNCHANGED e` where a leaf of `e` is no state variable.
const NOT_VARIABLE: &str = "UNCHANGED of non-variable";

/// The state variables of `UNCHANGED` operand `expr`, in order. Definitions
/// that are not replaced by a value, and the expressions of operator arguments
/// and `LET` values, are expanded, and tuples are flattened at every depth,
/// since `<<a, <<b, c>>>>' = <<a, <<b, c>>>>` holds exactly when each of `a`,
/// `b` and `c` is unchanged.
pub(super) fn unchanged_items(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    expr: ExprId,
    env: &Env,
    items: &mut Vec<dive_ir::VarId>,
) -> Result<(), Error> {
    let ir = cx.ir;
    match &eval::node(ir, expr)?.expr {
        Expr::Def(def) if !cx.model.overrides.contains_key(def) => {
            let (body, frame) = core::call(cx, *def, &[], env, call.assigned)?;
            cx.nested(|cx| unchanged_items(cx, call, body, &frame, items))
        }
        Expr::Tuple(elements) => {
            for &element in elements {
                unchanged_items(cx, call, element, env, items)?;
            }
            Ok(())
        }
        Expr::Local(local) => {
            let bound = env
                .frame(local.up)
                .and_then(|frame| frame.expression(local.slot))
                .ok_or_else(|| Error::refusal(NOT_VARIABLE))?;
            cx.nested(|cx| unchanged_items(cx, call, bound.body, &bound.env, items))
        }
        _ => {
            let var = named_variable(cx, expr, env)?;
            items.push(var.ok_or_else(|| Error::refusal(NOT_VARIABLE))?);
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
    unchanged_items(cx, call, operand, call.env, &mut items)?;
    let mut result = call.assigned.clone();
    let mut guard = call.guard.clone();
    for var in items {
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
