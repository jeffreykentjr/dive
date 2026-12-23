//! `ENABLED A`: the states from which the branch walk of `A` finds a
//! successor. Successors are compared as values, never through the layout.

use dive_ir::{Expr, ExprId};

use crate::bdd::Bdd;
use crate::branches::Call;
use crate::dialect;
use crate::error::Error;
use crate::eval::{self, core};
use crate::model::{Assigned, Cx, Env};
use crate::ops;
use crate::value::Value;

/// The states where `action` (and, with `sub`, `<<action>>_sub`) is enabled.
///
/// # Errors
///
/// A refusal of the walk, or a stop.
pub fn enabled(
    cx: &mut Cx<'_>,
    action: ExprId,
    env: &Env,
    sub: Option<ExprId>,
) -> Result<Bdd, Error> {
    let mut out = cx.manager.constant(false);
    let empty = Assigned::default();
    let call = Call {
        expr: action,
        env,
        init: false,
        guard: cx.manager.constant(true),
        assigned: &empty,
        action_conjunct: false,
    };
    dialect::branches(cx, &call, &mut |cx, mut guard, values| {
        if let Some(sub) = sub {
            let changed = changed(cx, sub, env, values)?;
            guard = cx.manager.and(&guard, &changed)?;
        }
        out = cx.manager.or(&out, &guard)?;
        Ok(())
    })?;
    Ok(out)
}

/// Where the step to `values` changes `sub`.
pub(crate) fn changed(
    cx: &mut Cx<'_>,
    sub: ExprId,
    env: &Env,
    values: &Assigned,
) -> Result<Bdd, Error> {
    // A tuple of variables changes where one of its components does.
    let mut target = sub;
    loop {
        match &eval::node(cx.ir, target)?.expr {
            Expr::Def(def) => target = cx.ir.def(*def).body,
            Expr::Tuple(items) => {
                let mut any = cx.manager.constant(false);
                for &item in items {
                    let one = changed(cx, item, env, values)?;
                    any = cx.manager.or(&any, &one)?;
                }
                return Ok(any);
            }
            _ => break,
        }
    }
    let before: Value = eval::eval(cx, sub, env, &Assigned::default())?;
    let after = core::prime(cx, sub, env, values)?;
    let same = ops::same(cx, &before, &after)?;
    cx.manager.not(&same)
}
