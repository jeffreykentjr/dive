//! `ENABLED A`: the states from which the branch walk of `A` finds a
//! successor. Successors are compared as values, never through the layout.

use dive_ir::{Expr, ExprId};

use super::Taken;
use crate::bdd::Bdd;
use crate::branches::Call;
use crate::dialect;
use crate::error::Error;
use crate::eval;
use crate::model::{Assigned, Cx, Env};
use crate::step_box;
use crate::value::Value;

pub(super) fn expr(cx: &mut Cx<'_>, expr: &Expr, env: &Env) -> Taken {
    let Expr::Enabled(action) = expr else {
        return None;
    };
    Some(enabled(cx, *action, env, None).map(Value::Bool))
}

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
    // `~ENABLED <<A>>_v` hands over the subscripted action itself.
    let (action, sub) = match (&eval::node(cx.ir, action)?.expr, sub) {
        (Expr::StepAngle { action, sub }, None) => (*action, Some(*sub)),
        _ => (action, sub),
    };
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
    // Bindings that read the successor are read again in here
    // ([`crate::eval::queries`]).
    cx.model.query += 1;
    let walked = dialect::branches(cx, &call, &mut |cx, mut guard, values| {
        if let Some(sub) = sub {
            let same = step_box::unchanged(cx, sub, env, values)?;
            let changed = cx.manager.not(&same)?;
            guard = cx.manager.and(&guard, &changed)?;
        }
        out = cx.manager.or(&out, &guard)?;
        Ok(())
    });
    cx.model.query -= 1;
    walked?;
    Ok(out)
}
