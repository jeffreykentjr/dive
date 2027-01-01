//! `ENABLED A`: the states from which the branch walk of `A` finds a
//! successor. Successors are compared as values, never through the layout.
//!
//! In `Init` the current state is what the conjuncts to the left of
//! `ENABLED` have assigned, as TLC reads it.

use dive_ir::{Expr, ExprId, JunctionKind};

use super::Taken;
use crate::bdd::Bdd;
use crate::branches::Call;
use crate::dialect;
use crate::error::{Error, require};
use crate::eval;
use crate::input::Profile;
use crate::model::{Assigned, Cx, Deferred, Env};
use crate::ops;
use crate::step_box;
use crate::value::Value;

pub(super) fn expr(cx: &mut Cx<'_>, expr: &Expr, env: &Env, assigned: &Assigned) -> Taken {
    let Expr::Enabled(action) = expr else {
        return None;
    };
    let holds = if cx.model.reading_init {
        initially(cx, *action, env, assigned)
    } else {
        literal(cx, *action, env)
    };
    Some(holds.map(Value::Bool))
}

/// Whether `action` is enabled in the initial state `assigned` gives. The
/// walk's own assignments are the successor's, so the state they start from
/// takes the place of the layout's while it runs.
///
/// # Errors
///
/// The refusal of a read of a variable `Init` has not assigned yet, and
/// those of [`enabled`].
fn initially(
    cx: &mut Cx<'_>,
    action: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Bdd, Error> {
    let layout = std::mem::replace(&mut cx.model.state, assigned.clone());
    cx.model.reading_init = false;
    cx.model.init_query = true;
    let holds = enabled(cx, action, env, None);
    cx.model.init_query = false;
    cx.model.reading_init = true;
    cx.model.state = layout;
    holds
}

/// The refusal of `(ENABLED A)'`, also through an operator, an argument or a
/// `LET` value. The walk of `A` would read its unprimed variables from what `A`
/// itself assigns, and not from the successor the prime stands for.
const PRIMED: &str = "ENABLED inside a primed expression";

#[derive(Clone, Copy)]
enum Use {
    Ordinary,
    Invariant,
    Pending,
}

/// A literal safety check can record an evaluated subscript error against
/// the states where the action has a candidate. In TLC mode a first
/// conjunct can fail before the rest of the conjunction is considered.
fn literal(cx: &mut Cx<'_>, action: ExprId, env: &Env) -> Result<Bdd, Error> {
    if cx.model.deferring != Some(Deferred::Invariants) {
        return enabled(cx, action, env, None);
    }
    if cx.model.doc.profile == Profile::Tlc
        && let Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } = &eval::node(cx.ir, action)?.expr
        && let [first, _, ..] = &items[..]
        && let Expr::StepAngle { action, sub } = eval::node(cx.ir, *first)?.expr
    {
        return walk(cx, action, env, Some(sub), Use::Pending);
    }
    walk(cx, action, env, None, Use::Invariant)
}

/// A free direct component suffices to make a tuple differ. A computed
/// subscript can be constant even when it reads a free variable.
fn variables(cx: &Cx<'_>, sub: ExprId) -> Result<bool, Error> {
    let variable = |id| {
        Ok(matches!(
            eval::node(cx.ir, id)?.expr,
            Expr::Var { primed: false, .. }
        ))
    };
    if let Expr::Tuple(items) = &eval::node(cx.ir, sub)?.expr {
        for &item in items {
            if !variable(item)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    variable(sub)
}

/// The states where `action` (and, with `sub`, `<<action>>_sub`) is enabled.
///
/// # Errors
///
/// A refusal inside `e'` or of the walk, or a stop.
pub fn enabled(
    cx: &mut Cx<'_>,
    action: ExprId,
    env: &Env,
    sub: Option<ExprId>,
) -> Result<Bdd, Error> {
    walk(cx, action, env, sub, Use::Ordinary)
}

fn walk(
    cx: &mut Cx<'_>,
    action: ExprId,
    env: &Env,
    sub: Option<ExprId>,
    usage: Use,
) -> Result<Bdd, Error> {
    require(!cx.model.priming, PRIMED)?;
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
            match step_box::unchanged(cx, sub, env, values) {
                Ok(same) => {
                    let changed = cx.manager.not(&same)?;
                    guard = cx.manager.and(&guard, &changed)?;
                    if matches!(usage, Use::Pending) && !cx.manager.is_false(&guard) {
                        return Err(Error::refusal("unsupported action guard: StepAngle"));
                    }
                }
                Err(Error::FreePrime(reason)) if !matches!(usage, Use::Ordinary) => {
                    if cx.model.doc.profile == Profile::Tlc {
                        return ops::partial(cx, &guard, &reason);
                    }
                    if !variables(cx, sub)? {
                        return Err(Error::FreePrime(reason));
                    }
                    // This branch already witnesses ENABLED. Its free
                    // variable can differ from the current value.
                }
                Err(error) => return Err(error),
            }
        }
        out = cx.manager.or(&out, &guard)?;
        Ok(())
    });
    cx.model.query -= 1;
    walked?;
    Ok(out)
}
