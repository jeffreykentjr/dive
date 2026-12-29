//! `A \cdot B` in the action walk: the steps `B` takes from each state that
//! `A` leads to.
//!
//! The intermediate state is never reached, so it is not encoded in the
//! layout: its variables are the values `A` assigned, functions of the state
//! the step starts from. `B` is walked with them as the current state, so
//! its guards and assignments are functions of the starting state too.

use dive_ir::ExprId;

use super::Call;
use crate::dialect::{self, EmitBranch};
use crate::error::{Error, require};
use crate::input::Profile;
use crate::model::{Assigned, Cx};
use crate::value::Value;

/// The witnesses of `first \cdot second`, with the TLA+ meaning (D-022).
///
/// # Errors
///
/// A refusal under `--compat=tlc`, where TLC does not support it, after an
/// assignment, or of a first action that leaves a variable unassigned; the
/// walks' refusals, and `emit`'s errors.
pub(super) fn composition(
    cx: &mut Cx<'_>,
    call: &Call<'_>,
    first: ExprId,
    second: ExprId,
    emit: &mut EmitBranch<'_>,
) -> Result<bool, Error> {
    if call.init {
        return Ok(false);
    }
    require(
        cx.model.doc.profile != Profile::Tlc,
        "action composition under --compat=tlc",
    )?;
    require(
        call.assigned.is_empty(),
        "a variable assigned before an action composition",
    )?;
    let Some(scope) = call.env.moved() else {
        return Err(Error::refusal(
            "an action composition under a value bound without its expression",
        ));
    };
    let unassigned = Assigned::default();
    let start = Call {
        expr: first,
        action_conjunct: false,
        ..call.clone()
    };
    cx.nested(|cx| {
        dialect::branches(cx, &start, &mut |cx, guard, middle| {
            if cx.manager.is_false(&guard) {
                return Ok(());
            }
            require(
                middle.len() == cx.model.names.len(),
                "an action composition whose first action leaves a variable unassigned",
            )?;
            require(
                !middle
                    .values()
                    .any(|value| matches!(value, Value::IntegerUpdate(_))),
                "projected integer is read: action composition",
            )?;
            let next = Call {
                expr: second,
                env: &scope,
                init: false,
                guard,
                assigned: &unassigned,
                action_conjunct: false,
            };
            // What the walk of `second` reads as the current state, and in
            // `emit`, whose continuation reads the starting state, that.
            let mut other = (middle.clone(), true);
            exchange(cx, &mut other);
            let walked = cx.nested(|cx| {
                dialect::branches(cx, &next, &mut |cx, guard, assigned| {
                    exchange(cx, &mut other);
                    let emitted = emit(cx, guard, assigned);
                    exchange(cx, &mut other);
                    emitted
                })
            });
            exchange(cx, &mut other);
            walked
        })
    })?;
    Ok(true)
}

/// Exchanges the current state with `other`.
fn exchange(cx: &mut Cx<'_>, other: &mut (Assigned, bool)) {
    std::mem::swap(&mut cx.model.state, &mut other.0);
    std::mem::swap(&mut cx.model.moved, &mut other.1);
}
