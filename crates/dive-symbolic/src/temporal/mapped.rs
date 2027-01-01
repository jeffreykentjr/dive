//! Atoms of a refinement claim under a mapping that binds a variable of the
//! instance to an expression.
//!
//! `ENABLED A` is read in the instance's own state: each mapped variable has
//! the value of its expression in the current state and any value in the
//! successor. Whether a step is an `A` step is read on the step
//! ([`super::stepped`]), since `A` assigns no variable of the model.

use super::Own;
use crate::error::Error;
use crate::eval;
use crate::model::{Assigned, Cx, Env};

/// Runs `body` with the variables of `own` in the current state.
pub(super) fn over<'a, T>(
    cx: &mut Cx<'a>,
    own: &[Own],
    body: impl FnOnce(&mut Cx<'a>) -> Result<T, Error>,
) -> Result<T, Error> {
    if own.is_empty() {
        return body(cx);
    }
    let mut values = Vec::with_capacity(own.len());
    for variable in own {
        let value = eval::eval(cx, variable.value, &Env::default(), &Assigned::default())?;
        values.push((variable.var, value));
    }
    let names = cx.model.names.clone();
    let state = cx.model.state.clone();
    for (variable, (var, value)) in own.iter().zip(values) {
        if cx.model.names.len() <= var.index() {
            cx.model.names.resize(var.index() + 1, String::new());
        }
        cx.model.names[var.index()].clone_from(&variable.name);
        cx.model.state.insert(var, value);
    }
    let result = body(cx);
    cx.model.names = names;
    cx.model.state = state;
    result
}
