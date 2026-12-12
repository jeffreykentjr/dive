//! Independent replay of a temporal property's error on an initial state
//! ([`crate::Ending::InitialTemporalError`], #1716).
//!
//! The checker's own walk is not consulted: this reads the freshly bound
//! model's temporal formulas and shares only the evaluator. TLC's tableau for
//! the negation `[]~S` of a property `<>S` has one node, whose only state
//! predicate is `~S`, so TLC evaluates `S` on every initial state it queues.
//! The first property of that shape whose `S` raises an error on the state,
//! in the order TLC holds the properties, must raise the claimed one.

use dive_eval::{ErrorClass, EvalError, St};
use dive_ir::{Expr, ExprId, Level, OpRef};
use dive_model::Model;
use dive_value::Value;

use crate::endpoint::TemporalStateEndpoint;
use crate::row_demand::FormulaError;

/// Whether the first `<>S` property whose `S` fails on `state` raises `ec`
/// at `endpoint`'s source. `Ok(Err(detail))` is an invalid claim.
pub(crate) fn replay(
    model: &Model,
    state: &crate::State,
    ec: &str,
    endpoint: &TemporalStateEndpoint,
    control: Option<&dyn dive_eval::HostControl>,
) -> Result<Result<(), String>, FormulaError> {
    let here = St::state(state.clone());
    for property in model.temporals.iter().chain(&model.implied_temporals) {
        if let Some(control) = control {
            control.check().map_err(EvalError::interrupted)?;
        }
        let Some(body) = eventually_state(model, property.pred.expr, 64) else {
            continue;
        };
        match model
            .evaluator
            .eval_scoped(&property.pred.scope, body, &here)
        {
            Ok(Value::Bool(_)) => {}
            Ok(_) => {
                return Err(FormulaError::Reference(
                    "an initial temporal state predicate that is not a Boolean".into(),
                ));
            }
            Err(error) if error.class() == ErrorClass::Eval && error.is_eval_exception() => {
                if error.ec().name() != ec {
                    return Ok(Err(format!(
                        "the first independent temporal error on this initial state is {}, not {ec}",
                        error.ec().name()
                    )));
                }
                if !endpoint.same_error(&model.ir, &error) {
                    return Ok(Err(
                        "the first independent temporal error on this initial state has a different source".into(),
                    ));
                }
                return Ok(Ok(()));
            }
            Err(error) => return Err(FormulaError::Evaluation(error)),
        }
    }
    Ok(Err(
        "no temporal property's state predicate raises an error on this initial state".into(),
    ))
}

/// The state predicate `S` of `<>S`, through definitions without arguments.
fn eventually_state(model: &Model, expression: ExprId, fuel: u32) -> Option<ExprId> {
    let fuel = fuel.checked_sub(1)?;
    match model.ir.expr(expression) {
        Expr::Def(definition)
        | Expr::Apply {
            callee: OpRef::Def(definition),
            ..
        } => {
            if let Expr::Apply { args, .. } = model.ir.expr(expression)
                && !args.is_empty()
            {
                return None;
            }
            if model.evaluator.redirected(*definition) != *definition
                || model.evaluator.is_value_override(*definition)
            {
                return None;
            }
            let def = model.ir.def(*definition);
            if !def.params.is_empty() || def.recursive || def.std.is_some() {
                return None;
            }
            eventually_state(model, def.body, fuel)
        }
        Expr::Eventually(body) if model.ir.node(*body).level == Level::State => Some(*body),
        _ => None,
    }
}
