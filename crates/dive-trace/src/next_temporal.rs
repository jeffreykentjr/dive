//! Independent primitive Next errors before a second temporal row completes.

use dive_eval::{ErrorClass, EvalError, ExceptionKind, HostControl};
use dive_model::Model;

use crate::ordered::{Driver, Event, Site};
use crate::{Check, Failure, NextStateEndpoint, State, Validation};

pub(crate) fn needed(model: &Model) -> bool {
    model
        .unsupported
        .iter()
        .any(|feature| feature.kind == dive_model::UnsupportedKind::TemporalProperty)
        || !model.temporals.is_empty()
        || !model.implied_temporals.is_empty()
}

#[allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "one fresh runtime owns both source reconstruction and terminal diagnostic execution"
)]
pub(crate) fn replay(
    model: &Model,
    claimed: &State,
    state_index: usize,
    ec: &str,
    endpoint: &NextStateEndpoint,
    host: &crate::validate::TraceHost,
    control: Option<&dyn HostControl>,
) -> Result<Validation, EvalError> {
    let refuse = |message: &str| Validation::Unsupported(message.into());
    if state_index != 1
        || endpoint.ordered_codes().is_none()
        || model.implied_temporals.is_empty()
        || !model.temporals.is_empty()
        || model.view.is_some()
        || model.symmetry.is_some()
        || model.alias.is_some()
        || !model.constraints.is_empty()
        || !model.action_constraints.is_empty()
        || !model.invariants.is_empty()
        || !model.implied_inits.is_empty()
        || !model.implied_actions.is_empty()
        || model
            .unsupported
            .iter()
            .any(|feature| feature.kind != dive_model::UnsupportedKind::TemporalProperty)
    {
        return Ok(refuse(
            "the validator confirms an error of Next beside a temporal property only in a model without VIEW, SYMMETRY, constraints, invariants or safety properties, at the second state",
        ));
    }
    for action in model.init_actions.iter().chain(&model.actions) {
        if let Some(control) = control {
            control.check().map_err(EvalError::interrupted)?;
        }
        if model
            .ir
            .node(action.expr())
            .effects
            .intersects(dive_ir::Effects::IMPURE)
            || model.evaluator.action_shares_side_effects(action)
            || action.scope().has_substitutions()
        {
            return Ok(refuse(
                "the validator does not confirm this error when Init or Next has side effects, such as printing or TLCSet, or comes from an INSTANCE with substitutions",
            ));
        }
    }
    let initial = Driver {
        initial: true,
        step_error: false,
        model,
        source: claimed,
        level: 0,
        host,
        control,
    };
    let first = match initial.sole_source()? {
        Ok(source) => source,
        Err(event) => return Ok(event_result(event, 0)),
    };
    if !recurrences(model, &first, true) {
        return Ok(refuse(
            "the validator confirms this error only when each temporal property has the form []<>P and P is true in the first state",
        ));
    }
    let prior = Driver {
        initial: false,
        step_error: false,
        source: &first,
        level: 1,
        ..initial
    };
    let second = match prior.sole_source()? {
        Ok(source) => source,
        Err(event) => return Ok(event_result(event, 0)),
    };
    if second == first || &second != claimed {
        return Ok(invalid(
            "claimed terminal row is not the sole newly admitted successor",
        ));
    }
    if !recurrences(model, &second, false) {
        return Ok(refuse(
            "the validator cannot evaluate a temporal property's state predicate in the last state",
        ));
    }
    // The sole completed source satisfies each recurrence. The next source
    // has no completed row or implicit stutter: its generator must fail before
    // any emission. No temporal accepting cycle or atom error precedes it.
    let terminal = Driver {
        initial: false,
        step_error: false,
        source: &second,
        level: 2,
        ..initial
    };
    let primary = match terminal.primary(true)? {
        Event::Error {
            site: Site::Next,
            error,
            ..
        } => error,
        event => return Ok(event_result(event, 1)),
    };
    if !primitive(&primary) {
        return Ok(refuse(
            "the validator cannot tell which error code TLC gives this error",
        ));
    }
    if primary.ec().name() != ec || !endpoint.matches_error_source(&model.ir, &primary) {
        return Ok(invalid(
            "actual temporal Next cause/source differs from the claim",
        ));
    }
    let diagnostic = match terminal.diagnostic()? {
        Event::Error {
            site: Site::Next,
            error,
            ..
        } => error,
        event => return Ok(crate::validate::of_diagnostic(event_result(event, 1))),
    };
    if !primitive(&diagnostic)
        || diagnostic.origin() != primary.origin()
        || !endpoint.matches_error_source(&model.ir, &diagnostic)
    {
        return Ok(refuse(
            "evaluating the error again raises another error, so the validator cannot tell which one TLC reports",
        ));
    }
    terminal.poll()?;
    Ok(if endpoint.ordered_codes() == Some((2179, 2179)) {
        Validation::Valid
    } else {
        invalid("temporal Next reported/deciding codes differ from actual execution")
    })
}

/// Admits a Next error on the first initial state of a temporal model to the
/// ordinary Next replay, or says why not (`Some`).
///
/// TLC reports an `EvalException` raised by Next on the first initial state
/// itself: the fairness row it still processes afterwards cannot replace that
/// primary (the `RowDifferentPrimary`, `DivRow` and `AssertNext` goldens of
/// the `fairness-primary` corpus). Temporal work TLC does earlier could: the
/// tableau's state predicates on every initial state, and every temporal check
/// on the row of an initial state it processes before the claimed one. So the
/// claimed state must be the first initial state admitted by the constraints,
/// and each state-level part of each temporal formula must evaluate to a
/// Boolean on every admitted initial state
/// (`Model::first_initial_next_error_precedes_temporal_errors`).
pub(crate) fn first_source(
    model: &Model,
    claimed: &State,
    control: Option<&dyn HostControl>,
) -> Result<Option<Validation>, EvalError> {
    let refuse = |message: &str| Ok(Some(Validation::Unsupported(message.into())));
    if model.view.is_some()
        || model.symmetry.is_some()
        || model.alias.is_some()
        || !model.action_constraints.is_empty()
        || !model.invariants.is_empty()
        || !model.implied_inits.is_empty()
        || !model.implied_actions.is_empty()
        || model
            .unsupported
            .iter()
            .any(|feature| feature.kind != dive_model::UnsupportedKind::TemporalProperty)
    {
        return refuse(
            "the validator does not confirm an error of Next beside a temporal property in this kind of model",
        );
    }
    for action in model.init_actions.iter().chain(&model.actions) {
        if let Some(control) = control {
            control.check().map_err(EvalError::interrupted)?;
        }
        if model
            .ir
            .node(action.expr())
            .effects
            .intersects(dive_ir::Effects::IMPURE)
            || model.evaluator.action_shares_side_effects(action)
            || action.scope().has_substitutions()
        {
            return refuse(
                "the validator does not confirm this error when Init or Next has side effects, such as printing or TLCSet, or comes from an INSTANCE with substitutions",
            );
        }
    }
    if model.constraints.iter().any(|constraint| {
        let pred = &constraint.pred;
        model
            .ir
            .node(pred.expr)
            .effects
            .intersects(dive_ir::Effects::IMPURE)
            || model.evaluator.scope_has_effects(&pred.scope)
            || pred.scope.has_substitutions()
    }) {
        return refuse(
            "the validator does not confirm this error when a CONSTRAINT has side effects or comes from an INSTANCE with substitutions",
        );
    }
    let mut poll = || control.map_or(Ok(()), |c| c.check().map_err(EvalError::interrupted));
    if !model.first_initial_next_error_precedes_temporal_errors(claimed, &mut poll)? {
        return refuse(
            "the last state is not the first initial state the constraints admit, or a state predicate of a temporal property may fail in an initial state, so an earlier error is possible",
        );
    }
    Ok(None)
}

fn primitive(error: &EvalError) -> bool {
    error.class() == ErrorClass::Eval
        && error.ec().code() == 2179
        && error.exception_kind() == Some(ExceptionKind::EvalException)
        && error.value_method().is_none()
        && error.origin().is_some()
}

fn recurrences(model: &Model, state: &State, must_hold: bool) -> bool {
    model.implied_temporals.iter().all(|property| {
        let pred = &property.pred;
        if pred.scope.has_substitutions() || model.evaluator.scope_has_effects(&pred.scope) {
            return false;
        }
        let mut expression = pred.expr;
        for _ in 0..16 {
            let definition = match model.ir.expr(expression) {
                dive_ir::Expr::Def(definition) => *definition,
                dive_ir::Expr::Apply {
                    callee: dive_ir::OpRef::Def(definition),
                    args,
                } if args.is_empty() => *definition,
                _ => break,
            };
            if model.evaluator.redirected(definition) != definition
                || model.evaluator.is_value_override(definition)
            {
                return false;
            }
            let definition = model.ir.def(definition);
            if !definition.params.is_empty() || definition.recursive || definition.std.is_some() {
                return false;
            }
            expression = definition.body;
        }
        let dive_ir::Expr::Always(eventually) = model.ir.expr(expression) else {
            return false;
        };
        let dive_ir::Expr::Eventually(atom) = model.ir.expr(*eventually) else {
            return false;
        };
        let dive_ir::Expr::Builtin {
            op: dive_ir::BuiltinOp::Eq,
            args,
        } = model.ir.expr(*atom)
        else {
            return false;
        };
        if args.len() != 2 {
            return false;
        }
        let (variable, literal) = match (model.ir.expr(args[0]), model.ir.expr(args[1])) {
            (dive_ir::Expr::Var { var, primed: false }, dive_ir::Expr::Num(literal))
            | (dive_ir::Expr::Num(literal), dive_ir::Expr::Var { var, primed: false }) => {
                (*var, literal)
            }
            _ => return false,
        };
        let Ok(literal) = literal.parse::<i32>() else {
            return false;
        };
        matches!(state.get(variable.index()), Some(Some(dive_value::Value::Int(value)))
            if !must_hold || *value == i64::from(literal))
    })
}

fn invalid(detail: &str) -> Validation {
    Validation::Invalid(Failure {
        state: 1,
        check: Check::Ending,
        detail: detail.into(),
    })
}

fn event_result(event: Event, state: usize) -> Validation {
    match event {
        Event::Refused(reason) => Validation::Unsupported(reason),
        Event::Failed { check, detail } => Validation::Invalid(Failure {
            state,
            check,
            detail,
        }),
        _ => Validation::Invalid(Failure {
            state,
            check: Check::Ending,
            detail: "actual temporal prefix or terminal execution differs from the claim".into(),
        }),
    }
}
