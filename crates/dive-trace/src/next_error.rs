//! Fresh source-bound Next replay with independently proved demand order.

use dive_eval::{ErrorClass, EvalError};
use dive_model::Model;

use crate::validate::other_diagnostic;
use crate::{Check, Failure, NextStateEndpoint, State, Validation};

#[allow(
    clippy::too_many_lines,
    reason = "one fresh runtime owns the preflight, the primary and its diagnostic"
)]
pub(crate) fn replay(
    model: &Model,
    state: &State,
    state_index: usize,
    ec: &str,
    endpoint: &NextStateEndpoint,
    host: &crate::validate::TraceHost,
    control: Option<&dyn dive_eval::HostControl>,
) -> Result<Validation, EvalError> {
    let poll = || {
        control.map_or(Ok(()), |control| {
            control.check().map_err(EvalError::interrupted)
        })
    };
    poll()?;
    let temporal_first = crate::next_temporal::needed(model) && state_index == 0;
    // D-053: a later Next error the temporal replay cannot place in TLC's
    // order is validated as an ordinary Next error; the temporal properties
    // are bystanders. The word claims only a behavior and its Next error.
    let mut temporal_bystander = false;
    if temporal_first {
        if let Some(refusal) = crate::next_temporal::first_source(model, state, control)? {
            return Ok(refusal);
        }
    } else if crate::next_temporal::needed(model) {
        let validation =
            crate::next_temporal::replay(model, state, state_index, ec, endpoint, host, control)?;
        if !matches!(validation, Validation::Unsupported(_)) {
            return Ok(validation);
        }
        temporal_bystander = true;
    }
    if let Some(refusal) = actions_preflight_for(
        model,
        false,
        control,
        Some(host),
        temporal_first || temporal_bystander,
    )? {
        return Ok(refusal);
    }
    // A diagnostic receiver catch requires its actual first-source history.
    // Prefix validation has a separate runtime; reconstruct Init here before
    // ordinary Next, retaining this runtime into diagnostic Next execution.
    if endpoint.deciding_code() == Some(2147) {
        if state_index != 0 {
            return Ok(Validation::Unsupported(
                "the validator confirms this error only in an initial state".into(),
            ));
        }
        if let Some(refusal) = preflight(model, true, control)? {
            return Ok(refusal);
        }
        let initial = crate::ordered::Driver {
            initial: true,
            step_error: false,
            model,
            source: state,
            level: 0,
            host,
            control,
        };
        match initial.initial_source()? {
            crate::ordered::Event::End => {}
            crate::ordered::Event::Refused(reason) => return Ok(Validation::Unsupported(reason)),
            _ => {
                return Ok(invalid(
                    state_index,
                    "Init fails before the claimed Next receiver",
                ));
            }
        }
    }
    let driver = crate::ordered::Driver {
        initial: false,
        step_error: false,
        model,
        source: state,
        level: state_index.saturating_add(1),
        host,
        control,
    };
    let error = match driver
        .primary(endpoint.ordered_codes().is_none() || endpoint.deciding_code() == Some(2147))?
    {
        crate::ordered::Event::Error {
            site: crate::ordered::Site::Next,
            error,
            ..
        } => error,
        crate::ordered::Event::Error { .. } => {
            return Ok(invalid(
                state_index,
                "an earlier candidate check fails at a different evaluation site",
            ));
        }
        crate::ordered::Event::Partial { .. } => {
            return Ok(invalid(
                state_index,
                "Next emits an incomplete candidate before the claimed error",
            ));
        }
        crate::ordered::Event::Failed { check, detail } => {
            return Ok(Validation::Invalid(Failure {
                state: state_index,
                check,
                detail,
            }));
        }
        crate::ordered::Event::Refused(reason) => return Ok(Validation::Unsupported(reason)),
        crate::ordered::Event::End => {
            return Ok(invalid(
                state_index,
                "Next completed without the claimed error",
            ));
        }
    };
    // With temporal obligations only an EvalException keeps its own class;
    // TLC's report for any other Next primary depends on the fairness row.
    if temporal_first && (!error.is_eval_exception() || endpoint.ordered_codes().is_none()) {
        return Ok(Validation::Unsupported(
            "the validator cannot tell which error code TLC gives this error".into(),
        ));
    }
    let validation = match_error(model, &error, state_index, ec, endpoint)?;
    if validation != Validation::Valid {
        return Ok(validation);
    }
    let result = check_diagnostic(&driver, &error, endpoint, state_index)?;
    poll()?;
    Ok(result)
}

fn check_diagnostic(
    driver: &crate::ordered::Driver<'_>,
    error: &EvalError,
    endpoint: &NextStateEndpoint,
    state_index: usize,
) -> Result<Validation, EvalError> {
    if let Some((reported, deciding)) = endpoint.ordered_codes() {
        let actual_reported = match error.exception_kind() {
            Some(dive_eval::ExceptionKind::EvalException) => error.ec().code(),
            Some(dive_eval::ExceptionKind::ToolRuntime) => 1000,
            None => {
                return Ok(Validation::Unsupported(
                    "the validator cannot tell which error code TLC gives this error".into(),
                ));
            }
        };
        if reported != actual_reported {
            return Ok(invalid(
                state_index,
                "reported wrapper differs from the actual primary exception",
            ));
        }
        let secondary = match if deciding == 2147 {
            driver.diagnostic_sources()?
        } else {
            driver.diagnostic()?
        } {
            crate::ordered::Event::Error {
                site: crate::ordered::Site::Next,
                error,
                ..
            } => error,
            crate::ordered::Event::Refused(reason) => return Ok(Validation::Unsupported(reason)),
            crate::ordered::Event::Error { .. } => {
                return Ok(Validation::Unsupported(
                    "evaluating the error again raises one in another check, which the validator does not confirm".into(),
                ));
            }
            _ => {
                return Ok(other_diagnostic(
                    state_index,
                    "diagnostic replay completes or stops quietly instead of the claimed error",
                ));
            }
        };
        if deciding == 2147 {
            return Ok(if same_function_receiver(error, &secondary) {
                Validation::Valid
            } else {
                Validation::Unsupported(
                    "the validator cannot tell which error code TLC gives this error".into(),
                )
            });
        }
        if crate::ordered_prefix::may_decide_fingerprint(driver.model, &secondary) {
            return Ok(Validation::Unsupported(
                "the error may come from storing a state, and then TLC gives it another error code"
                    .into(),
            ));
        }
        let actual_deciding = match secondary.exception_kind() {
            Some(dive_eval::ExceptionKind::EvalException) => secondary.ec().code(),
            Some(dive_eval::ExceptionKind::ToolRuntime) => 2103,
            None => {
                return Ok(Validation::Unsupported(
                    "the validator cannot tell which error code TLC gives this error".into(),
                ));
            }
        };
        if actual_deciding != deciding {
            return Ok(other_diagnostic(
                state_index,
                "deciding wrapper differs from the actual diagnostic exception",
            ));
        }
    }
    Ok(Validation::Valid)
}

fn same_function_receiver(primary: &EvalError, diagnostic: &EvalError) -> bool {
    primary.class() == ErrorClass::Eval
        && diagnostic.class() == ErrorClass::Eval
        && primary.ec() == diagnostic.ec()
        && primary.is_eval_exception() == diagnostic.is_eval_exception()
        && primary.exception_kind().is_some()
        && primary.exception_kind() == diagnostic.exception_kind()
        && primary.origin().is_some()
        && primary.origin() == diagnostic.origin()
        && primary.value_method().is_some_and(|receiver| {
            receiver.method() == dive_eval::ValueMethod::FunctionMaterialize
                && receiver.source().is_none()
                && diagnostic.value_method().is_some_and(|actual| {
                    actual.method() == receiver.method()
                        && actual.constructor() == receiver.constructor()
                        && actual.source() == Some(actual.constructor())
                })
        })
}

fn match_error(
    model: &Model,
    error: &EvalError,
    state_index: usize,
    ec: &str,
    endpoint: &NextStateEndpoint,
) -> Result<Validation, EvalError> {
    if error.class() != ErrorClass::Eval {
        return if error.class() == ErrorClass::Unsupported {
            Ok(Validation::Unsupported(error.to_string()))
        } else {
            Err(error.clone())
        };
    }
    if error.ec().name() != ec {
        return Ok(invalid(
            state_index,
            "the first Next error has a different underlying class",
        ));
    }
    let Some(observed) = NextStateEndpoint::from_error(&model.ir, error) else {
        return Ok(Validation::Unsupported(
            "the error of Next has no position in the specification".into(),
        ));
    };
    if observed.instantiated() && endpoint.ordered_codes().is_none() {
        return Ok(Validation::Unsupported(
            "the validator does not confirm an error of Next in an instantiated module".into(),
        ));
    }
    if !endpoint.matches_error_source(&model.ir, error) {
        return Ok(invalid(
            state_index,
            "the first Next error has a different source context",
        ));
    }
    Ok(Validation::Valid)
}

fn invalid(state: usize, detail: &str) -> Validation {
    Validation::Invalid(Failure {
        state,
        check: Check::Ending,
        detail: detail.into(),
    })
}

pub(crate) fn preflight(
    model: &Model,
    initial: bool,
    control: Option<&dyn dive_eval::HostControl>,
) -> Result<Option<Validation>, EvalError> {
    actions_preflight(model, initial, control, None)
}

pub(crate) fn actions_preflight(
    model: &Model,
    initial: bool,
    control: Option<&dyn dive_eval::HostControl>,
    host: Option<&crate::validate::TraceHost>,
) -> Result<Option<Validation>, EvalError> {
    actions_preflight_for(model, initial, control, host, false)
}

/// `temporal_proved`: [`crate::next_temporal::first_source`] has admitted this
/// model's temporal obligations, so they are not a reason to refuse.
pub(crate) fn actions_preflight_for(
    model: &Model,
    initial: bool,
    control: Option<&dyn dive_eval::HostControl>,
    host: Option<&crate::validate::TraceHost>,
    temporal_proved: bool,
) -> Result<Option<Validation>, EvalError> {
    if let Some(feature) = model.unsupported.iter().find(|feature| {
        !temporal_proved || feature.kind != dive_model::UnsupportedKind::TemporalProperty
    }) {
        return Ok(Some(Validation::Unsupported(format!(
            "the validator does not confirm an error of Next in a model that uses {}",
            feature.feature,
        ))));
    }
    if model.view.is_some()
        || model.symmetry.is_some()
        || (!temporal_proved
            && (!model.temporals.is_empty() || !model.implied_temporals.is_empty()))
    {
        return Ok(Some(Validation::Unsupported(
            "the validator does not confirm an error of Next in a model with VIEW, SYMMETRY or a temporal property".into(),
        )));
    }
    effects_preflight(model, initial, control, host)
}

/// Refuses a model that uses an unsupported feature.
pub(crate) fn feature_preflight(model: &Model) -> Option<Validation> {
    model
        .unsupported
        .iter()
        .find(|feature| feature.kind == dive_model::UnsupportedKind::Feature)
        .map(|feature| {
            Validation::Unsupported(format!(
                "the validator does not confirm an evaluation error in a model that uses {}",
                feature.feature,
            ))
        })
}

/// Refuses a model that uses an unsupported feature or whose actions have
/// side effects. Temporal properties and `SYMMETRY` are no reason to refuse:
/// they do not take part in the evaluation of an action.
pub(crate) fn effects_preflight(
    model: &Model,
    initial: bool,
    control: Option<&dyn dive_eval::HostControl>,
    host: Option<&crate::validate::TraceHost>,
) -> Result<Option<Validation>, EvalError> {
    if let Some(refusal) = feature_preflight(model) {
        return Ok(Some(refusal));
    }
    let actions = if initial {
        &model.init_actions
    } else {
        &model.actions
    };
    let impure = |action: &dive_eval::next::Action| {
        model
            .ir
            .node(action.expr())
            .effects
            .intersects(dive_ir::Effects::IMPURE)
    };
    // A guarded replay must establish the same closed syntax for every split
    // action, including siblings whose callable targets are unknown before binding.
    let guarded_prints = !initial
        && host.is_some_and(|host| host.next_error.load(std::sync::atomic::Ordering::Relaxed))
        && actions.iter().any(impure);
    for action in actions {
        if let Some(control) = control {
            control.check().map_err(EvalError::interrupted)?;
        }
        if model.evaluator.action_shares_side_effects(action)
            || if guarded_prints {
                !crate::diagnostic::closed_action(model, action.expr(), &action.scope())
            } else {
                impure(action)
            }
        {
            return Ok(Some(Validation::Unsupported(
                "the validator does not confirm an error of Next in a model whose evaluation has side effects, such as printing or TLCSet".into(),
            )));
        }
    }
    Ok(None)
}
