//! Partial terminal candidates are generated, never decoded as complete states.

use dive_eval::next::Flow;
use dive_eval::{ErrorClass, EvalError, HostControl};
use dive_model::Model;

use crate::{Check, Failure, PartialNextEndpoint, State, Validation};

pub(crate) fn replay(
    model: &Model,
    state: &State,
    terminal: usize,
    endpoint: &PartialNextEndpoint,
    host: &crate::validate::TraceHost,
    control: Option<&dyn HostControl>,
) -> Result<Validation, EvalError> {
    crate::error_claim::poll(control)?;
    let variables = crate::variables(model);
    let unassigned: std::collections::BTreeSet<_> = endpoint.unassigned().iter().collect();
    if unassigned.len() != endpoint.unassigned().len()
        || endpoint
            .unassigned()
            .iter()
            .any(|name| endpoint.assignments().contains_key(name))
        || endpoint.assignments().len() + endpoint.unassigned().len() != variables.len()
        || endpoint
            .assignments()
            .keys()
            .chain(endpoint.unassigned())
            .any(|name| !variables.contains(name))
    {
        return Ok(invalid(
            terminal,
            "partial bindings must partition the model's variables",
        ));
    }
    let mut expected = Vec::with_capacity(variables.len());
    for name in &variables {
        expected.push(if let Some(value) = endpoint.assignments().get(name) {
            match crate::value_json::from_json(value, &model.names, model.evaluator.options().ctx) {
                Ok(value) => Some(value),
                Err(_) => return Ok(invalid(terminal, "invalid assigned terminal value")),
            }
        } else {
            None
        });
    }
    // The first incomplete candidate where the order of the search can be
    // read. Otherwise, as for an evaluation error ([`crate::error_claim`]),
    // the claim holds when Next generates this candidate at all.
    let ordered = first(model, state, terminal, endpoint, &expected, host, control)?;
    if !matches!(ordered, Validation::Unsupported(_)) || endpoint.initial() {
        return Ok(ordered);
    }
    any(model, state, terminal, endpoint, &expected, host, control)
}

/// Whether some action of `Next` generates the claimed incomplete candidate.
fn any(
    model: &Model,
    source: &State,
    terminal: usize,
    endpoint: &PartialNextEndpoint,
    expected: &[Option<dive_value::Value>],
    host: &crate::validate::TraceHost,
    control: Option<&dyn HostControl>,
) -> Result<Validation, EvalError> {
    if let Some(refusal) = crate::next_error::effects_preflight(model, false, control, Some(host))?
    {
        return Ok(refusal);
    }
    let mut open = None;
    for action in &model.actions {
        if !endpoint.matches_source(&model.ir, action.expr()) {
            continue;
        }
        let mut found = Ok(false);
        let outcome = model
            .evaluator
            .next_states(action, source, 0, &mut |candidate| {
                found = crate::error_claim::poll(control).and_then(|()| {
                    if candidate.complete() {
                        return Ok(false);
                    }
                    match same(model, candidate.state, expected) {
                        Err(error)
                            if matches!(
                                error.class(),
                                ErrorClass::Eval | ErrorClass::Unsupported
                            ) =>
                        {
                            open.get_or_insert_with(|| error.to_string());
                            Ok(false)
                        }
                        other => other,
                    }
                });
                if matches!(found, Ok(false)) {
                    Flow::Continue
                } else {
                    Flow::Stop
                }
            });
        if found? {
            return Ok(Validation::Valid);
        }
        if let Err(failure) = outcome {
            match failure.error.class() {
                ErrorClass::Eval => {}
                ErrorClass::Unsupported => {
                    open.get_or_insert_with(|| failure.error.to_string());
                }
                _ => return Err(failure.error),
            }
        }
    }
    Ok(open.map_or_else(
        || {
            invalid(
                terminal,
                "Next does not generate the claimed partial candidate",
            )
        },
        Validation::Unsupported,
    ))
}

fn same(
    model: &Model,
    actual: &[Option<dive_value::Value>],
    expected: &[Option<dive_value::Value>],
) -> Result<bool, EvalError> {
    for pair in actual.iter().zip(expected) {
        match pair {
            (None, None) => {}
            (Some(actual), Some(expected)) if model.evaluator.equal_values(actual, expected)? => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The claimed candidate is the first event of the search from `state`.
fn first(
    model: &Model,
    state: &State,
    terminal: usize,
    endpoint: &PartialNextEndpoint,
    expected: &[Option<dive_value::Value>],
    host: &crate::validate::TraceHost,
    control: Option<&dyn HostControl>,
) -> Result<Validation, EvalError> {
    // As for a Next error: an incomplete successor of the first initial state
    // precedes TLC's temporal work once `first_source` admits that work. Of a
    // later state, the word claims only a behavior and its incomplete
    // successor, and the temporal properties are bystanders (D-053).
    let temporal = !endpoint.initial() && crate::next_temporal::needed(model);
    let temporal_first = temporal && terminal == 1;
    if temporal_first
        && let Some(refusal) = crate::next_temporal::first_source(model, state, control)?
    {
        return Ok(refusal);
    }
    if let Some(refusal) = crate::next_error::actions_preflight_for(
        model,
        endpoint.initial(),
        control,
        Some(host),
        temporal,
    )? {
        return Ok(refusal);
    }
    let driver = crate::ordered::Driver {
        initial: endpoint.initial(),
        step_error: false,
        model,
        source: state,
        level: terminal,
        host,
        control,
    };
    match driver.primary(false)? {
        crate::ordered::Event::Partial { state, expression } => {
            if !endpoint.matches_source(&model.ir, expression) {
                return Ok(invalid(
                    terminal,
                    "first incomplete candidate has a different source",
                ));
            }
            if !same(model, &state, expected)? {
                return Ok(invalid(
                    terminal,
                    "first incomplete candidate has different assignments",
                ));
            }
            crate::error_claim::poll(control)?;
            Ok(Validation::Valid)
        }
        crate::ordered::Event::Error { .. } => Ok(invalid(
            terminal,
            if endpoint.initial() {
                "Init raises an evaluation error before the partial candidate"
            } else {
                "Next raises an evaluation error before the partial candidate"
            },
        )),
        crate::ordered::Event::Failed { check, detail } => Ok(Validation::Invalid(Failure {
            state: terminal,
            check,
            detail,
        })),
        crate::ordered::Event::Refused(reason) => Ok(Validation::Unsupported(reason)),
        crate::ordered::Event::End => Ok(invalid(
            terminal,
            "Next completed without the claimed partial candidate",
        )),
    }
}

fn invalid(state: usize, detail: &str) -> Validation {
    Validation::Invalid(Failure {
        state,
        check: Check::Ending,
        detail: detail.into(),
    })
}
