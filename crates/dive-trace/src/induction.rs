//! Replay one failed induction obligation against the concrete model.
//! A candidate state need not be reachable, so this check is separate
//! from counterexample validation.

use dive_eval::{AssumptionOutcome, St};
use dive_ir::{Expr, JunctionKind};
use dive_model::{Model, Pred};

use crate::State;

/// The failed premise claimed by an induction checker.
#[derive(Clone, Copy, Debug)]
pub enum Failure<'a> {
    /// Init does not establish the named predicate.
    Initial(&'a str),
    /// An admitted candidate state violates the property.
    Implication,
    /// A candidate step fails to preserve the candidate or to ensure safety.
    Step {
        /// The source name or positional label of this alternative.
        action: &'a str,
        /// Zero-based position in the top-level disjunction of Next.
        ordinal: usize,
        /// Whether the destination violates the property directly.
        safety: bool,
    },
}

fn require(ok: bool, reason: &str) -> Result<(), String> {
    if ok { Ok(()) } else { Err(reason.to_owned()) }
}

fn read(model: &Model, pred: &Pred, state: &St) -> Result<bool, String> {
    model.eval_boolean(pred, state).map_err(|e| e.to_string())
}

fn holds(model: &Model, name: &str, state: &St) -> Result<bool, String> {
    let id = model
        .ir
        .root_def(name)
        .ok_or_else(|| format!("unknown induction predicate {name}"))?;
    let def = model.ir.def(id);
    require(
        def.params.is_empty(),
        "expected a nullary induction predicate",
    )?;
    let scope = model.evaluator.scope(id).map_err(|e| e.to_string())?;
    read(model, &Pred::new(def.body, scope), state)
}

fn admitted(model: &Model, state: &St) -> Result<(), String> {
    for constraint in &model.constraints {
        require(
            read(model, &constraint.pred, state)?,
            "induction state outside the constraint",
        )?;
    }
    Ok(())
}

fn action(model: &Model, ordinal: usize, label: &str, step: &St) -> Result<(), String> {
    let next = model.next.as_ref().ok_or("no action for induction step")?;
    require(read(model, next, step)?, "step does not satisfy Next")?;
    let Expr::Junction {
        kind: JunctionKind::Or,
        items,
        ..
    } = &model.ir.node(next.expr).expr
    else {
        return require(
            ordinal == 0 && label == "Next",
            "incorrect single action label",
        );
    };
    let &expr = items.get(ordinal).ok_or("induction action outside Next")?;
    let name = match model.ir.node(expr).expr {
        Expr::Def(id) => model.ir.def(id).name.clone(),
        _ => format!("Next[{}]", ordinal + 1),
    };
    require(name == label, "wrong induction action label")?;
    require(
        read(model, &Pred::new(expr, next.scope.clone()), step)?,
        "step does not satisfy the named action",
    )
}

/// The first of `count` complete states of a model that replay can decide.
fn complete<'a>(model: &Model, states: &'a [State], count: usize) -> Result<&'a State, String> {
    require(
        model.action_constraints.is_empty(),
        "induction replay with action constraints",
    )?;
    require(
        matches!(model.check_assumptions(), AssumptionOutcome::AllTrue),
        "induction replay assumptions",
    )?;
    let first = states.first().ok_or("missing induction state")?;
    require(states.len() == count, "wrong induction witness length")?;
    require(
        states
            .iter()
            .all(|state| state.len() == model.ir.vars().len() && state.iter().all(Option::is_some)),
        "incomplete induction state",
    )?;
    Ok(first)
}

fn initial(model: &Model, state: &State) -> Result<(), String> {
    require(!model.init.is_empty(), "missing Init")?;
    for init in &model.init {
        require(
            read(model, &init.pred, &St::initial(state.clone()))?,
            "induction witness outside Init",
        )?;
    }
    Ok(())
}

/// The first configured invariant that is false in `state`.
fn broken(model: &Model, state: &St) -> Result<Option<String>, String> {
    for invariant in &model.invariants {
        if !read(model, &invariant.pred, state)? {
            return Ok(Some(invariant.name.clone()));
        }
    }
    Ok(None)
}

/// The failed step of an induction on all configured invariants together.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Configured {
    /// An initial state breaks an invariant.
    Initiation,
    /// A state that satisfies the invariants has no successor.
    Deadlock,
    /// A step from a state that satisfies the invariants breaks one.
    Consecution,
}

/// Checks the state or step that `failure` claims against the original
/// model, and returns the invariant it breaks, or `None` for a deadlock. As
/// for [`validate`], a valid result makes no claim that a behavior reaches
/// the state.
///
/// # Errors
///
/// As [`validate`].
///
/// ```no_run
/// # fn check(model: &dive_model::Model, states: &[dive_trace::State]) -> Result<(),String> {
/// use dive_trace::induction::{validate_configured, Configured};
/// let broken = validate_configured(model, states, Configured::Consecution)?;
/// # let _ = broken;
/// # Ok(())
/// # }
/// ```
pub fn validate_configured(
    model: &Model,
    states: &[State],
    failure: Configured,
) -> Result<Option<String>, String> {
    let step = failure == Configured::Consecution;
    let first = complete(model, states, 1 + usize::from(step))?;
    let source = St::state(first.clone());
    let shows = |name: Option<String>| {
        name.map(Some)
            .ok_or_else(|| "the state satisfies every invariant".to_owned())
    };
    if failure == Configured::Initiation {
        initial(model, first)?;
        return shows(broken(model, &source)?);
    }
    admitted(model, &source)?;
    if let Some(name) = broken(model, &source)? {
        return Err(format!("the source does not satisfy {name}"));
    }
    let next = model.next.as_ref().ok_or("no action for induction step")?;
    if !step {
        require(
            model.settings.check_deadlock,
            "deadlock checking is off in the model",
        )?;
        let successor = crate::enabled::deadlock_successor(model, next, first)
            .map_err(|error| error.to_string())?;
        require(!successor, "the claimed deadlock has a successor")?;
        return Ok(None);
    }
    let last = &states[1];
    require(
        read(model, next, &St::action(first.clone(), last.clone()))?,
        "step does not satisfy Next",
    )?;
    shows(broken(model, &St::state(last.clone()))?)
}

/// Check a candidate valuation against the original Init, or an admitted
/// candidate state and, for consecution, its actual action and destination.
/// The source names are nullary state predicates. A valid result establishes
/// failure of the obligation only, with no claim of reachability.
///
/// # Errors
///
/// Wrong arity, a failed premise, an evaluation error, or an unsupported
/// model. This checker does not assume any proof engine's encoding.
///
/// ```no_run
/// # fn check(model: &dive_model::Model, states: &[dive_trace::State]) -> Result<(),String> {
/// use dive_trace::induction::{validate, Failure};
/// validate(model, states, "Layout", "Candidate", "Safe", Failure::Implication)
/// # }
/// ```
pub fn validate(
    model: &Model,
    states: &[State],
    layout: &str,
    candidate: &str,
    property: &str,
    failure: Failure<'_>,
) -> Result<(), String> {
    let first = complete(
        model,
        states,
        1 + usize::from(matches!(failure, Failure::Step { .. })),
    )?;
    let source = St::state(first.clone());
    require(
        holds(model, layout, &source)?,
        "induction source outside layout",
    )?;
    if let Failure::Initial(name) = failure {
        require(
            name == candidate || name == property,
            "unrelated initial predicate",
        )?;
        initial(model, first)?;
        return require(!holds(model, name, &source)?, "initial predicate holds");
    }
    admitted(model, &source)?;
    require(
        holds(model, candidate, &source)?,
        "induction source outside candidate",
    )?;
    let Failure::Step {
        action: label,
        ordinal,
        safety,
    } = failure
    else {
        return require(
            !holds(model, property, &source)?,
            "source satisfies the property",
        );
    };
    let last = states[1].clone();
    let step = St::action(first.clone(), last.clone());
    action(model, ordinal, label, &step)?;
    let destination = St::state(last);
    require(
        holds(model, layout, &destination)?,
        "induction destination outside layout",
    )?;
    let failed = if safety {
        property
    } else {
        admitted(model, &destination)?;
        candidate
    };
    require(
        !holds(model, failed, &destination)?,
        "destination satisfies the claimed predicate",
    )
}
