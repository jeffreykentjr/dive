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
    require(
        model.action_constraints.is_empty(),
        "induction replay with action constraints",
    )?;
    require(
        matches!(model.check_assumptions(), AssumptionOutcome::AllTrue),
        "induction replay assumptions",
    )?;
    let first = states.first().ok_or("missing induction state")?;
    require(
        states.len() == 1 + usize::from(matches!(failure, Failure::Step { .. })),
        "wrong induction witness length",
    )?;
    require(
        states
            .iter()
            .all(|state| state.len() == model.ir.vars().len() && state.iter().all(Option::is_some)),
        "incomplete induction state",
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
        require(!model.init.is_empty(), "missing Init")?;
        for init in &model.init {
            require(
                read(model, &init.pred, &St::initial(first.clone()))?,
                "induction witness outside Init",
            )?;
        }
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
