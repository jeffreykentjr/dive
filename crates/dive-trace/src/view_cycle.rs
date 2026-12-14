//! Loops that close on a `VIEW` (`"closure": "view"`, issue #1695).
//!
//! With a `VIEW`, a checker identifies states by their view: a lasso's last
//! state steps to a state `t` that only has the *view* of the state the loop
//! goes back to. Such a word is a real behavior only if the loop can be
//! repeated forever from `t`, with the same truth for every temporal atom the
//! properties read. [`Cycle::prove`] shows this independently of the checker
//! that produced the word:
//!
//! 1. *Masks.* For each loop state `c_i`, the scalar parts the `VIEW` does
//!    not read are hidden ([`dive_eval::hidden`]), the masked state `m_i`.
//! 2. *Steps.* For each loop step `c_i -> c_(i+1)` (the last one to `t`),
//!    the next-state relation has a masked successor `s_i` of `m_i`, decided without the
//!    hidden data, inside the state and action constraints, that matches the
//!    concrete successor. Its known parts outside the next mask (for the last
//!    step, the mask of the loop target `c_b`) equal the next loop state's,
//!    and it hides nothing outside that mask.
//! 3. *Atoms.* Each temporal atom the validator evaluates at a loop position
//!    is also decided on `(m_i, s_i)`, and equal to its concrete value
//!    ([`Cycle::step`], [`Cycle::state`], [`Cycle::enabled`],
//!    [`Cycle::stutters`]).
//!
//! By induction, every state agreeing with `c_i` outside its mask has a
//! successor agreeing with `c_(i+1)` outside its mask (with `c_b` after the
//! last position), and every atom has the same truth at both. `t` agrees with
//! `c_b` that way (step 2), so the loop repeats forever from `t`, and the
//! word's temporal truth, evaluated with the last step going to `t`, is the
//! truth on that behavior.

use dive_eval::Scope;
use dive_eval::hidden::{Abs, Fail, Masked, Session};
use dive_ir::ExprId;
use dive_model::Model;
use dive_value::Value;

use crate::State;
use crate::temporal::TemporalError;

/// A loop proved to repeat from its `VIEW` closing successor.
pub(crate) struct Cycle {
    session: Session,
    back: usize,
    /// `m_i` for each loop position, from `back`.
    masked: Vec<Masked>,
    /// `s_i`: the masked successor matching the step from each loop position.
    succ: Vec<Masked>,
}

type Mask = Vec<(usize, Vec<Value>)>;

impl Cycle {
    /// Proves steps 1 and 2 for the loop `states[back..]` closing at
    /// `closing`; the atoms are checked as the validator reads them.
    ///
    /// # Errors
    /// Why the loop is not shown to repeat, as an unsupported word.
    pub(crate) fn prove(
        model: &Model,
        states: &[State],
        back: usize,
        closing: &State,
    ) -> Result<Self, String> {
        let Some(view) = &model.view else {
            return Err("a VIEW closure needs a VIEW".into());
        };
        let session = model.evaluator.hidden_session();
        let concrete = |s: &State| -> Result<Vec<Value>, String> {
            s.iter()
                .cloned()
                .collect::<Option<Vec<Value>>>()
                .ok_or_else(|| "a state does not assign every variable".to_owned())
        };
        let cycle: Vec<Vec<Value>> = states[back..]
            .iter()
            .map(concrete)
            .collect::<Result<_, _>>()?;
        let closing = concrete(closing)?;
        let mut masks = Vec::with_capacity(cycle.len());
        let mut masked = Vec::with_capacity(cycle.len());
        for c in &cycle {
            let mask = mask(&session, &view.pred, c).map_err(|e| e.to_string())?;
            masked.push(session.mask(c, &mask).map_err(|e| e.to_string())?);
            masks.push(mask);
        }
        let mut succ = Vec::with_capacity(cycle.len());
        for i in 0..cycle.len() {
            let (next, next_mask, next_rep) = if i + 1 < cycle.len() {
                (&cycle[i + 1], &masks[i + 1], &cycle[i + 1])
            } else {
                (&closing, &masks[0], &cycle[0])
            };
            let s = step(model, &session, &masked[i], next, back + i)?;
            lands(model, &s, next_mask, next_rep, back + i)?;
            succ.push(s);
        }
        Ok(Self {
            session,
            back,
            masked,
            succ,
        })
    }

    fn at(&self, i: usize) -> Option<(&Masked, &Masked)> {
        let k = i.checked_sub(self.back)?;
        Some((self.masked.get(k)?, self.succ.get(k)?))
    }

    /// Step 3 for an atom evaluated on the step from position `i`, whose
    /// concrete truth is `truth`.
    pub(crate) fn step(
        &self,
        model: &Model,
        i: usize,
        scope: &Scope,
        expr: ExprId,
        truth: bool,
    ) -> Result<(), TemporalError> {
        let Some((m, s)) = self.at(i) else {
            return Ok(());
        };
        let value = self
            .session
            .eval(scope, expr, m, Some(s))
            .map_err(|f| undecided(model, &f))?;
        agree(model, &value, expr, truth)
    }

    /// Step 3 for `ENABLED`, with `sub` for `ENABLED <<A>>_sub`.
    pub(crate) fn enabled(
        &self,
        model: &Model,
        i: usize,
        scope: &Scope,
        action: ExprId,
        sub: Option<ExprId>,
        truth: bool,
    ) -> Result<(), TemporalError> {
        let Some((m, _)) = self.at(i) else {
            return Ok(());
        };
        let value = self
            .session
            .enabled(scope, action, sub, m)
            .map_err(|f| undecided(model, &f))?;
        agree(model, &Abs::Known(Value::Bool(value)), action, truth)
    }

    /// Step 3 for a stuttering test: whether `sub` is unchanged by the step
    /// from position `i`.
    pub(crate) fn stutters(
        &self,
        model: &Model,
        i: usize,
        scope: &Scope,
        sub: ExprId,
        same: bool,
    ) -> Result<(), TemporalError> {
        let Some((from, to)) = self.at(i) else {
            return Ok(());
        };
        let decided = (|| {
            let before = self.session.eval(scope, sub, from, None)?;
            let after = self.session.eval(scope, sub, to, None)?;
            self.session.equal(&before, &after)
        })()
        .map_err(|f| undecided(model, &f))?;
        match decided {
            Some(d) if d == same => Ok(()),
            Some(_) => Err(TemporalError::Invalid(
                "a step's subscript differs between the loop and its VIEW closure".into(),
            )),
            None => Err(TemporalError::Unsupported(format!(
                "the loop closes on the VIEW, and the subscript at {} reads data the VIEW drops",
                model.evaluator.location(sub)
            ))),
        }
    }
}

/// The scalar parts of `state` the VIEW does not read: whole variables and
/// subtrees first, then their parts.
fn mask(
    session: &Session,
    view: &dive_model::Pred,
    state: &[Value],
) -> Result<Mask, dive_eval::EvalError> {
    let mut paths = Vec::new();
    for (var, value) in state.iter().enumerate() {
        hide(
            session,
            view,
            state,
            &mut paths,
            var,
            &mut Vec::new(),
            value,
        )?;
    }
    Ok(paths)
}

fn hide(
    session: &Session,
    view: &dive_model::Pred,
    state: &[Value],
    paths: &mut Mask,
    var: usize,
    at: &mut Vec<Value>,
    value: &Value,
) -> Result<(), dive_eval::EvalError> {
    let mut leaves = Vec::new();
    scalars(value, at, &mut leaves);
    if leaves.is_empty() {
        return Ok(());
    }
    let before = paths.len();
    paths.extend(leaves.into_iter().map(|p| (var, p)));
    let m = session.mask(state, paths)?;
    if matches!(
        session.eval(&view.scope, view.expr, &m, None),
        Ok(Abs::Known(_))
    ) {
        return Ok(());
    }
    paths.truncate(before);
    if let Value::Fcn(f) = value {
        for (k, v) in f.iter() {
            at.push(k);
            hide(session, view, state, paths, var, at, v)?;
            at.pop();
        }
    }
    Ok(())
}

fn scalars(value: &Value, at: &mut Vec<Value>, out: &mut Vec<Vec<Value>>) {
    match value {
        Value::Fcn(f) => {
            for (k, v) in f.iter() {
                at.push(k);
                scalars(v, at, out);
                at.pop();
            }
        }
        _ => out.push(at.clone()),
    }
}

/// Step 2: a masked successor of `m` inside the constraints that matches
/// the concrete `next`.
fn step(
    model: &Model,
    session: &Session,
    m: &Masked,
    next: &[Value],
    position: usize,
) -> Result<Masked, String> {
    let fail = |f: &Fail| {
        format!(
            "the loop closes on the VIEW, and at state {}: {}",
            position + 1,
            located(model, f)
        )
    };
    // The next-state relation itself: a trace session binds predicates only,
    // without the checker's split actions.
    let Some(relation) = &model.next else {
        return Err("the loop closes on the VIEW, but the model has no next-state relation".into());
    };
    let successors = session
        .successors(&relation.scope, relation.expr, m)
        .map_err(|f| fail(&f))?;
    for s in successors {
        if !covers(model, &s, next).map_err(|e| e.to_string())? {
            continue;
        }
        if in_model(session, model, m, &s).map_err(|f| fail(&f))? {
            return Ok(s);
        }
    }
    Err(format!(
        "the loop closes on the VIEW, and the step from state {} is not one of its successors with the data the VIEW drops hidden",
        position + 1
    ))
}

/// Step 2: `s` agrees with `rep` outside `mask` and hides nothing outside it.
fn lands(
    model: &Model,
    s: &Masked,
    mask: &Mask,
    rep: &[Value],
    position: usize,
) -> Result<(), String> {
    let ev = &model.evaluator;
    let ctx = ev.options().ctx;
    let name = |var: usize| {
        let ir = &model.ir;
        ir.vars()
            .get(var)
            .map_or_else(|| format!("variable {var}"), |d| ir.decl(*d).name.clone())
    };
    for (var, (a, r)) in s.iter().zip(rep).enumerate() {
        let Some(a) = a else {
            return Err("a loop successor with an unassigned variable".into());
        };
        let mut a = a.clone();
        for (_, p) in mask.iter().filter(|(w, _)| *w == var) {
            a = a.hide(p, ctx).map_err(|e| e.to_string())?;
        }
        if !a.covers(r, ev).map_err(|e| e.to_string())? {
            return Err(format!(
                "the loop closes on the VIEW, and the step from state {} sets `{}` in a way that depends on data the VIEW drops",
                position + 1,
                name(var)
            ));
        }
        for q in a.hidden_paths() {
            if !mask.iter().any(|(w, p)| *w == var && q.starts_with(p)) {
                return Err(format!(
                    "the loop closes on the VIEW, and the step from state {} copies data the VIEW drops into a part of `{}` the VIEW keeps",
                    position + 1,
                    name(var)
                ));
            }
        }
    }
    Ok(())
}

fn covers(model: &Model, s: &Masked, state: &[Value]) -> Result<bool, dive_eval::EvalError> {
    if s.len() != state.len() {
        return Ok(false);
    }
    for (a, v) in s.iter().zip(state) {
        match a {
            Some(a) if a.covers(v, &model.evaluator)? => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn in_model(session: &Session, model: &Model, m: &Masked, s: &Masked) -> Result<bool, Fail> {
    for c in &model.constraints {
        if !truth(
            &session.eval(&c.pred.scope, c.pred.expr, s, None)?,
            c.pred.expr,
        )? {
            return Ok(false);
        }
    }
    for c in &model.action_constraints {
        if !truth(
            &session.eval(&c.pred.scope, c.pred.expr, m, Some(s))?,
            c.pred.expr,
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn truth(a: &Abs, expr: ExprId) -> Result<bool, Fail> {
    match a {
        Abs::Known(Value::Bool(b)) => Ok(*b),
        Abs::Known(_) => Err(Fail::Unsupported {
            expr,
            what: "a predicate that is not a Boolean",
        }),
        _ => Err(Fail::Undecided {
            expr,
            what: "a predicate",
        }),
    }
}

fn agree(model: &Model, value: &Abs, expr: ExprId, truth: bool) -> Result<(), TemporalError> {
    match value {
        Abs::Known(Value::Bool(b)) if *b == truth => Ok(()),
        Abs::Known(Value::Bool(_)) => Err(TemporalError::Invalid(format!(
            "the temporal atom at {} differs between the loop and its VIEW closure",
            model.evaluator.location(expr)
        ))),
        _ => Err(TemporalError::Unsupported(format!(
            "the loop closes on the VIEW, and the temporal atom at {} reads data the VIEW drops",
            model.evaluator.location(expr)
        ))),
    }
}

fn located(model: &Model, f: &Fail) -> String {
    match f {
        Fail::Undecided { expr, what } => format!(
            "{what} at {} reads data the VIEW drops",
            model.evaluator.location(*expr)
        ),
        Fail::Unsupported { expr, what } => format!(
            "{what} at {} is not evaluated over data the VIEW drops",
            model.evaluator.location(*expr)
        ),
        Fail::Eval(e) => format!("evaluating with the data the VIEW drops hidden: {e}"),
    }
}

fn undecided(model: &Model, f: &Fail) -> TemporalError {
    TemporalError::Unsupported(format!(
        "the loop closes on the VIEW, and {}",
        located(model, f)
    ))
}
