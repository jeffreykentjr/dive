//! The BFS discovery level of a trace's states, regenerated independently.
//!
//! `TLCGet("level")` is the level at which TLC's breadth-first search first
//! discovered the state being expanded: an initial state is at level 1, and
//! a state first generated from one at level `d` is at level `d + 1`. TLC's
//! counterexample follows predecessor pointers, so its state `k` (numbered
//! from 0) is at level `k + 1`. A trace supplied as data can be longer than
//! the shortest path to its states, so a check that reads the level cannot
//! take the position as the level. [`prove`] regenerates the search through
//! the trace's last level, with the shared evaluator's successor generator
//! and TLC's `CONSTRAINT` and `ACTION_CONSTRAINT` filtering, and compares
//! each state's discovery level with its position.
//!
//! A level is a set, so the order in which the search generates states does
//! not matter: the search expands the unsplit initial predicates and
//! next-state relation, never the checker's actions or store. It is bounded
//! by [`STATE_LIMIT`] and declines `VIEW`, `SYMMETRY`, configuration
//! substitutions, effects (printing, random draws, registers) and strings
//! created at run time, which make discovery depend on more than the states.
//! The one effect admitted is Init reading registers that start-up wrote.

use std::collections::HashMap;
use std::sync::atomic::Ordering;

use dive_eval::next::{Action, Flow};
use dive_eval::{ErrorClass, EvalError, HostControl, St};
use dive_ir::actions::ActionName;
use dive_model::{Model, Named, Pred};
use dive_value::Value;

use crate::State;
use crate::validate::TraceHost;

/// The most distinct states the regenerated search may discover.
pub(crate) const STATE_LIMIT: usize = 100_000;

/// What the regenerated search shows about the trace's levels.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Levels {
    /// Every state `k` of the trace is first discovered at level `k + 1`.
    Proven,
    /// State `state` (numbered from 0) is first discovered at `level`, or
    /// (`None`) at no level up to its position's.
    Mismatch {
        /// The trace state.
        state: usize,
        /// Its discovery level, if it is at most its position's.
        level: Option<usize>,
    },
    /// [`Last::Seen`]: every earlier state is at its position's level, and
    /// the last state was first discovered at `level`, no later than its
    /// source's, through a step the constraints admit.
    Seen {
        /// The last state's discovery level.
        level: usize,
    },
    /// [`Last::Seen`]: the last state is not discovered by its source's
    /// level, so TLC would record it as new and check its invariants.
    New,
    /// [`Last::Seen`]: the constraints exclude the step into the last state,
    /// so TLC would check its invariants without recording it.
    Excluded,
    /// The search could not be regenerated, and why.
    Unproven(String),
}

/// What the ending claims TLC did with the trace's last state, which decides
/// the level it must have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Last {
    /// TLC expanded it (a deadlock or a `Next` error), so it was first
    /// discovered at its position's level.
    Expanded,
    /// TLC checked an invariant on it as a generated successor. TLC checks
    /// only a state its fingerprint set did not hold: one first discovered
    /// at its position's level, or one the constraints exclude there, which
    /// TLC never records.
    Checked,
    /// TLC checked an action property on the step into it. That reads the
    /// source's level, whether or not the state is new, so only the earlier
    /// states need their levels.
    Successor,
    /// As [`Last::Successor`], and an invariant that reads the level is false
    /// on the last state at its position's level. TLC checks invariants only
    /// on a successor it has not recorded, so the trace stands only if the
    /// last state was recorded already: first discovered no later than its
    /// source's level, with the step into it inside the constraints. The
    /// search then expands every level through the source's.
    Seen,
}

/// Regenerates TLC's breadth-first search through level `states.len()` and
/// compares each state's discovery level with its position; `last` says
/// what the last state needs ([`Last`]).
///
/// # Errors
/// An interruption, resource limit or internal evaluator error. Ordinary
/// evaluation errors and refusals give [`Levels::Unproven`].
pub(crate) fn prove(
    model: &Model,
    host: &TraceHost,
    states: &[State],
    last: Last,
    control: Option<&dyn HostControl>,
) -> Result<Levels, EvalError> {
    let full = states;
    let seen_mode = last == Last::Seen;
    if seen_mode && full.len() < 2 {
        return Ok(Levels::Unproven(
            "an action property needs a step".to_owned(),
        ));
    }
    let (states, last_excluded) = match last {
        Last::Expanded => (states, false),
        Last::Checked => (states, true),
        Last::Successor | Last::Seen => (&states[..states.len().saturating_sub(1)], false),
    };
    let (inits, next) = match actions(model) {
        Ok(Ok(actions)) => actions,
        Ok(Err(why)) => return Ok(Levels::Unproven(why.to_owned())),
        Err(error) => return failed(error),
    };
    let Some(last) = states.len().checked_sub(1) else {
        return Ok(Levels::Proven);
    };
    let poll = || control.map_or(Ok(()), |c| c.check().map_err(EvalError::interrupted));
    let mut search = Search {
        model,
        host,
        seen: HashMap::new(),
        poll: &poll,
        excluded_last: false,
    };
    // Init is generated at startup level 0; its states are checked at level 1.
    host.set_replay_level(0);
    host.startup.store(true, Ordering::Relaxed);
    let generated = generate(&poll, |sink| model.evaluator.init_states(&inits, sink));
    host.startup.store(false, Ordering::Relaxed);
    let generated = match generated? {
        Ok(generated) => generated,
        Err(why) => return Ok(Levels::Unproven(why)),
    };
    let mut frontier = Vec::new();
    for state in generated {
        let at_last = last == 0 && state == states[0];
        match search.admit(state, None, 1, at_last, false)? {
            Admit::New(state) => frontier.push(state),
            Admit::Seen | Admit::Excluded => {}
            Admit::Unproven(why) => return Ok(Levels::Unproven(why)),
        }
    }
    for level in 1..=states.len() {
        // Every state at `level` or below is now known.
        let k = level - 1;
        match search.seen.get(&states[k]) {
            Some(&found) if found == level => {}
            _ if k == last && last_excluded && search.excluded_last => {}
            found => {
                return Ok(Levels::Mismatch {
                    state: k,
                    level: found.copied(),
                });
            }
        }
        if level == states.len() {
            break;
        }
        // A seen last state may be at any level through its source's, so
        // that mode expands every level in full.
        if level == last && !seen_mode {
            // Every state at `last` or below is known, so the last state is
            // first reached at `last + 1` exactly when its own step admits
            // it there (another source's admission is at the same level, and
            // a state constraint reads only the state and level). The trace
            // replay checks that the step is a `Next` step. Expanding the
            // rest of this frontier would cost its whole width again.
            let (source, state) = (&states[last - 1], &states[last]);
            poll()?;
            if let Admit::Unproven(why) =
                search.admit(state.clone(), Some(source), level + 1, true, true)?
            {
                return Ok(Levels::Unproven(why));
            }
            continue;
        }
        let mut reached = Vec::new();
        for source in &frontier {
            poll()?;
            host.set_replay_level(level);
            let generated = generate(&poll, |sink| {
                model.evaluator.next_states(&next, source, 0, sink)
            });
            let successors = match generated? {
                Ok(successors) => successors,
                Err(why) => return Ok(Levels::Unproven(why)),
            };
            for successor in successors {
                match search.admit(successor, Some(source), level + 1, false, false)? {
                    Admit::New(state) => reached.push(state),
                    Admit::Seen | Admit::Excluded => {}
                    Admit::Unproven(why) => return Ok(Levels::Unproven(why)),
                }
            }
        }
        frontier = reached;
    }
    if seen_mode {
        // Every state at the source's level or below is known.
        return search.recorded(
            &full[states.len() - 1],
            &full[states.len()],
            states.len() + 1,
        );
    }
    Ok(Levels::Proven)
}

/// The complete states one generator call emits, or why they cannot be
/// used. The call stops once it emits more than [`STATE_LIMIT`] states, so
/// the search never holds many more states than its bound.
fn generate(
    poll: &dyn Fn() -> Result<(), EvalError>,
    run: impl FnOnce(
        &mut dyn FnMut(&dive_eval::next::Successor<'_>) -> Flow,
    ) -> Result<dive_eval::next::Outcome, dive_eval::next::NextError>,
) -> Result<Result<Vec<State>, String>, EvalError> {
    let mut states = Vec::new();
    let mut refused = None;
    let outcome = run(&mut |c| {
        if poll().is_err() {
            return Flow::Stop;
        }
        if !c.complete() {
            refused = Some("a generated state does not assign every variable".to_owned());
            return Flow::Stop;
        }
        if states.len() >= STATE_LIMIT {
            refused = Some(format!(
                "one expansion generates more than {STATE_LIMIT} states"
            ));
            return Flow::Stop;
        }
        states.push(c.state.iter().cloned().collect::<State>());
        Flow::Continue
    });
    poll()?;
    if let Err(failure) = outcome {
        return passed_on(failure.error).map(|why| Err(format!("the search fails: {why}")));
    }
    if let Some(why) = refused {
        return Ok(Err(why));
    }
    Ok(Ok(states))
}

/// The initial predicates and the next-state relation as generator actions,
/// or why the search cannot be regenerated from the states alone.
fn actions(model: &Model) -> Result<Result<(Vec<Action>, Action), &'static str>, EvalError> {
    let effects = |pred: &Pred| {
        model
            .ir
            .node(pred.expr)
            .effects
            .intersects(dive_ir::Effects::IMPURE.union(dive_ir::Effects::LIVE_TLCGET))
            || model.evaluator.scope_has_effects(&pred.scope)
    };
    let Some(next) = &model.next else {
        return Ok(Err("the model has no next-state relation"));
    };
    if model.view.is_some() || model.symmetry.is_some() || model.symmetry_reduction.is_some() {
        return Ok(Err("VIEW or SYMMETRY merges states"));
    }
    if model.has_runtime_names() {
        return Ok(Err(crate::RUNTIME_NAMES_UNSUPPORTED));
    }
    let redirected = (0..model.ir.defs().len()).any(|index| {
        u32::try_from(index).map_or(true, |index| {
            let id = dive_ir::DefId(index);
            model.evaluator.redirected(id) != id
        })
    });
    if redirected {
        return Ok(Err("a configuration substitution (<-)"));
    }
    // Init may read the registers the start-up `ASSUME`s wrote, which
    // replay serves with start-up authority, as it does for the first state.
    let startup_reads = model.init.iter().all(|init| {
        // Registers are live keys too. Replay serves them from start-up,
        // and refuses a live counter, which ends the search unproven.
        !model.evaluator.scope_has_effects(&init.pred.scope)
            && only_reads(&model.ir, init.pred.expr)
    });
    if model.init.iter().any(|init| effects(&init.pred)) && !startup_reads
        || effects(next)
        || model
            .constraints
            .iter()
            .chain(&model.action_constraints)
            .any(|c| effects(&c.pred))
    {
        return Ok(Err("the search has effects"));
    }
    let mut inits = Vec::new();
    for (index, init) in model.init.iter().enumerate() {
        inits.push(model.evaluator.predicate_in(
            &init.pred.scope,
            init.pred.expr,
            ActionName::Unnamed,
            index,
        )?);
    }
    let next =
        model
            .evaluator
            .predicate_in(&next.scope, next.expr, ActionName::Unnamed, inits.len())?;
    Ok(Ok((inits, next)))
}

/// Whether the only effect `root` can have, through the definitions it
/// uses, is `TLCGet`: a read that changes nothing, so generating Init again
/// gives the same states.
fn only_reads(ir: &dive_ir::Ir, root: dive_ir::ExprId) -> bool {
    use dive_ir::{Expr, OpRef, StdOp};
    let mut seen = vec![false; ir.nodes().len()];
    let mut pending = vec![root];
    while let Some(at) = pending.pop() {
        let Some(slot) = seen.get_mut(at.index()) else {
            return false;
        };
        if std::mem::replace(slot, true) {
            continue;
        }
        let node = ir.node(at);
        if !node.effects.intersects(dive_ir::Effects::IMPURE) {
            continue;
        }
        match &node.expr {
            Expr::Def(def) => pending.push(ir.def(*def).body),
            Expr::Let { defs, .. } => pending.extend(defs.iter().map(|d| ir.def(*d).body)),
            _ => {}
        }
        for op in node.expr.op_refs() {
            let std = match op {
                OpRef::Std(op) => Some(*op),
                OpRef::Def(def) => {
                    pending.push(ir.def(*def).body);
                    ir.def(*def).std
                }
                OpRef::Builtin(_) | OpRef::Unbound(_) => None,
                OpRef::Param(_) | OpRef::Const(_) | OpRef::Subst(_) => return false,
            };
            if std.is_some_and(|op| op.impure() && op != StdOp::TlcTLCGet) {
                return false;
            }
        }
        node.expr.for_each_child(|child| pending.push(child));
    }
    true
}

enum Admit {
    New(State),
    Seen,
    Excluded,
    Unproven(String),
}

struct Search<'a> {
    model: &'a Model,
    host: &'a TraceHost,
    seen: HashMap<State, usize>,
    poll: &'a dyn Fn() -> Result<(), EvalError>,
    /// The constraints excluded the trace's last state at its level.
    excluded_last: bool,
}

impl Search<'_> {
    /// TLC's `isInModel` and `isInActions`, then the fingerprint set: a
    /// generated state is recorded at `level` when the constraints admit it
    /// and it is new. Constraints read the state's level, action
    /// constraints the source's. `last` marks the trace's last state at its
    /// position's level, and `last_step` the trace's own step to it.
    fn admit(
        &mut self,
        state: State,
        source: Option<&State>,
        level: usize,
        last: bool,
        last_step: bool,
    ) -> Result<Admit, EvalError> {
        (self.poll)()?;
        let here = St::state(state.clone());
        self.host.set_replay_level(level);
        for c in &self.model.constraints {
            match self.truth(c, &here)? {
                Ok(true) => {}
                Ok(false) => {
                    self.excluded_last |= last;
                    return Ok(Admit::Excluded);
                }
                Err(why) => return Ok(Admit::Unproven(why)),
            }
        }
        if let Some(source) = source {
            let step = St::action(source.clone(), state.clone());
            self.host.set_replay_level(level - 1);
            for c in &self.model.action_constraints {
                match self.truth(c, &step)? {
                    Ok(true) => {}
                    Ok(false) => {
                        self.excluded_last |= last_step;
                        return Ok(Admit::Excluded);
                    }
                    Err(why) => return Ok(Admit::Unproven(why)),
                }
            }
        }
        if self.seen.contains_key(&state) {
            return Ok(Admit::Seen);
        }
        if self.seen.len() >= STATE_LIMIT {
            return Ok(Admit::Unproven(format!(
                "the search reaches more than {STATE_LIMIT} distinct states"
            )));
        }
        self.seen.insert(state.clone(), level);
        Ok(Admit::New(state))
    }

    /// [`Last::Seen`]'s answer for the step from `source` to `target` at
    /// `level`, once every state below `level` is known: `target` counts as
    /// recorded when the search has it below `level`. One first reached at
    /// `level` itself is not accepted, since whether TLC recorded it before
    /// this step depends on its queue order.
    fn recorded(
        &mut self,
        source: &State,
        target: &State,
        level: usize,
    ) -> Result<Levels, EvalError> {
        let Some(&found) = self.seen.get(target) else {
            return Ok(Levels::New);
        };
        Ok(
            match self.admit(target.clone(), Some(source), level, false, false)? {
                Admit::Seen => Levels::Seen { level: found },
                Admit::Excluded => Levels::Excluded,
                Admit::Unproven(why) => Levels::Unproven(why),
                Admit::New(_) => Levels::Unproven("the search lost a recorded state".to_owned()),
            },
        )
    }

    fn truth(&self, c: &Named, st: &St) -> Result<Result<bool, String>, EvalError> {
        match self.model.eval(&c.pred, st) {
            Ok(Value::Bool(b)) => Ok(Ok(b)),
            Ok(v) => Ok(Err(format!(
                "constraint {} is not a boolean on a searched state: {}",
                c.name,
                v.kind_name()
            ))),
            Err(e) => passed_on(e).map(Err),
        }
    }
}

fn failed(error: EvalError) -> Result<Levels, EvalError> {
    passed_on(error).map(|why| Levels::Unproven(format!("the search fails: {why}")))
}

/// An ordinary error or refusal, described; any other is passed on.
fn passed_on(error: EvalError) -> Result<String, EvalError> {
    match error.class() {
        ErrorClass::Eval | ErrorClass::Unsupported => Ok(error.to_string()),
        _ => Err(error),
    }
}
