//! The successor generator: ports of TLC's `Tool.getInitStates`,
//! `Tool.getNextStates`, `processUnchanged`, `enabled` and `getActions`
//! (`tlc2/tool/impl/Tool.java`, ported from tlaplus at `94d0c50`), rule by
//! rule.
//!
//! **What it reproduces.** For each state and action, the exact sequence of
//! successors TLC's enumerator hands to its functor, duplicates included,
//! since "states generated" counts every one (probe `DuplicateSuccessors`).
//! The enumeration works in continuation-passing style over an explicit
//! continuation list, TLC's `ActionItemList`, with one successor buffer that
//! is bound and unbound as TLC binds and unbinds its `TLCStateMut`:
//!
//! | Construct | Rule (Java) |
//! |---|---|
//! | `A /\ B /\ C` | `A` with the continuation `B, C` consed in order (`:1176-1183`) |
//! | `A \/ B` | each disjunct with the same continuation, left to right (`:1184-1207`) |
//! | `\E x \in S, y \in T : A` | one enumeration of `A` per binding, normalized, **first** variable fastest (`ContextEnumerator`, `:1208-1229`; probes `ExistsOrder`, `ExistsSetOrder`) |
//! | `\A x \in S : A` | the first binding's `A`, with the other bindings consed onto the continuation, last first (`:1230-1246`) |
//! | `x' = e` | binds `x'` if unassigned, otherwise checks equality (`:1353-1378`) |
//! | `x' \in S` | binds each element of `S` in TLC's `elements()` order if unassigned, otherwise checks membership (`:1422-1468`; probes `InSetOrder`, `FilterSetOrder`, `MapSetOrder`); for lazily represented sets TLC's unnormalized `elements()` order, refused where it depends on history (`tlc_enum.rs`) |
//! | `x' \subseteq S` | the same over `SUBSET S` (`:1379-1421`) |
//! | `UNCHANGED e` | a variable, a tuple (items consed), a zero-arity definition or argument (followed), a definition of an instance (followed, where TLC compares it: D-089), anything else compared (`processUnchanged`, `:1551-1661`) |
//! | `[A]_e` | `A`, then the `UNCHANGED e` successor (`:1284-1295`; probe `StutterInNext`) |
//! | `<A>_e` | `A` with a `CHANGED e` check consed (`:1279-1283`) |
//! | `IF`, `CASE`, `=>` | guard evaluated, then the chosen branch (`:1296-1352`, `:1469-1482`) |
//! | `LET`, labels, `INSTANCE` substitutions, `Op!1` | transparent; substitutions are bound as uncached lazy values (`:960-990`) |
//! | user operator | its body, its arguments bound lazily; an argument naming an action is followed (`LazyValue`, `:1112-1158`) |
//! | `f[a]` | the body of a lazy function, or the function's boolean value (`:1247-1278`) |
//! | anything else | evaluated as a boolean (`:1536-1546`) |
//!
//! Once every variable of the successor is assigned, the rest of the
//! continuation is evaluated as booleans instead (`getNextStatesAllAssigned`,
//! `:1036-1082`), unless warnings are off ([`crate::Options::warnings`]).
//! Initial states follow `getInitStates` (`:427-890`), which has the same
//! rules over unprimed variables, its own error texts and an unconditional
//! all-assigned path.
//!
//! **What it does not do.** It never deduplicates, filters or reorders: the
//! checker counts, constrains and stores. A successor that leaves a
//! variable unassigned is still emitted ([`Successor::complete`]); TLC reports
//! it in its functor (`TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT`).
//!
//! # Driving it
//!
//! A checker gets the initial predicates and the split actions from
//! the binding stage ([`Evaluator::init_predicate`], [`Evaluator::actions`],
//! or [`Evaluator::scope`] and its relatives for formulas found inside
//! definitions and instances), generates the initial states, then expands
//! each state with [`Evaluator::successors`]. Every state handed to the sink
//! counts as generated. Run it on a thread with
//! [`crate::RECOMMENDED_STACK`].
//!
//! ```
//! use std::sync::Arc;
//! use dive_eval::next::{Flow, StateVals};
//! use dive_eval::{Evaluator, Model, Options};
//! use dive_ir::actions::{ActionName, split};
//! use dive_sema::{Options as SemaOptions, analyze_source};
//!
//! let src = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\n\
//!            Init == x \\in {0, 1}\nNext == x' = x + 1 \\/ x' = x + 1\n====\n";
//! let ir = dive_ir::lower(&analyze_source("M.tla", src, &SemaOptions::default())).expect("lowers");
//! let ir = Arc::new(ir);
//! let (init, next) = (ir.root_def("Init").expect("Init"), ir.root_def("Next").expect("Next"));
//! let ev = Evaluator::new(Model::new(ir.clone()), Options::tlc()).expect("valid context");
//! let inits = vec![ev.init_predicate(init, 0).expect("no arguments")];
//! let tree = split(&ir, ir.def(next).body, ActionName::Def(next), next, &Default::default());
//! let actions = ev.actions(&tree, next, inits.len()).expect("splits");
//! assert_eq!(actions.len(), 2);
//!
//! let mut states: Vec<StateVals> = Vec::new();
//! ev.init_states(&inits, &mut |s| {
//!     states.push(s.state.into());
//!     Flow::Continue
//! })
//! .expect("initial states");
//! assert_eq!(states.len(), 2);
//!
//! // Both disjuncts generate x = 1 from x = 0: two successors, one state.
//! let mut generated = 0;
//! ev.successors(&actions, &states[0], &mut |s| {
//!     assert_eq!(s.ordinal, generated);
//!     generated += 1;
//!     Flow::Continue
//! })
//! .expect("successors");
//! assert_eq!(generated, 2);
//! ```

#![allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "each rule ports one TLC method and is kept together for comparison, with the short names of the TLC code"
)]

use std::borrow::Cow;
use std::sync::Arc;

use dive_ir::actions::{ActionName, ActionTree, Split, label};
use dive_ir::{
    Arg, BuiltinOp, DefId, DefScope, Effects, Expr, ExprId, JunctionKind, OpRef, QuantKind,
};
use dive_value::Value;

use crate::core::{Core, is_enumerable};
use crate::enabled_scope::EnabledScope;
use crate::env::{Env, Ev, OpVal, St, StateRef, Sv, Thunk, control};
use crate::error::{Ec, ErrorClass, EvalError, Result};
pub use crate::scope::Scope;
use crate::{ConstBinding, Evaluator};

mod assigning;
mod cdot;

/// A state's variable values by [`dive_ir::VarId`], `None` where unassigned.
pub type StateVals = Arc<[Option<Value>]>;

/// Whether to go on enumerating after a successor or initial state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    /// Go on.
    Continue,
    /// Stop now: no further successor is generated or evaluated (TLC's
    /// functor throwing, for example at an invariant violation).
    Stop,
}

/// One initial predicate or next-state action with its context (TLC's
/// `Action`): an expression, the bindings it is evaluated under, its name
/// and its label.
#[derive(Clone, Debug)]
pub struct Action {
    pub(crate) expr: ExprId,
    pub(crate) env: Env,
    owner: Arc<dive_ir::Ir>,
    names: Arc<dive_value::Interner>,
    context: std::sync::Weak<crate::core::Core>,
    name: ActionName,
    params: Vec<(String, Value)>,
    lazy_call: Option<Box<(ExprId, Env)>>,
    label: String,
    id: usize,
}

impl Action {
    /// The predicate.
    #[must_use]
    pub fn expr(&self) -> ExprId {
        self.expr
    }

    /// The captured evaluation context, for conservative backend preflight.
    /// Reading the context does not evaluate or force any captured value.
    #[must_use]
    pub fn scope(&self) -> Scope {
        Scope {
            env: self.env.clone(),
            owner: self.owner.clone(),
            names: self.names.clone(),
            context: self.context.clone(),
            wrapper: None,
        }
    }

    /// A predicate and its scope for compiling this action. For a single
    /// leaf with pure constant arguments this can be the original call,
    /// allowing a backend to compile a large set expression lazily. The
    /// evaluator keeps the leaf and its bound values for replay.
    ///
    /// ```
    /// # fn compile(action: &dive_eval::next::Action) {
    /// let (expr, scope) = action.compilation_predicate();
    /// # }
    /// ```
    #[must_use]
    pub fn compilation_predicate(&self) -> (ExprId, Scope) {
        let mut scope = self.scope();
        if let Some((call, env)) = self.lazy_call.as_deref() {
            scope.env = env.clone();
            (*call, scope)
        } else {
            (self.expr, scope)
        }
    }

    /// What the action is named after.
    #[must_use]
    pub fn name(&self) -> ActionName {
        self.name
    }

    /// The values of the named definition's parameters bound by splitting,
    /// in parameter order (TLC's `Action.getParameters`).
    #[must_use]
    pub fn params(&self) -> &[(String, Value)] {
        &self.params
    }

    /// TLC's label, `<Name(v1,v2) line L, col C to line L2, col C2 of
    /// module M>` (`Action.getLocation`), as printed in counterexamples.
    #[must_use]
    pub fn label(&self) -> &str {
        &self.label
    }

    /// The action's id: initial predicates first, then the next-state
    /// actions, as TLC numbers them (`Tool.java:225-241`).
    #[must_use]
    pub fn id(&self) -> usize {
        self.id
    }
}

/// A successor or initial state handed to the sink.
#[derive(Debug)]
pub struct Successor<'a> {
    /// The state, by [`dive_ir::VarId`]; `None` where the action left a
    /// variable unassigned.
    pub state: &'a [Option<Value>],
    /// The action (or initial predicate) that produced it.
    pub action: &'a Action,
    /// Its position among the states generated from the same expanded state
    /// (or among the initial states), from 0.
    pub ordinal: u64,
}

impl Successor<'_> {
    /// Whether every variable is assigned (`TLCState.allAssigned`). TLC's
    /// functor reports an incomplete state as
    /// `TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT` (or `_INITIAL`).
    #[must_use]
    pub fn complete(&self) -> bool {
        self.state.iter().all(Option::is_some)
    }

    /// The variables left unassigned, by [`dive_ir::VarId`] index.
    #[must_use]
    pub fn unassigned(&self) -> Vec<usize> {
        self.state
            .iter()
            .enumerate()
            .filter_map(|(i, v)| v.is_none().then_some(i))
            .collect()
    }
}

/// How an enumeration ended without an error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcome {
    /// States handed to the sink.
    pub emitted: u64,
    /// Intermediate states of action compositions that count as generated
    /// without being handed to the sink (TLC's
    /// `nss.incrementStatesGenerated`; [`crate::ActionComposition::Tlc`]
    /// only, 0 otherwise). A checker adds them to its generated count, and
    /// they keep the expanded state from being a deadlock, as in TLC.
    pub intermediate: u64,
    /// Whether the sink stopped the enumeration.
    pub stopped: bool,
}

/// An error that ended an enumeration, with the number of states already
/// handed to the sink (they count as generated, probe `EvalErrorMidLevel`).
#[derive(Clone, Debug)]
pub struct NextError {
    /// The error.
    pub error: EvalError,
    /// States handed to the sink before it.
    pub emitted: u64,
    /// Intermediate states counted as generated before it (see
    /// [`Outcome::intermediate`]).
    pub intermediate: u64,
    /// The action being enumerated (`None` for initial states).
    pub action: Option<usize>,
}

impl std::fmt::Display for NextError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} (after {} states)", self.error, self.emitted)
    }
}

impl std::error::Error for NextError {}

// -----------------------------------------------------------------------------
// The public entry points
// -----------------------------------------------------------------------------

impl Evaluator {
    /// An initial predicate named by `INIT` (or a level-1 conjunct of a
    /// `SPECIFICATION` that is a use of `def`): `def`'s body in its own frame
    /// (`SpecProcessor.processConfigInitAndNext`).
    ///
    /// # Errors
    /// A bug if `def` has parameters.
    pub fn init_predicate(&self, def: DefId, id: usize) -> Result<Action> {
        let d = self.admit_def(def)?;
        if !d.params.is_empty() {
            return Err(EvalError::bug(format!("{} takes arguments", d.name)));
        }
        self.predicate(def, d.body, ActionName::Def(def), id)
    }

    /// An initial predicate or action that is the expression `expr` of the
    /// top-level definition `frame`, evaluated in a fresh frame of it (for
    /// example the `Init` conjunct of a `SPECIFICATION`, named `Unnamed`).
    ///
    /// # Errors
    /// An unknown ID, a foreign context or an incompatible lexical frame.
    pub fn predicate(
        &self,
        frame: DefId,
        expr: ExprId,
        name: ActionName,
        id: usize,
    ) -> Result<Action> {
        self.predicate_in(&self.scope(frame)?, expr, name, id)
    }

    /// An initial predicate or action `expr` evaluated in `scope`.
    ///
    /// # Errors
    /// An unknown ID, a foreign context or an incompatible lexical frame.
    pub fn predicate_in(
        &self,
        scope: &Scope,
        expr: ExprId,
        name: ActionName,
        id: usize,
    ) -> Result<Action> {
        self.validate_scope(scope)?;
        self.admit_scoped_expr(scope, expr)?;
        if let ActionName::Def(d) = name {
            self.admit_def(d)?;
        }
        Ok(Action {
            owner: self.core.ir.clone(),
            names: self.core.names.clone(),
            context: Arc::downgrade(&self.core),
            expr,
            env: scope.env.clone(),
            name,
            params: Vec::new(),
            lazy_call: None,
            label: label(&self.core.ir, name, &[], scope.wrapper.unwrap_or(expr)),
            id,
        })
    }

    /// Splits a next-state relation into TLC's action list (`Tool.getActions`,
    /// `Tool.java:250-419`), expanding the tree `dive_ir::actions::split`
    /// built: each split `\E` is enumerated in the empty state and each
    /// inlined operator's constant arguments are evaluated. `frame` is the
    /// top-level definition the relation is evaluated in; the actions are
    /// numbered from `first_id`.
    ///
    /// # Errors
    /// A refusal or bug while expanding, or TLC's failure to split (an
    /// operator TLC cannot cast at the top of the relation), which is refused.
    pub fn actions(&self, split: &Split, frame: DefId, first_id: usize) -> Result<Vec<Action>> {
        self.actions_in(&self.scope(frame)?, split, first_id)
    }

    /// [`Evaluator::actions`] for a relation found in `scope` (inside a
    /// parameterized definition's body, for example). A relation under a
    /// substitution is not split by TLC: build its one action with
    /// [`Evaluator::predicate_in`] instead.
    ///
    /// # Errors
    /// As [`Evaluator::actions`].
    pub fn actions_in(&self, scope: &Scope, split: &Split, first_id: usize) -> Result<Vec<Action>> {
        self.actions_in_bounded(scope, split, first_id, usize::MAX)
    }

    /// Expands a scoped action tree with a budget for materialized actions.
    /// A speculative action that is later discarded still uses one unit.
    ///
    /// # Errors
    /// As [`Evaluator::actions_in`], or a resource limit if expansion would
    /// exceed `limit` actions. No partial expansion is returned.
    pub fn actions_in_bounded(
        &self,
        scope: &Scope,
        split: &Split,
        first_id: usize,
        limit: usize,
    ) -> Result<Vec<Action>> {
        self.validate_scope(scope)?;
        self.admit_split(split)?;
        let env = scope.env.clone();
        let mut x = Expander {
            evaluator: self,
            split,
            out: Vec::new(),
            stack: Vec::new(),
            first_id,
            remaining: limit,
        };
        // Leaves, `\E`s and constants carry their own names.
        let r = on_stack(move || x.expand(&split.root, &env).map(|()| x.out));
        match r {
            Ok(Ok(v)) => Ok(v),
            Ok(Err(Split1::Throw(e))) => Err(EvalError::unsupported(format!(
                "a next-state relation TLC cannot split ({})",
                e.message().lines().next().unwrap_or("")
            ))),
            Ok(Err(Split1::Fatal(e))) | Err(e) => Err(e),
        }
    }

    fn admit_split(&self, split: &Split) -> Result<()> {
        let mut work = vec![&split.root];
        for (&def, tree) in &split.defs {
            self.admit_def(def)?;
            work.push(tree);
        }
        let mut remaining = 65_536_usize;
        while let Some(tree) = work.pop() {
            remaining = remaining
                .checked_sub(1)
                .ok_or_else(|| EvalError::resource_limit("action split admission"))?;
            let (expr, name) = match tree {
                ActionTree::Disj { expr, children } => {
                    work.extend(children);
                    (*expr, None)
                }
                ActionTree::Exists { expr, name, body } => {
                    work.push(body);
                    (*expr, Some(*name))
                }
                ActionTree::Scope { expr, body } => {
                    work.push(body);
                    (*expr, None)
                }
                ActionTree::Inline { expr, def, .. } => {
                    self.admit_def(*def)?;
                    (*expr, None)
                }
                ActionTree::Leaf { expr, name } | ActionTree::Configured { expr, name } => {
                    (*expr, Some(*name))
                }
                ActionTree::Throws { expr } => (*expr, None),
            };
            self.admit_expr(expr)?;
            if let Some(ActionName::Def(def)) = name {
                self.admit_def(def)?;
            }
            if work.len() > remaining {
                return Err(EvalError::resource_limit("action split admission"));
            }
        }
        Ok(())
    }

    /// Evaluates an action's predicate as an expression (TLC's
    /// `Tool.eval(pred, con, s0, s1, EvalControl.Clear)`), for a checker's
    /// invariants, constraints and implied actions found by a binding stage.
    ///
    /// # Errors
    /// Any evaluation error, refusal or resource limit.
    pub fn eval_action(&self, action: &Action, st: &St) -> Result<Value> {
        self.validate_scope(&action.scope())?;
        self.validate_state_context(st)?;
        let ev = self.core.eval(&mut action.env.clone(), st, action.expr)?;
        self.core.force_fcn(ev)
    }

    /// [`Evaluator::scope_shares_side_effects`] for an initial predicate or
    /// action.
    #[must_use]
    pub fn action_shares_side_effects(&self, action: &Action) -> bool {
        self.scope_shares_side_effects(&action.scope())
    }

    /// Generates the initial states (`Tool.getInitStates`): every initial
    /// predicate in order, the first one enumerated and the others consed as
    /// its continuation. Each state, duplicates included, goes to `sink`
    /// (TLC's `DoInitFunctor.addElement` counts every one).
    ///
    /// # Errors
    /// The evaluation error, refusal or resource limit that ended the
    /// enumeration, with the number of states emitted before it.
    pub fn init_states(
        &self,
        inits: &[Action],
        sink: &mut dyn FnMut(&Successor<'_>) -> Flow,
    ) -> std::result::Result<Outcome, NextError> {
        self.init_states_mode(inits, sink, false)
    }

    /// Runs the same initial generator with the diagnostic tool's source hook.
    /// Cached/stored values are not relabeled; only actual fresh constructors
    /// acquire diagnostic sources. The current host owner remains installed.
    ///
    /// # Errors
    /// The actual generation error, refusal or owned interruption.
    pub fn init_states_diagnostic(
        &self,
        inits: &[Action],
        sink: &mut dyn FnMut(&Successor<'_>) -> Flow,
    ) -> std::result::Result<Outcome, NextError> {
        self.init_states_mode(inits, sink, true)
    }

    fn init_states_mode(
        &self,
        inits: &[Action],
        sink: &mut dyn FnMut(&Successor<'_>) -> Flow,
        diagnostic: bool,
    ) -> std::result::Result<Outcome, NextError> {
        for action in inits {
            self.validate_scope(&action.scope())
                .map_err(|error| NextError {
                    error,
                    emitted: 0,
                    intermediate: 0,
                    action: None,
                })?;
        }
        let Some(first) = inits.first() else {
            return Ok(Outcome {
                emitted: 0,
                intermediate: 0,
                stopped: false,
            });
        };
        let nvars = self.core.ir.vars().len();
        let mut acts: Acts = None;
        for a in inits[1..].iter().rev() {
            acts = cons(&acts, Kind::Pred, a.expr, &a.env);
        }
        let mut g = Gen {
            core: &self.core,
            init: true,
            diagnostic,
            s0: StateRef::Empty,
            s1: vec![None; nvars].into(),
            action: first,
            ordinal: 0,
            emitted: 0,
            intermediate: 0,
            sink,
            choices: None,
        };
        let r = g.step(first.expr, &acts, &first.env);
        g.finish(r, None)
    }

    /// Generates the successors of `s0` under one action
    /// (`Tool.getNextStates(functor, state, action)`), in TLC's order,
    /// duplicates included. `ordinal` is the number of successors of `s0`
    /// already generated by earlier actions.
    ///
    /// # Errors
    /// The evaluation error, refusal or resource limit that ended the
    /// enumeration, with the number of successors emitted before it.
    pub fn next_states(
        &self,
        action: &Action,
        s0: &StateVals,
        ordinal: u64,
        sink: &mut dyn FnMut(&Successor<'_>) -> Flow,
    ) -> std::result::Result<Outcome, NextError> {
        self.next_states_mode(action, s0, ordinal, sink, false, None)
    }

    /// Traverses Next's disjunctions and bounded existentials in a seeded
    /// constructive order. The sink stops after its first admitted complete
    /// state; returning [`Flow::Continue`] searches the remaining alternatives.
    /// Init and predicate evaluation, including `ENABLED`, retain their ordinary
    /// semantics. `choose(n)` must return an index below the positive `n`.
    ///
    /// # Errors
    /// The ordinary generation errors, an unsupported indexed domain, or an
    /// out-of-range index returned by the caller.
    pub fn next_states_generation(
        &self,
        action: &Action,
        s0: &StateVals,
        ordinal: u64,
        choose: &mut dyn FnMut(u64) -> u64,
        sink: &mut dyn FnMut(&Successor<'_>) -> Flow,
    ) -> std::result::Result<Outcome, NextError> {
        self.next_states_mode(action, s0, ordinal, sink, false, Some(choose))
    }

    /// Generates Next with the diagnostic tool's source hook. Only receivers
    /// actually constructed during this execution acquire diagnostic sources;
    /// cached or stored values retain their original lifetime and provenance.
    /// The current host owner remains installed.
    ///
    /// ```no_run
    /// # fn replay(ev: &dive_eval::Evaluator, action: &dive_eval::next::Action, source: &dive_eval::next::StateVals) {
    /// let result = ev.next_states_diagnostic(action, source, 0, &mut |_| {
    ///     dive_eval::next::Flow::Continue
    /// });
    /// // Inspect the actual error's typed receiver source, never its text.
    /// # let _ = result;
    /// # }
    /// ```
    ///
    /// # Errors
    /// The actual generation error, refusal or owned interruption.
    pub fn next_states_diagnostic(
        &self,
        action: &Action,
        s0: &StateVals,
        ordinal: u64,
        sink: &mut dyn FnMut(&Successor<'_>) -> Flow,
    ) -> std::result::Result<Outcome, NextError> {
        self.next_states_mode(action, s0, ordinal, sink, true, None)
    }

    fn next_states_mode(
        &self,
        action: &Action,
        s0: &StateVals,
        ordinal: u64,
        sink: &mut dyn FnMut(&Successor<'_>) -> Flow,
        diagnostic: bool,
        choices: Option<&mut dyn FnMut(u64) -> u64>,
    ) -> std::result::Result<Outcome, NextError> {
        self.validate_scope(&action.scope())
            .map_err(|error| NextError {
                error,
                emitted: 0,
                intermediate: 0,
                action: Some(action.id),
            })?;
        let mut g = Gen {
            core: &self.core,
            init: false,
            diagnostic,
            s0: StateRef::Vals(s0.clone()),
            s1: vec![None; s0.len()].into(),
            action,
            ordinal,
            emitted: 0,
            intermediate: 0,
            sink,
            choices,
        };
        let r = g.step(action.expr, &None, &action.env);
        g.finish(r, Some(action.id))
    }

    /// Generates the successors of `s0` under every action in order
    /// (`Tool.getNextStates(functor, state)`).
    ///
    /// # Errors
    /// As [`Evaluator::next_states`]; `emitted` counts all actions' states.
    pub fn successors(
        &self,
        actions: &[Action],
        s0: &StateVals,
        sink: &mut dyn FnMut(&Successor<'_>) -> Flow,
    ) -> std::result::Result<Outcome, NextError> {
        let mut total = 0u64;
        let mut intermediate = 0u64;
        for a in actions {
            match self.next_states(a, s0, total, sink) {
                Ok(o) => {
                    total += o.emitted;
                    intermediate += o.intermediate;
                    if o.stopped {
                        return Ok(Outcome {
                            emitted: total,
                            intermediate,
                            stopped: true,
                        });
                    }
                }
                Err(mut e) => {
                    e.emitted += total;
                    e.intermediate += intermediate;
                    return Err(e);
                }
            }
        }
        Ok(Outcome {
            emitted: total,
            intermediate,
            stopped: false,
        })
    }
}

/// Runs `f` on a thread with [`crate::RECOMMENDED_STACK`] (splitting can
/// evaluate deeply recursive operators).
fn on_stack<T: Send>(f: impl FnOnce() -> T + Send) -> Result<T> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(crate::RECOMMENDED_STACK)
            .spawn_scoped(s, f)
            .map_err(|e| EvalError::resource_limit(format!("cannot start a thread: {e}")))?
            .join()
            .map_err(|_| EvalError::bug("action expansion panicked"))
    })
}

// -----------------------------------------------------------------------------
// The continuation list
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// `IActionItemList.PRED` and conjuncts.
    Pred,
    /// `IActionItemList.UNCHANGED`.
    Unchanged,
    /// `IActionItemList.CHANGED`.
    Changed,
}

#[derive(Debug)]
struct Item {
    kind: Kind,
    expr: ExprId,
    env: Env,
    next: Acts,
}

/// TLC's `ActionItemList`: a persistent list.
type Acts = Option<Arc<Item>>;

#[allow(
    clippy::unnecessary_wraps,
    reason = "a cons cell is a non-empty list, used where lists are expected"
)]
fn cons(acts: &Acts, kind: Kind, expr: ExprId, env: &Env) -> Acts {
    Some(Arc::new(Item {
        kind,
        expr,
        env: env.clone(),
        next: acts.clone(),
    }))
}

// -----------------------------------------------------------------------------
// The generator
// -----------------------------------------------------------------------------

/// `getInitStates` (with `init`) or `getNextStates` over one action.
struct Gen<'a, 's, 'c> {
    core: &'a Arc<Core>,
    init: bool,
    diagnostic: bool,
    /// The current state (`Empty` for initial states).
    s0: StateRef,
    /// The successor being built (`ps`, the initial state, with `init`).
    s1: StateVals,
    action: &'a Action,
    ordinal: u64,
    emitted: u64,
    /// Intermediate states of `\cdot` counted as generated (`cdot.rs`).
    intermediate: u64,
    sink: &'s mut dyn FnMut(&Successor<'_>) -> Flow,
    /// Only this actual Next generator may draw; ordinary evaluator calls
    /// and separately constructed ENABLED generators never inherit it.
    choices: Option<&'c mut dyn FnMut(u64) -> u64>,
}

impl Gen<'_, '_, '_> {
    fn finish(
        &self,
        r: Result<Flow>,
        action: Option<usize>,
    ) -> std::result::Result<Outcome, NextError> {
        match r {
            Ok(flow) => Ok(Outcome {
                emitted: self.emitted,
                intermediate: self.intermediate,
                stopped: flow == Flow::Stop,
            }),
            Err(error) => Err(NextError {
                error,
                emitted: self.emitted,
                intermediate: self.intermediate,
                action,
            }),
        }
    }

    /// The states and control TLC evaluates expressions under.
    fn st(&self) -> St {
        if self.init {
            // `eval(e, c, ps, TLCState.Empty, EvalControl.Init)`
            St {
                s0: StateRef::Vals(self.s1.clone()),
                s1: StateRef::Empty,
                control: control::INIT
                    | if self.diagnostic {
                        control::DIAGNOSTIC
                    } else {
                        0
                    },
                enabled: None,
            }
        } else {
            St {
                s0: self.s0.clone(),
                s1: StateRef::Vals(self.s1.clone()),
                control: if self.diagnostic {
                    control::DIAGNOSTIC
                } else {
                    control::CLEAR
                },
                enabled: None,
            }
        }
    }

    /// The states a `LazyValue`'s cache is consulted under
    /// (`getCachedValue(this, ps, null, Clear)` for initial states).
    fn st_cache(&self) -> St {
        if self.init {
            St {
                s0: StateRef::Vals(self.s1.clone()),
                s1: StateRef::Null,
                control: control::CLEAR,
                enabled: None,
            }
        } else {
            self.st()
        }
    }

    fn what(&self) -> &'static str {
        if self.init {
            "initial states"
        } else {
            "next states"
        }
    }

    fn bind(&mut self, var: usize, v: Value) {
        if let Some(slot) = Arc::make_mut(&mut self.s1).get_mut(var) {
            *slot = Some(v);
        }
    }

    fn unbind(&mut self, var: usize) {
        if let Some(slot) = Arc::make_mut(&mut self.s1).get_mut(var) {
            *slot = None;
        }
    }

    fn all_assigned(&self) -> bool {
        self.s1.iter().all(Option::is_some)
    }

    fn emit(&mut self) -> Result<Flow> {
        let succ = Successor {
            state: &self.s1,
            action: self.action,
            ordinal: self.ordinal,
        };
        let flow = (self.sink)(&succ);
        self.ordinal += 1;
        self.emitted += 1;
        // Storing the state needs the identity of every value it holds. It
        // is generated, as Core generates it, before that fails: the replay
        // of a Core error counts the states emitted before it.
        crate::tla_cmp::require_stored_identity(&self.s1, self.core.ctx)?;
        Ok(flow)
    }

    fn eval(&self, env: &Env, e: ExprId) -> Result<Ev> {
        self.core.eval(&mut env.clone(), &self.st(), e)
    }

    fn eval_v(&self, env: &Env, e: ExprId) -> Result<Value> {
        self.core.eval_v(&mut env.clone(), &self.st(), e)
    }

    /// `getNextStates(action, acts, s0, s1, ...)` / `getInitStates(acts, ps,
    /// ...)`: the continuation.
    fn cont(&mut self, acts: &Acts) -> Result<Flow> {
        match self.pending(acts) {
            Err(error) if crate::eq3::is_open(&error) => self.after_open(error, acts),
            flow => flow,
        }
    }

    /// After the pending `acts` stopped at an open equality: whether the
    /// tests they start with are false together. Those are one test,
    /// strong-Kleene in its conjuncts (ADR 0172), however the source groups
    /// them, as in Core. When it is false, nothing after it was reached.
    #[cold]
    fn after_open(&mut self, error: EvalError, acts: &Acts) -> Result<Flow> {
        if self.core.opts.comparisons != crate::options::Comparisons::Tla || self.choices.is_some()
        {
            return Err(error);
        }
        let mut run = Vec::new();
        let mut cur = acts.as_ref();
        while let Some(item) = cur
            && item.kind == Kind::Pred
            && self.leading_tests(item.expr, &item.env, &mut run)
        {
            cur = item.next.as_ref();
        }
        if run.len() < 2 {
            return Err(error);
        }
        let held = match self.all_hold(&run) {
            Err(open) if crate::eq3::is_open(&open) && !crate::eq3::reading_active() => {
                let core = self.core;
                match core.settle_jointly(open, || self.all_hold(&run).map(Value::Bool)) {
                    Ok(held) => held == Value::Bool(true),
                    Err(open) if crate::eq3::is_open(&open) => true,
                    Err(other) => return Err(other),
                }
            }
            Err(open) if crate::eq3::is_open(&open) => true,
            held => held?,
        };
        if held { Err(error) } else { Ok(Flow::Continue) }
    }

    /// Adds the tests `e` starts with to `run`. Returns whether `e` is
    /// nothing else.
    fn leading_tests(&self, e: ExprId, env: &Env, run: &mut Vec<(ExprId, Env)>) -> bool {
        // With every variable assigned, a conjunct is only evaluated.
        if self.all_assigned() || (self.assigns_nothing(e, env) && self.plain(e, 0)) {
            run.push((e, env.clone()));
            return true;
        }
        match &self.core.ir.node(e).expr {
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => items.iter().all(|&i| self.leading_tests(i, env, run)),
            _ => false,
        }
    }

    /// The strong-Kleene conjunction of `run`.
    fn all_hold(&mut self, run: &[(ExprId, Env)]) -> Result<bool> {
        let mut open = crate::eq3::Open::default();
        self.holding(run, &mut open).or_else(|error| {
            let core = self.core;
            core.settle_failure(&mut open, error, || self.all_hold(run).map(Value::Bool))
                .map(|held| held == Value::Bool(true))
        })
    }

    /// The tests of [`Self::all_hold`] in order. After a failure `open` holds
    /// the open tests before it.
    fn holding(&mut self, run: &[(ExprId, Env)], open: &mut crate::eq3::Open) -> Result<bool> {
        for (e, env) in run {
            let held = if self.all_assigned() {
                match self.kleene_value(*e, env, open)? {
                    Some(Ev::V(Value::Bool(held))) => Some(held),
                    Some(other) => return Err(self.expected_bool(&other, *e)),
                    None => None,
                }
            } else {
                self.kleene_test(*e, env, open)?
            };
            if held == Some(false) {
                return Ok(false);
            }
        }
        std::mem::take(open).error().map_or(Ok(true), Err)
    }

    /// [`Self::cont`] without its rule for open tests.
    fn pending(&mut self, acts: &Acts) -> Result<Flow> {
        let Some(item) = acts else {
            return self.emit();
        };
        if self.init {
            if self.all_assigned() {
                return self.init_all_assigned(acts);
            }
            return self.step(item.expr, &item.next, &item.env);
        }
        if self.core.opts.warnings && self.all_assigned() {
            return self.next_all_assigned(acts);
        }
        match item.kind {
            Kind::Pred => self.step(item.expr, &item.next, &item.env),
            Kind::Unchanged => self.unchanged(item.expr, &item.next, &item.env),
            Kind::Changed => {
                if self.changed(item)? {
                    self.cont(&item.next)
                } else {
                    Ok(Flow::Continue)
                }
            }
        }
    }

    /// The `CHANGED e` item of `<A>_e`: `e` differs between the states.
    fn changed(&self, item: &Item) -> Result<bool> {
        let s0 = St {
            s0: self.s0.clone(),
            s1: StateRef::Empty,
            control: control::CLEAR,
            enabled: None,
        };
        let s1 = St {
            s0: StateRef::Vals(self.s1.clone()),
            s1: StateRef::Empty,
            control: control::CLEAR,
            enabled: None,
        };
        let v1 = self.core.eval_v(&mut item.env.clone(), &s0, item.expr)?;
        let v2 = self.core.eval_v(&mut item.env.clone(), &s1, item.expr)?;
        Ok(!self.core.same_state(&v1, &v2)?)
    }

    /// `getInitStates(acts, ps, ...)` once every variable is assigned
    /// (`Tool.java:540-572`).
    fn init_all_assigned(&mut self, acts: &Acts) -> Result<Flow> {
        let mut cur = acts.clone();
        while let Some(item) = cur.take() {
            let v = self.eval(&item.env, item.expr)?;
            match v {
                Ev::V(Value::Bool(true)) => {}
                Ev::V(Value::Bool(false)) => {
                    return Ok(Flow::Continue);
                }
                other => return Err(self.expected_bool(&other, item.expr)),
            }
            cur.clone_from(&item.next);
        }
        self.emit()
    }

    /// `getNextStatesAllAssigned` (`Tool.java:1047-1082`).
    fn next_all_assigned(&mut self, acts: &Acts) -> Result<Flow> {
        let mut cur = acts.clone();
        while let Some(item) = cur.take() {
            match item.kind {
                Kind::Pred => {
                    let v = self.eval(&item.env, item.expr)?;
                    match v {
                        Ev::V(Value::Bool(true)) => {}
                        Ev::V(Value::Bool(false)) => return Ok(Flow::Continue),
                        other => return Err(self.expected_bool(&other, item.expr)),
                    }
                }
                Kind::Unchanged => return self.unchanged(item.expr, &item.next, &item.env),
                Kind::Changed => {
                    if !self.changed(&item)? {
                        return Ok(Flow::Continue);
                    }
                }
            }
            cur.clone_from(&item.next);
        }
        self.emit()
    }

    /// `TLC_EXPECTED_EXPRESSION_IN_COMPUTING` for a non-boolean.
    fn expected_bool(&self, v: &Ev, at: ExprId) -> EvalError {
        EvalError::not_boolean_in(
            self.what(),
            Some(&self.core.ev_string(v)),
            &self.core.loc(at),
        )
    }

    /// Continues after a predicate that evaluated to `v`.
    fn after_bool(&mut self, v: &Ev, acts: &Acts, at: ExprId) -> Result<Flow> {
        match v {
            Ev::V(Value::Bool(true)) => self.cont(acts),
            Ev::V(Value::Bool(false)) => Ok(Flow::Continue),
            other => Err(self.expected_bool(other, at)),
        }
    }

    /// A disjunction of tests, strong-Kleene in its disjuncts: each that
    /// holds continues, as TLC's rule does; an open one stops the action
    /// only when none holds.
    fn kleene_branches(&mut self, items: &[ExprId], acts: &Acts, env: &Env) -> Result<Flow> {
        let mut open = crate::eq3::Open::default();
        let mut held = false;
        for &i in items {
            match self.kleene_test(i, env, &mut open) {
                Ok(Some(true)) => {
                    held = true;
                    if self.cont(acts)? == Flow::Stop {
                        return Ok(Flow::Stop);
                    }
                }
                Ok(_) => {}
                Err(error) => {
                    let tests = items.iter().map(|&i| (i, env));
                    return Err(self.past_tests(error, &tests));
                }
            }
        }
        match open.error() {
            Some(error) if !held => {
                // The action continues once when some disjunct holds under
                // every identification of the open scalars, as Core's does.
                let core = self.core;
                let tests = items.iter().map(|&i| (i, env));
                let some = core.settle_jointly(error, || self.some_holds(tests.clone()))?;
                self.after_settled(&some, acts)
            }
            _ => Ok(Flow::Continue),
        }
    }

    /// The strong-Kleene disjunction of `tests`.
    fn some_holds<'e>(&mut self, tests: impl Iterator<Item = (ExprId, &'e Env)>) -> Result<Value> {
        let mut open = crate::eq3::Open::default();
        for (e, env) in tests {
            if self.kleene_test(e, env, &mut open)? == Some(true) {
                return Ok(Value::Bool(true));
            }
        }
        open.error().map_or(Ok(Value::Bool(false)), Err)
    }

    /// The error of the disjunction of `tests`, one of which stopped with
    /// `error`: another one may decide ([`Core::past_part`]).
    fn past_tests<'e>(
        &mut self,
        error: EvalError,
        tests: &(impl Iterator<Item = (ExprId, &'e Env)> + Clone),
    ) -> EvalError {
        let core = self.core;
        match core.past_part(error, || self.some_holds(tests.clone())) {
            Err(error) => error,
            Ok(_) => EvalError::bug("a failed test with a value"),
        }
    }

    /// Continues once after a jointly settled test.
    fn after_settled(&mut self, v: &Value, acts: &Acts) -> Result<Flow> {
        if *v == Value::Bool(true) {
            self.cont(acts)
        } else {
            Ok(Flow::Continue)
        }
    }

    /// [`Self::test`], with an error that depends on an equality TLA+ leaves
    /// open kept in `open` as `None`.
    fn kleene_test(
        &mut self,
        e: ExprId,
        env: &Env,
        open: &mut crate::eq3::Open,
    ) -> Result<Option<bool>> {
        match self.test(e, env) {
            Ok(b) => Ok(Some(b)),
            Err(error) if crate::eq3::is_open(&error) => {
                open.note(error);
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }

    /// Whether a test that assigns nothing holds. It follows the rules
    /// [`Self::step`] applies to it, in TLC's order and with TLC's errors
    /// (conjuncts in order, a `\A`'s first binding and then the others from
    /// the last, an operator's body), strong-Kleene in its open operands
    /// (ADR 0172). Only [`Self::plain`] tests reach it: each continues at
    /// most once, so the test decides whether its rule continues.
    fn test(&mut self, e: ExprId, env: &Env) -> Result<bool> {
        self.test_inner(e, env).map_err(|error| error.at(e))
    }

    /// A value of a test's condition, with an open error kept in `open`.
    fn kleene_value(
        &mut self,
        e: ExprId,
        env: &Env,
        open: &mut crate::eq3::Open,
    ) -> Result<Option<Ev>> {
        match self.eval(env, e) {
            Ok(v) => Ok(Some(v)),
            Err(error) if crate::eq3::is_open(&error) => {
                open.note(error);
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }

    #[allow(clippy::too_many_lines, reason = "one arm per rule of `step`")]
    fn test_inner(&mut self, e: ExprId, env: &Env) -> Result<bool> {
        let core = self.core;
        let _g = core.enter(e)?;
        let node = core.ir.node(e);
        match &node.expr {
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => {
                let mut open = crate::eq3::Open::default();
                for &i in items {
                    match self.kleene_test(i, env, &mut open) {
                        Ok(Some(false)) => return Ok(false),
                        Ok(_) => {}
                        Err(error) => {
                            return core
                                .settle_failure(&mut open, error, || {
                                    self.test_inner(e, env).map(Value::Bool)
                                })
                                .map(|held| held == Value::Bool(true));
                        }
                    }
                }
                open.error().map_or(Ok(true), Err)
            }
            Expr::Quant {
                kind: QuantKind::Forall,
                bounds,
                body,
            } if bounds.iter().all(|b| b.domain.is_some()) => {
                let st = self.st();
                let mut envs: Vec<Env> = Vec::new();
                core.for_each_quantified_context(
                    &mut env.clone(),
                    &st,
                    bounds,
                    e,
                    &mut |_, env1| {
                        envs.push(env1.clone());
                        Ok(true)
                    },
                )?;
                if envs.len() > 1 {
                    envs[1..].reverse();
                }
                let mut open = crate::eq3::Open::default();
                for env1 in &envs {
                    match self.kleene_test(*body, env1, &mut open) {
                        Ok(Some(false)) => return Ok(false),
                        Ok(_) => {}
                        // Another binding may decide.
                        Err(error) => {
                            return core
                                .past_part(error, || self.test_inner(e, env).map(Value::Bool))
                                .map(|held| held == Value::Bool(true));
                        }
                    }
                }
                open.error().map_or(Ok(true), Err)
            }
            Expr::If { cond, then, other } => {
                let mut open = crate::eq3::Open::default();
                match self
                    .kleene_value(*cond, env, &mut open)
                    .map_err(EvalError::beside_others)?
                {
                    Some(Ev::V(Value::Bool(c))) => self.test(if c { *then } else { *other }, env),
                    Some(other) => {
                        let kind = core.kind_of(&other);
                        Err(EvalError::general(if self.init {
                            format!(
                                "In computing initial states, a non-boolean expression ({kind}) was used as the condition of an IF.\n{}",
                                core.loc(e)
                            )
                        } else {
                            format!(
                                "In computing next states, a non-boolean expression ({kind}) was used as the condition of an IF.{}",
                                core.loc(e)
                            )
                        }))
                    }
                    None => {
                        let mut branches = crate::eq3::Open::default();
                        let t = self
                            .kleene_test(*then, env, &mut branches)
                            .map_err(EvalError::beside_others)?;
                        let o = self
                            .kleene_test(*other, env, &mut branches)
                            .map_err(EvalError::beside_others)?;
                        match (t, o) {
                            (Some(t), Some(o)) if t == o => Ok(t),
                            (Some(_), Some(_)) => Err(open.error().unwrap_or_else(|| {
                                EvalError::bug("an open condition without an error")
                            })),
                            _ => Err(crate::eq3::undecided(
                                "an IF whose condition and branches are open",
                            )),
                        }
                    }
                }
            }
            Expr::Implies(a, b) => {
                let mut open = crate::eq3::Open::default();
                let p = self.kleene_value(*a, env, &mut open);
                match p.map_err(EvalError::beside_others)? {
                    Some(Ev::V(Value::Bool(true))) => self.test(*b, env),
                    Some(Ev::V(Value::Bool(false))) => Ok(true),
                    Some(other) => {
                        let kind = core.kind_of(&other);
                        Err(EvalError::general(if self.init {
                            format!(
                                "In computing initial states of a predicate of form P => Q, P was {kind}\n.{}",
                                core.loc(e)
                            )
                        } else {
                            format!(
                                "In computing next states of a predicate of the form P => Q, P was\n{kind}.\n{}",
                                core.loc(e)
                            )
                        }))
                    }
                    None => match self
                        .kleene_test(*b, env, &mut open)
                        .map_err(EvalError::beside_others)?
                    {
                        Some(true) => Ok(true),
                        _ => Err(open.error().unwrap_or_else(|| {
                            EvalError::bug("an open implication without an error")
                        })),
                    },
                }
            }
            Expr::Case { arms, other } => {
                for arm in arms {
                    match self
                        .eval(env, arm.guard)
                        .map_err(EvalError::beside_others)?
                    {
                        Ev::V(Value::Bool(true)) => return self.test(arm.value, env),
                        Ev::V(Value::Bool(false)) => {}
                        other => {
                            return Err(EvalError::general(format!(
                                "In computing {}, a non-boolean expression ({}) was used as a guard condition of a CASE.\n{}",
                                self.what(),
                                core.kind_of(&other),
                                core.loc(arm.value)
                            )));
                        }
                    }
                }
                match other {
                    Some(o) => self.test(*o, env),
                    None => Err(EvalError::general(format!(
                        "In computing {}, TLC encountered a CASE with no conditions true.\n{}",
                        self.what(),
                        core.loc(e)
                    ))),
                }
            }
            Expr::Let { defs, body } => {
                let env1 = core.bind_let_kept(env, defs);
                self.test(*body, &env1)
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.test(*body, env),
            Expr::Def(_) | Expr::Apply { .. } => {
                let st = self.st();
                match core.op_target(env, &st, e)? {
                    OpTarget::Body(env1, body) => self.test(body, &env1),
                    OpTarget::Thunk(t) => {
                        match t.cached(&self.st_cache(), core.host.cache_domain()) {
                            Some(v) => self.bool_of(&v, e),
                            None => self.test(t.expr, &t.env),
                        }
                    }
                    OpTarget::Value(v) => self.bool_of(&v, e),
                }
            }
            _ => match self.eval(env, e)? {
                Ev::V(Value::Bool(b)) => Ok(b),
                other if self.init => Err(EvalError::not_boolean_in_init(
                    &self.core.ev_string(&other),
                    &self.core.loc(e),
                )),
                _ if matches!(node.expr, Expr::Num(_) | Expr::Str(_)) => {
                    Err(EvalError::general(format!(
                        "The next state relation is not a boolean expression.\n{}",
                        self.core.loc(e)
                    )))
                }
                other => Err(self.expected_bool(&other, e)),
            },
        }
    }

    /// The boolean an operator's value gives, as [`Self::after_bool`] reads it.
    fn bool_of(&self, v: &Ev, e: ExprId) -> Result<bool> {
        match v {
            Ev::V(Value::Bool(b)) => Ok(*b),
            other => Err(self.expected_bool(other, e)),
        }
    }

    /// Whether the default profile's strong-Kleene rule applies to `e` in
    /// [`Self::step`]: a disjunction of [`Self::plain`] tests, a `\E` over
    /// one, or a plain test.
    fn plain_gate(&self, e: ExprId) -> bool {
        match &self.core.ir.node(e).expr {
            Expr::Junction {
                kind: JunctionKind::Or,
                items,
                ..
            } => items.iter().all(|&i| self.plain(i, 1)),
            Expr::Quant {
                kind: QuantKind::Exists,
                bounds,
                body,
            } => bounds.iter().all(|b| b.domain.is_some()) && self.plain(*body, 1),
            _ => self.plain(e, 0),
        }
    }

    /// Whether `e` is a test whose rule in [`Self::step`] continues at most
    /// once with nothing assigned: a leaf, or a conjunction, `\A`, `IF`,
    /// `=>`, `CASE`, `LET`, label or user-defined operator of such tests.
    /// A disjunction, `\E` or function application is not one: its rule
    /// may continue once for each disjunct, binding or lambda body.
    fn plain(&self, e: ExprId, depth: u32) -> bool {
        if depth > 64 {
            return false;
        }
        let ir = &self.core.ir;
        match &ir.node(e).expr {
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } => items.iter().all(|&i| self.plain(i, depth + 1)),
            Expr::Junction { .. }
            | Expr::Quant { .. }
            | Expr::FcnApply { .. }
            | Expr::Subst { .. }
            | Expr::Local(_)
            | Expr::Const(_)
            | Expr::SubstRef { .. }
            | Expr::Unchanged(_)
            | Expr::Cdot(..)
            | Expr::StepBox { .. }
            | Expr::StepAngle { .. } => matches!(
                &ir.node(e).expr,
                Expr::Quant { kind: QuantKind::Forall, bounds, body }
                    if bounds.iter().all(|b| b.domain.is_some()) && self.plain(*body, depth + 1)
            ),
            Expr::If { then, other, .. } => {
                self.plain(*then, depth + 1) && self.plain(*other, depth + 1)
            }
            Expr::Implies(_, b) => self.plain(*b, depth + 1),
            Expr::Case { arms, other } => {
                arms.iter().all(|arm| self.plain(arm.value, depth + 1))
                    && other.is_none_or(|o| self.plain(o, depth + 1))
            }
            Expr::Let { body, .. } | Expr::Label { body, .. } | Expr::Selected(body) => {
                self.plain(*body, depth + 1)
            }
            Expr::Def(d)
            | Expr::Apply {
                callee: OpRef::Def(d),
                ..
            } => self.plain(ir.def(*d).body, depth + 1),
            Expr::Apply { callee, .. } => matches!(callee, OpRef::Std(_)),
            _ => true,
        }
    }

    /// Whether an expression of SANY level `level` cannot assign a
    /// variable here: constant level in an initial predicate, at most state
    /// level in an action. That also holds for what the names it reads are
    /// bound to in `env`, which its own level does not show.
    fn assigns_nothing(&self, e: ExprId, env: &Env) -> bool {
        let node = self.core.ir.node(e);
        let level = if self.init {
            dive_ir::Level::Constant
        } else {
            dive_ir::Level::State
        };
        // A constant the configuration binds to a definition (`Set <- Assign`)
        // has the level of that definition, which the IR level does not see.
        node.level <= level
            && (!node.effects.intersects(dive_ir::Effects::OPEN)
                || !self
                    .core
                    .consts
                    .iter()
                    .flatten()
                    .any(|binding| match binding {
                        ConstBinding::Def(d) => {
                            let body = self.core.ir.def(*d).body;
                            self.core.ir.node(body).level != dive_ir::Level::Constant
                        }
                        ConstBinding::Value(_) => false,
                    }))
            && !self.core.reads_above(e, env, level)
    }

    /// The default rule: evaluate `e` as a boolean.
    fn default_rule(&mut self, e: ExprId, acts: &Acts, env: &Env) -> Result<Flow> {
        let v = self.eval(env, e)?;
        match v {
            Ev::V(Value::Bool(true)) => self.cont(acts),
            Ev::V(Value::Bool(false)) => Ok(Flow::Continue),
            other if self.init => Err(EvalError::not_boolean_in_init(
                &self.core.ev_string(&other),
                &self.core.loc(e),
            )),
            _ if matches!(self.core.ir.expr(e), Expr::Num(_) | Expr::Str(_)) => {
                Err(EvalError::general(format!(
                    "The next state relation is not a boolean expression.\n{}",
                    self.core.loc(e)
                )))
            }
            other => Err(self.expected_bool(&other, e)),
        }
    }

    /// `getNextStates(action, pred, acts, c, ...)` / `getInitStates(init,
    /// acts, c, ...)`.
    fn step(&mut self, e: ExprId, acts: &Acts, env: &Env) -> Result<Flow> {
        self.step_inner(e, acts, env).map_err(|error| error.at(e))
    }

    fn step_inner(&mut self, e: ExprId, acts: &Acts, env: &Env) -> Result<Flow> {
        let core = self.core;
        let _g = core.enter(e)?;
        let node = core.ir.node(e);
        // In the default profile a test that assigns nothing is
        // strong-Kleene in its open operands (ADR 0172): a binding, conjunct
        // or disjunct that depends on an equality TLA+ leaves open stops the
        // action only when the others do not decide the test. TLC's order
        // is kept: a disjunct or `\E` binding that holds continues at once.
        if core.opts.comparisons == crate::options::Comparisons::Tla
            && self.choices.is_none()
            && self.assigns_nothing(e, env)
            && self.plain_gate(e)
        {
            match &node.expr {
                Expr::Junction {
                    kind: JunctionKind::Or,
                    items,
                    ..
                } => return self.kleene_branches(items, acts, env),
                Expr::Quant {
                    kind: QuantKind::Exists,
                    bounds,
                    body,
                } if bounds.iter().all(|b| b.domain.is_some()) => {
                    let st = self.st();
                    let mut envs: Vec<Env> = Vec::new();
                    core.for_each_quantified_context(
                        &mut env.clone(),
                        &st,
                        bounds,
                        e,
                        &mut |_, env1| {
                            envs.push(env1.clone());
                            Ok(true)
                        },
                    )?;
                    let mut open = crate::eq3::Open::default();
                    let mut held = false;
                    let body = *body;
                    for env1 in &envs {
                        match self.kleene_test(body, env1, &mut open) {
                            Ok(Some(true)) => {
                                held = true;
                                if self.cont(acts)? == Flow::Stop {
                                    return Ok(Flow::Stop);
                                }
                            }
                            Ok(_) => {}
                            Err(error) => {
                                let tests = envs.iter().map(|env| (body, env));
                                return Err(self.past_tests(error, &tests));
                            }
                        }
                    }
                    return match open.error() {
                        Some(error) if !held => {
                            let tests = envs.iter().map(|env| (body, env));
                            let some =
                                core.settle_jointly(error, || self.some_holds(tests.clone()))?;
                            self.after_settled(&some, acts)
                        }
                        _ => Ok(Flow::Continue),
                    };
                }
                Expr::Junction { .. }
                | Expr::Quant {
                    kind: QuantKind::Forall,
                    ..
                }
                | Expr::If { .. }
                | Expr::Implies(..) => {
                    let held = match self.test(e, env) {
                        Err(error)
                            if crate::eq3::is_open(&error) && !crate::eq3::reading_active() =>
                        {
                            core.settle_jointly(error, || self.test(e, env).map(Value::Bool))?
                        }
                        r => Value::Bool(r?),
                    };
                    return self.after_settled(&held, acts);
                }
                _ => {}
            }
        }
        match &node.expr {
            Expr::Junction { kind, items, .. } => match kind {
                JunctionKind::And => {
                    // OPCODE_cl / OPCODE_land
                    let mut acts1 = acts.clone();
                    for &i in items.iter().skip(1).rev() {
                        acts1 = cons(&acts1, Kind::Pred, i, env);
                    }
                    match items.first() {
                        Some(&first) => match self.step(first, &acts1, env) {
                            Err(error) if crate::eq3::is_open(&error) => {
                                self.after_open(error, &cons(&acts1, Kind::Pred, first, env))
                            }
                            flow => flow,
                        },
                        None => self.cont(acts),
                    }
                }
                JunctionKind::Or => {
                    // OPCODE_dl / OPCODE_lor
                    if let Some(choose) = self.choices.as_deref_mut() {
                        let len = u64::try_from(items.len()).map_err(|_| {
                            EvalError::resource_limit("generation disjunction size")
                        })?;
                        let mut order = crate::generation::IndexOrder::new(len, choose)?;
                        while let Some(index) = order.current() {
                            let index = usize::try_from(index).map_err(|_| {
                                EvalError::resource_limit("generation branch index")
                            })?;
                            if self.step(items[index], acts, env)? == Flow::Stop {
                                return Ok(Flow::Stop);
                            }
                            if !order.advance() {
                                break;
                            }
                        }
                        return Ok(Flow::Continue);
                    }
                    for &i in items {
                        if self.step(i, acts, env)? == Flow::Stop {
                            return Ok(Flow::Stop);
                        }
                    }
                    Ok(Flow::Continue)
                }
            },
            Expr::Quant {
                kind: QuantKind::Exists,
                bounds,
                body,
            } if bounds.iter().all(|b| b.domain.is_some()) => {
                // OPCODE_be
                let st = self.st();
                if let Some(choose) = self.choices.as_deref_mut() {
                    let mut inner = env.clone();
                    let mut contexts =
                        core.generation_contexts(&mut inner, &st, bounds, e, choose)?;
                    while contexts.bind(core, &mut inner)? {
                        if self.step(*body, acts, &inner)? == Flow::Stop {
                            return Ok(Flow::Stop);
                        }
                        contexts.advance();
                    }
                    return Ok(Flow::Continue);
                }
                let mut flow = Flow::Continue;
                let mut err: Option<EvalError> = None;
                let body = *body;
                core.for_each_quantified_context(
                    &mut env.clone(),
                    &st,
                    bounds,
                    e,
                    &mut |_, env1| match self.step(body, acts, env1) {
                        Ok(Flow::Continue) => Ok(true),
                        Ok(Flow::Stop) => {
                            flow = Flow::Stop;
                            Ok(false)
                        }
                        Err(x) => {
                            err = Some(x);
                            Ok(false)
                        }
                    },
                )?;
                match err {
                    Some(x) => Err(x),
                    None => Ok(flow),
                }
            }
            Expr::Quant {
                kind: QuantKind::Forall,
                bounds,
                body,
            } if bounds.iter().all(|b| b.domain.is_some()) => {
                // OPCODE_bf
                let st = self.st();
                let mut envs: Vec<Env> = Vec::new();
                core.for_each_quantified_context(
                    &mut env.clone(),
                    &st,
                    bounds,
                    e,
                    &mut |_, env1| {
                        envs.push(env1.clone());
                        Ok(true)
                    },
                )?;
                let Some((first, rest)) = envs.split_first() else {
                    return self.cont(acts);
                };
                let mut acts1 = acts.clone();
                for c2 in rest {
                    acts1 = cons(&acts1, Kind::Pred, *body, c2);
                }
                self.step(*body, &acts1, first)
            }
            Expr::If { cond, then, other } => {
                // OPCODE_ite
                let g = self.eval(env, *cond).map_err(EvalError::beside_others)?;
                let b = match g {
                    Ev::V(Value::Bool(b)) => b,
                    other => {
                        let kind = core.kind_of(&other);
                        return Err(EvalError::general(if self.init {
                            format!(
                                "In computing initial states, a non-boolean expression ({kind}) was used as the condition of an IF.\n{}",
                                core.loc(e)
                            )
                        } else {
                            format!(
                                "In computing next states, a non-boolean expression ({kind}) was used as the condition of an IF.{}",
                                core.loc(e)
                            )
                        }));
                    }
                };
                self.step(if b { *then } else { *other }, acts, env)
            }
            Expr::Case { arms, other } => {
                if self.choices.is_some() {
                    return Err(EvalError::unsupported(
                        "constructive generation of CASE actions",
                    ));
                }
                // OPCODE_case
                for arm in arms {
                    match self
                        .eval(env, arm.guard)
                        .map_err(EvalError::beside_others)?
                    {
                        Ev::V(Value::Bool(true)) => return self.step(arm.value, acts, env),
                        Ev::V(Value::Bool(false)) => {}
                        other => {
                            return Err(EvalError::general(format!(
                                "In computing {}, a non-boolean expression ({}) was used as a guard condition of a CASE.\n{}",
                                self.what(),
                                core.kind_of(&other),
                                core.loc(arm.value)
                            )));
                        }
                    }
                }
                match other {
                    Some(o) => self.step(*o, acts, env),
                    None => Err(EvalError::general(format!(
                        "In computing {}, TLC encountered a CASE with no conditions true.\n{}",
                        self.what(),
                        core.loc(e)
                    ))),
                }
            }
            Expr::Implies(a, b) => {
                // OPCODE_implies
                match self.eval(env, *a).map_err(EvalError::beside_others)? {
                    Ev::V(Value::Bool(true)) => self.step(*b, acts, env),
                    Ev::V(Value::Bool(false)) => self.cont(acts),
                    other => {
                        let kind = core.kind_of(&other);
                        Err(EvalError::general(if self.init {
                            format!(
                                "In computing initial states of a predicate of form P => Q, P was {kind}\n.{}",
                                core.loc(e)
                            )
                        } else {
                            format!(
                                "In computing next states of a predicate of the form P => Q, P was\n{kind}.\n{}",
                                core.loc(e)
                            )
                        }))
                    }
                }
            }
            Expr::Builtin {
                op: op @ (BuiltinOp::Eq | BuiltinOp::In | BuiltinOp::Subseteq),
                args,
            } if args.len() == 2 => self.assign(*op, args[0], args[1], e, acts, env),
            Expr::Unchanged(a) if !self.init => self.unchanged(*a, acts, env),
            Expr::Cdot(a, b) if !self.init => self.cdot(*a, *b, acts, env, e),
            Expr::StepBox { action, sub } if !self.init => {
                // OPCODE_sa
                if self.step(*action, acts, env)? == Flow::Stop {
                    return Ok(Flow::Stop);
                }
                self.unchanged(*sub, acts, env)
            }
            Expr::StepAngle { action, sub } if !self.init => {
                // OPCODE_aa
                let acts1 = cons(acts, Kind::Changed, *sub, env);
                self.step(*action, &acts1, env)
            }
            Expr::Let { defs, body } => {
                // LetInKind: the definitions are not bound; a use finds the
                // definition and evaluates its body afresh each time. A pure
                // value is kept for the states that agree with it.
                let env1 = core.bind_let_kept(env, defs);
                self.step(*body, acts, &env1)
            }
            Expr::Subst { bindings, body } => {
                // SubstInKind: uncached lazy values over the outer context.
                let env1 = core.bind_subst(env, &self.st(), bindings, false)?;
                self.step(*body, acts, &env1)
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.step(*body, acts, env),
            Expr::FcnApply { fcn, arg } => self.fcn_apply(*fcn, *arg, e, acts, env),
            Expr::Def(_)
            | Expr::Apply { .. }
            | Expr::Local(_)
            | Expr::Const(_)
            | Expr::SubstRef { primed: false, .. } => self.user_op(e, acts, env),
            _ => self.default_rule(e, acts, env),
        }
    }

    /// Once an axis is empty there is no candidate. A later non-set need
    /// not be enumerated, but all operand expressions must already have run.
    fn empty_initial_axis(&self, rhs: ExprId, value: &Value, depth: u8) -> Result<Option<bool>> {
        use dive_value::SetKind;
        let Value::Set(set) = value else {
            return Ok(None);
        };
        if depth >= 64 {
            return Ok(None);
        }
        if depth > 0 && set.kind() == SetKind::Interval {
            // A size overflow must reach the ordinary enumeration path.
            return Ok(set
                .size(self.core.ctx)
                .ok()
                .and_then(|n| i32::try_from(n).ok())
                .map(|n| n == 0));
        }
        if depth > 0 && matches!(set.kind(), SetKind::Raw | SetKind::Enum) {
            return Ok(Some(dive_value::tlc::is_empty(value, self.core.ctx)?));
        }
        match self.core.ir.expr(rhs) {
            Expr::Cartesian(items) if set.kind() == SetKind::Product => {
                for (&id, (_, component)) in items.iter().zip(set.components()) {
                    match self.empty_initial_axis(id, &component, depth + 1)? {
                        Some(false) => {}
                        outcome => return Ok(outcome),
                    }
                }
            }
            Expr::RecordSet(fields) if set.kind() == SetKind::RcdSet => {
                let components = set.components();
                for (field, name) in fields.iter().zip(self.core.field_atoms(rhs)?) {
                    let Some((_, axis)) = components
                        .iter()
                        .find(|(key, _)| key.as_ref() == Some(name))
                    else {
                        return Ok(None);
                    };
                    match self.empty_initial_axis(field.value, axis, depth + 1)? {
                        Some(false) => {}
                        outcome => return Ok(outcome),
                    }
                }
            }
            _ => return Ok(None),
        }
        Ok(Some(false))
    }

    /// `x' = e`, `x' \in S`, `x' \subseteq S` (`x = e`, ... in an initial
    /// predicate).
    fn assign(
        &mut self,
        op: BuiltinOp,
        lhs: ExprId,
        rhs: ExprId,
        e: ExprId,
        acts: &Acts,
        env: &Env,
    ) -> Result<Flow> {
        let core = self.core;
        let var = if self.init {
            core.var_of(env, lhs, false)?
        } else {
            core.primed_var(env, lhs, false)?
        };
        let Some(var) = var else {
            let v = self.eval(env, e)?;
            return match v {
                Ev::V(Value::Bool(true)) => self.cont(acts),
                Ev::V(Value::Bool(false)) => Ok(Flow::Continue),
                _ => Err(EvalError::bug("=, \\in or \\subseteq not boolean")),
            };
        };
        let lval = self.s1.get(var).cloned().flatten();
        match op {
            BuiltinOp::Eq => {
                let rval = match self.eval(env, rhs) {
                    // A successor must be one state under every reading.
                    Err(error) if lval.is_none() && crate::eq3::is_open(&error) => {
                        return Err(crate::eq3::state_identity(&error));
                    }
                    r => core.embed_component(r?)?,
                };
                match lval {
                    None => {
                        self.bind(var, rval);
                        let flow = self.cont(acts);
                        self.unbind(var);
                        flow
                    }
                    Some(l) => {
                        if core.equals(&l, &rval)? {
                            self.cont(acts)
                        } else {
                            Ok(Flow::Continue)
                        }
                    }
                }
            }
            BuiltinOp::In => {
                let rval = self.eval_v(env, rhs)?;
                match lval {
                    None => {
                        let Value::Set(s) = &rval else {
                            return Err(self.not_enumerable_in(e));
                        };
                        if !is_enumerable(&rval) {
                            return Err(self.not_enumerable_in(e));
                        }
                        if let Some((lo, hi)) = s.as_interval() {
                            // IntervalValue.elements() walks ascending integers;
                            // no normalized copy or history-sensitive lazy-set
                            // decision is needed. Reach the sink before building
                            // an entire domain so its stop can interrupt Init
                            // and successor enumeration.
                            return self.bind_interval(var, lo, hi, acts);
                        }
                        // Independent Init replay must check the source
                        // order before enumerating a normalized record.
                        if self.init
                            && core.host.cache_domain() != 0
                            && self.empty_initial_axis(rhs, &rval, 0)? == Some(true)
                        {
                            return Ok(Flow::Continue);
                        }
                        if let Some(elements) = core.in_element_stream(s)? {
                            for value in elements.with_owner(rval) {
                                let value = value?;
                                if self.bind_value(var, value, acts)? == Flow::Stop {
                                    return Ok(Flow::Stop);
                                }
                            }
                            return Ok(Flow::Continue);
                        }
                        let elems = core.in_elements(s)?;
                        self.bind_each(var, &elems, acts)
                    }
                    Some(l) => {
                        if core.member(&l, &rval)? {
                            self.cont(acts)
                        } else {
                            Ok(Flow::Continue)
                        }
                    }
                }
            }
            _ => {
                let rset = self.eval_v(env, rhs)?;
                if !matches!(rset, Value::Set(_)) {
                    return Err(EvalError::unsupported(format!(
                        "x' \\subseteq S where S is not a set ({})",
                        core.loc(e)
                    )));
                }
                let rval = Value::subset(rset, core.ctx);
                match lval {
                    None => {
                        let Value::Set(s) = &rval else {
                            return Err(EvalError::bug("SUBSET is not a set"));
                        };
                        let elems = core.explore(s)?;
                        self.bind_each(var, &elems, acts)
                    }
                    Some(l) => {
                        if core.member(&l, &rval)? {
                            self.cont(acts)
                        } else {
                            Ok(Flow::Continue)
                        }
                    }
                }
            }
        }
    }

    fn not_enumerable_in(&self, e: ExprId) -> EvalError {
        EvalError::unenumerable(format!(
            "In computing {}, the right side of \\IN is not enumerable.\n{}",
            self.what(),
            self.core.loc(e)
        ))
    }

    fn bind_each(&mut self, var: usize, elems: &[Value], acts: &Acts) -> Result<Flow> {
        for x in elems {
            if self.bind_value(var, x.clone(), acts)? == Flow::Stop {
                return Ok(Flow::Stop);
            }
        }
        Ok(Flow::Continue)
    }

    fn bind_value(&mut self, var: usize, value: Value, acts: &Acts) -> Result<Flow> {
        // A candidate is real work even when its continuation rejects it and
        // no successor reaches the sink, including private composition sinks.
        self.core.loop_work()?;
        self.bind(var, value);
        let flow = self.cont(acts);
        self.unbind(var);
        flow
    }

    fn bind_interval(
        &mut self,
        var: usize,
        lo: &dive_value::Int,
        hi: &dive_value::Int,
        acts: &Acts,
    ) -> Result<Flow> {
        if let (Some(lo), Some(hi)) = (lo.to_i64(), hi.to_i64()) {
            for value in lo..=hi {
                if self.bind_value(var, Value::Int(value), acts)? == Flow::Stop {
                    return Ok(Flow::Stop);
                }
            }
        } else {
            let mut value = lo.clone();
            while value <= *hi {
                if self.bind_value(var, Value::int(value.clone()), acts)? == Flow::Stop {
                    return Ok(Flow::Stop);
                }
                if value == *hi {
                    break;
                }
                value = value.add(&dive_value::Int::ONE, dive_value::IntMode::Big)?;
            }
        }
        Ok(Flow::Continue)
    }

    /// `processUnchanged` (`Tool.java:1557-1661`).
    fn unchanged(&mut self, e: ExprId, acts: &Acts, env: &Env) -> Result<Flow> {
        let core = self.core;
        let _g = core.enter(e)?;
        if let Some(var) = core.var_of(env, e, false)? {
            let name = &core.ir.decl(core.ir.vars()[var]).name;
            let Some(val0) = core.state_variable(&self.s0, name, Some(var))?.cloned() else {
                return Err(EvalError::bug(
                    "UNCHANGED of a variable the current state lacks",
                ));
            };
            return match self.s1.get(var).cloned().flatten() {
                None => {
                    self.bind(var, val0);
                    let flow = self.cont(acts);
                    self.unbind(var);
                    flow
                }
                Some(val1) => {
                    if core.equals(&val0, &val1)? {
                        self.cont(acts)
                    } else {
                        core.unchanged_warning(var, e);
                        Ok(Flow::Continue)
                    }
                }
            };
        }
        match &core.ir.node(e).expr {
            Expr::Tuple(items) => {
                let Some((&first, rest)) = items.split_first() else {
                    return self.cont(acts);
                };
                let mut acts1 = acts.clone();
                for &i in rest.iter().rev() {
                    acts1 = cons(&acts1, Kind::Unchanged, i, env);
                }
                self.unchanged(first, &acts1, env)
            }
            // The body of a definition of an instance is followed, so that a
            // tuple there assigns its variables. TLC compares it (D-089).
            Expr::Subst { bindings, body } => {
                let env1 = core.bind_subst(env, &St::default(), bindings, false)?;
                self.unchanged(*body, acts, &env1)
            }
            _ => match core.zero_arity_target(env, e)? {
                Target::Body(env1, body) => self.unchanged(body, acts, &env1),
                Target::Value => self.verify_unchanged(e, acts, env),
            },
        }
    }

    /// `verifyUnchanged`: `e` has the same value in both states.
    fn verify_unchanged(&mut self, e: ExprId, acts: &Acts, env: &Env) -> Result<Flow> {
        let st0 = St {
            s0: self.s0.clone(),
            s1: StateRef::Empty,
            control: control::CLEAR,
            enabled: None,
        };
        let st1 = St {
            s0: StateRef::Vals(self.s1.clone()),
            s1: StateRef::Null,
            control: control::CLEAR,
            enabled: None,
        };
        let v0 = self.core.eval_v(&mut env.clone(), &st0, e)?;
        let v1 = self.core.eval_v(&mut env.clone(), &st1, e)?;
        if self.core.equals(&v0, &v1)? {
            self.cont(acts)
        } else {
            Ok(Flow::Continue)
        }
    }

    /// `OPCODE_fa` in an action.
    fn fcn_apply(
        &mut self,
        fcn: ExprId,
        arg: ExprId,
        e: ExprId,
        acts: &Acts,
        env: &Env,
    ) -> Result<Flow> {
        let core = self.core;
        let st = if self.init {
            self.st()
        } else {
            self.st().keep_lazy()
        };
        let mut f = core.eval(&mut env.clone(), &st, fcn);
        if !self.init {
            f = match core.selected_body(env, &self.st(), fcn, arg, f)? {
                Ok((inner, body)) => return self.step(body, acts, &inner),
                Err(value) => Ok(value),
            };
        }
        let fv = match f? {
            Ev::F(lf) => {
                if let Some(v) = lf.materialized.get(core.host.cache_domain()) {
                    v
                } else {
                    // `getFcnContext`: the lambda's body, its parameters bound.
                    let a = self.eval_v(env, arg)?;
                    return match core.applied_fcn(&lf, &a, e)? {
                        Applied::Body(env1) => self.step(lf.body, acts, &env1),
                        Applied::Value(v) => self.applied_bool(&v, acts, e),
                    };
                }
            }
            Ev::V(v) => v,
        };
        let Value::Fcn(fv) = fv else {
            return Err(EvalError::general(format!(
                "In computing {}, a non-function ({}) was applied as a function.\n{}",
                self.what(),
                crate::core::kind_string(&fv),
                core.loc(e)
            )));
        };
        let a = self.eval_v(env, arg)?;
        let v = core.apply_fcn(&fv, &a)?;
        self.applied_bool(&Ev::V(v), acts, e)
    }

    /// The value of a function applied as an action, read as one Boolean.
    fn applied_bool(&mut self, v: &Ev, acts: &Acts, e: ExprId) -> Result<Flow> {
        match v {
            Ev::V(Value::Bool(true)) => self.cont(acts),
            Ev::V(Value::Bool(false)) => Ok(Flow::Continue),
            _ => Err(EvalError::not_boolean_in(
                self.what(),
                None,
                &self.core.loc(e),
            )),
        }
    }

    /// `opcode == 0`: a user-defined operator, an argument or `LET` value, a
    /// constant or a Java override, looked up and followed or evaluated
    /// (`Tool.java:1112-1158` and `getNextStatesApplUsrDefOp`).
    fn user_op(&mut self, e: ExprId, acts: &Acts, env: &Env) -> Result<Flow> {
        let core = self.core;
        let st = self.st();
        match core.op_target(env, &st, e)? {
            OpTarget::Body(env1, body) => self.step(body, acts, &env1),
            OpTarget::Thunk(t) => {
                if let Some(v) = t.cached(&self.st_cache(), core.host.cache_domain()) {
                    return self.user_bool(&v, acts, e);
                }
                self.step(t.expr, acts, &t.env)
            }
            OpTarget::Value(v) => self.user_bool(&v, acts, e),
        }
    }

    fn user_bool(&mut self, v: &Ev, acts: &Acts, e: ExprId) -> Result<Flow> {
        self.after_bool(v, acts, e)
    }
}

// -----------------------------------------------------------------------------
// Lookups shared by the generator and ENABLED
// -----------------------------------------------------------------------------

/// What a zero-arity name in `UNCHANGED` leads to.
pub(crate) enum Target {
    /// Follow the expression in this environment.
    Body(Env, ExprId),
    /// Compare its value.
    Value,
}

/// What an operator application in an action leads to.
pub(crate) enum OpTarget {
    /// A definition's body, with its parameters bound.
    Body(Env, ExprId),
    /// A `LazyValue` (an argument, `LET` value or substitution).
    Thunk(Arc<Thunk>),
    /// A value: a constant, a Java override's result, a bound variable.
    Value(Ev),
}

impl Core {
    /// `Tool.lookup` for an operator in an action, and the step TLC takes
    /// with the result: a definition is followed, a `LazyValue` is consulted,
    /// anything else is evaluated (`OpValue.eval`, with the control the
    /// generator uses).
    pub(crate) fn op_target(self: &Arc<Self>, env: &Env, st: &St, e: ExprId) -> Result<OpTarget> {
        self.op_target_inner(env, st, e)
            .map_err(|error| error.at(e))
    }

    fn op_target_inner(self: &Arc<Self>, env: &Env, st: &St, e: ExprId) -> Result<OpTarget> {
        let node = self.ir.node(e);
        let mut env = env.clone();
        match &node.expr {
            Expr::Def(d) => self.def_target(&mut env, st, *d, &[], e),
            Expr::Apply { callee, args } => match callee {
                OpRef::Def(d) => self.def_target(&mut env, st, *d, args, e),
                OpRef::Std(op) => Ok(OpTarget::Value(self.eval_std(&mut env, st, *op, args, e)?)),
                _ => {
                    let op = self.op_value(&env, callee)?;
                    self.opval_target(&mut env, st, &op, args, e)
                }
            },
            Expr::Local(lr) => match self.slot(&env, *lr)?.clone() {
                Sv::Thunk(t) => Ok(OpTarget::Thunk(t)),
                Sv::Op(op) => self.opval_target(&mut env, st, &op, &[], e),
                Sv::Unset => {
                    crate::hidden::note_missing();
                    Err(EvalError::bug("read of an unbound slot"))
                }
                sv => Ok(OpTarget::Value(self.force(&mut env, &sv, st, e)?)),
            },
            Expr::Const(c) => match self.consts.get(c.index()).and_then(Option::as_ref) {
                Some(ConstBinding::Def(d)) => self.def_target(&mut env, st, *d, &[], e),
                _ => Ok(OpTarget::Value(self.eval(&mut env, st, e)?)),
            },
            Expr::SubstRef {
                decl,
                primed: false,
            } => match env.dynamic.lookup(*decl).cloned() {
                Some(Sv::Thunk(t)) => Ok(OpTarget::Thunk(t)),
                Some(Sv::Op(op)) => self.opval_target(&mut env, st, &op, &[], e),
                Some(_) => Ok(OpTarget::Value(self.eval(&mut env, st, e)?)),
                None => {
                    let bound = self
                        .ir
                        .decl(*decl)
                        .constant
                        .and_then(|c| self.consts.get(c.index()).and_then(Option::as_ref));
                    match bound {
                        Some(ConstBinding::Def(d)) => self.def_target(&mut env, st, *d, &[], e),
                        _ => Ok(OpTarget::Value(self.eval(&mut env, st, e)?)),
                    }
                }
            },
            _ => Err(EvalError::bug("op_target on a non-operator")),
        }
    }

    fn def_target(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        d: DefId,
        args: &[Arg],
        e: ExprId,
    ) -> Result<OpTarget> {
        let r = self.redirect(d);
        // TLC's lookup gives the value start-up computed (`processConstantDefns`),
        // as `eval_def_use` does; only `Op <- D` evaluates `D`'s body at every use.
        if r == d
            && args.is_empty()
            && let Some(v) = self.startup[d.index()].get()
        {
            return Ok(OpTarget::Value(Ev::V(v.clone())));
        }
        let d = r;
        if let Some(v) = self.def_values.get(&d) {
            return Ok(OpTarget::Value(Ev::V(v.clone())));
        }
        let def = self.ir.def(d);
        if let Some(op) = def.std {
            return Ok(OpTarget::Value(self.eval_std(env, st, op, args, e)?));
        }
        if args.is_empty() && self.cacheable(d) {
            // TLC precomputed it at start-up (`processConstantDefns`) and
            // looks the value up; a failure there left the definition lazy.
            if let Some(v) = self.def_cache[d.index()].get() {
                return Ok(OpTarget::Value(Ev::V(v.clone())));
            }
            let mut fresh = Env::new(
                d,
                def.depth,
                def.frame.len(),
                None,
                crate::env::Dyn::default(),
            );
            match self.eval(&mut fresh, &St::constant(), def.body) {
                Ok(Ev::V(v)) => {
                    if !crate::eq3::reading_active() {
                        let _ = self.def_cache[d.index()].set(v.clone());
                    }
                    return Ok(OpTarget::Value(Ev::V(v)));
                }
                Ok(ev) => return Ok(OpTarget::Value(ev)),
                Err(err) if err.class() == ErrorClass::Eval => {}
                Err(err) => return Err(err),
            }
        }
        let env1 = self.callee_env(env, st, d, None, args)?;
        Ok(OpTarget::Body(env1, def.body))
    }

    fn opval_target(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        op: &OpVal,
        args: &[Arg],
        e: ExprId,
    ) -> Result<OpTarget> {
        match op {
            OpVal::Def {
                def,
                parent,
                dynamic,
            } => {
                if self.ir.def(*def).std.is_some() {
                    return Ok(OpTarget::Value(self.apply_op(op, env, st, args, e)?));
                }
                // As `apply_op`: an operator passed with its context is
                // applied in that context.
                let mut env1 = self.callee_env(env, st, *def, parent.clone(), args)?;
                if let Some(d) = dynamic {
                    env1.dynamic = self.op_dynamic(st, &env.dynamic, d);
                }
                Ok(OpTarget::Body(env1, self.ir.def(*def).body))
            }
            OpVal::Const(c) => match self.consts.get(c.index()).and_then(Option::as_ref) {
                Some(ConstBinding::Def(d)) => self.def_target(env, st, *d, args, e),
                _ => Ok(OpTarget::Value(self.apply_op(op, env, st, args, e)?)),
            },
            OpVal::Builtin(b) => match b {
                BuiltinOp::Eq
                | BuiltinOp::In
                | BuiltinOp::Subseteq
                | BuiltinOp::And
                | BuiltinOp::Or
                | BuiltinOp::Implies
                | BuiltinOp::Unchanged
                | BuiltinOp::Prime
                | BuiltinOp::Enabled
                | BuiltinOp::Cdot => Err(EvalError::unsupported(format!(
                    "the built-in operator {b:?} passed as an operator argument and applied in an action ({})",
                    self.loc(e)
                ))),
                _ => Ok(OpTarget::Value(self.apply_op(op, env, st, args, e)?)),
            },
            OpVal::Std(_) | OpVal::Unbound(_) => {
                Ok(OpTarget::Value(self.apply_op(op, env, st, args, e)?))
            }
        }
    }

    /// For `UNCHANGED` and `ENABLED`'s `UNCHANGED`: a zero-arity operator is
    /// followed when its lookup is a definition or a `LazyValue`
    /// (`processUnchangedImpl0Arity`).
    pub(crate) fn zero_arity_target(self: &Arc<Self>, env: &Env, e: ExprId) -> Result<Target> {
        match &self.ir.node(e).expr {
            Expr::Def(d) => Ok(self
                .def_follow(env, *d)
                .map_or(Target::Value, |(env1, body)| Target::Body(env1, body))),
            Expr::Local(lr) => match self.slot(env, *lr)? {
                Sv::Thunk(t) => Ok(Target::Body(t.env.clone(), t.expr)),
                _ => Ok(Target::Value),
            },
            Expr::Const(c) => match self.consts.get(c.index()).and_then(Option::as_ref) {
                Some(ConstBinding::Def(d)) => Ok(self
                    .def_follow(env, *d)
                    .map_or(Target::Value, |(env1, body)| Target::Body(env1, body))),
                _ => Ok(Target::Value),
            },
            Expr::SubstRef {
                decl,
                primed: false,
            } => match env.dynamic.lookup(*decl) {
                Some(Sv::Thunk(t)) => Ok(Target::Body(t.env.clone(), t.expr)),
                _ => Ok(Target::Value),
            },
            _ => Ok(Target::Value),
        }
    }

    /// A zero-arity definition TLC's lookup finds as an `OpDefNode`: its body
    /// in a fresh frame (`None` when the lookup gives a value instead).
    pub(crate) fn def_follow(&self, env: &Env, d: DefId) -> Option<(Env, ExprId)> {
        let r = self.redirect(d);
        // A start-up value is what the lookup gives (`def_target`).
        if r == d && self.startup[d.index()].get().is_some() {
            return None;
        }
        let d = r;
        let def = self.ir.def(d);
        if self.def_values.contains_key(&d)
            || def.std.is_some()
            || (self.cacheable(d) && self.def_cache[d.index()].get().is_some())
            || !def.params.is_empty()
        {
            return None;
        }
        let parent = match def.scope {
            DefScope::Local { .. } | DefScope::Inline { .. } => {
                Some(env.frame_at_depth(def.depth.saturating_sub(1))?.clone())
            }
            _ => None,
        };
        Some((
            Env::new(d, def.depth, def.frame.len(), parent, env.dynamic.clone()),
            def.body,
        ))
    }

    /// `getVar`: the root variable `e` denotes, if it is one, seeing through
    /// substitutions, `LET`s, labels, zero-arity definitions and lazy
    /// arguments (`SymbolNodeValueLookupProvider.getVar`).
    pub(crate) fn var_of(
        self: &Arc<Self>,
        env: &Env,
        e: ExprId,
        cutoff: bool,
    ) -> Result<Option<usize>> {
        Ok(self
            .var_lookup(env, e, VariableLookup::Root(cutoff), false, 0)?
            .and_then(|decl| self.ir.decl(decl).var)
            .map(dive_ir::VarId::index))
    }

    /// `getPrimedVar`: the root variable `e` is the primed form of.
    pub(crate) fn primed_var(
        self: &Arc<Self>,
        env: &Env,
        e: ExprId,
        cutoff: bool,
    ) -> Result<Option<usize>> {
        Ok(self
            .var_lookup(env, e, VariableLookup::Root(cutoff), true, 0)?
            .and_then(|decl| self.ir.decl(decl).var)
            .map(dive_ir::VarId::index))
    }

    fn var_lookup(
        self: &Arc<Self>,
        env: &Env,
        e: ExprId,
        mode: VariableLookup<'_>,
        primed: bool,
        depth: u32,
    ) -> Result<Option<dive_ir::DeclId>> {
        if depth > 256 {
            return Err(EvalError::resource_limit(format!(
                "following definitions to a variable more than 256 levels deep ({})",
                self.loc(e)
            )));
        }
        let next = |core: &Arc<Self>, env: &Env, e: ExprId| {
            core.var_lookup(env, e, mode, primed, depth + 1)
        };
        let env = &*EnabledScope::inside(mode.scope(), env);
        match &self.ir.node(e).expr {
            Expr::Subst { bindings, body } => {
                let env1 = self.bind_subst(env, &St::default(), bindings, false)?;
                next(self, &env1, *body)
            }
            Expr::Let { defs, body } => {
                let env1 = self.bind_let_uncached(env, defs);
                next(self, &env1, *body)
            }
            Expr::Label { body, .. } => next(self, env, *body),
            Expr::Var { var, primed: p } => {
                if *p != primed {
                    return Ok(None);
                }
                let decl = self.ir.vars()[var.index()];
                self.admit_primed(mode.scope(), env, &self.ir.decl(decl).name, e)?;
                Ok(Some(decl))
            }
            Expr::Prime(a) if primed => self.var_lookup(env, *a, mode, false, depth + 1),
            Expr::SubstRef { decl, primed: p } => {
                if *p && !primed {
                    return Ok(None);
                }
                // `x'` with `x` substituted is `getVar(x)`.
                let as_primed = primed && !*p;
                let d = self.ir.decl(*decl);
                let cut = mode.cutoff() && d.variable;
                match env.dynamic.lookup_cut(*decl, cut) {
                    Some(Sv::Thunk(t)) => {
                        self.var_lookup(&t.env, t.expr, mode, as_primed, depth + 1)
                    }
                    Some(_) => Ok(None),
                    None if d.variable && !as_primed => {
                        self.admit_primed(mode.scope(), env, &d.name, e)?;
                        if d.var.is_some() || matches!(mode, VariableLookup::Enabled(_)) {
                            return Ok(Some(*decl));
                        }
                        match self.root_var_named(&d.name) {
                            Some(v) => Ok(Some(self.ir.vars()[v])),
                            None => Err(EvalError::unsupported(format!(
                                "a variable of an instantiated module, hidden by ENABLED, with no root variable of its name ({})",
                                self.loc(e)
                            ))),
                        }
                    }
                    None => match d.constant {
                        Some(c) => match self.consts.get(c.index()).and_then(Option::as_ref) {
                            Some(ConstBinding::Def(t)) => match self.def_follow(env, *t) {
                                Some((env1, body)) => {
                                    self.var_lookup(&env1, body, mode, as_primed, depth + 1)
                                }
                                None => Ok(None),
                            },
                            _ => Ok(None),
                        },
                        None => Ok(None),
                    },
                }
            }
            Expr::Def(d) => match self.def_follow(env, *d) {
                Some((env1, body)) => next(self, &env1, body),
                None => Ok(None),
            },
            Expr::Local(lr) => match self.slot(env, *lr)? {
                Sv::Thunk(t) => self.var_lookup(&t.env, t.expr, mode, primed, depth + 1),
                _ => Ok(None),
            },
            Expr::Const(c) => match self.consts.get(c.index()).and_then(Option::as_ref) {
                Some(ConstBinding::Def(t)) => match self.def_follow(env, *t) {
                    Some((env1, body)) => next(self, &env1, body),
                    None => Ok(None),
                },
                _ => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// The variable of the root module that the variable `e` stands for,
    /// through every substitution around it.
    pub(crate) fn root_variable(self: &Arc<Self>, env: &Env, e: ExprId) -> Option<dive_ir::DeclId> {
        let (Expr::Var { primed, .. } | Expr::SubstRef { primed, .. }) = &self.ir.node(e).expr
        else {
            return None;
        };
        self.var_lookup(env, e, VariableLookup::Root(false), *primed, 0)
            .ok()?
    }

    /// Binds a `LET`'s zero-arity definitions as uncached lazy values: the
    /// enumerator does not bind them, and each use evaluates the definition
    /// afresh (`getNextStates`, `LetInKind`).
    pub(crate) fn bind_let_uncached(self: &Arc<Self>, env: &Env, defs: &[DefId]) -> Env {
        self.bind_let(env, defs, false)
    }

    /// [`Self::bind_let_uncached`], but a value without side effects is kept
    /// for the uses under states that agree with the one it was computed in
    /// (`Thunk::cached`). Each of a chain of definitions that use the one
    /// before twice is then evaluated once, where TLC's time doubles.
    fn bind_let_kept(self: &Arc<Self>, env: &Env, defs: &[DefId]) -> Env {
        // The effects do not show what the configuration replaces.
        let known = self.open_ok || self.redirects.is_empty();
        self.bind_let_where(env, defs, |def| {
            known
                && !def
                    .effects
                    .intersects(Effects::IMPURE | Effects::LIVE_TLCGET | Effects::READS_LEVEL)
                && (self.open_ok || !def.effects.intersects(Effects::OPEN))
        })
    }

    fn bind_let(self: &Arc<Self>, env: &Env, defs: &[DefId], cachable: bool) -> Env {
        self.bind_let_where(env, defs, |_| cachable)
    }

    fn bind_let_where(
        self: &Arc<Self>,
        env: &Env,
        defs: &[DefId],
        cachable: impl Fn(&dive_ir::Def) -> bool,
    ) -> Env {
        let mut env1 = env.clone();
        for &d in defs {
            let def = self.ir.def(d);
            if let DefScope::LetValue { slot, .. } = def.scope {
                let t = Thunk::new(def.body, env1.clone(), cachable(def));
                env1.bind(slot.index(), Sv::Thunk(t));
            }
        }
        env1
    }

    /// Conses a `Subst`'s bindings onto the dynamic context, as lazy values
    /// over the outer context (cached or not, as the caller's TLC code does).
    /// `Tool.getFcnContext`: the lambda's context with its parameters bound
    /// to `arg`, for applying a lazy function as an action, without its
    /// pending `EXCEPT`s ([`Self::applied_fcn`]). An argument TLC would reject
    /// is refused (its messages are not reproduced).
    pub(crate) fn fcn_context(
        self: &Arc<Self>,
        f: &Arc<crate::lazy::LazyFcn>,
        arg: &Value,
        e: ExprId,
    ) -> Result<Env> {
        let refuse = |what: &str| {
            Err(EvalError::unsupported(format!(
                "applying a lazily evaluated function (TLC's FcnLambdaValue) as an action, {what} ({})",
                self.loc(e)
            )))
        };
        let mut env = f.body_env();
        // One bound can bind several names: `[j, k \in S |-> e]`.
        if f.arity() == 1 {
            let b = &f.bounds[0];
            if !self.member(arg, &b.domain)? {
                return refuse("to an argument outside its domain");
            }
            if b.tuple {
                match arg {
                    Value::Fcn(t) if t.as_tuple().is_some_and(|t| t.len() == b.slots.len()) => {
                        self.bind_one(&mut env, &b.slots, true, arg, e)?;
                    }
                    _ => return refuse("to an argument that does not match its tuple parameter"),
                }
            } else if let Some(&s) = b.slots.first() {
                env.bind(s, Sv::Val(arg.clone()));
            }
            return Ok(env);
        }
        let Some(elems) = (match arg {
            Value::Fcn(t) => t.as_tuple(),
            _ => None,
        }) else {
            return refuse("to an argument that is not a tuple");
        };
        if elems.len() > f.arity() {
            return refuse("to too many arguments");
        }
        let mut k = 0;
        for b in &f.bounds {
            let n = if b.tuple { 1 } else { b.slots.len() };
            for j in 0..n {
                let Some(x) = elems.get(k) else {
                    return refuse("to too few arguments");
                };
                if !self.member(x, &b.domain)? {
                    return refuse("to an argument outside its domain");
                }
                if b.tuple {
                    match x {
                        Value::Fcn(t) if t.as_tuple().is_some_and(|t| t.len() == b.slots.len()) => {
                            self.bind_one(&mut env, &b.slots, true, x, e)?;
                        }
                        _ => {
                            return refuse(
                                "to an argument that does not match its tuple parameter",
                            );
                        }
                    }
                } else {
                    env.bind(b.slots[j], Sv::Val(x.clone()));
                }
                k += 1;
            }
        }
        Ok(env)
    }

    /// What applying `f` to `arg` as an action reads. TLC ignores the pending
    /// `EXCEPT`s here (D-080): an update of the applied entry gives its value,
    /// and any other leaves the original body. The entry must be in the
    /// domain, which an `EXCEPT` does not extend.
    fn applied_fcn(
        self: &Arc<Self>,
        f: &Arc<crate::lazy::LazyFcn>,
        arg: &Value,
        e: ExprId,
    ) -> Result<Applied> {
        let mut env = self.fcn_context(f, arg, e)?;
        // Updates inside the entry, newest first.
        let mut inside = Vec::new();
        let mut updated = None;
        for ex in f.excepts.iter().rev() {
            if self.equals(ex.current(), arg)? {
                if ex.is_last() {
                    updated = Some(ex.value.clone());
                    break;
                }
                inside.push(ex.advanced());
            }
        }
        let mut value = match updated {
            Some(value) => value,
            None if inside.is_empty() => return Ok(Applied::Body(env)),
            None => {
                let _g = self.enter(f.node)?;
                self.eval(&mut env, &f.st, f.body)?
            }
        };
        for ex in inside.iter().rev() {
            value = self.take_except_ev(value, &ex.path[ex.idx..], ex.value.clone())?;
        }
        Ok(Applied::Value(value))
    }

    /// TLC's `toString` of a value in a message.
    pub(crate) fn ev_string(self: &Arc<Self>, v: &Ev) -> String {
        match v {
            Ev::V(v) => dive_value::print::to_tlc_string_lenient(v, self.ctx),
            Ev::F(f) => match self.materialize(f) {
                Ok(v) => dive_value::print::to_tlc_string_lenient(&v, self.ctx),
                Err(_) => "a function".to_owned(),
            },
        }
    }

    /// `TLC_UNCHANGED_VARIABLE_CHANGED` (2143), a warning.
    pub(crate) fn unchanged_warning(&self, var: usize, e: ExprId) {
        let name = self
            .ir
            .vars()
            .get(var)
            .map_or("?", |&d| self.ir.decl(d).name.as_str());
        self.unchanged_named_warning(name, e);
    }

    fn unchanged_named_warning(&self, name: &str, e: ExprId) {
        self.warn(&format!(
            "The variable {name} was changed while it is specified as UNCHANGED at\n{}",
            self.loc(e)
        ));
    }
}

// -----------------------------------------------------------------------------
// Splitting the next-state relation (`Tool.getActions`)
// -----------------------------------------------------------------------------

/// The most nested calls of a definition on the splitter's Rust stack.
const MAX_SELF_INLINES: usize = 256;

/// What applying a lazy function as an action reads.
enum Applied {
    /// The constructor's body, with its parameters bound.
    Body(Env),
    /// The value an `EXCEPT` gives the applied entry.
    Value(Ev),
}

/// Why a subtree could not be split.
enum Split1 {
    /// TLC throws here (`ClassCastException`, a failed evaluation): the
    /// nearest enclosing inlining or `\E` catches it.
    Throw(EvalError),
    /// dive cannot tell what TLC does (a refusal, a resource limit, a bug).
    Fatal(EvalError),
}

impl From<EvalError> for Split1 {
    fn from(e: EvalError) -> Self {
        if e.class() == ErrorClass::Eval {
            Self::Throw(e)
        } else {
            Self::Fatal(e)
        }
    }
}

type Parameters = Vec<(String, Value)>;

struct Expander<'a> {
    evaluator: &'a Evaluator,
    split: &'a Split,
    out: Vec<Action>,
    /// The definitions inlined around the current node, with their
    /// parameters' values.
    stack: Vec<(DefId, Parameters)>,
    first_id: usize,
    remaining: usize,
}

/// Return the terminal disjuncts in source order only if the very
/// last disjunct is this direct recursive call. Binary and bulleted
/// disjunctions can nest. No other child may start another expansion.
fn linear_prefix(
    ev: &Evaluator,
    body: &ActionTree,
    expr: ExprId,
    def: DefId,
) -> Option<Vec<(ExprId, ActionName)>> {
    // Do not let the split depth decide how often an effectful call
    // runs. A local operator can also capture a lazy argument.
    let op = ev.ir().def(def);
    if op.scope != DefScope::TopLevel
        || op.params.is_empty()
        || op.params.iter().any(|param| param.arity != 0)
        || op
            .effects
            .intersects(dive_ir::Effects::IMPURE | dive_ir::Effects::OPEN)
        || ev.impure_redirect()
    {
        return None;
    }
    let mut leaves = Vec::new();
    let mut pending = vec![body];
    while let Some(node) = pending.pop() {
        match node {
            ActionTree::Disj { children, .. } => pending.extend(children.iter().rev()),
            ActionTree::Leaf { expr, name } => leaves.push((*expr, *name)),
            ActionTree::Inline {
                expr: tail,
                def: target,
                ..
            } if *tail == expr && *target == def && pending.is_empty() && !leaves.is_empty() => {
                return Some(leaves);
            }
            _ => return None,
        }
    }
    None
}

impl Expander<'_> {
    fn startup_name(&self, set: &dive_value::Set) -> Option<&str> {
        let core = &self.evaluator.core;
        core.startup
            .iter()
            .zip(core.ir.defs())
            .find_map(|(cell, def)| {
                (!def.name.is_empty() && matches!(cell.get(), Some(Value::Set(s)) if s.ptr_eq(set)))
                    .then_some(def.name.as_str())
            })
    }

    /// Rendering a lazy set can enumerate it before its action ever runs.
    /// Pick the first name for the same set in IR order. An anonymous
    /// filter still has a source location.
    fn label_value(&self, value: &Value) -> String {
        let core = &self.evaluator.core;
        if let Value::Set(set) = value
            && set.exceeds_startup_enumeration(core.ctx)
        {
            if let Some(name) = self.startup_name(set) {
                return name.to_owned();
            }
            if let Some(provider) = set.as_deferred() {
                let any: &dyn std::any::Any = provider.as_ref();
                if let Some(filter) = any.downcast_ref::<crate::lazy::Filter>() {
                    return format!("set at {}", core.loc(filter.node));
                }
            }
            return "deferred set".into();
        }
        dive_value::print::to_tlc_string_lenient(value, core.ctx)
    }

    fn push(
        &mut self,
        expr: ExprId,
        env: &Env,
        name: ActionName,
    ) -> std::result::Result<(), Split1> {
        self.remaining = self.remaining.checked_sub(1).ok_or_else(|| {
            Split1::Fatal(EvalError::resource_limit(
                "next-state action expansion limit",
            ))
        })?;
        self.evaluator.core.loop_work().map_err(Split1::Fatal)?;
        let params = match name {
            ActionName::Def(d) => self
                .stack
                .iter()
                .rev()
                .find(|(s, _)| *s == d)
                .map(|(_, p)| p.clone())
                .unwrap_or_default(),
            _ => Vec::new(),
        };
        let core = &self.evaluator.core;
        let values: Vec<String> = params.iter().map(|(_, v)| self.label_value(v)).collect();
        let id = self.first_id + self.out.len();
        self.out.push(Action {
            owner: core.ir.clone(),
            names: core.names.clone(),
            context: Arc::downgrade(core),
            expr,
            env: env.clone(),
            name,
            label: label(&core.ir, name, &values, expr),
            params,
            lazy_call: None,
            id,
        });
        Ok(())
    }

    fn expand(&mut self, t: &ActionTree, env: &Env) -> std::result::Result<(), Split1> {
        let core = &self.evaluator.core;
        let st = St {
            s0: StateRef::Empty,
            s1: StateRef::Empty,
            control: control::CLEAR,
            enabled: None,
        };
        match t {
            ActionTree::Leaf { expr, name } => self.push(*expr, env, *name),
            ActionTree::Throws { expr } => Err(Split1::Throw(EvalError::general(format!(
                "TLC cannot split the next-state relation at {}",
                core.loc(*expr)
            )))),
            ActionTree::Disj { children, .. } => {
                for c in children {
                    self.expand(c, env)?;
                }
                Ok(())
            }
            ActionTree::Scope { expr, body } => {
                let env1 = match &core.ir.node(*expr).expr {
                    Expr::Let { defs, .. } => core.bind_let_uncached(env, defs),
                    _ => env.clone(),
                };
                self.expand(body, &env1)
            }
            ActionTree::Exists {
                expr,
                name: n,
                body,
            } => {
                let cnt = self.out.len();
                let Expr::Quant { bounds, .. } = &core.ir.node(*expr).expr else {
                    return Err(Split1::Fatal(EvalError::bug(
                        "Exists node is not a quantifier",
                    )));
                };
                let mut calls = 0usize;
                let mut failed: Option<Split1> = None;
                let r = core.for_each_quantified_context(
                    &mut env.clone(),
                    &st,
                    bounds,
                    *expr,
                    &mut |_, env1| {
                        calls += 1;
                        match self.expand(body, env1) {
                            Ok(()) => Ok(true),
                            Err(x) => {
                                failed = Some(x);
                                Ok(false)
                            }
                        }
                    },
                );
                let outcome = match (r, failed) {
                    // Which elements the domain has is open: the step that
                    // draws from it reports that.
                    (Err(e), _) if crate::eq3::is_open(&e) || e.is_failing() => Split1::Throw(e),
                    (Err(e), _) => Split1::from(e),
                    (Ok(()), Some(x)) => x,
                    (Ok(()), None) => {
                        if calls == 0 {
                            // `Enum.isDone()`: an empty enumeration is one action.
                            self.push(*expr, env, *n)?;
                        }
                        return Ok(());
                    }
                };
                match outcome {
                    Split1::Throw(_) => {
                        self.out.truncate(cnt);
                        self.push(*expr, env, *n)
                    }
                    fatal @ Split1::Fatal(_) => Err(fatal),
                }
            }
            ActionTree::Inline {
                expr,
                def,
                constant_args,
            } => self.inline(*expr, *def, *constant_args, env),
            ActionTree::Configured { expr, name: n } => {
                let node = &core.ir.node(*expr).expr;
                let (c, args): (Option<dive_ir::ConstId>, &[Arg]) = match node {
                    Expr::Const(c) => (Some(*c), &[]),
                    Expr::Apply {
                        callee: OpRef::Const(c),
                        args,
                    } => (Some(*c), args),
                    _ => (None, &[]),
                };
                let Some(c) = c else {
                    return Err(Split1::Fatal(EvalError::unsupported(format!(
                        "an instance substitution used as an action of the next-state relation ({})",
                        core.loc(*expr)
                    ))));
                };
                match core.consts.get(c.index()).and_then(Option::as_ref) {
                    Some(ConstBinding::Def(d)) => {
                        let constant = args.iter().all(|a| match a {
                            Arg::Expr { expr, .. } => {
                                core.ir.node(*expr).level == dive_ir::Level::Constant
                            }
                            Arg::Op { level, .. } => *level == dive_ir::Level::Constant,
                        });
                        let _ = n;
                        self.inline(*expr, *d, constant, env)
                    }
                    _ => Err(Split1::Throw(EvalError::general(format!(
                        "TLC cannot split the next-state relation at {}",
                        core.loc(*expr)
                    )))),
                }
            }
        }
    }

    /// Bind constant arguments in the caller's environment as for getActionsAppl.
    fn inline_env(
        &self,
        def: DefId,
        args: &[Arg],
        env: &Env,
    ) -> std::result::Result<(Env, Parameters), Split1> {
        let core = &self.evaluator.core;
        let st = St {
            s0: StateRef::Empty,
            s1: StateRef::Empty,
            control: control::CLEAR,
            enabled: None,
        };
        let d = core.ir.def(def);
        // `eval(args[i], con, TLCState.Empty)`: values, not lazy values.
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(match a {
                Arg::Expr { expr, .. } => Sv::from(core.eval(&mut env.clone(), &st, *expr)?),
                Arg::Op { op, .. } => Sv::op(core.op_argument(env, op)?),
            });
        }
        let parent = match d.scope {
            DefScope::Local { .. } | DefScope::Inline { .. } => Some(
                env.frame_at_depth(d.depth.saturating_sub(1))
                    .cloned()
                    .ok_or_else(|| Split1::Fatal(EvalError::bug("no enclosing frame")))?,
            ),
            DefScope::LetValue { .. } | DefScope::TopLevel => None,
        };
        let mut env1 = match d.scope {
            // A zero-arity `LET` value is evaluated in its parent's frame.
            DefScope::LetValue { .. } => env.clone(),
            _ => Env::new(def, d.depth, d.frame.len(), parent, env.dynamic.clone()),
        };
        let mut params = Vec::new();
        for (i, sv) in vals.into_iter().enumerate() {
            if let (Sv::Val(v), Some(p)) = (&sv, d.params.get(i)) {
                params.push((p.name.clone(), v.clone()));
            }
            env1.bind(i, sv);
        }
        Ok((env1, params))
    }

    /// One direct self call after one or more terminal leaves. The
    /// caller's frame suffices at every step. Stay within the evaluator's
    /// depth budget and leave the full remaining call as the last action.
    fn linear_calls(
        &mut self,
        expr: ExprId,
        def: DefId,
        args: &[Arg],
        env: &Env,
        prefix: &[(ExprId, ActionName)],
        depth: usize,
    ) -> std::result::Result<(), Split1> {
        let limit = self.evaluator.core.opts.max_depth as usize;
        let mut caller = env.clone();
        let base = self.stack.len();
        let result = (|| {
            for _ in depth..limit {
                if self.remaining <= prefix.len() {
                    break;
                }
                let (next, params) = match self.inline_env(def, args, &caller) {
                    Ok(bound) => bound,
                    Err(Split1::Throw(_)) => break,
                    Err(fatal) => return Err(fatal),
                };
                self.stack.truncate(base);
                self.stack.push((def, params));
                for &(leaf, name) in prefix {
                    self.push(leaf, &next, name)?;
                }
                caller = next;
            }
            self.push(expr, &caller, ActionName::Def(def))
        })();
        self.stack.truncate(base);
        result
    }

    /// `getActionsAppl` for a user definition: inlined with its constant
    /// arguments evaluated, or one action named after it.
    fn inline(
        &mut self,
        expr: ExprId,
        def: DefId,
        constant_args: bool,
        env: &Env,
    ) -> std::result::Result<(), Split1> {
        let core = &self.evaluator.core;
        let name = ActionName::Def(def);
        if !constant_args {
            return self.push(expr, env, name);
        }
        let Some(body) = self.split.defs.get(&def) else {
            return Err(Split1::Fatal(EvalError::bug(
                "inlined definition without a tree",
            )));
        };
        let args = match &core.ir.node(expr).expr {
            Expr::Apply { args, .. } => args.as_ref(),
            _ => &[],
        };
        let depth = self.stack.iter().filter(|(outer, _)| *outer == def).count();
        if depth > 0
            && env.dynamic.subst.is_none()
            && let Some(prefix) = linear_prefix(self.evaluator, body, expr, def)
        {
            return self.linear_calls(expr, def, args, env, &prefix, depth);
        }
        if depth >= MAX_SELF_INLINES {
            return Err(Split1::Fatal(EvalError::resource_limit(
                "next-state action expansion limit",
            )));
        }
        let attempt = (|| -> std::result::Result<(), Split1> {
            let d = core.ir.def(def);
            let (env1, params) = self.inline_env(def, args, env)?;
            // Keep the call only when compiling it reproduces precisely the
            // one split leaf. The binder includes redirect effects in the
            // IR, so even an indirect print or draw bars reevaluation.
            let lazy_call = matches!(body, ActionTree::Leaf { .. })
                && d.scope == DefScope::TopLevel
                && !d.recursive
                && env.dynamic.subst.is_none()
                && matches!(core.ir.expr(expr), Expr::Apply { callee: OpRef::Def(id), .. } if *id == def)
                && params.iter().any(|(_, v)| {
                    matches!(v, Value::Set(s) if s.exceeds_startup_enumeration(core.ctx)
                        && self.startup_name(s).is_none())
                })
                && args.iter().all(|arg| {
                    let Arg::Expr { expr, .. } = arg else {
                        return false;
                    };
                    let node = core.ir.node(*expr);
                    node.level == dive_ir::Level::Constant
                        && !node.effects.intersects(dive_ir::Effects::IMPURE)
                });
            let first = self.out.len();
            self.stack.push((def, params));
            let r = self.expand(body, &env1);
            self.stack.pop();
            if lazy_call && let Some(action) = self.out.get_mut(first) {
                action.lazy_call = Some(Box::new((expr, env.clone())));
            }
            r
        })();
        match attempt {
            Ok(()) => Ok(()),
            Err(Split1::Throw(_)) => {
                // `catch (Throwable e) { /*SKIP*/ }`: the actions the body
                // added stay, and the application is one more action.
                self.push(expr, env, name)
            }
            Err(fatal) => Err(fatal),
        }
    }
}

// -----------------------------------------------------------------------------
// ENABLED (`Tool.enabled`, `Tool.java:2953-3570`)
// -----------------------------------------------------------------------------

impl Evaluator {
    /// Decides whether a scoped action has a successor, using TLC's existing
    /// ENABLED search. A subscript requests a non-stuttering successor,
    /// equivalent to `ENABLED <<action>>_sub`. The checker, the liveness
    /// checker and the trace validator all decide `ENABLED` here.
    ///
    /// ```
    /// use std::sync::Arc;
    /// use dive_eval::{Evaluator, Model, Options};
    /// use dive_value::Value;
    /// let src = "---- MODULE M ----\nVARIABLE x\nNext == x' = ~x\n====\n";
    /// let analysis = dive_sema::analyze_source("M.tla", src, &dive_sema::Options::default());
    /// let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
    /// let d = ir.root_def("Next").expect("Next");
    /// let ev = Evaluator::new(Model::new(ir.clone()), Options::tlc()).expect("valid context");
    /// assert!(ev.enabled_scoped(&ev.scope(d).expect("valid scope"), ir.def(d).body, None,
    ///     Arc::from([Some(Value::Bool(false))])).expect("enabled"));
    /// ```
    ///
    /// # Errors
    /// Malformed current state or the existing TLC ENABLED evaluation errors.
    pub fn enabled_scoped(
        &self,
        scope: &Scope,
        action: ExprId,
        sub: Option<ExprId>,
        state: StateVals,
    ) -> Result<bool> {
        self.search_step(scope, action, sub, state, false)
    }

    /// Whether a next-state relation has a step from `state`: a successor
    /// that gives the variables of the root module their values. It is
    /// [`Self::enabled_scoped`] except in an instance that renames variables.
    /// There `ENABLED` takes the instance's primed variables as its own
    /// (D-081), while in a step each one is what the instance puts for it:
    /// with `p <- a, q <- a`, `p' = 1 /\ q' = 2` has no step.
    ///
    /// # Errors
    /// As [`Self::enabled_scoped`].
    pub fn has_step(&self, scope: &Scope, next: ExprId, state: StateVals) -> Result<bool> {
        self.search_step(scope, next, None, state, true)
    }

    /// The search behind [`Self::enabled_scoped`] and, with `root`,
    /// [`Self::has_step`], which keeps the substitutions around the action in
    /// force for primed variables.
    fn search_step(
        &self,
        scope: &Scope,
        action: ExprId,
        sub: Option<ExprId>,
        state: StateVals,
        root: bool,
    ) -> Result<bool> {
        self.validate_scope(scope)?;
        self.admit_scoped_expr(scope, action)?;
        if let Some(sub) = sub {
            self.admit_scoped_expr(scope, sub)?;
        }
        if state.len() != self.core.ir.vars().len() || state.iter().any(Option::is_none) {
            return Err(EvalError::general(
                "ENABLED requires a complete current state",
            ));
        }
        let mut env = scope.env.clone();
        let enabled = if root {
            None
        } else {
            self.core.open_enabled(&mut env.dynamic)?
        };
        let acts = sub.and_then(|sub| cons(&None, Kind::Changed, sub, &env));
        let mut en = Enab {
            core: self.core.clone(),
            s0: StateRef::Vals(state),
            control: control::ENABLED,
            fairness: sub.is_some(),
            kleene: false,
            scope: enabled,
        };
        let empty = || crate::NamedState::empty(&self.core);
        let mut step = None;
        let found = match en.enabled(action, &acts, &env, empty()) {
            Ok(found) => {
                step = found;
                Ok(step.is_some())
            }
            // The search stopped at a comparison TLA+ leaves open. Search
            // again with each test decided as a whole, then under each
            // reading, as an ENABLED inside an expression is (ADR 0172).
            Err(error) if crate::eq3::is_open(&error) => {
                en.kleene = true;
                let search = || {
                    en.enabled(action, &acts, &env, empty())
                        .map(|found| Value::Bool(found.is_some()))
                };
                let found = match search() {
                    Err(error) if crate::eq3::is_open(&error) => {
                        self.core.settle_jointly(error, search)
                    }
                    found => found,
                };
                found.map(|found| found == Value::Bool(true))
            }
            Err(error) => Err(error),
        };
        let scope = en.scope.as_ref();
        if root {
            self.core
                .settle_levels(scope, found, step.as_deref(), action)
        } else {
            self.core
                .settle_enabled(scope, found, step.as_deref(), action)
        }
    }
}

impl Core {
    /// `OPCODE_enabled`: whether the action has a successor from the current
    /// state, searched as TLC's `enabled` searches, in a branched context.
    pub(crate) fn eval_enabled_native(
        self: &Arc<Self>,
        env: &mut Env,
        st: &St,
        a: ExprId,
        _e: ExprId,
    ) -> Result<Ev> {
        let mut env1 = env.clone();
        let scope = self.open_enabled(&mut env1.dynamic)?;
        let s1 = crate::NamedState::empty(self);
        let en = Enab {
            core: self.clone(),
            s0: st.s0.clone(),
            control: st.query_control(),
            fairness: false,
            kleene: false,
            scope,
        };
        let (found, step) = match en.enabled(a, &None, &env1, s1) {
            Ok(step) => (Ok(step.is_some()), step),
            Err(error) => (Err(error), None),
        };
        let found = self.settle_enabled(en.scope.as_ref(), found, step.as_deref(), a)?;
        Ok(Ev::V(Value::Bool(found)))
    }
}

#[derive(Clone, Copy)]
enum VariableLookup<'a> {
    Root(bool),
    Enabled(Option<&'a Arc<EnabledScope>>),
}

impl<'a> VariableLookup<'a> {
    /// The `ENABLED` that captured environments are brought inside.
    fn scope(self) -> Option<&'a Arc<EnabledScope>> {
        match self {
            Self::Root(_) => None,
            Self::Enabled(scope) => scope,
        }
    }

    fn cutoff(self) -> bool {
        match self {
            Self::Root(cutoff) => cutoff,
            Self::Enabled(_) => true,
        }
    }
}

type EnabledState = Arc<crate::NamedState>;

struct Enab {
    core: Arc<Core>,
    s0: StateRef,
    /// The control flags the action is evaluated under.
    control: u8,
    /// Whether the search is a fairness or temporal `ENABLED <<A>>_v` asked
    /// for through [`Evaluator::enabled_scoped`] with a subscript, where
    /// TLC's error is the WF/SF-specific one dive does not reproduce. A
    /// literal `ENABLED` evaluated as an expression is not.
    fairness: bool,
    /// Whether a part of the action that assigns nothing is evaluated as one
    /// strong-Kleene test, so that a false conjunct decides it whatever an
    /// earlier open one is. Set once a search has met an open comparison.
    kleene: bool,
    /// The `ENABLED` itself, for bringing the arguments it reaches inside it.
    scope: Option<Arc<EnabledScope>>,
}

impl Enab {
    fn st(&self, s1: &EnabledState) -> St {
        St {
            s0: self.s0.clone(),
            s1: StateRef::Named(s1.clone()),
            control: self.control,
            enabled: self.scope.clone(),
        }
    }

    /// A captured environment, inside this `ENABLED`.
    fn captured<'e>(&self, env: &'e Env) -> Cow<'e, Env> {
        EnabledScope::inside(self.scope.as_ref(), env)
    }

    fn eval(&self, env: &Env, s1: &EnabledState, e: ExprId) -> Result<Ev> {
        self.core.eval(&mut env.clone(), &self.st(s1), e)
    }

    fn with(&self, s1: &EnabledState, var: dive_ir::DeclId, v: Value) -> EnabledState {
        s1.with(&self.core.ir.decl(var).name, v)
    }

    fn loc(&self, e: ExprId) -> String {
        self.core.loc(e)
    }

    /// The value of a function applied as an action, read as one Boolean.
    fn applied_bool(
        &self,
        v: &Ev,
        acts: &Acts,
        s1: EnabledState,
        e: ExprId,
    ) -> Result<Option<EnabledState>> {
        match v {
            Ev::V(Value::Bool(true)) => self.cont(acts, s1),
            Ev::V(Value::Bool(false)) => Ok(None),
            _ => Err(EvalError::not_boolean_in("ENABLED", None, &self.loc(e))),
        }
    }

    /// Whose `error` is, met when the next state was `s1` so far and, with
    /// `tried`, a value for that variable was sought.
    ///
    /// It is the specification's if the variables with a value stand for
    /// different root variables. TLC then tries the same values for them.
    /// For any other primed variable it takes what the instance puts for it,
    /// which is one of the values dive tries. So where no earlier alternative
    /// gave dive a next state, none gave TLC one, and TLC comes to the same
    /// error.
    fn owned(&self, error: EvalError, s1: &EnabledState, tried: Option<&str>) -> EvalError {
        let proven = self.scope.as_ref().is_none_or(|scope| {
            scope.stands_for_root(|name| tried == Some(name) || s1.get(name).is_some())
        });
        error.met_in_search(proven)
    }

    /// `enabled(acts, s0, s1)`.
    fn cont(&self, acts: &Acts, s1: EnabledState) -> Result<Option<EnabledState>> {
        // Without a renaming instance every error is proven, and the search
        // changes its only copy of `s1` in place.
        if self.scope.is_none() {
            return self.cont_inner(acts, s1);
        }
        self.cont_inner(acts, s1.clone())
            .map_err(|error| self.owned(error, &s1, None))
    }

    fn cont_inner(&self, acts: &Acts, s1: EnabledState) -> Result<Option<EnabledState>> {
        let Some(item) = acts else {
            return Ok(Some(s1));
        };
        match item.kind {
            Kind::Pred => self.enabled(item.expr, &item.next, &item.env, s1),
            Kind::Unchanged => self.unchanged(item.expr, &item.next, &item.env, s1),
            Kind::Changed => {
                let st0 = St {
                    s0: self.s0.clone(),
                    s1: StateRef::Empty,
                    control: self.control,
                    enabled: self.scope.clone(),
                };
                let st1 = St {
                    s0: StateRef::Named(s1.clone()),
                    s1: StateRef::Null,
                    control: control::PRIMED,
                    enabled: self.scope.clone(),
                };
                let v1 = self.core.eval_v(&mut item.env.clone(), &st0, item.expr)?;
                if item.next.is_none()
                    && self.core.opts.free_primes == crate::FreePrimes::Decide
                    && self.free_component(&item.env, &s1, item.expr, 0)?
                {
                    // A primed value different from the current one exists for
                    // a free component, so the subscript can change.
                    return Ok(Some(s1));
                }
                let v2 = match self.core.eval_v(&mut item.env.clone(), &st1, item.expr) {
                    Err(e)
                        if e.undefined_identifier()
                            .is_some_and(|name| self.free(&s1, name)) =>
                    {
                        let name = e.undefined_identifier().unwrap_or_default();
                        return Err(self.free_refusal(item.expr, name));
                    }
                    other => other?,
                };
                if self.core.same_state(&v1, &v2)? {
                    return Ok(None);
                }
                self.cont(&item.next, s1)
            }
        }
    }

    /// Whether `name` is a state variable the partial successor leaves
    /// without a value. It may be a variable of an instantiated module, which
    /// the search assigns under its own name.
    fn free(&self, s1: &EnabledState, name: &str) -> bool {
        s1.get(name).is_none()
            && self
                .core
                .ir
                .decls()
                .iter()
                .any(|d| d.variable && *d.name == *name)
    }

    /// Whether `e` is a variable `s1` leaves free, or a tuple with such a
    /// component, by the walk of `dive_ir::subscript` (#1895), which Core's
    /// compiler shares. Any other shape is not decided here.
    ///
    /// The walk looks for the names the subscript's primed value reads. A
    /// substitution made outside the `ENABLED` does not apply to them: with
    /// `v <- x`, the action's `v' = 0` assigns `v`, and `x` stays unassigned
    /// without being free.
    fn free_component(&self, env: &Env, s1: &EnabledState, e: ExprId, depth: u32) -> Result<bool> {
        use dive_ir::subscript::{MAX_DEPTH, Step, step};
        if depth > MAX_DEPTH {
            return Ok(false);
        }
        let ir = &self.core.ir;
        match step(ir, e) {
            Step::Var(var) => {
                let name = &ir.decl(ir.vars()[var.index()]).name;
                self.core.admit_primed(self.scope.as_ref(), env, name, e)?;
                Ok(s1.get(name).is_none())
            }
            Step::Tuple(items) => {
                for item in items {
                    if self.free_component(env, s1, *item, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Step::Body(body) => self.free_component(env, s1, body, depth + 1),
            Step::Let(defs, body) => {
                let env1 = self.core.bind_let(env, defs, true);
                self.free_component(&env1, s1, body, depth + 1)
            }
            Step::Subst(bindings, body) => {
                let env1 = self.core.bind_subst(env, &self.st(s1), bindings, false)?;
                self.free_component(&env1, s1, body, depth + 1)
            }
            // A definition, an operator applied to arguments (bound to its
            // parameters), a LET value, an argument or a substitution:
            // followed as the ENABLED search follows them.
            // A substituted variable is looked up as its primed value is.
            Step::Reference => {
                if let Expr::SubstRef { decl, .. } = &ir.node(e).expr
                    && ir.decl(*decl).variable
                {
                    return match env.dynamic.lookup_cut(*decl, true) {
                        Some(Sv::Thunk(t)) => {
                            self.free_component(&self.captured(&t.env), s1, t.expr, depth + 1)
                        }
                        Some(_) => Ok(false),
                        None => {
                            let name = &ir.decl(*decl).name;
                            self.core.admit_primed(self.scope.as_ref(), env, name, e)?;
                            Ok(s1.get(name).is_none())
                        }
                    };
                }
                match self.core.op_target(env, &self.st(s1), e)? {
                    OpTarget::Body(env1, body) => self.free_component(&env1, s1, body, depth + 1),
                    OpTarget::Thunk(t) => {
                        self.free_component(&self.captured(&t.env), s1, t.expr, depth + 1)
                    }
                    OpTarget::Value(_) => Ok(false),
                }
            }
            Step::Opaque => Ok(false),
        }
    }

    /// The answer to a subscript that reads `name`, a variable the action
    /// leaves free, where [`Self::free_component`] does not decide it. The
    /// default profile refuses by name. Under `--compat=tlc` a literal
    /// `ENABLED` raises TLC's own error, which names WF/SF whatever the
    /// placement; a fairness or temporal one is refused by name, because TLC
    /// raises it during its liveness pass, at a state its evaluation order
    /// picks, which dive's liveness checker does not reproduce.
    fn free_refusal(&self, sub: ExprId, name: &str) -> EvalError {
        match self.core.opts.free_primes {
            crate::FreePrimes::Decide => EvalError::free_primes(&self.loc(sub)),
            crate::FreePrimes::Refuse if self.fairness => {
                EvalError::free_primes_compat(&self.loc(sub))
            }
            crate::FreePrimes::Refuse => EvalError::general(format!(
                "The action formula A appearing in a WF_v(A) or SF_v(A) operator does not \
                 specify the primed value of the variable {name} occurring in the state \
                 formula v."
            )),
        }
    }

    fn after_bool(
        &self,
        v: &Ev,
        acts: &Acts,
        s1: EnabledState,
        e: ExprId,
    ) -> Result<Option<EnabledState>> {
        match v {
            Ev::V(Value::Bool(true)) => self.cont(acts, s1),
            Ev::V(Value::Bool(false)) => Ok(None),
            other => Err(EvalError::not_boolean_in(
                "ENABLED",
                Some(&self.core.ev_string(other)),
                &self.loc(e),
            )),
        }
    }

    fn wrong(&self, what: &str, e: ExprId) -> EvalError {
        EvalError::coded(
            Ec::EnabledWrongFormula,
            format!(
                "In computing ENABLED, TLC encountered a temporal formula ({what}).\n{}",
                self.loc(e)
            ),
        )
    }

    /// `enabled(pred, acts, c, s0, s1)`.
    fn enabled(
        &self,
        e: ExprId,
        acts: &Acts,
        env: &Env,
        s1: EnabledState,
    ) -> Result<Option<EnabledState>> {
        if self.scope.is_none() {
            return self
                .enabled_inner(e, acts, env, s1)
                .map_err(|error| error.at(e));
        }
        self.enabled_inner(e, acts, env, s1.clone())
            .map_err(|error| self.owned(error.at(e), &s1, None))
    }

    fn enabled_inner(
        &self,
        e: ExprId,
        acts: &Acts,
        env: &Env,
        s1: EnabledState,
    ) -> Result<Option<EnabledState>> {
        let core = &self.core;
        let _g = core.enter(e)?;
        if self.kleene
            && matches!(
                core.ir.node(e).level,
                dive_ir::Level::Constant | dive_ir::Level::State
            )
        {
            // The level of an operator parameter does not show that its
            // argument is an action, which fails here where it assigns: the
            // search's own rules decide it, or report the error.
            match self.eval(env, &s1, e) {
                Err(error) if error.is_eval() && !crate::eq3::is_open(&error) => {}
                v => return self.after_bool(&v?, acts, s1, e),
            }
        }
        match &core.ir.node(e).expr {
            Expr::Let { defs, body } => {
                let env1 = core.bind_let(env, defs, true);
                self.enabled(*body, acts, &env1, s1)
            }
            Expr::Subst { bindings, body } => {
                let env1 = core.bind_subst(env, &self.st(&s1), bindings, false)?;
                self.enabled(*body, acts, &env1, s1)
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.enabled(*body, acts, env, s1),
            Expr::Def(_)
            | Expr::Apply { .. }
            | Expr::Local(_)
            | Expr::Const(_)
            | Expr::SubstRef { primed: false, .. } => {
                match core.op_target(env, &self.st(&s1), e)? {
                    OpTarget::Body(env1, body) => self.enabled(body, acts, &env1, s1),
                    OpTarget::Thunk(t) => self.enabled(t.expr, acts, &self.captured(&t.env), s1),
                    OpTarget::Value(v) => self.after_bool(&v, acts, s1, e),
                }
            }
            Expr::StepAngle { action, sub } => {
                let acts1 = cons(acts, Kind::Changed, *sub, env);
                self.enabled(*action, &acts1, env, s1)
            }
            Expr::Quant {
                kind: QuantKind::Exists,
                bounds,
                body,
            } if bounds.iter().all(|b| b.domain.is_some()) => {
                let st = self.st(&s1);
                let mut found = None;
                let mut err = None;
                core.for_each_quantified_context(
                    &mut env.clone(),
                    &st,
                    bounds,
                    e,
                    &mut |_, env1| match self.enabled(*body, acts, env1, s1.clone()) {
                        Ok(Some(s)) => {
                            found = Some(s);
                            Ok(false)
                        }
                        Ok(None) => Ok(true),
                        Err(x) => {
                            err = Some(x);
                            Ok(false)
                        }
                    },
                )?;
                match err {
                    Some(x) => Err(x),
                    None => Ok(found),
                }
            }
            Expr::Quant {
                kind: QuantKind::Forall,
                bounds,
                body,
            } if bounds.iter().all(|b| b.domain.is_some()) => {
                let st = self.st(&s1);
                let mut envs: Vec<Env> = Vec::new();
                core.for_each_quantified_context(
                    &mut env.clone(),
                    &st,
                    bounds,
                    e,
                    &mut |_, env1| {
                        envs.push(env1.clone());
                        Ok(true)
                    },
                )?;
                let Some((first, rest)) = envs.split_first() else {
                    return self.cont(acts, s1);
                };
                let mut acts1 = acts.clone();
                for c2 in rest {
                    acts1 = cons(&acts1, Kind::Pred, *body, c2);
                }
                self.enabled(*body, &acts1, first, s1)
            }
            // A bounded `CHOOSE` is a value: it is evaluated as any other.
            Expr::Quant { kind, bounds, .. }
                if *kind != QuantKind::Choose || bounds.iter().any(|b| b.domain.is_none()) =>
            {
                Err(EvalError::general(match kind {
                    QuantKind::Choose => format!(
                        "In computing ENABLED, TLC encountered unbounded CHOOSE. Make sure that the expression is of form CHOOSE x \\in S: P(x).\n{}",
                        self.loc(e)
                    ),
                    QuantKind::Exists => format!(
                        "In computing ENABLED, TLC encountered unbounded quantifier. Make sure that the expression is of form \\E x \\in S: P(x).\n{}",
                        self.loc(e)
                    ),
                    QuantKind::Forall => format!(
                        "In computing ENABLED, TLC encountered unbounded quantifier. Make sure that the expression is of form \\A x \\in S: P(x).\n{}",
                        self.loc(e)
                    ),
                }))
            }
            Expr::Case { arms, other } => {
                for arm in arms {
                    match self
                        .eval(env, &s1, arm.guard)
                        .map_err(EvalError::beside_others)?
                    {
                        Ev::V(Value::Bool(true)) => return self.enabled(arm.value, acts, env, s1),
                        Ev::V(Value::Bool(false)) => {}
                        other => {
                            return Err(EvalError::general(format!(
                                "In computing ENABLED, a non-boolean expression({}) was used as a guard condition of a CASE.\n{}",
                                core.kind_of(&other),
                                self.loc(arm.value)
                            )));
                        }
                    }
                }
                match other {
                    Some(o) => self.enabled(*o, acts, env, s1),
                    None => Err(EvalError::general(format!(
                        "In computing ENABLED, TLC encountered a CASE with no conditions true.\n{}",
                        self.loc(e)
                    ))),
                }
            }
            Expr::Junction { kind, items, .. } => match kind {
                JunctionKind::And => {
                    let mut acts1 = acts.clone();
                    for &i in items.iter().skip(1).rev() {
                        acts1 = cons(&acts1, Kind::Pred, i, env);
                    }
                    match items.first() {
                        Some(&f) => self.enabled(f, &acts1, env, s1),
                        None => self.cont(acts, s1),
                    }
                }
                JunctionKind::Or => {
                    for &i in items {
                        if let Some(s) = self.enabled(i, acts, env, s1.clone())? {
                            return Ok(Some(s));
                        }
                    }
                    Ok(None)
                }
            },
            Expr::FcnApply { fcn, arg } => {
                let st = St {
                    control: self.control | control::KEEP_LAZY,
                    ..self.st(&s1)
                };
                let f = core.eval(&mut env.clone(), &st, *fcn);
                let f = match core.selected_body(env, &self.st(&s1), *fcn, *arg, f) {
                    Ok(Ok((inner, body))) => {
                        return self.enabled(body, acts, &self.captured(&inner), s1);
                    }
                    Ok(Err(value)) => value,
                    Err(error) => return self.held(error, e, acts, env, s1),
                };
                let fv = match f {
                    Ev::F(lf) => {
                        if let Some(v) = lf.materialized.get(core.host.cache_domain()) {
                            v
                        } else {
                            let a = core.force_fcn(self.eval(env, &s1, *arg)?)?;
                            match core.applied_fcn(&lf, &a, e)? {
                                Applied::Body(env1) => {
                                    return self.enabled(lf.body, acts, &self.captured(&env1), s1);
                                }
                                Applied::Value(v) => return self.applied_bool(&v, acts, s1, e),
                            }
                        }
                    }
                    Ev::V(v) => v,
                };
                let Value::Fcn(fv) = fv else {
                    return Err(EvalError::general(format!(
                        "In computing ENABLED, a non-function ({}) was applied as a function.\n{}",
                        crate::core::kind_string(&fv),
                        self.loc(e)
                    )));
                };
                let a = core.force_fcn(self.eval(env, &s1, *arg)?)?;
                let v = core.apply_fcn(&fv, &a)?;
                self.applied_bool(&Ev::V(v), acts, s1, e)
            }
            Expr::If { cond, then, other } => match self
                .eval(env, &s1, *cond)
                .map_err(EvalError::beside_others)?
            {
                Ev::V(Value::Bool(b)) => {
                    self.enabled(if b { *then } else { *other }, acts, env, s1)
                }
                other => Err(EvalError::general(format!(
                    "In computing ENABLED, a non-boolean expression({}) was used as the guard condition of an IF.\n{}",
                    core.kind_of(&other),
                    self.loc(e)
                ))),
            },
            Expr::StepBox { action, sub } => {
                if let Some(s) = self.enabled(*action, acts, env, s1.clone())? {
                    return Ok(Some(s));
                }
                self.unchanged(*sub, acts, env, s1)
            }
            Expr::TemporalQuant { .. } => Err(EvalError::general(format!(
                "In computing ENABLED, TLC encountered temporal quantifier.\n{}",
                self.loc(e)
            ))),
            Expr::Sf { .. } => Err(self.wrong("SF", e)),
            Expr::Wf { .. } => Err(self.wrong("WF", e)),
            Expr::Always(_) => Err(self.wrong("[]", e)),
            Expr::Eventually(_) => Err(self.wrong("<>", e)),
            Expr::LeadsTo(..) => Err(EvalError::general(format!(
                "In computing ENABLED, TLC encountered a temporal formula (a ~> b).\n{}",
                self.loc(e)
            ))),
            Expr::WhilePlus(..) => Err(EvalError::general(format!(
                "In computing ENABLED, TLC encountered a temporal formula (a -+-> formula).\n{}",
                self.loc(e)
            ))),
            Expr::Unchanged(a) => self.unchanged(*a, acts, env, s1),
            Expr::Implies(a, b) => match self.eval(env, &s1, *a)? {
                Ev::V(Value::Bool(true)) => self.enabled(*b, acts, env, s1),
                Ev::V(Value::Bool(false)) => self.cont(acts, s1),
                other => Err(EvalError::general(format!(
                    "While computing ENABLED of an expression of the form P => Q, P was {}.\n{}",
                    core.kind_of(&other),
                    self.loc(e)
                ))),
            },
            Expr::Cdot(a, b) => self.cdot(*a, *b, acts, env, &s1, e),
            Expr::Builtin {
                op: op @ (BuiltinOp::Eq | BuiltinOp::In | BuiltinOp::Subseteq),
                args,
            } if args.len() == 2 => self.assign(*op, args[0], args[1], e, acts, env, s1),
            Expr::RecordSelect { .. } => match self.eval(env, &s1, e) {
                Ok(v) => self.after_bool(&v, acts, s1, e),
                Err(error) => self.held(error, e, acts, env, s1),
            },
            _ => {
                let v = self.eval(env, &s1, e)?;
                self.after_bool(&v, acts, s1, e)
            }
        }
    }

    /// Searches the action that the selection `e` takes out of a record,
    /// tuple or function, whose value failed with `error` (D-088).
    fn held(
        &self,
        error: EvalError,
        e: ExprId,
        acts: &Acts,
        env: &Env,
        s1: EnabledState,
    ) -> Result<Option<EnabledState>> {
        if self.core.opts.free_primes != crate::FreePrimes::Decide
            || !error.is_eval()
            || crate::eq3::is_open(&error)
        {
            return Err(error);
        }
        match self.core.held_action(env, &self.st(&s1), e) {
            Ok(Some((inner, body))) => self.enabled(body, acts, &self.captured(&inner), s1),
            Err(stop) if !stop.is_eval() => Err(stop),
            _ => Err(error),
        }
    }

    fn bind_value(
        &self,
        var: dive_ir::DeclId,
        value: Value,
        acts: &Acts,
        s1: &EnabledState,
    ) -> Result<Option<EnabledState>> {
        // Rejected query candidates are work even when no witness is found.
        self.core.loop_work()?;
        self.cont(acts, self.with(s1, var, value))
    }

    fn bind_interval(
        &self,
        var: dive_ir::DeclId,
        lo: &dive_value::Int,
        hi: &dive_value::Int,
        acts: &Acts,
        s1: &EnabledState,
    ) -> Result<Option<EnabledState>> {
        // IntervalValue.elements() is incremental and ascending, as in the
        // ordinary assignment path. ENABLED stops at its first witness.
        if let (Some(lo), Some(hi)) = (lo.to_i64(), hi.to_i64()) {
            for value in lo..=hi {
                if let Some(found) = self.bind_value(var, Value::Int(value), acts, s1)? {
                    return Ok(Some(found));
                }
            }
        } else {
            let mut value = lo.clone();
            while value <= *hi {
                if let Some(found) = self.bind_value(var, Value::int(value.clone()), acts, s1)? {
                    return Ok(Some(found));
                }
                if value == *hi {
                    break;
                }
                value = value.add(&dive_value::Int::ONE, dive_value::IntMode::Big)?;
            }
        }
        Ok(None)
    }

    /// Gives `var` each member of `rval` in turn, for `var' \in rval` at `e`.
    fn try_members(
        &self,
        var: dive_ir::DeclId,
        rval: Value,
        e: ExprId,
        acts: &Acts,
        s1: &EnabledState,
    ) -> Result<Option<EnabledState>> {
        let core = &self.core;
        let elems = match &rval {
            Value::Set(set) if is_enumerable(&rval) => {
                if let Some((lo, hi)) = set.as_interval() {
                    return self.bind_interval(var, lo, hi, acts, s1);
                }
                if let Some(elements) = core.in_element_stream(set)? {
                    for value in elements.with_owner(rval) {
                        if let Some(found) = self.bind_value(var, value?, acts, s1)? {
                            return Ok(Some(found));
                        }
                    }
                    return Ok(None);
                }
                core.in_elements(set)?
            }
            _ => {
                return Err(EvalError::unenumerable(format!(
                    "The right side of \\IN is not enumerable.\n{}",
                    self.loc(e)
                )));
            }
        };
        for x in elems.iter() {
            if let Some(s) = self.bind_value(var, x.clone(), acts, s1)? {
                return Ok(Some(s));
            }
        }
        Ok(None)
    }

    /// Gives `var` each element of the set of subsets `rval` in turn.
    fn try_subsets(
        &self,
        var: dive_ir::DeclId,
        rval: &Value,
        acts: &Acts,
        s1: &EnabledState,
    ) -> Result<Option<EnabledState>> {
        let Value::Set(s) = rval else {
            return Err(EvalError::bug("SUBSET is not a set"));
        };
        for x in self.core.explore(s)?.iter() {
            if let Some(s) = self.cont(acts, self.with(s1, var, x.clone()))? {
                return Ok(Some(s));
            }
        }
        Ok(None)
    }

    fn assign(
        &self,
        op: BuiltinOp,
        lhs: ExprId,
        rhs: ExprId,
        e: ExprId,
        acts: &Acts,
        env: &Env,
        s1: EnabledState,
    ) -> Result<Option<EnabledState>> {
        let core = &self.core;
        let Some(var) = core.var_lookup(
            env,
            lhs,
            VariableLookup::Enabled(self.scope.as_ref()),
            true,
            0,
        )?
        else {
            return match self.eval(env, &s1, e)? {
                Ev::V(Value::Bool(true)) => self.cont(acts, s1),
                Ev::V(Value::Bool(false)) => Ok(None),
                _ => Err(EvalError::bug("=, \\in or \\subseteq not boolean")),
            };
        };
        let lval = s1.get(&core.ir.decl(var).name).cloned();
        match op {
            BuiltinOp::Eq => {
                let rval = match self.eval(env, &s1, rhs) {
                    // A successor must be one state under every reading.
                    Err(error) if lval.is_none() && crate::eq3::is_open(&error) => {
                        return Err(crate::eq3::state_identity(&error));
                    }
                    r => core.embed(r?)?,
                };
                match lval {
                    None => {
                        let s2 = s1.with_owned(&core.ir.decl(var).name, rval);
                        self.cont(acts, s2)
                    }
                    Some(l) => {
                        if core.equals(&l, &rval)? {
                            self.cont(acts, s1)
                        } else {
                            Ok(None)
                        }
                    }
                }
            }
            BuiltinOp::In => {
                let rval = core.force_fcn(self.eval(env, &s1, rhs)?)?;
                match lval {
                    None => self
                        .try_members(var, rval, e, acts, &s1)
                        .map_err(|error| self.owned(error, &s1, Some(&core.ir.decl(var).name))),
                    Some(l) => {
                        if core.member(&l, &rval)? {
                            self.cont(acts, s1)
                        } else {
                            Ok(None)
                        }
                    }
                }
            }
            _ => {
                let rset = core.force_fcn(self.eval(env, &s1, rhs)?)?;
                if !matches!(rset, Value::Set(_)) {
                    return Err(EvalError::unsupported(format!(
                        "x' \\subseteq S where S is not a set ({})",
                        self.loc(e)
                    )));
                }
                let rval = Value::subset(rset, core.ctx);
                match lval {
                    None => self
                        .try_subsets(var, &rval, acts, &s1)
                        .map_err(|error| self.owned(error, &s1, Some(&core.ir.decl(var).name))),
                    Some(l) => {
                        if core.member(&l, &rval)? {
                            self.cont(acts, s1)
                        } else {
                            Ok(None)
                        }
                    }
                }
            }
        }
    }

    /// `enabledUnchanged` (`Tool.java:3506-3570`).
    fn unchanged(
        &self,
        e: ExprId,
        acts: &Acts,
        env: &Env,
        s1: EnabledState,
    ) -> Result<Option<EnabledState>> {
        let core = &self.core;
        let _g = core.enter(e)?;
        if let Some(var) = core.var_lookup(
            env,
            e,
            VariableLookup::Enabled(self.scope.as_ref()),
            false,
            0,
        )? {
            let v0 = core.force_fcn(self.eval(env, &s1, e)?)?;
            return match s1.get(&core.ir.decl(var).name).cloned() {
                None => {
                    let s2 = s1.with_owned(&core.ir.decl(var).name, v0);
                    self.cont(acts, s2)
                }
                Some(v1) => {
                    if core.equals(&v1, &v0)? {
                        self.cont(acts, s1)
                    } else {
                        core.unchanged_named_warning(&core.ir.decl(var).name, e);
                        Ok(None)
                    }
                }
            };
        }
        match &core.ir.node(e).expr {
            Expr::Tuple(items) => {
                let Some((&first, rest)) = items.split_first() else {
                    return self.cont(acts, s1);
                };
                // `for (int i = 1; i < alen; i++) acts1 = acts1.cons(args[i])`:
                // the last item is checked right after the first.
                let mut acts1 = acts.clone();
                for &i in rest {
                    acts1 = cons(&acts1, Kind::Unchanged, i, env);
                }
                self.unchanged(first, &acts1, env, s1)
            }
            // Followed as in a step (D-089).
            Expr::Subst { bindings, body } => {
                let env1 = core.bind_subst(env, &St::default(), bindings, false)?;
                self.unchanged(*body, acts, &self.captured(&env1), s1)
            }
            Expr::Def(_)
            | Expr::Local(_)
            | Expr::Const(_)
            | Expr::SubstRef { primed: false, .. } => {
                match core.zero_arity_target(env, e)? {
                    Target::Body(env1, body) => {
                        self.unchanged(body, acts, &self.captured(&env1), s1)
                    }
                    // Any other value of a zero-arity name is unchanged.
                    Target::Value => self.cont(acts, s1),
                }
            }
            _ => {
                let st0 = St {
                    s0: self.s0.clone(),
                    s1: StateRef::Empty,
                    control: self.control,
                    enabled: self.scope.clone(),
                };
                let st1 = St {
                    s0: StateRef::Named(s1.clone()),
                    s1: StateRef::Empty,
                    control: control::PRIMED,
                    enabled: self.scope.clone(),
                };
                let v0 = core.eval_v(&mut env.clone(), &st0, e)?;
                let v1 = core.eval_v(&mut env.clone(), &st1, e)?;
                if core.equals(&v0, &v1)? {
                    self.cont(acts, s1)
                } else {
                    Ok(None)
                }
            }
        }
    }
}
