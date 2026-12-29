//! Liveness over a `VIEW`'s quotient (issue #1695).
//!
//! With a `VIEW`, the search keeps one state per view value: the first one
//! found, the class's *representative*. Temporal checking on that graph is
//! exact when every state of a class behaves like its representative: the
//! same atoms, and successors that land in the same classes. [`certify`]
//! proves this for every class of a complete graph, or names what breaks it.
//!
//! **The certificate.** For each class `C` with representative `r`:
//!
//! 1. *Mask.* The parts of `r` the `VIEW` does not read are hidden: each
//!    scalar part (a value that is not a function) whose hiding leaves the
//!    `VIEW` known. Function domains stay known. Call the hidden paths
//!    `mask(C)` and the masked state `m`.
//! 2. *Successors.* Each action's successors of `m` are enumerated with the
//!    hidden parts unknown ([`dive_eval::hidden`]); every decision must read
//!    known data, as must the state and action constraints. The masked
//!    successors match the representative's actual successors one for one,
//!    action by action.
//! 3. *Landing.* A masked successor `t` matched to a successor in class `D`
//!    agrees with `D`'s representative outside `mask(D)`, and hides nothing
//!    outside `mask(D)`.
//! 4. *Atoms.* Every state atom is known at `m`, every action atom on each
//!    `(m, t)` and on the stutter `(m, m)`. Steps from `C` into one class
//!    may differ on an action atom: the analysis labels each edge by its own
//!    original step, so the quotient keeps one edge per step of the
//!    representative, each with the atoms every member's matching step has.
//! 5. *Initial states.* Every initial state in the model agrees with its
//!    class's representative outside that class's mask.
//! 6. *Kinds.* Each hidden part has, in every initial state of its class and
//!    in every matched masked successor, the kind (Boolean, integer, string,
//!    model value, set) its class representative has there. An operator on
//!    hidden data is computed only when it is defined for every value of
//!    the operands' kinds; otherwise the certificate fails, as it does when
//!    a junction would set aside an operand that was not evaluated to the
//!    end ([`dive_eval::hidden`]).
//!
//! **Why it suffices.** By induction on the length of a behavior, every
//! reachable state `s` of class `D` agrees with `D`'s representative outside
//! `mask(D)` (5 for initial states; 2 and 3 for steps), so `s` is one of the
//! states `m` stands for. Its successors are then those of the masked
//! successors, with the same constraints and the same classes, and its atoms
//! are the representative's (2 and 4). So the quotient and the full graph
//! have the same behaviors up to the atoms the properties read, and a
//! property holds on one exactly when it holds on the other.
//!
//! By 6, every evaluation the certificate decides is free of errors in every
//! state of the class, so an error only a merged state raises fails the
//! certificate and the run is checked on the concrete graph.

use std::cell::RefCell;
use std::collections::HashMap;

use dive_eval::St;
use dive_eval::hidden::{Abs, Fail, Kind, Masked, Session, value_at};
use dive_eval::next::{Flow, Successor};
use dive_model::Model;
use dive_value::Value;

use crate::formula::AtomKind;
use crate::plan::{AtomTest, PredicateAtom};

pub mod shift;

/// A complete quotient graph to certify.
pub trait Quotient {
    /// The classes found so far. A quotient may find more as their
    /// representatives' successors are read; the certificate reads classes
    /// until every one found has been read.
    fn vertices(&self) -> usize;
    /// The initial classes.
    fn roots(&self) -> Vec<usize>;
    /// The representative of `vertex`, by variable.
    ///
    /// # Errors
    /// The value cannot be read.
    fn representative(&mut self, vertex: usize) -> Result<Vec<Value>, String>;
    /// The representative's generated successors inside the model, in order.
    ///
    /// # Errors
    /// The values cannot be read.
    fn successors(&mut self, vertex: usize) -> Result<Vec<Original>, String>;
}

/// A generated successor of a representative.
#[derive(Clone, Debug)]
pub struct Original {
    /// The index of the action in `Model::actions` that generated it.
    pub action: Option<usize>,
    /// Its values, by variable.
    pub state: Vec<Value>,
    /// Its class.
    pub target: usize,
}

/// Why the quotient is not certified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Uncertified {
    /// A class whose states may behave differently, and why.
    Class {
        /// The class.
        vertex: usize,
        /// What differs: the construct reading dropped data and its location.
        detail: String,
    },
    /// The run's budget ran out while certifying.
    Stopped,
    /// A graph value could not be read.
    Read(String),
}

impl std::fmt::Display for Uncertified {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Class { detail, .. } => write!(f, "{detail}"),
            Self::Stopped => write!(f, "the run budget ran out certifying the VIEW"),
            Self::Read(e) => write!(f, "reading the behavior graph: {e}"),
        }
    }
}

/// Certifies that temporal checking on `graph`, the complete quotient of
/// `model` by its `VIEW`, is exact for `atoms` (see the module
/// documentation). `stop` is polled inside every loop, and a failure while
/// it reports a spent budget is that stop: a reading or evaluation the
/// run's control interrupted is not a reason the classes differ. A model
/// without a `VIEW` is certified trivially.
///
/// # Errors
/// [`Uncertified`].
pub fn certify<'a>(
    model: &Model,
    atoms: impl IntoIterator<Item = &'a PredicateAtom>,
    graph: &mut dyn Quotient,
    stop: &mut dyn FnMut() -> bool,
) -> Result<(), Uncertified> {
    certify_steps(
        model,
        atoms,
        std::iter::empty(),
        std::iter::empty(),
        graph,
        stop,
    )
}

/// [`certify`] for `atoms`, and for `steps`: atoms checked on every
/// generated step, as the safety search checks invariants and implied
/// actions, so also on a step to a successor outside the model (one that
/// fails a `CONSTRAINT` or `ACTION_CONSTRAINT`). Such a step is not an
/// edge of `graph`; `steps` must be decided on it from the class
/// representative's masked state alone. `initial` are state atoms the
/// search checks on initial states only, such as a `PROPERTY`'s
/// initial-state predicate: they must be decided on each initial class.
///
/// # Errors
/// [`Uncertified`].
pub fn certify_steps<'a, 'b>(
    model: &Model,
    atoms: impl IntoIterator<Item = &'a PredicateAtom>,
    steps: impl IntoIterator<Item = &'a PredicateAtom>,
    initial: impl IntoIterator<Item = &'b PredicateAtom>,
    graph: &mut dyn Quotient,
    stop: &mut dyn FnMut() -> bool,
) -> Result<(), Uncertified> {
    let Some(view) = &model.view else {
        return Ok(());
    };
    let outside: Vec<&PredicateAtom> = steps.into_iter().collect();
    let atoms: Vec<&PredicateAtom> = atoms.into_iter().chain(outside.iter().copied()).collect();
    let c = Certifier {
        model,
        session: model.evaluator.hidden_session(),
        view: &view.pred,
        atoms,
        outside,
        initial: initial.into_iter().collect(),
        stop: RefCell::new(stop),
    };
    let mut classes: Vec<Option<Class>> = Vec::new();
    match c.run(graph, &mut classes) {
        Err(Uncertified::Stopped) => Err(Uncertified::Stopped),
        Err(_) if c.halt().is_err() => Err(Uncertified::Stopped),
        other => other,
    }
}

/// An evaluation error while reading: the run's stop when the host
/// interrupted it.
fn unread(e: &dive_eval::EvalError) -> Uncertified {
    if e.class() == dive_eval::ErrorClass::Interrupted {
        Uncertified::Stopped
    } else {
        Uncertified::Read(e.to_string())
    }
}

/// Hidden parts of a state: a variable index and a path in its value.
type Mask = Vec<(usize, Vec<Value>)>;

/// A class's representative and mask.
#[derive(Clone)]
struct Class {
    rep: Vec<Value>,
    mask: Vec<(usize, Vec<Value>)>,
}

struct Certifier<'m> {
    model: &'m Model,
    session: Session,
    view: &'m dive_model::Pred,
    atoms: Vec<&'m PredicateAtom>,
    /// The atoms also decided on steps that leave the model.
    outside: Vec<&'m PredicateAtom>,
    /// The state atoms decided on the initial classes only.
    initial: Vec<&'m PredicateAtom>,
    /// The run budget's stop, polled inside every loop.
    stop: RefCell<&'m mut dyn FnMut() -> bool>,
}

impl Certifier<'_> {
    /// Steps 1 to 5.
    fn run(
        &self,
        graph: &mut dyn Quotient,
        classes: &mut Vec<Option<Class>>,
    ) -> Result<(), Uncertified> {
        let mut v = 0;
        while v < graph.vertices() {
            self.halt()?;
            self.class(graph, classes, v)?;
            self.expand(graph, classes, v)?;
            v += 1;
        }
        self.initial(graph, classes)
    }

    /// Stops when the run budget is spent.
    fn halt(&self) -> Result<(), Uncertified> {
        if (self.stop.borrow_mut())() {
            Err(Uncertified::Stopped)
        } else {
            Ok(())
        }
    }

    fn uncertified(vertex: usize, detail: String) -> Uncertified {
        Uncertified::Class { vertex, detail }
    }

    /// Why an evaluation over a masked state has no answer, located.
    fn failed(&self, vertex: usize, fail: &Fail) -> Uncertified {
        if let Fail::Eval(e) = fail {
            match e.class() {
                // The run's time limit or cancellation reached a hidden
                // evaluation.
                dive_eval::ErrorClass::Interrupted => return Uncertified::Stopped,
                dive_eval::ErrorClass::ResourceLimit => {
                    return Self::uncertified(
                        vertex,
                        format!("could not certify the VIEW: {}", e.message()),
                    );
                }
                _ => {}
            }
        }
        let detail = match fail {
            Fail::Undecided { expr, what } | Fail::Unsupported { expr, what } => {
                let location = self.model.evaluator.location(*expr);
                match fail {
                    Fail::Undecided { .. } => {
                        format!("{what} at {location} reads data the VIEW drops")
                    }
                    _ => format!("{what} at {location} is not evaluated over data the VIEW drops"),
                }
            }
            Fail::Eval(e) => format!("evaluating with the data the VIEW drops hidden: {e}"),
        };
        Self::uncertified(vertex, detail)
    }

    fn class<'c>(
        &self,
        graph: &mut dyn Quotient,
        classes: &'c mut Vec<Option<Class>>,
        v: usize,
    ) -> Result<&'c Class, Uncertified> {
        if v < graph.vertices() && classes.len() <= v {
            classes.resize(v + 1, None);
        }
        if classes.get(v).is_none() {
            return Err(Uncertified::Read(format!("class {v} out of range")));
        }
        if classes[v].is_none() {
            self.halt()?;
            let rep = graph.representative(v).map_err(Uncertified::Read)?;
            let mask = self
                .mask(&rep)
                .map_err(|e| self.failed(v, &Fail::Eval(e)))?;
            classes[v] = Some(Class { rep, mask });
        }
        classes[v]
            .as_ref()
            .ok_or_else(|| Uncertified::Read("class".into()))
    }

    /// The scalar parts of `rep` the VIEW does not read: whole variables and
    /// subtrees first, then their parts. A subtree whose hidden leaves all
    /// reach the VIEW's value is not searched further, and a function's
    /// arguments are tried in halves, so a VIEW that reads a large function
    /// whole costs a few evaluations, not one per leaf.
    fn mask(&self, rep: &[Value]) -> Result<Vec<(usize, Vec<Value>)>, dive_eval::EvalError> {
        self.search(rep).map(|(paths, _)| paths)
    }

    /// [`Self::mask`], with the number of `VIEW` evaluations it took.
    fn search(&self, rep: &[Value]) -> Result<(Mask, usize), dive_eval::EvalError> {
        let mut search = MaskSearch {
            certifier: self,
            rep,
            paths: Vec::new(),
            tries: 0,
        };
        for (var, value) in rep.iter().enumerate() {
            search.subtree(var, &mut Vec::new(), value)?;
        }
        Ok((search.paths, search.tries))
    }

    /// Steps 2 to 4 for class `v`.
    fn expand(
        &self,
        graph: &mut dyn Quotient,
        classes: &mut Vec<Option<Class>>,
        v: usize,
    ) -> Result<(), Uncertified> {
        let class = self.class(graph, classes, v)?.clone();
        let m = self
            .session
            .mask(&class.rep, &class.mask)
            .map_err(|e| self.failed(v, &Fail::Eval(e)))?;
        for atom in self.atoms.iter().filter(|a| a.kind == AtomKind::State) {
            self.state_atom(atom, &m).map_err(|f| self.failed(v, &f))?;
        }
        let mut masked: Vec<(usize, Masked)> = Vec::new();
        for (i, action) in self.model.actions.iter().enumerate() {
            self.halt()?;
            let next = self
                .session
                .successors(&action.scope(), action.expr(), &m)
                .map_err(|f| self.failed(v, &f))?;
            for t in next {
                if self.in_model(&m, &t).map_err(|f| self.failed(v, &f))? {
                    masked.push((i, t));
                } else {
                    self.outside_atoms(&m, &t).map_err(|f| self.failed(v, &f))?;
                }
            }
        }
        let originals = graph.successors(v).map_err(Uncertified::Read)?;
        if originals.len() != masked.len() {
            return Err(Self::uncertified(
                v,
                format!(
                    "a state has {} successors with the data the VIEW drops hidden, its class representative {}",
                    masked.len(),
                    originals.len()
                ),
            ));
        }
        let mut used = vec![false; masked.len()];
        for o in &originals {
            self.halt()?;
            let mut found = None;
            for (j, (action, t)) in masked.iter().enumerate() {
                if used[j] || o.action.is_some_and(|a| a != *action) {
                    continue;
                }
                if self.covers(t, &o.state).map_err(|f| self.failed(v, &f))? {
                    found = Some(j);
                    break;
                }
            }
            let Some(j) = found else {
                return Err(Self::uncertified(
                    v,
                    "a successor of a class representative is not one of its successors with the data the VIEW drops hidden".into(),
                ));
            };
            used[j] = true;
            let t = &masked[j].1;
            let target = self.class(graph, classes, o.target)?.clone();
            self.lands(v, t, &target)?;
            self.step_atoms(&m, t).map_err(|f| self.failed(v, &f))?;
        }
        self.step_atoms(&m, &m).map_err(|f| self.failed(v, &f))?;
        Ok(())
    }

    /// Step 3: `t` agrees with `target`'s representative outside its mask
    /// and hides nothing outside it.
    fn lands(&self, v: usize, t: &Masked, target: &Class) -> Result<(), Uncertified> {
        let ctx = self.model.evaluator.options().ctx;
        for (var, (a, r)) in t.iter().zip(&target.rep).enumerate() {
            let Some(a) = a else {
                return Err(Self::uncertified(
                    v,
                    "a successor with an unassigned variable".into(),
                ));
            };
            let mut a = a.clone();
            for (_, p) in target.mask.iter().filter(|(w, _)| *w == var) {
                let kind = a.at(p).and_then(|x| x.kind());
                if kind.is_none() || kind != value_at(r, p).map(Kind::of) {
                    return Err(self.kind_differs(v, var));
                }
            }
            for (_, p) in target.mask.iter().filter(|(w, _)| *w == var) {
                a = a.hide(p, ctx).map_err(|e| self.failed(v, &Fail::Eval(e)))?;
            }
            if !a
                .covers(r, &self.model.evaluator)
                .map_err(|e| self.failed(v, &Fail::Eval(e)))?
            {
                return Err(self.differs(v, var));
            }
            for q in a.hidden_paths() {
                if !target
                    .mask
                    .iter()
                    .any(|(w, p)| *w == var && q.starts_with(p))
                {
                    return Err(self.kept(v, var));
                }
            }
        }
        Ok(())
    }

    fn var_name(&self, var: usize) -> String {
        let ir = self.model.evaluator.ir();
        ir.vars()
            .get(var)
            .map_or_else(|| format!("variable {var}"), |d| ir.decl(*d).name.clone())
    }

    fn differs(&self, v: usize, var: usize) -> Uncertified {
        Self::uncertified(
            v,
            format!(
                "a step sets `{}` in a way that depends on data the VIEW drops",
                self.var_name(var)
            ),
        )
    }

    fn kind_differs(&self, v: usize, var: usize) -> Uncertified {
        Self::uncertified(
            v,
            format!(
                "a step may set data the VIEW drops in `{}` to a value of another kind than its class representative has",
                self.var_name(var)
            ),
        )
    }

    fn kept(&self, v: usize, var: usize) -> Uncertified {
        Self::uncertified(
            v,
            format!(
                "a step copies data the VIEW drops into a part of `{}` the VIEW keeps",
                self.var_name(var)
            ),
        )
    }

    fn covers(&self, t: &Masked, state: &[Value]) -> Result<bool, Fail> {
        if t.len() != state.len() {
            return Ok(false);
        }
        for (a, v) in t.iter().zip(state) {
            match a {
                Some(a) if a.covers(v, &self.model.evaluator)? => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether `t` satisfies the state and action constraints.
    fn in_model(&self, m: &Masked, t: &Masked) -> Result<bool, Fail> {
        for c in &self.model.constraints {
            if !truth(
                &self.session.eval(&c.pred.scope, c.pred.expr, t, None)?,
                c.pred.expr,
            )? {
                return Ok(false);
            }
        }
        for c in &self.model.action_constraints {
            if !truth(
                &self.session.eval(&c.pred.scope, c.pred.expr, m, Some(t))?,
                c.pred.expr,
            )? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn state_atom(&self, atom: &PredicateAtom, m: &Masked) -> Result<bool, Fail> {
        let scope = &atom.pred.scope;
        match atom.test {
            AtomTest::Predicate => truth(
                &self.session.eval(scope, atom.pred.expr, m, None)?,
                atom.pred.expr,
            ),
            AtomTest::Enabled { sub } => self.session.enabled(scope, atom.pred.expr, sub, m),
            AtomTest::NegatedEnabled { action } => {
                Ok(!self.session.enabled(scope, action, None, m)?)
            }
            AtomTest::Nonstuttering { .. } => Err(Fail::Unsupported {
                expr: atom.pred.expr,
                what: "a step atom on one state",
            }),
        }
    }

    /// Decides [`Self::outside`] on the step `(m, t)` to a successor
    /// outside the model: its action atoms on the step and its state atoms
    /// on `t`. In the model, `t`'s class decides the state atoms.
    fn outside_atoms(&self, m: &Masked, t: &Masked) -> Result<(), Fail> {
        for atom in &self.outside {
            match atom.kind {
                AtomKind::State => {
                    self.state_atom(atom, t)?;
                }
                AtomKind::Action => {
                    self.step_atom(atom, m, t)?;
                }
            }
        }
        Ok(())
    }

    /// The action atoms on the step `(m, t)`.
    fn step_atoms(&self, m: &Masked, t: &Masked) -> Result<Vec<bool>, Fail> {
        self.atoms
            .iter()
            .filter(|a| a.kind == AtomKind::Action)
            .map(|atom| self.step_atom(atom, m, t))
            .collect()
    }

    /// The action atom `atom` on the step `(m, t)`.
    fn step_atom(&self, atom: &PredicateAtom, m: &Masked, t: &Masked) -> Result<bool, Fail> {
        let scope = &atom.pred.scope;
        Ok(match atom.test {
            AtomTest::Nonstuttering { sub } => {
                let action = || {
                    truth(
                        &self.session.eval(scope, atom.pred.expr, m, Some(t))?,
                        atom.pred.expr,
                    )
                };
                // Both values must exist, whatever the data the VIEW drops is:
                // TLC reads them first on the full state space.
                let a = self.session.eval(scope, sub, m, None)?;
                let b = self.session.eval(scope, sub, t, None)?;
                match self.session.equal_state(&a, &b) {
                    Ok(Some(true)) => false,
                    Ok(Some(false)) => action()?,
                    // Only whether they are equal is open. An action that is
                    // false whatever the dropped data is decides the step.
                    open @ (Ok(None) | Err(Fail::Undecided { .. } | Fail::Unsupported { .. })) => {
                        if !matches!(action(), Ok(false)) {
                            open?;
                            return Err(Fail::Undecided {
                                expr: sub,
                                what: "a step's subscript",
                            });
                        }
                        false
                    }
                    Err(fail) => return Err(fail),
                }
            }
            _ => truth(
                &self.session.eval(scope, atom.pred.expr, m, Some(t))?,
                atom.pred.expr,
            )?,
        })
    }

    /// Step 5.
    fn initial(
        &self,
        graph: &mut dyn Quotient,
        classes: &mut Vec<Option<Class>>,
    ) -> Result<(), Uncertified> {
        let ev = &self.model.evaluator;
        let view = |state: &[Value]| -> Result<Value, Uncertified> {
            let st = St::state(state.iter().cloned().map(Some).collect());
            ev.eval_scoped(&self.view.scope, self.view.expr, &st)
                .map_err(|e| unread(&e))
        };
        // Keyed by VIEW value (`Value`'s equality is TLA+ equality), so each
        // initial state finds its class in constant time.
        #[allow(
            clippy::mutable_key_type,
            reason = "graph values are immutable; their cached hashes preserve semantic equality"
        )]
        let mut roots: HashMap<Value, usize> = HashMap::new();
        for r in graph.roots() {
            self.halt()?;
            let class = self.class(graph, classes, r)?.clone();
            if !self.initial.is_empty() {
                let m = self
                    .session
                    .mask(&class.rep, &class.mask)
                    .map_err(|e| self.failed(r, &Fail::Eval(e)))?;
                for atom in &self.initial {
                    self.state_atom(atom, &m).map_err(|f| self.failed(r, &f))?;
                }
            }
            let key = view(&class.rep)?;
            roots.entry(key).or_insert(r);
        }
        let mut states = Vec::new();
        let mut error = None;
        let mut halted = false;
        let outcome = ev.init_states(&self.model.init_actions, &mut |s: &Successor<'_>| {
            if states.len().is_multiple_of(256) && (self.stop.borrow_mut())() {
                halted = true;
                return Flow::Stop;
            }
            if let Some(state) = s.state.iter().cloned().collect::<Option<Vec<Value>>>() {
                states.push(state);
            } else {
                error = Some("an initial state with an unassigned variable".to_owned());
                return Flow::Stop;
            }
            Flow::Continue
        });
        if halted {
            return Err(Uncertified::Stopped);
        }
        if let Some(e) = error {
            return Err(Uncertified::Read(e));
        }
        outcome.map_err(|e| Uncertified::Read(format!("{e:?}")))?;
        for s in states {
            self.halt()?;
            if !self.concrete_in_model(&s)? {
                continue;
            }
            let key = view(&s)?;
            let Some(&r) = roots.get(&key) else {
                return Err(Uncertified::Read(
                    "an initial state outside every initial VIEW class".into(),
                ));
            };
            let class = self.class(graph, classes, r)?.clone();
            let m = self
                .session
                .mask(&class.rep, &class.mask)
                .map_err(|e| self.failed(r, &Fail::Eval(e)))?;
            for (var, p) in &class.mask {
                let kind =
                    |state: &[Value]| state.get(*var).and_then(|x| value_at(x, p)).map(Kind::of);
                if kind(&s) != kind(&class.rep) {
                    return Err(Self::uncertified(
                        r,
                        format!(
                            "two initial states of one VIEW class have data the VIEW drops in `{}` of different kinds",
                            self.var_name(*var)
                        ),
                    ));
                }
            }
            for (var, (a, v)) in m.iter().zip(&s).enumerate() {
                let covered = match a {
                    Some(a) => a.covers(v, ev).map_err(|e| unread(&e))?,
                    None => false,
                };
                if !covered {
                    return Err(Self::uncertified(
                        r,
                        format!(
                            "two initial states of one VIEW class differ in `{}` outside the data the VIEW drops",
                            self.var_name(var)
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    fn concrete_in_model(&self, s: &[Value]) -> Result<bool, Uncertified> {
        let st = St::state(s.iter().cloned().map(Some).collect());
        for c in &self.model.constraints {
            match self
                .model
                .evaluator
                .eval_scoped(&c.pred.scope, c.pred.expr, &st)
            {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => return Ok(false),
                Ok(_) => {
                    return Err(Uncertified::Read(
                        "a state constraint is not a Boolean".into(),
                    ));
                }
                Err(e) => return Err(unread(&e)),
            }
        }
        Ok(true)
    }
}

/// The hidden parts of a representative found so far, and the number of
/// `VIEW` evaluations.
struct MaskSearch<'a, 'c> {
    certifier: &'a Certifier<'c>,
    rep: &'a [Value],
    paths: Mask,
    tries: usize,
}

/// What hiding a group of leaves does to the `VIEW`.
enum Hidden {
    /// The `VIEW` stays known: the leaves stay hidden.
    Kept,
    /// Every hidden leaf reaches the `VIEW`'s value: none of them is hidden.
    Read,
    /// Some of the leaves may still be hidden alone.
    Mixed,
}

impl MaskSearch<'_, '_> {
    /// Hides the leaves at `group` of `var` if the `VIEW` stays known.
    fn try_hide(
        &mut self,
        var: usize,
        group: Vec<Vec<Value>>,
    ) -> Result<Hidden, dive_eval::EvalError> {
        if group.is_empty() {
            return Ok(Hidden::Kept);
        }
        let session = &self.certifier.session;
        let view = self.certifier.view;
        let before = self.paths.len();
        self.paths.extend(group.into_iter().map(|p| (var, p)));
        self.tries += 1;
        let m = session.mask(self.rep, &self.paths)?;
        let outcome = match session.eval(&view.scope, view.expr, &m, None) {
            Ok(Abs::Known(_)) => return Ok(Hidden::Kept),
            // A spent budget or a stopped run ends the search rather than
            // reading as a part the VIEW keeps.
            Err(Fail::Eval(e))
                if matches!(
                    e.class(),
                    dive_eval::ErrorClass::Interrupted | dive_eval::ErrorClass::ResourceLimit
                ) =>
            {
                return Err(e);
            }
            Ok(value) if self.reaches_all(&value, before) => Hidden::Read,
            _ => Hidden::Mixed,
        };
        self.paths.truncate(before);
        Ok(outcome)
    }

    /// Whether every leaf hidden from `self.paths[from..]` is copied into
    /// `value` as it is, each counted once. Such a leaf stays in the value
    /// when it alone is hidden, since every decision read known data; a leaf
    /// that only feeds an operator does not count.
    fn reaches_all(&self, value: &Abs, from: usize) -> bool {
        #[allow(
            clippy::mutable_key_type,
            reason = "a value's hash cache is its only interior mutability and never changes its hash"
        )]
        let reached: std::collections::HashSet<(usize, Vec<Value>)> =
            value.copied_leaves().into_iter().collect();
        self.paths[from..].iter().all(|leaf| reached.contains(leaf))
    }

    /// Hides `value`, at `at` in `var`, whole or in parts.
    fn subtree(
        &mut self,
        var: usize,
        at: &mut Vec<Value>,
        value: &Value,
    ) -> Result<(), dive_eval::EvalError> {
        let mut leaves = Vec::new();
        scalar_paths(value, at, &mut leaves);
        if !matches!(self.try_hide(var, leaves)?, Hidden::Mixed) {
            return Ok(());
        }
        if let Value::Fcn(f) = value {
            let children: Vec<(Value, Value)> = f.iter().map(|(k, v)| (k, v.clone())).collect();
            self.children(var, at, &children)?;
        }
        Ok(())
    }

    /// Hides the arguments `children` of the function at `at`: together if
    /// the `VIEW` allows it, otherwise each half, down to one argument.
    fn children(
        &mut self,
        var: usize,
        at: &mut Vec<Value>,
        children: &[(Value, Value)],
    ) -> Result<(), dive_eval::EvalError> {
        match children {
            [] => Ok(()),
            [(k, v)] => {
                at.push(k.clone());
                let done = self.subtree(var, at, v);
                at.pop();
                done
            }
            _ => {
                let mut leaves = Vec::new();
                for (k, v) in children {
                    at.push(k.clone());
                    scalar_paths(v, at, &mut leaves);
                    at.pop();
                }
                if !matches!(self.try_hide(var, leaves)?, Hidden::Mixed) {
                    return Ok(());
                }
                let (left, right) = children.split_at(children.len() / 2);
                self.children(var, at, left)?;
                self.children(var, at, right)
            }
        }
    }
}

/// The paths of the scalar parts of `value` under `at`.
fn scalar_paths(value: &Value, at: &mut Vec<Value>, out: &mut Vec<Vec<Value>>) {
    match value {
        Value::Fcn(f) => {
            for (k, v) in f.iter() {
                at.push(k);
                scalar_paths(v, at, out);
                at.pop();
            }
        }
        _ => out.push(at.clone()),
    }
}

/// A known Boolean.
fn truth(a: &Abs, expr: dive_ir::ExprId) -> Result<bool, Fail> {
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

#[cfg(test)]
mod tests {
    #![allow(clippy::expect_used, reason = "test fixtures")]

    use std::cell::RefCell;
    use std::sync::Arc;

    use dive_value::Value;

    use super::Certifier;

    const N: i64 = 256;

    /// The parts of the representative `x = 0, h = 0, f = [i \in 1..N |-> 0]`
    /// hidden under `view`, by variable name, and the VIEW evaluations taken.
    fn hidden(view: &str) -> (Vec<(String, usize)>, usize) {
        let source = format!(
            "---- MODULE ViewMask ----
EXTENDS Integers
VARIABLES x, h, f
vars == <<x, h, f>>
Init == x = 0 /\\ h = 0 /\\ f = [i \\in 1..{N} |-> 0]
Next == x' = 1 - x /\\ h' = (h + 1) % 3 /\\ f' = f
View == {view}
====
"
        );
        let analysis =
            dive_sema::analyze_source("ViewMask.tla", &source, &dive_sema::Options::default());
        let ir = Arc::new(dive_ir::lower(&analysis).expect("IR"));
        let config = dive_config::parse("INIT Init\nNEXT Next\nVIEW View\n")
            .into_config()
            .expect("config");
        let model =
            dive_model::bind(ir, &config, &dive_model::BindOptions::default()).expect("model");
        let ctx = model.evaluator.options().ctx;
        let names: Vec<String> = model
            .ir
            .vars()
            .iter()
            .map(|d| model.ir.decl(*d).name.clone())
            .collect();
        let f = Value::fcn(
            (1..=N).map(|i| (Value::from(i), Value::from(0))).collect(),
            ctx,
        )
        .expect("function");
        let rep: Vec<Value> = names
            .iter()
            .map(|n| if n == "f" { f.clone() } else { Value::from(0) })
            .collect();
        let mut never = || false;
        let view = model.view.as_ref().expect("VIEW");
        let certifier = Certifier {
            model: &model,
            session: model.evaluator.hidden_session(),
            view: &view.pred,
            atoms: Vec::new(),
            outside: Vec::new(),
            initial: Vec::new(),
            stop: RefCell::new(&mut never),
        };
        let (paths, tries) = certifier.search(&rep).expect("mask");
        let mut by_var: Vec<(String, usize)> = Vec::new();
        for (var, _) in paths {
            match by_var.iter_mut().find(|(n, _)| *n == names[var]) {
                Some((_, count)) => *count += 1,
                None => by_var.push((names[var].clone(), 1)),
            }
        }
        (by_var, tries)
    }

    #[test]
    fn a_view_that_reads_a_function_whole_takes_a_few_evaluations() {
        let (paths, tries) = hidden("<<x, f>>");
        assert_eq!(paths, vec![("h".to_owned(), 1)]);
        assert!(tries <= 4, "{tries} VIEW evaluations");
    }

    #[test]
    fn a_view_that_reads_one_argument_hides_the_others_in_halves() {
        let n = usize::try_from(N).expect("small");
        for view in [
            "<<x, f[1]>>",
            "<<x, f[1], f[1]>>",
            "[p |-> x, q |-> f[1], r |-> f[1]]",
        ] {
            let (paths, tries) = hidden(view);
            assert_eq!(
                paths,
                vec![("h".to_owned(), 1), ("f".to_owned(), n - 1)],
                "{view}"
            );
            assert!(tries <= 3 + 2 * 9, "{view}: {tries} VIEW evaluations");
        }
    }
}
