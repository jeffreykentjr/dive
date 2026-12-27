//! Transcripts for bounded checking and induction.
//!
//! A state is the symbolic value of each variable. The first state is chosen
//! by declared symbols. Finite action choices are grounded. Integer choices
//! use free witnesses for transitions and existential guards for availability.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::rc::Rc;

use dive_symbolic::datum::Datum;
use dive_symbolic::system::{Branch, Fault, Predicate, System, Update};
use dive_symbolic::term::{CmpOp, Frame, Infinite, SetOp, Term, TermId};
use num_bigint::BigInt;

use crate::eval::{Eval, Outcome};
use crate::script::{Name, Script};
use crate::value::{Elem, Entries, Value};
use crate::verdict::{Answer, Check, Question, Verdict, verdict};

/// The most grounded branch instances of one step.
const INSTANCE_LIMIT: usize = 10_000;

/// One value per variable.
type State = Vec<Rc<Value>>;

/// A branch with its choices fixed: when it is enabled and where it leads.
struct Instance {
    // An excluded branch can still rule out deadlock in the original model.
    selected: bool,
    enabled: Name,
    next: State,
}

/// A transcript and what each of its questions means.
pub struct Obligations {
    /// SMT-LIB 2 text with one `(check-sat)` per entry of `checks`.
    pub script: String,
    /// The questions, in transcript order.
    pub checks: Vec<Check>,
    /// Per check, where its text starts and what it assumes.
    places: Vec<(usize, Name)>,
    states: Vec<State>,
    terms: Script,
}

impl Obligations {
    /// What `answers`, one per check in order, establish.
    #[must_use]
    pub fn verdict(&self, answers: &[Answer]) -> Verdict {
        verdict(&self.checks, answers)
    }

    /// A transcript that asks check `at` again and then for the values of
    /// the states leading to it.
    #[must_use]
    pub fn witness_script(&self, at: usize) -> Option<String> {
        let (start, condition) = self.places.get(at)?;
        let step = self.checks.get(at)?.step;
        let mut script = self.script.get(..*start)?.to_owned();
        let _ = writeln!(script, "(assert {condition})\n(check-sat)");
        let mut symbols = BTreeSet::new();
        for value in self.states.iter().take(step + 1).flatten() {
            value.symbols(&mut symbols);
        }
        if !symbols.is_empty() {
            let symbols: Vec<_> = symbols.into_iter().collect();
            let _ = writeln!(script, "(get-value ({}))", symbols.join(" "));
        }
        Some(script)
    }

    /// The states leading to check `at`, one value per variable, read from
    /// the solver's reply to [`Self::witness_script`].
    #[must_use]
    pub fn witness(&self, at: usize, reply: &str) -> Option<Vec<Vec<Datum>>> {
        let model = model(reply);
        let step = self.checks.get(at)?.step;
        self.states
            .get(..=step)?
            .iter()
            .map(|state| {
                state
                    .iter()
                    .map(|value| value.decode(&self.terms, &model))
                    .collect()
            })
            .collect()
    }
}

/// The `(symbol value)` pairs of a `get-value` reply.
fn model(reply: &str) -> BTreeMap<Name, String> {
    let spaced = reply.replace('(', " ( ").replace(')', " ) ");
    let tokens: Vec<&str> = spaced.split_whitespace().collect();
    let mut model = BTreeMap::new();
    let mut at = 0;
    while at + 2 < tokens.len() {
        let (name, rest) = (tokens[at + 1], &tokens[at + 2..]);
        if tokens[at] == "(" && name != "(" && name != ")" {
            match rest {
                ["(", "-", digits, ")", ")", ..] => {
                    model.insert(name.to_owned(), format!("(- {digits})"));
                }
                [value, ")", ..] if *value != "(" => {
                    model.insert(name.to_owned(), (*value).to_owned());
                }
                _ => {}
            }
        }
        at += 1;
    }
    model
}

struct Unroll<'a> {
    eval: Eval<'a>,
    script: String,
    checks: Vec<Check>,
    places: Vec<(usize, Name)>,
    states: Vec<State>,
}

impl<'a> Unroll<'a> {
    fn new(system: &'a System) -> Self {
        Self {
            eval: Eval::new(system),
            script: String::new(),
            checks: Vec::new(),
            places: Vec::new(),
            states: Vec::new(),
        }
    }

    /// Appends what was declared, defined and asserted since the last call.
    fn flush(&mut self) {
        let text = self.eval.script.take();
        self.script.push_str(&text);
    }

    fn ask(&mut self, condition: &str, question: Question, step: usize) {
        self.flush();
        if Script::known(condition) == Some(false) {
            return;
        }
        self.places.push((self.script.len(), condition.to_owned()));
        self.checks.push(Check { question, step });
        let _ = writeln!(
            self.script,
            "(push 1)\n(assert {condition})\n(check-sat)\n(pop 1)"
        );
    }

    /// Asks whether anything evaluated since the last call can fail.
    fn ask_faults(&mut self, step: usize) {
        let bad = std::mem::replace(&mut self.eval.bad, Script::truth(false));
        self.ask(&bad, Question::Fault, step);
    }

    fn done(mut self) -> Obligations {
        self.flush();
        let header = format!("(set-logic {})\n", self.eval.script.logic());
        self.script.insert_str(0, &header);
        for (offset, _) in &mut self.places {
            *offset += header.len();
        }
        Obligations {
            script: self.script,
            checks: self.checks,
            places: self.places,
            states: self.states,
            terms: self.eval.script,
        }
    }

    /// A predicate's truth; its faults are recorded.
    fn predicate(&mut self, predicate: &Predicate) -> Outcome<Name> {
        self.faults(&predicate.faults, None)?;
        self.eval.truth(predicate.holds)
    }

    /// Records the faults raised after `after` choices, or all of them.
    fn faults(&mut self, faults: &[Fault], after: Option<usize>) -> Outcome<()> {
        for fault in faults {
            if after.is_none_or(|after| usize::try_from(fault.after) == Ok(after)) {
                let when = self.eval.truth(fault.when)?;
                let not = self.eval.script.not(&when);
                self.eval.require(&not);
            }
        }
        Ok(())
    }

    fn assumptions(&mut self) -> Outcome<()> {
        let system = self.eval.system;
        for assumption in &system.assumptions {
            let holds = self.predicate(assumption)?;
            self.eval.require(&holds);
        }
        self.ask_faults(0);
        Ok(())
    }

    fn constraints(&mut self) -> Outcome<Name> {
        let system = self.eval.system;
        let mut all = Script::truth(true);
        for constraint in &system.constraints {
            let holds = self.predicate(constraint)?;
            all = self.eval.script.and(&all, &holds);
        }
        Ok(all)
    }

    fn invariants(&mut self, step: usize, mut keep: impl FnMut(usize) -> bool) -> Outcome<()> {
        let system = self.eval.system;
        for (index, invariant) in system.invariants.iter().enumerate() {
            if !keep(index) {
                continue;
            }
            let holds = self.predicate(invariant)?;
            self.ask_faults(step);
            let broken = self.eval.script.not(&holds);
            self.ask(&broken, Question::Violation(invariant.name.clone()), step);
        }
        Ok(())
    }

    /// The members of `set` as alternatives: a value and whether the choice
    /// of it is one of them.
    fn pick(&mut self, set: &[Elem]) -> (Value, Name) {
        let mut value = Value::default();
        let mut valid = Script::truth(false);
        let mut taken = Script::truth(false);
        for (at, elem) in set.iter().enumerate() {
            let symbol = if at + 1 == set.len() {
                Script::truth(true)
            } else {
                self.eval.script.declare("Bool")
            };
            let free = self.eval.script.not(&taken);
            let here = self.eval.script.and(&symbol, &free);
            value = self.eval.ite(&here, &elem.value, &value);
            let member = self.eval.script.and(&here, &elem.guard);
            valid = self.eval.script.or(&valid, &member);
            taken = self.eval.script.or(&taken, &symbol);
        }
        (value, valid)
    }

    /// A symbolic subset of the set `base`, and the condition under which it
    /// is one.
    fn subset_of(&mut self, base: TermId) -> Outcome<(Value, Name)> {
        let mut valid = Script::truth(true);
        let mut elems = Vec::new();
        for elem in self.eval.members(base)? {
            let guard = self.eval.script.declare("Bool");
            let absent = self.eval.script.not(&guard);
            let allowed = self.eval.script.or(&absent, &elem.guard);
            valid = self.eval.script.and(&valid, &allowed);
            elems.push(Elem { guard, ..elem });
        }
        Ok((Value::set(elems), valid))
    }

    /// A symbolic member of the set `domain`, and the condition under which
    /// it is one.
    fn fresh(&mut self, domain: TermId) -> Outcome<(Value, Name)> {
        let system = self.eval.system;
        let term = system.terms.get(domain).ok_or("a dangling term")?;
        Ok(match term {
            Term::Infinite(set @ (Infinite::Nat | Infinite::Int)) => {
                let symbol = self.eval.script.declare("Int");
                let valid = if *set == Infinite::Nat {
                    let zero = self.eval.script.int(&BigInt::from(0));
                    self.eval.script.compare(Some(CmpOp::Ge), &symbol, &zero)
                } else {
                    Script::truth(true)
                };
                (Value::int(symbol), valid)
            }
            Term::PowerSet(base) => self.subset_of(*base)?,
            Term::FunctionSet(keys, range) => {
                let mut valid = Script::truth(true);
                let mut entries = Entries::new();
                for key in self.eval.members(*keys)? {
                    if Script::known(&key.guard) != Some(true) {
                        return Err("a function set over a symbolic domain".to_owned());
                    }
                    let at = key.datum.ok_or("a symbolic function domain")?;
                    let (value, ok) = self.fresh(*range)?;
                    valid = self.eval.script.and(&valid, &ok);
                    entries.insert(at, (Script::truth(true), Rc::new(value)));
                }
                (Value::fun(entries), valid)
            }
            Term::SetOp(SetOp::Union, a, b) => {
                let (left, left_ok) = self.fresh(*a)?;
                let (right, right_ok) = self.fresh(*b)?;
                let side = self.eval.script.declare("Bool");
                let other = self.eval.script.not(&side);
                let left_ok = self.eval.script.and(&side, &left_ok);
                let right_ok = self.eval.script.and(&other, &right_ok);
                let valid = self.eval.script.or(&left_ok, &right_ok);
                (self.eval.ite(&side, &left, &right), valid)
            }
            _ => {
                let members = self.eval.members(domain)?;
                self.pick(&members)
            }
        })
    }

    /// The first state, from the branches of `Init`.
    fn initial(&mut self, mut keep: impl FnMut(usize) -> bool) -> Outcome<State> {
        let system = self.eval.system;
        let mut instances = Vec::new();
        for (index, branch) in system.init.iter().enumerate() {
            if !keep(index) {
                continue;
            }
            let mut enabled = Script::truth(true);
            self.faults(&branch.faults, Some(0))?;
            for (at, choice) in branch.choices.iter().enumerate() {
                let outer = std::mem::replace(&mut self.eval.path, enabled.clone());
                let chosen = self.fresh(choice.domain);
                self.eval.path = outer;
                let (value, valid) = chosen?;
                enabled = self.eval.script.and(&enabled, &valid);
                self.eval.binds.insert(choice.bind, Rc::new(value));
                let outer = std::mem::replace(&mut self.eval.path, enabled.clone());
                let faulted = self.faults(&branch.faults, Some(at + 1));
                self.eval.path = outer;
                faulted?;
            }
            instances.push(self.leaf(branch, &enabled)?);
        }
        self.ask_faults(0);
        if instances.is_empty() && !system.init.is_empty() {
            return Err("transition filter excludes all initial branches".to_owned());
        }
        self.transition(instances)
    }

    /// The instance of `branch` under the current bindings.
    fn leaf(&mut self, branch: &Branch, prefix: &str) -> Outcome<Instance> {
        let outer = std::mem::replace(&mut self.eval.path, prefix.to_owned());
        let out = self.assign(branch, prefix);
        self.eval.path = outer;
        out
    }

    fn assign(&mut self, branch: &Branch, prefix: &str) -> Outcome<Instance> {
        let guard = self.eval.truth(branch.guard)?;
        let enabled = self.eval.script.and(prefix, &guard);
        self.eval.path.clone_from(&enabled);
        let mut next = Vec::new();
        for (at, update) in branch.updates.iter().enumerate() {
            next.push(match update {
                Update::Assign(term) => Rc::new(self.eval.eval(*term)?),
                Update::Unchanged => self
                    .eval
                    .state
                    .get(at)
                    .cloned()
                    .ok_or("an initial state that leaves a variable unassigned")?,
            });
        }
        if next.len() != self.eval.system.vars.len() {
            return Err("a branch that does not update every variable".to_owned());
        }
        Ok(Instance {
            enabled,
            next,
            selected: true,
        })
    }

    /// Grounds the choices of `branch` from `at` on.
    fn ground(
        &mut self,
        branch: &Branch,
        at: usize,
        prefix: &str,
        out: &mut Vec<Instance>,
    ) -> Outcome<()> {
        if Script::known(prefix) == Some(false) {
            return Ok(());
        }
        let outer = std::mem::replace(&mut self.eval.path, prefix.to_owned());
        let result = self.faults(&branch.faults, Some(at)).and_then(|()| {
            let Some(choice) = branch.choices.get(at) else {
                if out.len() >= INSTANCE_LIMIT {
                    return Err("too many action instances in one step".to_owned());
                }
                out.push(self.leaf(branch, prefix)?);
                return Ok(());
            };
            let elements = if integers(&self.eval, choice.domain).is_some() {
                let (value, guard) = self.fresh(choice.domain)?;
                vec![Elem {
                    guard,
                    value: Rc::new(value),
                    datum: None,
                }]
            } else {
                self.eval.members(choice.domain)?
            };
            for elem in elements {
                let prefix = self.eval.script.and(prefix, &elem.guard);
                let old = self.eval.binds.insert(choice.bind, elem.value);
                let grounded = self.ground(branch, at + 1, &prefix, out);
                match old {
                    Some(old) => self.eval.binds.insert(choice.bind, old),
                    None => self.eval.binds.remove(&choice.bind),
                };
                grounded?;
            }
            Ok(())
        });
        self.eval.path = outer;
        result
    }

    fn successors(
        &mut self,
        reached: &str,
        mut keep: impl FnMut(usize) -> bool,
    ) -> Outcome<(Vec<Instance>, Option<Name>)> {
        let system = self.eval.system;
        let mut out = Vec::new();
        let mut enabled = Vec::new();
        let branches = system.actions.iter().flat_map(|action| &action.branches);
        for (index, branch) in branches.enumerate() {
            let selected = keep(index);
            if !selected && !system.check_deadlock {
                continue;
            }
            let start = out.len();
            self.ground(branch, 0, reached, &mut out)?;
            if !selected {
                for instance in &mut out[start..] {
                    instance.selected = false;
                }
            }
            if !system.check_deadlock {
                continue;
            }
            if branch
                .choices
                .iter()
                .any(|choice| integers(&self.eval, choice.domain).is_some())
            {
                // The free witness above may miss every enabled value.
                // Rebuild just the guard under existential quantifiers.
                enabled.push(
                    self.eval
                        .under(reached, |eval| available(eval, branch, 0))?,
                );
            } else {
                enabled.extend(out[start..].iter().map(|instance| instance.enabled.clone()));
            }
        }
        let stuck = system.check_deadlock.then(|| {
            let any = self.eval.script.any(&enabled);
            let none = self.eval.script.not(&any);
            self.eval.script.and(reached, &none)
        });
        Ok((out, stuck))
    }

    /// Asserts that one instance is taken and returns the state it leads to.
    fn transition(&mut self, instances: Vec<Instance>) -> Outcome<State> {
        let mut some = Script::truth(false);
        let mut taken = Vec::new();
        for instance in instances {
            if !instance.selected || Script::known(&instance.enabled) == Some(false) {
                continue;
            }
            let symbol = self.eval.script.declare("Bool");
            let no = self.eval.script.not(&symbol);
            let allowed = self.eval.script.or(&no, &instance.enabled);
            self.eval.script.assert(&allowed);
            some = self.eval.script.or(&some, &symbol);
            taken.push((symbol, instance.next));
        }
        self.eval.script.assert(&some);
        let variables = self.eval.system.vars.len();
        let mut state = Vec::new();
        for at in 0..variables {
            let mut value: Option<Rc<Value>> = None;
            for (symbol, next) in taken.iter().rev() {
                let here = next.get(at).ok_or("a short state")?;
                value = Some(match value {
                    None => here.clone(),
                    Some(rest) if Rc::ptr_eq(&rest, here) => rest,
                    Some(rest) => Rc::new(self.eval.ite(symbol, here, &rest)),
                });
            }
            state.push(value.unwrap_or_default());
        }
        self.flush();
        Ok(state)
    }

    fn enter(&mut self, state: State) {
        self.eval.state.clone_from(&state);
        self.states.push(state);
    }

    /// The set a conjunct of an invariant confines each variable to.
    fn typing(&self) -> Outcome<Vec<(TermId, bool)>> {
        let system = self.eval.system;
        let mut found = vec![None; system.vars.len()];
        let mut pending: Vec<TermId> = system
            .invariants
            .iter()
            .rev()
            .map(|invariant| invariant.holds)
            .collect();
        while let Some(id) = pending.pop() {
            let (x, set, subsets) = match system.terms.get(id) {
                Some(Term::And(items)) => {
                    pending.extend(items.iter().rev());
                    continue;
                }
                Some(Term::Member(x, set)) => (*x, *set, false),
                Some(Term::Subset(x, set)) => (*x, *set, true),
                _ => continue,
            };
            if let Some(Term::Read {
                var,
                frame: Frame::Current,
            }) = system.terms.get(x)
                && let Some(slot) = usize::try_from(var.0).ok().and_then(|at| found.get_mut(at))
                && slot.is_none()
            {
                *slot = Some((set, subsets));
            }
        }
        system
            .vars
            .iter()
            .zip(found)
            .map(|(var, found)| {
                found.ok_or_else(|| {
                    format!(
                        "induction without a type conjunct `{} \\in ...` in an invariant",
                        var.name
                    )
                })
            })
            .collect()
    }
}

fn integers(eval: &Eval<'_>, domain: TermId) -> Option<Infinite> {
    match eval.system.terms.get(domain) {
        Some(Term::Infinite(set @ (Infinite::Nat | Infinite::Int))) => Some(*set),
        _ => None,
    }
}

/// Existentially close the entire guard, including finite choices
/// dependent on an earlier integer. Only the transition uses the updates.
fn available(eval: &mut Eval<'_>, branch: &Branch, at: usize) -> Outcome<Name> {
    let Some(choice) = branch.choices.get(at) else {
        return eval.truth(branch.guard);
    };
    if let Some(set) = integers(eval, choice.domain) {
        return eval.integer_quantifier(choice.bind, set, false, |e| available(e, branch, at + 1));
    }
    let mut any = Script::truth(false);
    for elem in eval.members(choice.domain)? {
        let holds = eval.under(&elem.guard, |e| {
            e.with(choice.bind, elem.value, |e| available(e, branch, at + 1))
        })?;
        let here = eval.script.and(&elem.guard, &holds);
        any = eval.script.or(&any, &here);
    }
    Ok(any)
}

/// The questions whether a behavior of at most `bound` steps violates an
/// invariant, deadlocks (when the system asks) or fails to evaluate.
///
/// # Errors
///
/// A description of the construct that has no encoding.
pub fn bounded(system: &System, bound: u32) -> Result<Obligations, String> {
    bounded_filtered(system, bound, |_, _| true, |_, _| true)
}

/// Selects initial branches at step zero and next branches by the step
/// they enter. The second callback selects state invariants by depth.
/// Both callbacks receive a zero-based index in the lowered system.
/// Branch selection never narrows the deadlock test. A passing answer
/// covers only the retained prefixes and selected invariants.
///
/// `bounded_filtered(system, bound, |_, _| true, |_, _| true)` is
/// equivalent to [`bounded`].
///
/// # Errors
///
/// As [`bounded`], or when no initial branch was selected.
pub fn bounded_filtered(
    system: &System,
    bound: u32,
    mut transition: impl FnMut(usize, usize) -> bool,
    mut invariant: impl FnMut(usize, usize) -> bool,
) -> Result<Obligations, String> {
    let mut unroll = Unroll::new(system);
    unroll.assumptions()?;
    let first = unroll.initial(|i| transition(0, i))?;
    unroll.enter(first);
    let bound = usize::try_from(bound).map_err(|_| "a bound out of range")?;
    for step in 0..=bound {
        unroll.invariants(step, |i| invariant(step, i))?;
        if step == bound && !system.check_deadlock {
            break;
        }
        let reached = unroll.constraints()?;
        let mut selected = false;
        let (instances, stuck) = unroll.successors(&reached, |i| {
            let keep = step == bound || transition(step + 1, i);
            selected |= keep;
            keep
        })?;
        unroll.ask_faults(step);
        if let Some(stuck) = stuck {
            unroll.ask(&stuck, Question::Deadlock, step);
        }
        // With no selected branch there is no longer prefix to check.
        if step == bound || !selected {
            break;
        }
        let next = unroll.transition(instances)?;
        unroll.enter(next);
    }
    Ok(unroll.done())
}

/// The base and step of induction on the conjunction of the invariants: the
/// initial states satisfy it, and no step leaves it. When the system asks
/// about deadlock, the step also asks whether a state satisfying them can
/// have no successor.
///
/// # Errors
///
/// A description of the construct that has no encoding, or of the variable
/// without a type conjunct.
pub fn induction(system: &System) -> Result<[Obligations; 2], String> {
    let mut base = Unroll::new(system);
    base.assumptions()?;
    let first = base.initial(|_| true)?;
    base.enter(first);
    base.invariants(0, |_| true)?;

    let mut step = Unroll::new(system);
    step.assumptions()?;
    let sets = step.typing()?;
    let mut state = Vec::new();
    for (set, subsets) in sets {
        let (value, valid) = if subsets {
            step.subset_of(set)?
        } else {
            step.fresh(set)?
        };
        step.eval.script.assert(&valid);
        state.push(Rc::new(value));
    }
    step.enter(state);
    let mut assumed = step.constraints()?;
    for invariant in &system.invariants {
        let outer = std::mem::replace(&mut step.eval.path, assumed.clone());
        let holds = step.predicate(invariant);
        step.eval.path = outer;
        assumed = step.eval.script.and(&assumed, &holds?);
    }
    step.ask_faults(0);
    let (instances, stuck) = step.successors(&assumed, |_| true)?;
    step.ask_faults(0);
    if let Some(stuck) = stuck {
        step.ask(&stuck, Question::Deadlock, 0);
    }
    let next = step.transition(instances)?;
    step.enter(next);
    step.invariants(1, |_| true)?;
    Ok([base.done(), step.done()])
}
