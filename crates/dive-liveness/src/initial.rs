//! The state predicates of temporal properties on the initial states.
//!
//! TLC enumerates Init, checking the invariants, and stops at the first
//! initial state that violates one. It then asks, for each state it queued and
//! each initial node of each property's tableau, whether the state satisfies
//! the node, and evaluates the node's state predicates until one has the wrong
//! value. An evaluation error there ends the check ahead of the violation, a
//! deadlock and everything later. TLC then enumerates the initial states again
//! to describe the error, and ends with another one when a later queued state
//! has one too. The operand of an outer `[]<>` or `<>[]` and fairness are not
//! in the tableau, so they are first evaluated when a state is expanded.
//!
//! The order of the predicates in a node comes from TLC's tableau construction
//! and is not followed here. A node counts as an error only when no predicate
//! in it has the wrong value, so that every order meets the error.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use dive_eval::{ErrorClass, EvalError, St};
use dive_model::{InitialViolation, Model, Pred};
use dive_value::Value;

use crate::formula::{self, Atom, AtomKind, Formula, Limits, Literal, Node};
use crate::plan::{self, AtomError, AtomTest, PredicateAtom};

/// What the temporal properties do on the initial states.
#[derive(Debug)]
#[non_exhaustive]
pub enum InitialEvent {
    /// No predicate is known to end the check.
    Clear,
    /// TLC ends the check at a predicate.
    Error(InitialError),
    /// The initial states ([`Model::initial_queue`]) or a property cannot be
    /// followed.
    Unknown,
}

/// An evaluation error of a temporal property on an initial state.
#[derive(Debug)]
pub struct InitialError {
    /// The first error, or the predicate's non-Boolean value.
    pub error: EvalError,
    /// The initial state it is on.
    pub state: Arc<[Option<Value>]>,
    /// Whether TLC reports it as a failure of the initial state (2102) and
    /// not as the error it is (1000).
    pub initial_state: bool,
    /// Whether it also meets an error on a later state, which it reports
    /// while it describes the first (2103).
    pub repeated: bool,
    /// Initial states generated.
    pub generated: usize,
    /// Distinct initial states.
    pub distinct: usize,
    /// The violation at which the enumeration of the initial states ended.
    /// TLC prints its state beside an error it reports as 1000.
    pub violation: Option<InitialViolation>,
}

/// TLC's first event in the temporal properties of `model` on its initial
/// states. `poll` runs once per state and may interrupt.
///
/// ```
/// # fn ask(model: &dive_model::Model) -> Result<(), dive_eval::EvalError> {
/// use dive_liveness::{formula::Limits, initial};
///
/// let event = initial::first_event(model, Limits::default(), &mut || Ok(()))?;
/// if matches!(event, initial::InitialEvent::Clear) {
///     // The check's own ending comes first.
/// }
/// # Ok(())
/// # }
/// ```
///
/// # Errors
/// An interruption, or `poll`'s error.
pub fn first_event(
    model: &Model,
    limits: Limits,
    poll: &mut dyn FnMut() -> Result<(), EvalError>,
) -> Result<InitialEvent, EvalError> {
    let mut properties = Vec::with_capacity(model.implied_temporals.len());
    for property in &model.implied_temporals {
        let Some(property) = Property::new(model, &property.pred, limits) else {
            return Ok(InitialEvent::Unknown);
        };
        properties.push(property);
    }
    // TLC joins the violations, and builds no tableau for a constant.
    if properties.iter().any(|property| property.fails) {
        return Ok(InitialEvent::Clear);
    }
    let Some(queue) = model.initial_queue(poll)? else {
        return Ok(InitialEvent::Unknown);
    };
    let mut found: Option<InitialError> = None;
    for state in &queue.queued {
        poll()?;
        let here = St::state(state.clone());
        let Err(failed) = properties
            .iter()
            .try_for_each(|property| property.evaluate(model, &here))
        else {
            continue;
        };
        let not_boolean = matches!(failed, AtomError::NonBoolean(_));
        let error = failed.into_error();
        match error.class() {
            ErrorClass::Eval => {}
            ErrorClass::Unsupported => return Ok(InitialEvent::Unknown),
            _ => return Err(error),
        }
        if let Some(first) = &mut found {
            first.repeated = true;
            break;
        }
        found = Some(InitialError {
            initial_state: not_boolean || !error.is_eval_exception(),
            error,
            state: state.clone(),
            repeated: false,
            generated: queue.generated,
            distinct: queue.distinct,
            violation: queue.violation.clone(),
        });
    }
    Ok(found.map_or(InitialEvent::Clear, InitialEvent::Error))
}

/// The violation of one property, with the state predicates TLC keeps whole.
struct Property {
    atoms: Vec<PredicateAtom>,
    /// The planner's formula.
    nodes: Vec<Node>,
    /// The nodes that are one predicate to TLC, by the atom that stands for
    /// them in `initial`.
    whole: BTreeMap<usize, usize>,
    /// Whether the violation simplifies to `TRUE`.
    fails: bool,
    /// The state predicates of each initial node.
    initial: BTreeSet<Vec<Literal>>,
}

impl Property {
    fn new(model: &Model, pred: &Pred, limits: Limits) -> Option<Self> {
        let plan = plan::lower_violation(model, pred, limits).ok()?;
        let nodes = plan.formula.nodes().to_vec();
        let root = plan.formula.root();
        let (read, whole) = whole_predicates(&nodes, root, &plan.atoms);
        let (read, root) = simplified(&read, root);
        let fails = matches!(read[root], Node::Bool(true));
        let formula = Formula::new(read, root).ok()?;
        Some(Self {
            fails,
            initial: formula::initial_literals(&formula, limits).ok()?,
            atoms: plan.atoms,
            nodes,
            whole,
        })
    }

    /// The error TLC meets in the initial nodes in every order of their
    /// predicates.
    fn evaluate(&self, model: &Model, state: &St) -> Result<(), AtomError> {
        let mut values: Vec<Option<bool>> = vec![None; self.atoms.len()];
        for node in &self.initial {
            let mut failed: Option<AtomError> = None;
            let mut decided = false;
            for literal in node {
                let index = literal.atom.index;
                let value = match (values[index], self.whole.get(&index)) {
                    (Some(value), _) => Ok(value),
                    (None, Some(node)) => self.holds(model, state, *node),
                    (None, None) => self.atoms[index].evaluate_detailed(model, state),
                };
                match value {
                    Ok(value) => {
                        values[index] = Some(value);
                        if value != literal.positive {
                            decided = true;
                            break;
                        }
                    }
                    Err(error) if error.class() == ErrorClass::Eval => {
                        failed.get_or_insert(error);
                    }
                    // What cannot be evaluated here may be the wrong value.
                    Err(error) => return Err(error),
                }
            }
            if let Some(error) = failed.filter(|_| !decided) {
                return Err(error);
            }
        }
        Ok(())
    }

    /// Evaluates a state predicate's operands in order until one decides it.
    fn holds(&self, model: &Model, state: &St, node: usize) -> Result<bool, AtomError> {
        Ok(match &self.nodes[node] {
            Node::Bool(value) => *value,
            Node::Atom(atom) => self.atoms[atom.index].evaluate_detailed(model, state)?,
            Node::Not(inner) => !self.holds(model, state, *inner)?,
            Node::And(items) => {
                for item in items {
                    if !self.holds(model, state, *item)? {
                        return Ok(false);
                    }
                }
                true
            }
            Node::Or(items) => {
                for item in items {
                    if self.holds(model, state, *item)? {
                        return Ok(true);
                    }
                }
                false
            }
            // `whole_predicates` takes no temporal node.
            Node::Always(_) | Node::Eventually(_) => {
                return Err(EvalError::general("a temporal operator in a state predicate").into());
            }
        })
    }
}

/// `nodes` with each largest state-level subformula that contains `ENABLED`
/// as one atom, and those subformulas.
///
/// The planner gives `ENABLED` an atom of its own and so takes the formula
/// around it apart. TLC keeps a state-level formula whole. The first atom of
/// the subformula stands for it.
fn whole_predicates(
    nodes: &[Node],
    root: usize,
    atoms: &[PredicateAtom],
) -> (Vec<Node>, BTreeMap<usize, usize>) {
    // For a state-level node: its first atom, and whether it has `ENABLED`.
    let mut state: Vec<Option<(Option<usize>, bool)>> = Vec::with_capacity(nodes.len());
    let mut outermost = vec![false; nodes.len()];
    outermost[root] = true;
    for node in nodes {
        let level = match node {
            Node::Bool(_) => Some((None, false)),
            Node::Atom(atom) if atom.kind == AtomKind::State => Some((
                Some(atom.index),
                !matches!(atoms[atom.index].test, AtomTest::Predicate),
            )),
            Node::Atom(_) | Node::Always(_) | Node::Eventually(_) => None,
            Node::Not(inner) => state[*inner],
            Node::And(items) | Node::Or(items) => {
                items.iter().try_fold((None, false), |found, item| {
                    let (first, enabled) = state[*item]?;
                    let first = [found.0, first].into_iter().flatten().min();
                    Some((first, found.1 || enabled))
                })
            }
        };
        if level.is_none() {
            match node {
                Node::Bool(_) | Node::Atom(_) => {}
                Node::Not(inner) | Node::Always(inner) | Node::Eventually(inner) => {
                    outermost[*inner] = true;
                }
                Node::And(items) | Node::Or(items) => {
                    for item in items {
                        outermost[*item] = true;
                    }
                }
            }
        }
        state.push(level);
    }
    let mut read = nodes.to_vec();
    let mut whole = BTreeMap::new();
    for (id, level) in state.into_iter().enumerate() {
        if let Some((Some(index), true)) = level
            && outermost[id]
        {
            read[id] = Node::Atom(Atom {
                kind: AtomKind::State,
                index,
            });
            whole.insert(index, id);
        }
    }
    (read, whole)
}

/// `nodes` and `root` as TLC simplifies them before it builds the tableau:
/// without constants in a conjunction or disjunction, and with `[][]F` and
/// `[]~<>~F` as `[]F`, and the same for `<>`.
fn simplified(nodes: &[Node], root: usize) -> (Vec<Node>, usize) {
    let mut read: Vec<Node> = Vec::with_capacity(nodes.len());
    // The node that stands for each one.
    let mut same: Vec<usize> = Vec::with_capacity(nodes.len());
    for (id, node) in nodes.iter().enumerate() {
        let mut stands = id;
        let node = match node {
            Node::Bool(_) | Node::Atom(_) => node.clone(),
            Node::Not(inner) => match read[same[*inner]] {
                Node::Bool(value) => Node::Bool(!value),
                Node::Not(twice) => {
                    stands = twice;
                    read[twice].clone()
                }
                _ => Node::Not(same[*inner]),
            },
            Node::Always(inner) | Node::Eventually(inner) => {
                let always = matches!(node, Node::Always(_));
                let inner = same[*inner];
                let (below, negated) = match read[inner] {
                    Node::Not(below) => (&read[below], true),
                    _ => (&read[inner], false),
                };
                let nested = match below {
                    Node::Always(_) => always != negated,
                    Node::Eventually(_) => always == negated,
                    _ => false,
                };
                if nested {
                    stands = inner;
                }
                if always {
                    Node::Always(inner)
                } else {
                    Node::Eventually(inner)
                }
            }
            Node::And(items) | Node::Or(items) => {
                let or = matches!(node, Node::Or(_));
                let constant = |item: &usize| match read[*item] {
                    Node::Bool(value) => Some(value),
                    _ => None,
                };
                let mut items: Vec<usize> = items.iter().map(|item| same[*item]).collect();
                if items.iter().any(|item| constant(item) == Some(or)) {
                    Node::Bool(or)
                } else {
                    items.retain(|item| constant(item).is_none());
                    match items.as_slice() {
                        [] => Node::Bool(!or),
                        [only] => {
                            stands = *only;
                            read[*only].clone()
                        }
                        _ if or => Node::Or(items),
                        _ => Node::And(items),
                    }
                }
            }
        };
        read.push(node);
        same.push(stands);
    }
    (read, same[root])
}
