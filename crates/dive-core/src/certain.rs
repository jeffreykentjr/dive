//! Expressions that no reading can make fail ([`dive_ir::certain`]).
//!
//! The compiler asks for the form of each source expression and keeps the
//! answer with the plan node it becomes. A node that no source expression
//! became counts as one that may fail, unless it only wraps another node or
//! replaces one, so a rewrite of the plan cannot claim more than its source.

use std::sync::Arc;

use dive_ir::ExprId;
use dive_ir::certain::{Binder, Constant, Kind, Limits, PassesOn, Rule, VALUE_DEPTH};

use crate::eval::Machine;
use crate::handle::{Handle, Tag};
use crate::node;
use crate::plan::{Code, Node, P};

/// Knows the constant parts of a specification: the expressions that read no
/// variable and no name bound outside them.
pub trait ConstantParts: std::fmt::Debug + Send + Sync {
    /// What is known of `e`, an expression of [`crate::compile::Handoff::ir`]. The
    /// answer for an expression does not change.
    fn constant_part(&self, e: ExprId) -> Constant;
}

/// What the plan keeps about its nodes.
#[derive(Clone, Debug, Default)]
pub struct Table {
    /// By node; shorter than the plan where the last nodes have no entry.
    entries: Vec<Option<Box<Entry>>>,
    parts: Option<Arc<dyn ConstantParts>>,
}

#[derive(Clone, Debug)]
struct Entry {
    /// The expressions that became the node, from the innermost: the body of
    /// `F` before the use `F(2)`. One that is a constant part decides.
    sources: Vec<ExprId>,
    /// Whether one of them has an effect.
    impure: bool,
    /// Whether each of them passes on what an open operand's error says.
    passes_on: bool,
    step: Step,
}

/// What the compiler notes of a source expression beside its form.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Source {
    pub(crate) e: ExprId,
    pub(crate) impure: bool,
    pub(crate) passes_on: PassesOn,
}

/// One level of a node's source, with the operands as nodes.
#[derive(Clone, Debug)]
pub(crate) enum Step {
    MayFail,
    /// A name for what the node or its body holds.
    Wraps(P),
    /// A stored value: a variable, or a name bound in the plan.
    Held,
    Is(Kind),
    Of(Rule, Box<[P]>),
    /// The domains with their slots, and the body.
    Each(Binder, Box<[(P, Box<[u32]>)]>, P),
    Field(P, usize),
}

impl Table {
    /// An empty table that asks `parts` about constant parts.
    pub(crate) fn new(parts: Option<Arc<dyn ConstantParts>>) -> Self {
        Self {
            entries: Vec::new(),
            parts,
        }
    }

    pub(crate) fn has(&self, p: P) -> bool {
        self.entry(p).is_some()
    }

    /// Whether the node has an effect. One that no source expression became
    /// counts as one that has.
    pub(crate) fn impure(&self, p: P) -> bool {
        self.entry(p).is_none_or(|entry| entry.impure)
    }

    /// Whether every source of the node passes on what the error of an open
    /// operand says of its value ([`dive_ir::certain::passes_on`]).
    pub(crate) fn passes_on(&self, p: P) -> bool {
        self.entry(p).is_some_and(|entry| entry.passes_on)
    }

    /// The nodes of the operands of `source`, a form with a [`Rule`].
    #[must_use]
    pub fn operands(&self, source: ExprId) -> Option<&[P]> {
        let kept = self.entries.iter().flatten();
        match &kept
            .into_iter()
            .find(|entry| entry.sources[0] == source)?
            .step
        {
            Step::Of(_, parts) => Some(parts),
            _ => None,
        }
    }

    /// The node `new` has the value of `old`, whose source it takes over.
    pub(crate) fn replaced(&mut self, old: P, new: P) {
        if !self.has(new)
            && let Some(entry) = self.entry(old).cloned()
        {
            self.insert(new, entry);
        }
    }

    fn entry(&self, p: P) -> Option<&Entry> {
        self.entries.get(p as usize)?.as_deref()
    }

    /// Notes that `source` too became the node `p`, which has an entry. If the
    /// form of `source` proves nothing, neither does the entry.
    pub(crate) fn also(&mut self, p: P, source: Source, proven: bool) {
        if let Some(Some(entry)) = self.entries.get_mut(p as usize) {
            if !entry.sources.contains(&source.e) {
                entry.sources.push(source.e);
            }
            entry.impure |= source.impure;
            // The body of the callee is a source of its own.
            entry.passes_on &= source.passes_on != PassesOn::No;
            if !proven {
                entry.step = Step::MayFail;
            }
        }
    }

    /// Keeps `step` for the node `p`, which `source` became. `called` says that
    /// the node calls an operator with a definition.
    pub(crate) fn keep(&mut self, p: P, source: Source, called: bool, step: Step) {
        let entry = Entry {
            sources: vec![source.e],
            impure: source.impure,
            passes_on: match source.passes_on {
                PassesOn::No => false,
                PassesOn::Yes => true,
                PassesOn::Callee => called,
            },
            step,
        };
        self.insert(p, entry);
    }

    fn insert(&mut self, p: P, entry: Entry) {
        let at = p as usize;
        if self.entries.len() <= at {
            self.entries.resize_with(at + 1, || None);
        }
        self.entries[at] = Some(Box::new(entry));
    }
}

impl Machine {
    /// The kind of the value of a node that has one under every reading. Only
    /// the forms known to do so count; every other one may fail.
    #[must_use]
    pub fn certain_kind(&self, code: &Code, p: P) -> Option<Kind> {
        let mut walk = Walk {
            machine: self,
            code,
            bound: Vec::new(),
            limits: Limits::default(),
        };
        walk.kind(p)
    }
}

struct Walk<'a> {
    machine: &'a Machine,
    code: &'a Code,
    /// The slots bound inside the expression, with the kind of their values.
    bound: Vec<(u32, Kind)>,
    limits: Limits,
}

impl Walk<'_> {
    fn kind(&mut self, p: P) -> Option<Kind> {
        let table = &self.code.certain;
        let Some(entry) = table.entry(p) else {
            // A wrapper added around a node has the value of that node.
            return match self.code.nodes.get(p as usize)? {
                Node::Lazy { body, .. }
                | Node::Scope { body, .. }
                | Node::Memo { body, .. }
                | Node::Spec(body) => self.kind(*body),
                _ => None,
            };
        };
        if let Some(parts) = &table.parts {
            for &source in &entry.sources {
                match parts.constant_part(source) {
                    Constant::Is(kind) => return Some(kind),
                    Constant::MayFail => return None,
                    Constant::No => {}
                }
            }
        }
        match &entry.step {
            Step::MayFail => None,
            Step::Wraps(body) => self.kind(*body),
            Step::Held => self.held(p),
            Step::Is(kind) => Some(*kind),
            Step::Of(rule, parts) => {
                self.limits.enter()?;
                let kinds = self.kinds(parts)?;
                self.limits.leave();
                rule.value(&kinds)
            }
            Step::Each(binder, domains, body) => {
                self.limits.enter()?;
                let outer = self.bound.len();
                let mut inner = Vec::new();
                let mut kinds = Vec::with_capacity(domains.len());
                for (domain, slots) in domains {
                    let domain = self.kind(*domain)?;
                    let element = binder.element(domain)?;
                    kinds.push(domain);
                    inner.extend(slots.iter().map(|&slot| (slot, element)));
                }
                self.bound.extend(inner);
                let body = self.kind(*body)?;
                self.bound.truncate(outer);
                self.limits.leave();
                binder.value(&kinds, body)
            }
            Step::Field(record, at) => {
                let Step::Of(Rule::Holding, fields) = &table.entry(*record)?.step else {
                    return None;
                };
                self.limits.enter()?;
                let kinds = self.kinds(fields)?;
                self.limits.leave();
                kinds.get(*at).copied()
            }
        }
    }

    fn kinds(&mut self, parts: &[P]) -> Option<Vec<Kind>> {
        parts.iter().map(|&part| self.kind(part)).collect()
    }

    /// The kind of the stored value the node `p` reads.
    fn held(&mut self, p: P) -> Option<Kind> {
        let machine = self.machine;
        let value = match self.code.nodes.get(p as usize)? {
            Node::Const(value) => *value,
            Node::Slot(slot) => {
                if let Some(&(_, kind)) = self.bound.iter().rfind(|(bound, _)| bound == slot) {
                    return Some(kind);
                }
                machine.slot(*slot)
            }
            Node::Var(i) => *machine.s0.get(usize::from(*i))?,
            Node::Primed(i) => *machine.s1.get(usize::from(*i))?,
            _ => return None,
        };
        self.value(value, VALUE_DEPTH)
    }

    /// The kind of a value all of whose comparisons have a value or are open:
    /// it holds no typed model value and no expression.
    fn value(&mut self, value: Handle, depth: u32) -> Option<Kind> {
        let depth = depth.checked_sub(1)?;
        match value.tag() {
            Tag::Int => return Some(Kind::Int),
            Tag::Bool => return Some(Kind::Bool),
            Tag::Str => return Some(Kind::Atom),
            Tag::Model => {
                let typed = crate::compare::mv_type(&self.machine.heap, value).is_some();
                return (!typed).then_some(Kind::Atom);
            }
            Tag::Empty => return None,
            Tag::Persistent | Tag::Transient => {}
        }
        let view = self.machine.heap.view(value);
        match view.kind {
            node::Kind::BigInt => return Some(Kind::Int),
            node::Kind::Nat | node::Kind::Int => return Some(Kind::Set),
            node::Kind::Interval => return Some(Kind::Ints),
            node::Kind::Fcn => self.limits.read(view.data.len() / 2)?,
            node::Kind::Set | node::Kind::SetEnum | node::Kind::IntFcn => {
                self.limits.read(view.data.len())?;
            }
            _ => {}
        }
        let mut parts = Vec::with_capacity(view.data.len());
        for &part in view.data {
            parts.push(self.value(part, depth)?);
        }
        match view.kind {
            node::Kind::Set | node::Kind::SetEnum => Some(Kind::listing(&parts)),
            node::Kind::IntFcn | node::Kind::Fcn => Some(Kind::holding(&parts)),
            node::Kind::Subset | node::Kind::Product | node::Kind::FcnSet => Kind::composed(&parts),
            node::Kind::SeqSet => Kind::composed(&parts).map(|_| Kind::Composed),
            // The names of the fields come first.
            node::Kind::RecSet => Kind::composed(&parts[parts.len() / 2..]),
            _ => None,
        }
    }
}
