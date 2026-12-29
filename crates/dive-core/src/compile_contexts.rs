//! When two `INSTANCE` substitutions in force mean the same.
//!
//! A recursion that passes through an instance binds the instance's
//! declarations again at each call: `B(n) == I!Get(n - 1)`, where `Get`
//! reaches `B`, binds `y` once more for `I == INSTANCE In WITH y <- x`. The
//! function compiled for `B` serves the inner call only if both bindings are
//! seen to be one, so [`Compiler::context`] identifies them by what they
//! bind, not by where they were made.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use dive_ir::{Arg, ConstId, DeclId, DefId, DefScope, Expr, ExprId, OpRef, SubstBinding};

use super::{Compiler, ConstBinding};
use crate::Error;
use crate::plan::P;

/// How deep a recursive definition may be compiled inside itself, each time
/// under other substitutions, before it is refused.
const MAX_NESTED_CONTEXTS: usize = 32;

/// A bound expression or operator.
type Source = Result<ExprId, OpRef>;

/// What one substitution binds its declaration to.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Bound {
    /// An expression or an operator: what is bound, the environment if it
    /// reads one, and the substituted declarations it reads with what each
    /// is bound to around the instance.
    Source(Source, Option<usize>, Vec<(DeclId, Option<u32>)>),
    /// A value of the role.
    Value(P),
}

/// What evaluating an expression reads besides the state.
#[derive(Debug, Default)]
struct Reads {
    /// The substituted declarations, also those its definitions read.
    decls: BTreeSet<DeclId>,
    /// The lowest slot it reads of the frame around the instance.
    slot: Option<u32>,
    /// Whether it reads a frame further out.
    outer: bool,
}

/// The substitutions and contexts seen so far.
#[derive(Default)]
pub(super) struct Contexts {
    bound: HashMap<Bound, u32>,
    in_force: HashMap<Vec<(DeclId, u32)>, u32>,
    reads: HashMap<Source, Rc<Reads>>,
    /// The definitions [`Compiler::nest`] refused.
    endless: BTreeSet<DefId>,
}

/// The number of `key`, a new one if it has none.
fn number<K: std::hash::Hash + Eq>(numbers: &mut HashMap<K, u32>, key: K) -> u32 {
    let next = u32::try_from(numbers.len()).unwrap_or(u32::MAX);
    *numbers.entry(key).or_insert(next)
}

/// The expressions and definitions a binding still has to be followed into.
#[derive(Default)]
struct Walk {
    reads: Reads,
    seen: BTreeSet<DefId>,
    /// Each expression, with the nesting of its frame below the one around
    /// the instance, or `None` in a definition with a frame of its own.
    todo: Vec<(ExprId, Option<u32>)>,
}

impl Walk {
    fn local(&mut self, local: dive_ir::LocalRef, level: Option<u32>) {
        match level.map(|level| local.up.cmp(&level)) {
            Some(Ordering::Equal) => {
                let slot = local.slot.0;
                self.reads.slot = Some(self.reads.slot.map_or(slot, |s| s.min(slot)));
            }
            Some(Ordering::Greater) => self.reads.outer = true,
            Some(Ordering::Less) | None => {}
        }
    }
}

impl Compiler<'_> {
    /// The substitutions in force: under equal numbers every declaration
    /// stands for the same. `None` without any.
    pub(super) fn context(&mut self) -> Option<u32> {
        if self.substs.is_empty() {
            return None;
        }
        // The innermost binding of a declaration is the last.
        let innermost: BTreeMap<DeclId, u32> =
            self.substs.iter().map(|s| (s.decl, s.bound)).collect();
        Some(number(
            &mut self.contexts.in_force,
            innermost.into_iter().collect(),
        ))
    }

    /// What `b`, one of the `bindings` of an instance evaluated in `env`,
    /// binds under the substitutions in force around the instance.
    pub(super) fn bound(&mut self, b: &SubstBinding, bindings: &[SubstBinding], env: usize) -> u32 {
        let source = match &b.value {
            Arg::Expr { expr, .. } => Ok(*expr),
            Arg::Op { op, .. } => Err(op.clone()),
        };
        let reads = self.binding_reads(&source);
        let around = reads
            .decls
            .iter()
            .map(|&decl| {
                let innermost = self.substs.iter().rev().find(|s| s.decl == decl);
                (decl, innermost.map(|s| s.bound))
            })
            .collect();
        // Where the instance is the whole of a top-level definition, all it
        // can read of the frame is parameters: its own binders use the
        // other slots.
        let def = self.ir.def(self.envs[env].def);
        let whole = def.scope == DefScope::TopLevel
            && matches!(&self.ir.node(def.body).expr,
                Expr::Subst { bindings: own, .. } if **own == *bindings);
        let parameter = reads
            .slot
            .is_some_and(|slot| (slot as usize) < def.params.len());
        let frame = (!whole || reads.outer || parameter).then_some(env);
        number(
            &mut self.contexts.bound,
            Bound::Source(source, frame, around),
        )
    }

    /// What a substitution of a role binds: a value, or a source evaluated in
    /// the environment `env` of its own.
    pub(super) fn role_bound(&mut self, value: &Result<Arg, P>, env: usize) -> u32 {
        let bound = match value {
            Ok(Arg::Expr { expr, .. }) => Bound::Source(Ok(*expr), Some(env), Vec::new()),
            Ok(Arg::Op { op, .. }) => Bound::Source(Err(op.clone()), Some(env), Vec::new()),
            Err(p) => Bound::Value(*p),
        };
        number(&mut self.contexts.bound, bound)
    }

    /// Whether the operator `op` reads the frame it is written in, or one
    /// further out.
    pub(super) fn reads_frame(&mut self, op: &OpRef) -> bool {
        let reads = self.binding_reads(&Err(op.clone()));
        reads.outer || reads.slot.is_some()
    }

    fn binding_reads(&mut self, source: &Source) -> Rc<Reads> {
        if let Some(reads) = self.contexts.reads.get(source) {
            return Rc::clone(reads);
        }
        let mut walk = Walk::default();
        match source {
            Ok(expr) => walk.todo.push((*expr, Some(0))),
            Err(op) => self.operator_reads(op, Some(0), &mut walk),
        }
        while let Some((expr, level)) = walk.todo.pop() {
            let node = &self.ir.node(expr).expr;
            match node {
                Expr::SubstRef { decl, .. } => {
                    walk.reads.decls.insert(*decl);
                }
                Expr::Local(local) => walk.local(*local, level),
                Expr::Def(d) => self.definition_reads(*d, level, &mut walk),
                Expr::Const(c) => self.constant_reads(*c, &mut walk),
                Expr::Let { defs, .. } => {
                    for &d in defs {
                        self.definition_reads(d, level, &mut walk);
                    }
                }
                _ => {}
            }
            for op in node.op_refs() {
                self.operator_reads(op, level, &mut walk);
            }
            node.for_each_child(|child| walk.todo.push((child, level)));
        }
        let reads = Rc::new(walk.reads);
        self.contexts
            .reads
            .insert(source.clone(), Rc::clone(&reads));
        reads
    }

    fn operator_reads(&self, op: &OpRef, level: Option<u32>, walk: &mut Walk) {
        match op {
            OpRef::Def(d) => self.definition_reads(*d, level, walk),
            OpRef::Param(local) => walk.local(*local, level),
            OpRef::Const(c) => self.constant_reads(*c, walk),
            OpRef::Subst(decl) => {
                walk.reads.decls.insert(*decl);
            }
            OpRef::Std(_) | OpRef::Builtin(_) | OpRef::Unbound(_) => {}
        }
    }

    fn constant_reads(&self, c: ConstId, walk: &mut Walk) {
        if let Some(Some(ConstBinding::Def(d))) = self.h.constants.get(c.index()) {
            self.definition_reads(*d, None, walk);
        }
    }

    fn definition_reads(&self, d: DefId, level: Option<u32>, walk: &mut Walk) {
        let d = self.redirect(d);
        let def = self.ir.def(d);
        if def.std.is_some() || !walk.seen.insert(d) {
            return;
        }
        // An instance is evaluated in a top-level frame wherever `level`
        // matters, so a definition's depth is its nesting below that frame.
        let level = level.filter(|_| def.scope != DefScope::TopLevel);
        walk.todo.push((def.body, level.map(|_| def.depth)));
    }

    /// Refuses to compile the recursive definition `d` inside itself without
    /// end, when no two of its calls have the same context.
    pub(super) fn nest(&mut self, d: DefId) -> Result<(), Error> {
        let nested = || self.lifts.iter().filter(|l| l.def == d).count();
        if self.contexts.endless.contains(&d) || nested() >= MAX_NESTED_CONTEXTS {
            self.contexts.endless.insert(d);
            return Err(Error::unsupported(format!(
                "a recursion of {} through an INSTANCE that substitutes something else at each call",
                self.ir.def(d).name
            )));
        }
        Ok(())
    }
}
