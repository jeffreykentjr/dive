//! What an `ENABLED` asks about.
//!
//! `ENABLED A` binds the next state of the variables of the module it is
//! written in. In an instance with `x <- n` and `y <- s`, those are two
//! unknowns, and a consumer can write them as `n'` and `s'`: no other `n'` is
//! read inside the `ENABLED`, and nothing outside reads these. That holds as
//! long as no two declarations that the question reads are one variable of
//! the root module. What the specification holds elsewhere does not matter.

use std::collections::BTreeSet;

use crate::{
    Arg, BuiltinOp, DeclId, DefId, DefScope, Expr, ExprId, Ir, Level, LocalRef, OpRef, Slot,
    SlotKind, VarId,
};

/// What an `ENABLED` reads of the scope around it ([`Ir::question`]).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Question {
    /// The declarations of the module it is written in, in either state.
    pub reads: BTreeSet<DeclId>,
    /// The variables of the root module that it names directly, in either
    /// state: an instance binds a declaration of the same name to them.
    pub vars: BTreeSet<VarId>,
    /// The parameters of the definitions around it, each with its definition.
    /// An argument can hold an action, so a consumer must know it.
    pub parameters: BTreeSet<(DefId, Slot)>,
}

/// A tree still to be read.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Visit {
    tree: ExprId,
    /// The definition whose names it reads.
    within: Option<DefId>,
    /// The declarations that an instance inside the question binds.
    bound: BTreeSet<DeclId>,
}

impl Ir {
    /// What the action of an `ENABLED`, written in the definition `within`,
    /// reads of its surroundings; `asked` is the action and its subscript if
    /// it has one. `None` for a question that cannot be told apart from them:
    /// it reads an operator that an instance or the configuration gives, a
    /// `LET` value from outside that is not constant, or it has an `ENABLED`
    /// or `\cdot` of its own.
    ///
    /// ```
    /// # fn example(ir: &dive_ir::Ir, action: dive_ir::ExprId, within: dive_ir::DefId) {
    /// if let Some(question) = ir.question(&[action], Some(within)) {
    ///     assert!(question.reads.len() <= ir.decls().len());
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn question(&self, asked: &[ExprId], within: Option<DefId>) -> Option<Question> {
        let outside: BTreeSet<DefId> =
            std::iter::successors(within.map(|def| self.framed(def)), |def| self.around(*def))
                .collect();
        let mut question = Question::default();
        let mut written = BTreeSet::new();
        let mut named = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut stack: Vec<Visit> = asked
            .iter()
            .map(|&tree| Visit {
                tree,
                within,
                bound: BTreeSet::new(),
            })
            .collect();
        while let Some(at) = stack.pop() {
            if !seen.insert(at.clone()) {
                continue;
            }
            let expr = &self.exprs.get(at.tree.index())?.expr;
            let mut used = Vec::new();
            match expr {
                Expr::Enabled(_) | Expr::Cdot(..) => return None,
                Expr::Var { var, .. } => {
                    question.vars.insert(*var);
                }
                Expr::SubstRef { decl, .. } => {
                    if !at.bound.contains(decl) {
                        question.reads.insert(*decl);
                    }
                }
                Expr::Local(local) => {
                    let (frame, kind) = self.slot(*local, at.within)?;
                    match kind {
                        SlotKind::LetValue(value) => {
                            named.insert(*value);
                        }
                        SlotKind::Param if outside.contains(&frame) => {
                            question.parameters.insert((frame, local.slot));
                        }
                        SlotKind::FcnName if outside.contains(&frame) => return None,
                        SlotKind::Bound | SlotKind::Param | SlotKind::FcnName => {}
                    }
                }
                Expr::Def(def) => used.push(*def),
                Expr::Let { defs, .. } => {
                    written.extend(defs.iter().copied());
                    used.extend(defs.iter().copied());
                }
                Expr::Builtin { op, .. } if !plain(*op) => return None,
                Expr::Subst { bindings, body } => {
                    let mut bound = at.bound.clone();
                    for binding in bindings {
                        bound.insert(binding.decl);
                        match &binding.value {
                            Arg::Expr { expr, .. } => stack.push(Visit {
                                tree: *expr,
                                ..at.clone()
                            }),
                            Arg::Op { .. } => return None,
                        }
                    }
                    stack.push(Visit {
                        tree: *body,
                        within: at.within,
                        bound,
                    });
                    continue;
                }
                _ => {}
            }
            for op in expr.op_refs() {
                match op {
                    OpRef::Def(def) => used.push(*def),
                    OpRef::Std(_) => {}
                    OpRef::Builtin(op) if plain(*op) => {}
                    OpRef::Param(local)
                        if self
                            .slot(*local, at.within)
                            .is_some_and(|(frame, _)| !outside.contains(&frame)) => {}
                    _ => return None,
                }
            }
            for def in used {
                let body = self.defs.get(def.index())?;
                // A Java override's body is never evaluated.
                if body.std.is_none() {
                    stack.push(Visit {
                        tree: body.body,
                        within: Some(def),
                        bound: at.bound.clone(),
                    });
                }
            }
            expr.for_each_child(|tree| stack.push(Visit { tree, ..at.clone() }));
        }
        named
            .difference(&written)
            .all(|value| self.constant_tree(self.defs[value.index()].body))
            .then_some(question)
    }

    /// Whether the tree at `e` and every definition it uses are constant and
    /// read no name of a scope around them.
    #[must_use]
    pub fn constant_tree(&self, e: ExprId) -> bool {
        self.fixed_value(e).is_some() && {
            let mut stack = vec![e];
            let mut names = false;
            while let Some(e) = stack.pop() {
                let node = &self.exprs[e.index()];
                names |= node.level != Level::Constant
                    || matches!(node.expr, Expr::Local(_) | Expr::Let { .. })
                    || node
                        .expr
                        .op_refs()
                        .iter()
                        .any(|op| matches!(op, OpRef::Param(_)) || self.is_nested(op));
                node.expr.for_each_child(|child| stack.push(child));
            }
            !names
        }
    }

    /// Whether `op` is a `LAMBDA` or an operator of a `LET`.
    fn is_nested(&self, op: &OpRef) -> bool {
        matches!(op, OpRef::Def(def) if self.defs[def.index()].scope != DefScope::TopLevel)
    }

    /// The definition whose frame holds the names `def` reads: a `LET` value
    /// reads those of the definition it is written in.
    pub(crate) fn framed(&self, mut def: DefId) -> DefId {
        while let DefScope::LetValue { parent, .. } = self.defs[def.index()].scope {
            def = parent;
        }
        def
    }

    /// The definition whose frame is around the one of `def`.
    pub(crate) fn around(&self, def: DefId) -> Option<DefId> {
        match self.defs[self.framed(def).index()].scope {
            DefScope::Local { parent } | DefScope::Inline { parent } => Some(self.framed(parent)),
            _ => None,
        }
    }

    /// The definition whose frame holds `local`, read in `within`, and what
    /// the slot is.
    pub(crate) fn slot(
        &self,
        local: LocalRef,
        within: Option<DefId>,
    ) -> Option<(DefId, &SlotKind)> {
        let mut frame = self.framed(within?);
        for _ in 0..local.up {
            frame = self.around(frame)?;
        }
        let slot = self.defs[frame.index()].frame.get(local.slot.index())?;
        Some((frame, &slot.kind))
    }
}

/// Whether `op` has no next state of its own.
fn plain(op: BuiltinOp) -> bool {
    !matches!(op, BuiltinOp::Enabled | BuiltinOp::Cdot)
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "fixed test modules")]
mod tests {
    use crate::renaming::tests::lower;
    use crate::{Expr, Ir};

    /// The question of `Can` in `Inner`: the names it reads, and how many
    /// parameters.
    fn asked(name: &str, inner: &str) -> Option<(Vec<String>, usize)> {
        let root = "---- MODULE Outer ----\nVARIABLES x, y\n\
                    A == INSTANCE Inner WITH a <- x, b <- y\n====\n";
        let deep = "---- MODULE Deep ----\nVARIABLE d\nStep == d' = ~d\n====\n";
        let inner = format!("---- MODULE Inner ----\nVARIABLES a, b\n{inner}\n====\n");
        let modules = [("Outer", root), ("Inner", &inner), ("Deep", deep)];
        let ir: Ir = lower(&format!("question-{name}"), &modules);
        let (within, action) = (0..ir.defs.len()).find_map(|at| {
            let def = crate::DefId::from_index(at);
            let mut stack = vec![ir.def(def).body];
            while let Some(e) = stack.pop() {
                match ir.expr(e) {
                    Expr::Enabled(action) if ir.def(def).name.ends_with("Can") => {
                        return Some((def, *action));
                    }
                    expr => expr.for_each_child(|child| stack.push(child)),
                }
            }
            None
        })?;
        let question = ir.question(&[action], Some(within))?;
        let names = question
            .reads
            .iter()
            .map(|decl| ir.decl(*decl).name.clone());
        Some((names.collect(), question.parameters.len()))
    }

    #[test]
    fn a_question_reads_what_its_own_action_reads() {
        let names = |names: &[&str]| names.iter().map(|n| (*n).to_owned()).collect::<Vec<_>>();
        for (name, inner, expected) in [
            ("one", "Can == ENABLED (a' = 1)", Some((&["a"][..], 0))),
            (
                "through-a-definition",
                "Put(p) == a' = p\nCan == ENABLED Put(b')",
                Some((&["a", "b"][..], 0)),
            ),
            (
                "bound-names",
                "Can == \\E i \\in {1, 2} : ENABLED (\\E j \\in {1} : a' = i /\\ j = 1)",
                Some((&["a"][..], 0)),
            ),
            (
                "its-own-let",
                "Can == ENABLED (LET n == b' IN a' = n)",
                Some((&["a", "b"][..], 0)),
            ),
            (
                "an-instance-inside",
                "D == INSTANCE Deep WITH d <- a\nCan == ENABLED D!Step",
                Some((&["a"][..], 0)),
            ),
            (
                "a-parameter",
                "Can(p) == ENABLED (a' = 1 /\\ p)",
                Some((&["a"][..], 1)),
            ),
            (
                "a-let-around",
                "Can == LET n == a' IN ENABLED (b' = n)",
                None,
            ),
            (
                "a-constant-around",
                "Can == LET n == 1 IN ENABLED (b' = n)",
                Some((&["b"][..], 0)),
            ),
            (
                "nested",
                "Can == ENABLED (a' = 1 /\\ ENABLED (b' = 1))",
                None,
            ),
        ] {
            let expected = expected.map(|(reads, parameters)| (names(reads), parameters));
            assert_eq!(asked(name, inner), expected, "{name}");
        }
    }
}
