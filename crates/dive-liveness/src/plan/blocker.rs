//! What a refusal of the planner names: the operator or construct in the
//! source that planning cannot admit, and where it is.
use std::collections::{HashSet, VecDeque};

use dive_eval::{ConstBinding, ErrorClass, EvalError, Scope, SlotView};
use dive_ir::{Arg, BuiltinOp, DefId, DefScope, Expr, ExprId, OpRef, StdOp, StdSupport};

use super::Lower;

/// A construct planning refuses wherever a formula reaches it. A lower rank
/// is refused in more places, so it is the one to name.
struct Blocker {
    rank: u8,
    expr: ExprId,
    feature: String,
}

/// What a refusal says of a native operator that can create a string.
pub(super) fn creates_string(op: StdOp) -> String {
    format!(
        "{}, which can create a string, in an operator argument",
        op.qualified_name()
    )
}

/// The walk's queue and the nodes and definitions it has met.
#[derive(Default)]
struct Walk {
    /// Each expression with the scope to read its names in, where known.
    todo: VecDeque<(ExprId, Option<Scope>)>,
    exprs: HashSet<ExprId>,
    defs: HashSet<DefId>,
    best: Option<Blocker>,
    /// Whether an operator that can create a string is one to name.
    strings: bool,
    /// Whether the walk starts inside an `INSTANCE` with substitutions.
    instance: bool,
}

impl Walk {
    fn expression(&mut self, expr: ExprId, scope: Option<Scope>) {
        if self.exprs.insert(expr) {
            self.todo.push_back((expr, scope));
        }
    }
    fn found(&mut self, rank: u8, expr: ExprId, feature: impl FnOnce() -> String) {
        if self.best.as_ref().is_none_or(|best| rank < best.rank) {
            self.best = Some(Blocker {
                rank,
                expr,
                feature: feature(),
            });
        }
    }
    fn native(&mut self, expr: ExprId, op: StdOp) {
        if matches!(op, StdOp::TlcTLCGet) || op.support() == StdSupport::Introspection {
            self.found(0, expr, || {
                format!("{}, which reads checker state", op.qualified_name())
            });
        } else if op.support() == StdSupport::Io {
            self.found(0, expr, || {
                format!("{}, which reads or writes outside", op.qualified_name())
            });
        } else if op.impure() {
            self.found(0, expr, || {
                format!("{}, which has effects", op.qualified_name())
            });
        } else if self.strings && op.creates_runtime_names() {
            self.found(5, expr, || creates_string(op));
        }
    }
}

impl Lower<'_> {
    /// The construct that makes planning refuse `expr`, or failing that the
    /// formula around it, with the expression that uses it. `None` when the
    /// source alone does not show it.
    pub(super) fn blocker(&self, expr: ExprId, instance: bool) -> Option<(ExprId, String)> {
        let walk = Walk {
            instance,
            ..Walk::default()
        };
        self.reached(walk, expr, None)
            .or_else(|| self.root_effect())
            .map(|b| (b.expr, b.feature))
    }

    fn root_effect(&self) -> Option<Blocker> {
        self.reached(Walk::default(), self.root_expr, self.root_scope.clone())
            .filter(|b| b.rank == 0)
    }

    /// The operator that makes the evaluator decline `expr` with `error`: one
    /// with effects, or in a callback one that can create a string.
    pub(super) fn unsupported_use(
        &self,
        expr: ExprId,
        error: &EvalError,
    ) -> Option<(ExprId, String)> {
        if error.class() != ErrorClass::Unsupported {
            return None;
        }
        let walk = Walk {
            strings: error.message().contains("callback"),
            ..Walk::default()
        };
        self.reached(walk, expr, None)
            .filter(|b| matches!(b.rank, 0 | 5))
            .map(|b| (b.expr, b.feature))
    }

    fn reached(&self, mut walk: Walk, expr: ExprId, scope: Option<Scope>) -> Option<Blocker> {
        let ev = &self.model.evaluator;
        walk.expression(expr, scope);
        while let Some((e, scope)) = walk.todo.pop_front() {
            let Some(node) = self.model.ir.nodes().get(e.index()) else {
                continue;
            };
            match &node.expr {
                Expr::Def(def) => self.used(&mut walk, e, *def, false),
                Expr::Const(constant) => self.configured(&mut walk, e, *constant, false),
                Expr::Apply { callee, args } => {
                    self.operator(&mut walk, e, callee, false);
                    for arg in args {
                        if let Arg::Op { op, .. } = arg {
                            self.operator(&mut walk, e, op, true);
                        }
                    }
                }
                Expr::Cdot(..)
                | Expr::Builtin {
                    op: BuiltinOp::Cdot,
                    ..
                } => walk.found(1, e, || "action composition (`\\cdot`)".into()),
                Expr::Local(local) => {
                    if let Some(SlotView::Lazy(body, inner)) =
                        scope.as_ref().map(|scope| ev.scope_slot(scope, *local))
                    {
                        walk.expression(body, Some(inner));
                    }
                }
                Expr::SubstRef { decl, .. } => {
                    if let Some(SlotView::Lazy(body, inner)) = scope
                        .as_ref()
                        .map(|scope| ev.scope_subst_slot(scope, *decl))
                    {
                        walk.expression(body, Some(inner));
                    }
                }
                _ => {}
            }
            node.expr
                .for_each_child(|child| walk.expression(child, scope.clone()));
        }
        walk.best
    }

    fn operator(&self, walk: &mut Walk, expr: ExprId, op: &OpRef, passed: bool) {
        match op {
            OpRef::Def(def) => self.used(walk, expr, *def, passed),
            OpRef::Std(op) => walk.native(expr, *op),
            OpRef::Const(constant) => self.configured(walk, expr, *constant, passed),
            _ => {}
        }
    }

    fn configured(&self, walk: &mut Walk, expr: ExprId, id: dive_ir::ConstId, passed: bool) {
        if let Some(ConstBinding::Def(def)) = self.model.evaluator.constant_binding(id) {
            self.used(walk, expr, def, passed);
        }
    }

    /// A use of `def` at `expr`: its body is part of the formula, unless
    /// start-up already fixed its value.
    fn used(&self, walk: &mut Walk, expr: ExprId, def: DefId, passed: bool) {
        let ev = &self.model.evaluator;
        let def = ev.redirected(def);
        let Some(info) = self.model.ir.defs().get(def.index()) else {
            return;
        };
        if ev.startup_fixed(def) || !walk.defs.insert(def) {
            return;
        }
        if let Some(op) = info.std {
            walk.native(expr, op);
            return;
        }
        if info.recursive {
            let (rank, place) = if info.scope != DefScope::TopLevel {
                (2, " defined in a LET")
            } else if walk.instance || info.source.is_some() {
                (2, " from an INSTANCE")
            } else if passed {
                (3, " passed as an operator argument")
            } else {
                (4, "")
            };
            walk.found(rank, expr, || {
                format!("the recursive operator `{}`{place}", info.name)
            });
        }
        walk.expression(info.body, None);
    }
}
