//! Expressions that temporal planning and validation evaluate whole.
//!
//! Both walk an atom of a temporal formula before they evaluate it: they need
//! its level, and they prove that it only computes a value. They expand every
//! call they meet in its scope. Some calls have no expansion: a recursive
//! operator unfolds as far as its arguments say, and an operator of a standard
//! module that takes an operator, such as `FoldSet`, applies it to values that
//! only evaluation finds. TLC leaves the whole atom to `Tool.eval`
//! (`Liveness.astToLive`), and so does dive once [`Evaluator::scope_whole`] has
//! looked at everything such a call can reach.
//!
//! The walk follows references instead of calls. Every expression, definition,
//! captured argument and captured operator is met once, so recursion ends, and
//! what is found holds for every argument.

use std::collections::HashSet;
use std::sync::Arc;

use dive_ir::StdOp;
use dive_ir::{
    Arg, BuiltinOp, ConstId, DeclId, DefId, DefScope, Effects, Expr, ExprId, Level, OpRef,
};

use crate::env::{Env, OpVal, Sv};
use crate::{ConstBinding, Evaluator, Scope};

/// How many expressions, definitions and bindings one walk may meet.
const MAX_REACH: usize = 100_000;

/// What evaluating an expression whole can read
/// ([`Evaluator::scope_whole`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Whole {
    /// The level to evaluate it at. It is never too low.
    pub level: Level,
    /// The highest level of an argument, local definition or operator that
    /// the scope holds, whether the expression reads it or not.
    pub captured: Level,
    /// Whether [`Self::level`] is that of the expression. It is not where
    /// only the scope holds an action, which the expression may not read.
    pub decided: bool,
}

impl Evaluator {
    /// What evaluating `expr` in `scope` can read, where that is a function of
    /// the step it is evaluated on. Nothing is evaluated.
    ///
    /// `None` where this is not proved: something it reaches prints, draws a
    /// random value, does I/O or reads the checker's state, is temporal, uses
    /// `ENABLED` or action composition; or a recursive function reads the next
    /// state.
    ///
    /// ```
    /// use std::sync::Arc;
    /// use dive_eval::{Evaluator, Model, Options};
    /// use dive_ir::Level;
    /// let source = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE v\n\
    ///     F(n) == LET RECURSIVE G(_) G(k) == IF k = 0 THEN v ELSE G(k - 1) IN G(n)\n\
    ///     A == F(2) = 0\nB == F(2)' = 0\nC == PrintT(F(2))\n====\n";
    /// let analysis = dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
    /// let ir = dive_ir::lower(&analysis).expect("IR");
    /// let evaluator = Evaluator::new(Model::new(Arc::new(ir)), Options::tlc()).expect("context");
    /// let level = |name| {
    ///     let def = evaluator.ir().root_def(name).expect("definition");
    ///     let scope = evaluator.scope(def).expect("scope");
    ///     let whole = evaluator.scope_whole(&scope, evaluator.ir().def(def).body);
    ///     whole.map(|whole| whole.level)
    /// };
    /// assert_eq!(level("A"), Some(Level::State));
    /// assert_eq!(level("B"), Some(Level::Action));
    /// assert_eq!(level("C"), None);
    /// ```
    #[must_use]
    pub fn scope_whole(&self, scope: &Scope, expr: ExprId) -> Option<Whole> {
        self.whole(scope, |reach| {
            reach.expr(expr);
            Some(())
        })
    }

    /// [`Self::scope_whole`] for applying `operator`, as an operator argument
    /// given in `scope`, to any values.
    #[must_use]
    pub fn scope_whole_operator(&self, scope: &Scope, operator: &OpRef) -> Option<Whole> {
        self.whole(scope, |reach| reach.operator(operator))
    }

    fn whole(
        &self,
        scope: &Scope,
        root: impl FnOnce(&mut Reach<'_>) -> Option<()>,
    ) -> Option<Whole> {
        self.validate_scope(scope).ok()?;
        let mut own = Reach::new(self);
        root(&mut own)?;
        own.run()?;
        let mut around = Reach::new(self);
        around.context(&scope.env)?;
        around.run()?;
        Some(Whole {
            level: own.level.max(around.level),
            captured: around.level,
            decided: own.level == Level::Action || around.level < Level::Action,
        })
    }
}

/// Whether `expr` is a function of its operands' values, each in the state
/// `expr` itself is evaluated in, so that an `ENABLED` among them is asked of
/// that state: no prime, no action operator, no `INSTANCE`, and no function
/// that recursion defines. Operands that a binder binds count too.
///
/// ```
/// use dive_eval::takes_values;
/// let source = "---- MODULE M ----\nVARIABLE v\nA == IF v THEN v ELSE v\nB == v'\n====\n";
/// let analysis = dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
/// let ir = dive_ir::lower(&analysis).expect("IR");
/// let body = |name| ir.expr(ir.def(ir.root_def(name).expect("definition")).body);
/// assert!(takes_values(body("A")));
/// assert!(!takes_values(body("B")));
/// ```
#[must_use]
pub fn takes_values(expr: &Expr) -> bool {
    match expr {
        Expr::Not(_)
        | Expr::Junction { .. }
        | Expr::Implies(..)
        | Expr::Equiv(..)
        | Expr::If { .. }
        | Expr::Case { .. }
        | Expr::Quant { .. }
        | Expr::SetFilter { .. }
        | Expr::SetMap { .. }
        | Expr::FcnCons { .. }
        | Expr::SetEnum(_)
        | Expr::Tuple(_)
        | Expr::Record(_)
        | Expr::RecordSet(_)
        | Expr::FcnSet { .. }
        | Expr::Cartesian(_)
        | Expr::FcnApply { .. }
        | Expr::RecordSelect { .. }
        | Expr::Except { .. }
        | Expr::Selected(_)
        | Expr::Label { .. }
        // A definition is looked into where it is applied.
        | Expr::Apply {
            callee: OpRef::Def(_),
            ..
        } => true,
        Expr::Builtin { op, .. }
        | Expr::Apply {
            callee: OpRef::Builtin(op),
            ..
        } => crate::scope::on_values(*op),
        Expr::Apply {
            callee: OpRef::Std(op),
            ..
        } => !op.impure(),
        _ => false,
    }
}

/// Everything met so far, and the expressions still to look into.
struct Reach<'a> {
    ev: &'a Evaluator,
    level: Level,
    todo: Vec<ExprId>,
    exprs: HashSet<ExprId>,
    defs: HashSet<DefId>,
    /// The recursive functions that were looked into on their own, or are
    /// now: one can reach itself through a recursive operator.
    functions: HashSet<ExprId>,
    /// Frames and arguments by address. The scope the walk starts
    /// from holds them all, so no address is used twice.
    bindings: HashSet<usize>,
}

impl<'a> Reach<'a> {
    fn new(ev: &'a Evaluator) -> Self {
        Self {
            ev,
            level: Level::Constant,
            todo: Vec::new(),
            exprs: HashSet::new(),
            defs: HashSet::new(),
            functions: HashSet::new(),
            bindings: HashSet::new(),
        }
    }

    fn expr(&mut self, expr: ExprId) {
        if self.exprs.insert(expr) {
            self.todo.push(expr);
        }
    }

    fn run(&mut self) -> Option<()> {
        while let Some(expr) = self.todo.pop() {
            if self.exprs.len() + self.defs.len() + self.bindings.len() > MAX_REACH {
                return None;
            }
            self.node(expr)?;
        }
        Some(())
    }

    fn node(&mut self, expr: ExprId) -> Option<()> {
        let ir = self.ev.ir();
        let node = ir.nodes().get(expr.index())?;
        let excluded = Effects::CHANGES
            .union(Effects::TEMPORAL)
            .union(Effects::USES_ENABLED);
        if node.effects.intersects(excluded) || node.level > Level::Action {
            return None;
        }
        self.level = self.level.max(node.level);
        match &node.expr {
            // What an instance substitutes is among the bindings, here or in
            // the scope, except for a constant that the configuration binds.
            Expr::Subst { bindings, .. } => {
                for binding in bindings {
                    if let Arg::Op { op, .. } = &binding.value {
                        self.operator(op)?;
                    }
                }
            }
            Expr::SubstRef { decl, .. } => self.declared(*decl)?,
            Expr::Unbound(_)
            | Expr::Unevaluable(_)
            | Expr::Cdot(..)
            | Expr::Builtin {
                op: BuiltinOp::Cdot,
                ..
            } => return None,
            Expr::Const(constant) => self.constant(*constant)?,
            Expr::Def(def) => self.def(*def)?,
            Expr::Apply { callee, args } => {
                self.operator(callee)?;
                for arg in args {
                    if let Arg::Op { op, .. } = arg {
                        self.operator(op)?;
                    }
                }
            }
            // A local definition without parameters is read as a name. The
            // others are met where they are applied.
            Expr::Let { defs, .. } => {
                for &def in defs {
                    if matches!(ir.def(def).scope, DefScope::LetValue { .. }) {
                        self.def(def)?;
                    }
                }
            }
            Expr::RecFcn { .. } if self.functions.insert(expr) => {
                let mut function = Self::new(self.ev);
                function.functions = std::mem::take(&mut self.functions);
                node.expr.for_each_child(|child| function.expr(child));
                function.run()?;
                self.functions = std::mem::take(&mut function.functions);
                if function.level > Level::State {
                    return None;
                }
            }
            _ => {}
        }
        node.expr.for_each_child(|child| self.expr(child));
        Some(())
    }

    fn def(&mut self, def: DefId) -> Option<()> {
        let def = self.ev.redirected(def);
        let info = self.ev.ir().defs().get(def.index())?;
        // A configured value is a constant.
        if !self.defs.insert(def) || self.ev.is_value_override(def) {
            return Some(());
        }
        if let Some(op) = info.std {
            return self.native(op);
        }
        self.expr(info.body);
        Some(())
    }

    fn native(&mut self, op: StdOp) -> Option<()> {
        if let Some(&target) = self.ev.core.std_redirects.get(&op) {
            return self.def(target);
        }
        // I/O and what reads the checker's state, `TLCGet` too, are impure.
        (!op.impure()).then_some(())
    }

    fn constant(&mut self, constant: ConstId) -> Option<()> {
        match self.ev.constant_binding(constant)? {
            ConstBinding::Value(_) => Some(()),
            ConstBinding::Def(def) => self.def(def),
        }
    }

    /// A declaration that an instance may substitute, where it does not.
    fn declared(&mut self, decl: DeclId) -> Option<()> {
        let decl = self.ev.ir().decls().get(decl.index())?;
        if decl.variable {
            self.level = self.level.max(Level::State);
        }
        match decl.constant.map(|c| self.ev.constant_binding(c)) {
            Some(Some(ConstBinding::Def(def))) => self.def(def),
            _ => Some(()),
        }
    }

    fn operator(&mut self, op: &OpRef) -> Option<()> {
        match op {
            OpRef::Def(def) => self.def(*def),
            OpRef::Std(op) => self.native(*op),
            OpRef::Builtin(op) => crate::scope::on_values(*op).then_some(()),
            OpRef::Const(constant) => self.constant(*constant),
            // Bound in the scope, or by a call that names the operator.
            OpRef::Param(_) => Some(()),
            OpRef::Subst(decl) => self.declared(*decl),
            OpRef::Unbound(_) => None,
        }
    }

    fn context(&mut self, env: &Env) -> Option<()> {
        // Deep chains of frames and arguments cannot use up the stack.
        let mut contexts = vec![env.clone()];
        while let Some(env) = contexts.pop() {
            if self.bindings.len() > MAX_REACH
                || env.dynamic.at.is_some()
                || env.dynamic.enabled.is_some()
            {
                return None;
            }
            let mut link = env.dynamic.subst.as_ref();
            while let Some(at) = link {
                if !self.met(at) {
                    break;
                }
                self.slot(&at.val, &env, &mut contexts)?;
                link = at.next.as_ref();
            }
            let mut frame = Some(&env.frame);
            while let Some(at) = frame {
                if !self.met(at) {
                    break;
                }
                for slot in &at.slots {
                    self.slot(slot, &env, &mut contexts)?;
                }
                frame = at.parent.as_ref();
            }
        }
        Some(())
    }

    fn slot(&mut self, slot: &Sv, env: &Env, contexts: &mut Vec<Env>) -> Option<()> {
        match slot {
            Sv::Unset | Sv::Val(_) | Sv::AnalysisConstant => {}
            Sv::AnalysisBound => self.level = self.level.max(Level::State),
            Sv::Thunk(thunk) => {
                if self.met(thunk) {
                    self.expr(thunk.expr);
                    contexts.push(thunk.env.clone());
                }
            }
            // Evaluation makes these. A scope for planning holds definitions.
            Sv::Fcn(_) => return None,
            Sv::Op(op) => match &**op {
                OpVal::Def {
                    def,
                    parent,
                    dynamic,
                } => {
                    self.def(*def)?;
                    contexts.push(Env {
                        frame: parent.clone().unwrap_or_else(|| env.frame.clone()),
                        dynamic: dynamic.clone().unwrap_or_else(|| env.dynamic.clone()),
                    });
                }
                OpVal::Std(op) => self.native(*op)?,
                OpVal::Builtin(op) => return crate::scope::on_values(*op).then_some(()),
                OpVal::Const(constant) => self.constant(*constant)?,
                OpVal::Unbound(_) => return None,
            },
        }
        Some(())
    }

    /// Records a binding, and whether it is new.
    fn met<T>(&mut self, binding: &Arc<T>) -> bool {
        self.bindings.insert(Arc::as_ptr(binding) as usize)
    }
}
