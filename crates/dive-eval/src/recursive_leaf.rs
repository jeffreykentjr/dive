//! Recursive operators that temporal planning and validation treat as
//! evaluation leaves, as TLC does.
//!
//! Temporal planning and the trace validator inline every non-recursive
//! operator they meet, so that the temporal structure and each binder of a
//! temporal atom is seen before evaluation. A `RECURSIVE` operator cannot be
//! inlined: its unfolding depends on the actual arguments. TLC does not expand
//! a call of a `RECURSIVE` operator whose level is at most `ActionLevel`; it
//! leaves the call to `Tool.eval`, which handles the recursion
//! (`Liveness.astToLive`, `Liveness.java:196-245` at the pinned oracle).
//!
//! dive admits the state-level part of that rule: a top-level `RECURSIVE`
//! operator whose body, together with every definition it reaches, is at most
//! state level and contains no operator argument, `ENABLED`, dynamic
//! substitution or effect.
//! State-level binders, `LET` and recursive functions are ordinary values of
//! that body. Admission uses semantic levels and effects, not expression shape.
//! Its arguments are still analyzed in the caller's context; the
//! call itself is a leaf that the core evaluator computes. An atom of a
//! temporal formula and a step of a trace are evaluated on a given pair of
//! states, so action-level bodies are leaves there too
//! ([`Evaluator::recursive_action_leaf`]), and they may use `ENABLED`,
//! operator arguments and configured definitions.

use std::collections::BTreeSet;

use dive_ir::{Arg, BuiltinOp, DefId, DefScope, Effects, Expr, ExprId, Level, OpRef};

use crate::{ConstBinding, Evaluator};

impl Evaluator {
    /// Whether a call of `def`, a top-level `RECURSIVE` operator, is a pure
    /// state-level evaluation leaf: its body and every definition it reaches
    /// are at most state level, with no operator argument, `ENABLED`,
    /// dynamic substitution or effect. Value-bound constants are supported;
    /// configured operator bindings and overrides retain their refusal. `false`
    /// for anything else, including a non-recursive or
    /// overridden definition.
    ///
    /// ```
    /// use std::sync::Arc;
    /// use dive_eval::{Evaluator, Model, Options};
    /// let source = "---- MODULE M ----\nEXTENDS Naturals, Sequences\nVARIABLE v\n\
    ///     RECURSIVE Sum(_)\nSum(q) == IF q = <<>> THEN 0 ELSE Head(q) + Sum(Tail(q))\n\
    ///     RECURSIVE Any(_)\nAny(q) == IF q = <<>> THEN FALSE ELSE \\E x \\in {Head(q)} : x > 0 \\/ Any(Tail(q))\n\
    ///     RECURSIVE Next(_)\nNext(q) == IF q = <<>> THEN v' = v ELSE Next(Tail(q))\n====\n";
    /// let analysis = dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
    /// let ir = dive_ir::lower(&analysis).expect("IR");
    /// let (sum, any, next) = (
    ///     ir.root_def("Sum").expect("Sum"),
    ///     ir.root_def("Any").expect("Any"),
    ///     ir.root_def("Next").expect("Next"),
    /// );
    /// let evaluator = Evaluator::new(Model::new(Arc::new(ir)), Options::tlc()).expect("context");
    /// assert!(evaluator.recursive_leaf(sum));
    /// assert!(evaluator.recursive_leaf(any));
    /// assert!(!evaluator.recursive_leaf(next));
    /// ```
    #[must_use]
    pub fn recursive_leaf(&self, def: DefId) -> bool {
        self.closed_recursion(
            def,
            Level::State,
            Effects::IMPURE | Effects::TEMPORAL | Effects::USES_ENABLED,
            false,
        )
    }

    /// Whether a call of `def`, a top-level `RECURSIVE` operator, is a
    /// function of the step it is evaluated on: as [`Self::recursive_leaf`],
    /// but its body may be an action, may use `ENABLED`, and may read
    /// configured definitions and operator parameters, though `def` itself
    /// must not be configured. The caller checks the operators it passes.
    /// Action composition is not admitted.
    ///
    /// ```
    /// use std::sync::Arc;
    /// use dive_eval::{Evaluator, Model, Options};
    /// let source = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE v\n\
    ///     RECURSIVE Step(_)\nStep(k) == IF k = 0 THEN v' = v + 1 ELSE Step(k - 1)\n\
    ///     RECURSIVE Loud(_)\nLoud(k) == IF k = 0 THEN PrintT(v') ELSE Loud(k - 1)\n====\n";
    /// let analysis = dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
    /// let ir = dive_ir::lower(&analysis).expect("IR");
    /// let (step, loud) = (ir.root_def("Step").expect("Step"), ir.root_def("Loud").expect("Loud"));
    /// let evaluator = Evaluator::new(Model::new(Arc::new(ir)), Options::tlc()).expect("context");
    /// assert!(evaluator.recursive_action_leaf(step));
    /// assert!(!evaluator.recursive_action_leaf(loud));
    /// ```
    #[must_use]
    pub fn recursive_action_leaf(&self, def: DefId) -> bool {
        self.closed_recursion(
            def,
            Level::Action,
            Effects::IMPURE | Effects::TEMPORAL,
            true,
        )
    }

    /// Whether every definition and expression `def` reaches is at most
    /// `level`, has none of the effects in `excluded` and reads no
    /// substitution. With `follow`, configured definitions are walked and
    /// operator parameters admitted; without it, both are refused.
    fn closed_recursion(&self, def: DefId, level: Level, excluded: Effects, follow: bool) -> bool {
        // Both definition and expression edges use a work list: cyclic
        // recursion and long acyclic helper chains cannot consume Rust stack.
        enum Work {
            Definition(DefId),
            Expression(ExprId),
        }
        let ir = self.ir();
        let Some(info) = ir.defs().get(def.index()) else {
            return false;
        };
        if !info.recursive
            || info.scope != DefScope::TopLevel
            || info.std.is_some()
            || self.redirected(def) != def
        {
            return false;
        }
        let mut seen_defs = BTreeSet::new();
        let mut seen_exprs = BTreeSet::new();
        let mut todo = vec![Work::Definition(def)];
        while let Some(work) = todo.pop() {
            let expr = match work {
                Work::Definition(def) => {
                    if !seen_defs.insert(def) {
                        continue;
                    }
                    let Some(info) = ir.defs().get(def.index()) else {
                        return false;
                    };
                    let target = self.redirected(def);
                    if follow && target != def {
                        todo.push(Work::Definition(target));
                        continue;
                    }
                    if self.is_value_override(def) || target != def {
                        return false;
                    }
                    // Native definitions use their evaluator implementation,
                    // not the TLA+ body retained for documentation.
                    if let Some(op) = info.std {
                        if !pure_native(op) {
                            return false;
                        }
                        continue;
                    }
                    if info.level > level
                        || (!follow && info.params.iter().any(|p| p.arity != 0))
                        || info.effects.intersects(excluded)
                    {
                        return false;
                    }
                    info.body
                }
                Work::Expression(expr) => expr,
            };
            if !seen_exprs.insert(expr) {
                continue;
            }
            let Some(node) = ir.nodes().get(expr.index()) else {
                return false;
            };
            if node.level > level || node.effects.intersects(excluded) {
                return false;
            }
            match &node.expr {
                Expr::Const(constant) => match self.constant_binding(*constant) {
                    Some(ConstBinding::Value(_)) => {}
                    Some(ConstBinding::Def(target)) if follow => {
                        todo.push(Work::Definition(target));
                    }
                    _ => return false,
                },
                Expr::Def(def) => todo.push(Work::Definition(*def)),
                Expr::Apply { callee, args } => {
                    let Some(defs) = self.called(callee, args, follow) else {
                        return false;
                    };
                    todo.extend(defs.into_iter().map(Work::Definition));
                }
                Expr::Let { defs, .. } => {
                    // Inspect even unused local definitions. Their lexical
                    // scope is part of this closed body's proof.
                    todo.extend(defs.iter().copied().map(Work::Definition));
                }
                // A substituted declaration can obtain a different level or
                // effect from its dynamic context. Static metadata cannot
                // establish the leaf proof for that context. Composition
                // searches an intermediate state under its own refusal.
                Expr::Subst { .. }
                | Expr::SubstRef { .. }
                | Expr::Cdot(..)
                | Expr::Builtin {
                    op: BuiltinOp::Cdot,
                    ..
                } => return false,
                // Other expressions use the core evaluator unchanged. Their
                // semantic level/effects and all children are checked above
                // and below, including binders and lazy function bodies.
                _ => {}
            }
            node.expr
                .for_each_child(|child| todo.push(Work::Expression(child)));
        }
        true
    }

    /// The definitions a call applies or passes as operators, or `None` for
    /// one [`Self::closed_recursion`] does not admit.
    fn called(&self, callee: &OpRef, args: &[Arg], follow: bool) -> Option<Vec<DefId>> {
        let passed: Vec<&OpRef> = args
            .iter()
            .filter_map(|arg| match arg {
                Arg::Op { op, .. } => Some(op),
                Arg::Expr { .. } => None,
            })
            .collect();
        if !follow && !passed.is_empty() {
            return None;
        }
        let mut defs = Vec::new();
        for op in std::iter::once(callee).chain(passed) {
            match op {
                OpRef::Def(def) => defs.push(*def),
                OpRef::Std(op) if pure_native(*op) => {}
                // Bound where this body, or a helper in it, is called; each
                // such operator is checked there.
                OpRef::Param(_) if follow => {}
                OpRef::Const(constant) if follow => match self.constant_binding(*constant) {
                    Some(ConstBinding::Def(target)) => defs.push(target),
                    _ => return None,
                },
                _ => return None,
            }
        }
        Some(defs)
    }
}

/// A standard-module operator that computes a value only: no effect, I/O or
/// checker introspection.
fn pure_native(op: dive_ir::StdOp) -> bool {
    !op.impure()
        && !matches!(
            op.support(),
            dive_ir::StdSupport::Io | dive_ir::StdSupport::Introspection
        )
}
