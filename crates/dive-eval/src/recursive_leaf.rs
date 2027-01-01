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
//!
//! A definition can also be recursive without `RECURSIVE`: `CONSTANT Op <- B`
//! makes `B(n) == IF n = 0 THEN 1 ELSE Op(n - 1)` call itself. Inlining it
//! has no end either, so [`Evaluator::is_recursive`] covers both kinds.

use std::collections::{BTreeMap, BTreeSet};

use dive_ir::{Arg, BuiltinOp, DefId, DefScope, Effects, Expr, ExprId, Level, OpRef};

use crate::core::Core;
use crate::{ConstBinding, Evaluator};

impl Core {
    /// The definitions on a call cycle that a configured replacement closes.
    /// A cycle through a `RECURSIVE` definition is not one: expansion stops
    /// there. Every other cycle passes through a configured definition, so
    /// only those are followed.
    pub(crate) fn replacement_cycles(&self) -> &BTreeSet<DefId> {
        self.replacement_cycles.get_or_init(|| {
            let bound = self.consts.iter().flatten().filter_map(|b| match b {
                ConstBinding::Def(target) => Some(*target),
                ConstBinding::Value(_) => None,
            });
            let targets: BTreeSet<DefId> = self
                .redirects
                .values()
                .copied()
                .chain(bound)
                .map(|target| self.redirect(target))
                .collect();
            let mut calls: BTreeMap<DefId, BTreeSet<DefId>> = BTreeMap::new();
            let mut cycles = BTreeSet::new();
            for target in targets {
                if cycles.contains(&target) {
                    continue;
                }
                let mut callers: BTreeMap<DefId, Vec<DefId>> = BTreeMap::new();
                let mut seen = BTreeSet::from([target]);
                let mut todo = vec![target];
                while let Some(def) = todo.pop() {
                    let called = calls.entry(def).or_insert_with(|| self.expanded_calls(def));
                    for &callee in called.iter() {
                        callers.entry(callee).or_default().push(def);
                        if seen.insert(callee) {
                            todo.push(callee);
                        }
                    }
                }
                // Back from the target: what it reaches and what reaches it.
                let mut todo = callers.get(&target).cloned().unwrap_or_default();
                while let Some(def) = todo.pop() {
                    if cycles.insert(def) {
                        todo.extend(callers.get(&def).into_iter().flatten());
                    }
                }
            }
            cycles
        })
    }

    /// The definitions that expanding `def` meets, with configured
    /// replacements applied; none for one that is not expanded.
    fn expanded_calls(&self, def: DefId) -> BTreeSet<DefId> {
        let mut called = BTreeSet::new();
        let Some(info) = self.ir.defs().get(def.index()) else {
            return called;
        };
        if info.recursive || info.std.is_some() || self.def_values.contains_key(&def) {
            return called;
        }
        let constant = |c: dive_ir::ConstId| match self.consts.get(c.index()) {
            Some(Some(ConstBinding::Def(target))) => Some(self.redirect(*target)),
            _ => None,
        };
        let operator = |op: &OpRef| match op {
            OpRef::Def(def) => Some(self.redirect(*def)),
            OpRef::Const(c) => constant(*c),
            _ => None,
        };
        let mut seen = BTreeSet::new();
        let mut todo = vec![info.body];
        while let Some(expr) = todo.pop() {
            if !seen.insert(expr) {
                continue;
            }
            let Some(node) = self.ir.nodes().get(expr.index()) else {
                continue;
            };
            match &node.expr {
                Expr::Def(def) => {
                    called.insert(self.redirect(*def));
                }
                Expr::Const(c) => called.extend(constant(*c)),
                Expr::Apply { callee, args } => {
                    called.extend(operator(callee));
                    called.extend(args.iter().filter_map(|arg| match arg {
                        Arg::Op { op, .. } => operator(op),
                        Arg::Expr { .. } => None,
                    }));
                }
                _ => {}
            }
            node.expr.for_each_child(|child| todo.push(child));
        }
        called
    }
}

impl Evaluator {
    /// Whether expanding calls of `def` in place has no end: it is
    /// `RECURSIVE`, or the configuration replaces an operator it calls, itself
    /// or through others, with `def`, as `CONSTANT Op <- B` does for
    /// `B(n) == IF n = 0 THEN 1 ELSE Op(n - 1)`. `def` is the definition that
    /// runs ([`Self::redirected`]).
    ///
    /// ```
    /// use std::sync::Arc;
    /// use dive_eval::{Evaluator, Model, Options};
    /// let source = "---- MODULE M ----\nEXTENDS Naturals\nOp(n) == n\n\
    ///     B(n) == IF n = 0 THEN 1 ELSE Op(n - 1)\nUse(n) == Op(n)\n====\n";
    /// let analysis = dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
    /// let ir = dive_ir::lower(&analysis).expect("IR");
    /// let def = |name| ir.root_def(name).expect("definition");
    /// let (op, b, user) = (def("Op"), def("B"), def("Use"));
    /// let mut model = Model::new(Arc::new(ir));
    /// let plain = Evaluator::new(model.clone(), Options::tlc()).expect("context");
    /// assert!(!plain.is_recursive(b));
    /// model.redirects.insert(op, b);
    /// let configured = Evaluator::new(model, Options::tlc()).expect("context");
    /// assert!(configured.is_recursive(b));
    /// assert!(!configured.is_recursive(user));
    /// ```
    #[must_use]
    pub fn is_recursive(&self, def: DefId) -> bool {
        self.ir()
            .defs()
            .get(def.index())
            .is_some_and(|info| info.recursive)
            || self.core.replacement_cycles().contains(&def)
    }

    /// The level of a call of `def`, a recursive leaf
    /// ([`Self::recursive_action_leaf`]), apart from its arguments: the least
    /// one proved for everything it reaches, with configured definitions in
    /// place of what they replace. `None` where neither constant nor state
    /// level is proved, as when `def` takes an operator or uses `ENABLED`:
    /// the call may be an action, and evaluating it on a step is right in
    /// either case. [`Self::recursive_call_level`] decides more.
    #[must_use]
    pub fn recursive_leaf_level(&self, def: DefId) -> Option<Level> {
        if self.recursive_leaf(def) {
            return Some(self.ir().def(def).level);
        }
        let excluded = Effects::IMPURE | Effects::TEMPORAL | Effects::USES_ENABLED;
        let first_order = |def: DefId| self.ir().def(def).params.iter().all(|p| p.arity == 0);
        [Level::Constant, Level::State].into_iter().find(|&level| {
            self.closed_recursion(def, level, excluded, true) && first_order(self.redirected(def))
        })
    }

    /// The level of a call of `def` with `args`, a recursive leaf
    /// ([`Self::recursive_action_leaf`]), apart from the arguments that are
    /// expressions. `ENABLED A` is at state level whatever `A` is, and the
    /// operators in `args` count with their own level. The level is
    /// [`Level::Action`] only where an action occurs, and `None` where it is
    /// not decided, as for a `LAMBDA`.
    ///
    /// ```
    /// use std::sync::Arc;
    /// use dive_eval::{Evaluator, Model, Options};
    /// use dive_ir::Level;
    /// let source = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE v\n\
    ///     RECURSIVE S(_)\nS(n) == IF n = 0 THEN ENABLED (v' = v + 1) ELSE S(n - 1)\n\
    ///     RECURSIVE T(_)\nT(n) == IF n = 0 THEN v' = v ELSE T(n - 1)\n====\n";
    /// let analysis = dive_sema::analyze_source("M.tla", source, &dive_sema::Options::default());
    /// let ir = dive_ir::lower(&analysis).expect("IR");
    /// let (s, t) = (ir.root_def("S").expect("S"), ir.root_def("T").expect("T"));
    /// let evaluator = Evaluator::new(Model::new(Arc::new(ir)), Options::tlc()).expect("context");
    /// assert_eq!(evaluator.recursive_leaf_level(s), None);
    /// assert_eq!(evaluator.recursive_call_level(s, &[]), Some(Level::State));
    /// assert_eq!(evaluator.recursive_call_level(t, &[]), Some(Level::Action));
    /// ```
    #[must_use]
    pub fn recursive_call_level(&self, def: DefId, args: &[Arg]) -> Option<Level> {
        if !self.recursive_action_leaf(def) {
            return None;
        }
        let mut level = self.least_level(def)?;
        for arg in args {
            level = level.max(match arg {
                Arg::Expr { .. } => continue,
                Arg::Op {
                    op: OpRef::Std(op), ..
                } if pure_native(*op) => Level::Constant,
                Arg::Op {
                    op: OpRef::Def(passed),
                    ..
                } => self.least_level(*passed)?,
                Arg::Op { .. } => return None,
            });
        }
        Some(level)
    }

    /// The least level proved for the body of `def`, a top-level definition,
    /// looking into `ENABLED`.
    fn least_level(&self, def: DefId) -> Option<Level> {
        let target = self.ir().defs().get(self.redirected(def).index())?;
        if target.scope != DefScope::TopLevel {
            return None;
        }
        let excluded = Effects::IMPURE | Effects::TEMPORAL;
        [Level::Constant, Level::State, Level::Action]
            .into_iter()
            .find(|&level| self.closed(def, level, excluded, true, true))
    }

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

    /// Whether a call of `def`, a top-level recursive operator
    /// ([`Self::is_recursive`]), is a function of the step it is evaluated
    /// on: as [`Self::recursive_leaf`], but its body may be an action, may
    /// use `ENABLED`, and may read configured definitions and operator
    /// parameters. A configured `def` stands for its replacement. The caller
    /// checks the operators it passes.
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
        let target = self.redirected(def);
        let Some(info) = self.ir().defs().get(target.index()) else {
            return false;
        };
        let recursive = if follow {
            self.is_recursive(target)
        } else {
            info.recursive && target == def
        };
        recursive
            && info.scope == DefScope::TopLevel
            && info.std.is_none()
            && self.closed(def, level, excluded, follow, false)
    }

    /// [`Self::closed_recursion`] for any `def`. With `enabled`, the operand
    /// of an `ENABLED` may be an action: the `ENABLED` is at state level.
    fn closed(
        &self,
        def: DefId,
        level: Level,
        excluded: Effects,
        follow: bool,
        enabled: bool,
    ) -> bool {
        // Both definition and expression edges use a work list: cyclic
        // recursion and long acyclic helper chains cannot consume Rust stack.
        enum Work {
            Definition(DefId),
            Expression(ExprId),
        }
        let ir = self.ir();
        let mut seen_defs = BTreeSet::new();
        let mut seen_exprs = BTreeSet::new();
        // Each with the level allowed where it occurs.
        let mut todo = vec![(Work::Definition(def), level)];
        while let Some((work, level)) = todo.pop() {
            let expr = match work {
                Work::Definition(def) => {
                    if !seen_defs.insert((def, level)) {
                        continue;
                    }
                    let Some(info) = ir.defs().get(def.index()) else {
                        return false;
                    };
                    let target = self.redirected(def);
                    if follow && target != def {
                        todo.push((Work::Definition(target), level));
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
            if !seen_exprs.insert((expr, level)) {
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
                        todo.push((Work::Definition(target), level));
                    }
                    _ => return false,
                },
                Expr::Def(def) => todo.push((Work::Definition(*def), level)),
                Expr::Apply { callee, args } => {
                    let Some(defs) = self.called(callee, args, follow) else {
                        return false;
                    };
                    todo.extend(defs.into_iter().map(|def| (Work::Definition(def), level)));
                }
                Expr::Let { defs, .. } => {
                    // Inspect even unused local definitions. Their lexical
                    // scope is part of this closed body's proof.
                    todo.extend(defs.iter().map(|&def| (Work::Definition(def), level)));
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
            let query = matches!(
                &node.expr,
                Expr::Enabled(_)
                    | Expr::Builtin {
                        op: BuiltinOp::Enabled,
                        ..
                    }
            );
            let level = if enabled && query {
                Level::Action
            } else {
                level
            };
            node.expr
                .for_each_child(|child| todo.push((Work::Expression(child), level)));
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
