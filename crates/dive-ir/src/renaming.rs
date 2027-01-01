//! Instance renamings resolved to the names they rename.
//!
//! `INSTANCE M` without `WITH` substitutes every constant and variable of
//! `M` by the root symbol of the same name, and `WITH x <- x` does so
//! explicitly. When every substitution of a declaration in the whole
//! specification names the same plain target, the dynamic lookup of
//! [`Expr::SubstRef`] always yields that target: for a variable, also under
//! `ENABLED` and inside a primed expression, where TLC's cut-off lookup
//! falls back to the root variable of the same name.
//! A single isolated query can also rename its own hidden successors
//! injectively. No lookup outside the query observes those successors.
//! [`Ir::with_renamings_resolved`] writes such references as the target
//! itself, and drops the substitution nodes whose bindings are all resolved.
//!
//! A constant that every instance substitutes by the same closed
//! constant-level expression, such as `WITH Values <- Int`, is resolved the
//! same way: its references read a copy of that expression. A closed
//! expression reads no variable, bound name, parameter, definition or
//! substituted declaration, so it has the same value in the instantiating
//! module and at every reference.
//!
//! A binding of a declaration to itself, from an instance nested in one that
//! binds it, names the enclosing binding's target. When every instance binds a
//! declaration of the root module to itself, it names that declaration.

use std::collections::{BTreeMap, BTreeSet};

use crate::{Arg, ConstId, DeclId, Effects, Expr, ExprId, Ir, Level, OpRef, Symbol, VarId};

/// What every substitution of one declaration names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Target {
    /// A root variable, unprimed.
    Var(VarId),
    /// A constant no instance substitutes.
    Const(ConstId),
    /// A closed constant-level expression ([`closed`]).
    Closed(ExprId),
}

/// Whether `e` is closed: built from literals, unsubstituted constants,
/// built-in and standard operators applied to closed operands, set
/// enumerations and tuples, at constant level and without effects on the
/// host. It then has one value wherever it is evaluated.
fn closed(ir: &Ir, e: ExprId, depth: usize) -> bool {
    let Some(node) = ir.exprs.get(e.index()) else {
        return false;
    };
    if depth > 64
        || node.level != Level::Constant
        || node
            .effects
            .intersects(Effects::IMPURE.union(Effects::LIVE_TLCGET))
    {
        return false;
    }
    match &node.expr {
        Expr::Bool(_) | Expr::Num(_) | Expr::Str(_) | Expr::Const(_) => true,
        Expr::Apply {
            callee: OpRef::Std(_) | OpRef::Builtin(_),
            args,
        } => args
            .iter()
            .all(|a| matches!(a, Arg::Expr { expr, .. } if closed(ir, *expr, depth + 1))),
        Expr::Builtin { args, .. } | Expr::SetEnum(args) | Expr::Tuple(args) => {
            args.iter().all(|&a| closed(ir, a, depth + 1))
        }
        _ => false,
    }
}

/// Whether the closed expressions `a` and `b` are written alike.
fn same_closed(ir: &Ir, left: ExprId, right: ExprId) -> bool {
    if left == right {
        return true;
    }
    let (Some(one), Some(other)) = (ir.exprs.get(left.index()), ir.exprs.get(right.index())) else {
        return false;
    };
    let all = |mine: &[ExprId], yours: &[ExprId]| {
        mine.len() == yours.len()
            && mine
                .iter()
                .zip(yours)
                .all(|(&this, &that)| same_closed(ir, this, that))
    };
    match (&one.expr, &other.expr) {
        (
            Expr::Apply {
                callee: callee_one,
                args: args_one,
            },
            Expr::Apply {
                callee: callee_other,
                args: args_other,
            },
        ) => {
            callee_one == callee_other
                && args_one.len() == args_other.len()
                && args_one
                    .iter()
                    .zip(args_other.iter())
                    .all(|pair| match pair {
                        (
                            Arg::Expr {
                                expr: this,
                                pass: pass_this,
                            },
                            Arg::Expr {
                                expr: that,
                                pass: pass_that,
                            },
                        ) => pass_this == pass_that && same_closed(ir, *this, *that),
                        _ => false,
                    })
        }
        (
            Expr::Builtin {
                op: op_one,
                args: args_one,
            },
            Expr::Builtin {
                op: op_other,
                args: args_other,
            },
        ) => op_one == op_other && all(args_one, args_other),
        (Expr::SetEnum(mine), Expr::SetEnum(yours)) | (Expr::Tuple(mine), Expr::Tuple(yours)) => {
            all(mine, yours)
        }
        (Expr::Bool(_) | Expr::Num(_) | Expr::Str(_) | Expr::Const(_), _) => one.expr == other.expr,
        _ => false,
    }
}

/// The binding values of each substituted declaration, and the declarations
/// some substitution or reference treats as an operator.
struct Uses {
    values: BTreeMap<DeclId, Vec<ExprId>>,
    operators: BTreeSet<DeclId>,
}

fn uses(ir: &Ir) -> Uses {
    let mut uses = Uses {
        values: BTreeMap::new(),
        operators: BTreeSet::new(),
    };
    for node in &ir.exprs {
        if let Expr::Subst { bindings, .. } = &node.expr {
            for b in bindings {
                match &b.value {
                    Arg::Expr { expr, .. } => uses.values.entry(b.decl).or_default().push(*expr),
                    Arg::Op { .. } => {
                        uses.operators.insert(b.decl);
                    }
                }
            }
        }
        for r in node.expr.op_refs() {
            if let OpRef::Subst(d) = r {
                uses.operators.insert(*d);
            }
        }
    }
    uses
}

/// An instance substitution with variables of its own
/// ([`Ir::with_own_state`]).
#[derive(Debug, Clone)]
pub struct OwnState {
    /// The IR with the new substitution.
    pub ir: Ir,
    /// The new substitution.
    pub wrapper: ExprId,
    /// Its variables, in binding order.
    pub state: Vec<OwnVariable>,
}

/// A variable that stands for one an instance binds to an expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnVariable {
    /// The variable, after every declared one.
    pub var: VarId,
    /// The name of the instance's variable.
    pub name: String,
    /// Its value in the current state, read in the root module's context.
    pub value: ExprId,
}

struct Resolver<'a> {
    ir: &'a Ir,
    uses: Uses,
    memo: BTreeMap<DeclId, Option<Target>>,
    hidden: BTreeMap<DeclId, VarId>,
}

impl Resolver<'_> {
    /// The target every substitution of `decl` names, if there is one and
    /// every lookup of `decl` yields it.
    fn resolve(&mut self, decl: DeclId, depth: usize) -> Option<Target> {
        if let Some(found) = self.memo.get(&decl) {
            return *found;
        }
        // A cycle or an implausibly deep chain resolves to nothing.
        self.memo.insert(decl, None);
        let found = if depth > 64 {
            None
        } else {
            self.compute(decl, depth)
        };
        self.memo.insert(decl, found);
        found
    }

    fn compute(&mut self, decl: DeclId, depth: usize) -> Option<Target> {
        let d = self.ir.decls.get(decl.index())?;
        if d.arity != 0 || self.uses.operators.contains(&decl) {
            return None;
        }
        let values = self.uses.values.get(&decl)?.clone();
        let mut target: Option<Target> = None;
        for value in values {
            let this = match &self.ir.exprs.get(value.index())?.expr {
                // An instance nested in another that binds `decl` to itself,
                // as `R == INSTANCE M` does for a constant both modules
                // extend, reads the enclosing binding: it names what the
                // other bindings name, and adds no target of its own.
                Expr::SubstRef {
                    decl: inner,
                    primed: false,
                } if *inner == decl => continue,
                Expr::Var { var, primed: false } => Target::Var(*var),
                Expr::Const(c) => Target::Const(*c),
                Expr::SubstRef {
                    decl: inner,
                    primed: false,
                } => self.resolve(*inner, depth + 1)?,
                _ if closed(self.ir, value, 0) => Target::Closed(value),
                _ => return None,
            };
            let same = |t: Target| match (t, this) {
                (Target::Closed(a), Target::Closed(b)) => same_closed(self.ir, a, b),
                _ => t == this,
            };
            match target {
                Some(t) if !same(t) => return None,
                _ => target = Some(this),
            }
        }
        // A declaration in the root module's context is also read where no
        // instance binds it, as itself. Any other one is read only inside
        // the definitions of the modules instances bind it in, and SANY
        // requires each instance to bind every declaration of its module.
        let visible = self.ir.modules.get(self.ir.root.index()).is_some_and(|m| {
            m.context
                .iter()
                .any(|(_, symbol)| *symbol == Symbol::Decl(decl))
        });
        // Every instance binds it to itself, as for a constant of a module
        // that the root and the instance both extend.
        let itself = || {
            let own = if d.variable {
                d.var.map(Target::Var)
            } else {
                d.constant.map(Target::Const)
            };
            own.filter(|_| visible)
        };
        let target = target.or_else(itself)?;
        let admitted = match target {
            // A cut-off lookup preserves the declaration's name. Inside
            // an isolated query, distinct private slots can instead be
            // alpha-renamed to distinct slots in its fresh successor.
            Target::Var(v) => {
                d.variable
                    && (!visible || d.var == Some(v))
                    && (self.hidden.get(&decl) == Some(&v)
                        || self
                            .ir
                            .vars
                            .get(v.index())
                            .and_then(|root| self.ir.decls.get(root.index()))
                            .is_some_and(|root| root.name == d.name))
            }
            Target::Const(c) => !d.variable && (!visible || d.constant == Some(c)),
            // A reference in the root module's context reads the constant
            // itself, so only an invisible one always reads the expression.
            Target::Closed(_) => !d.variable && !visible,
        };
        admitted.then_some(target)
    }
}

impl Ir {
    /// A copy in which references to declarations that every instance
    /// substitutes by the same root variable of their name, by the same
    /// unsubstituted constant, or (for a constant) by the same closed
    /// constant-level expression, read that target directly, and substitution
    /// nodes whose bindings are all such renamings are replaced by their
    /// bodies. Definitions whose body was such a node are no longer marked
    /// as instantiated ([`crate::Def::source`]). Everything else is
    /// unchanged: a declaration substituted by anything else, or by
    /// different targets in different instances, keeps its
    /// [`Expr::SubstRef`]s.
    ///
    /// This entry point keeps TLC's name requirement. Bind configurations
    /// against the original.
    ///
    /// ```
    /// use dive_ir::{Expr, lower};
    /// use dive_sema::Options;
    ///
    /// let inner = "---- MODULE Inner ----\nVARIABLE x\nInit == x = 0\n====\n";
    /// let dir = std::env::temp_dir().join(format!("dive-ir-renaming-{}", std::process::id()));
    /// std::fs::create_dir_all(&dir)?;
    /// std::fs::write(dir.join("Inner.tla"), inner)?;
    /// std::fs::write(dir.join("Outer.tla"), "---- MODULE Outer ----\nVARIABLE x\nINSTANCE Inner\n====\n")?;
    /// let analysis = dive_sema::analyze_file(&dir.join("Outer.tla"), &Options::default())?;
    /// let ir = lower(&analysis).map_err(|e| format!("{e:?}"))?;
    /// let resolved = ir.with_renamings_resolved();
    /// let init = resolved.root_def("Init").ok_or("Init")?;
    /// assert!(resolved.def(init).source.is_none());
    /// assert!(resolved.nodes().iter().all(|n| !matches!(n.expr, Expr::SubstRef { .. })));
    /// # std::fs::remove_dir_all(&dir)?;
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[must_use]
    pub fn with_renamings_resolved(&self) -> Ir {
        self.resolve_targets(&self.renaming_targets())
    }

    /// Resolve isolated queries using fresh hidden successors (D-027).
    /// Use [`Ir::with_renamings_resolved`] for TLC's name requirement.
    ///
    /// ```
    /// # fn example(ir: &dive_ir::Ir) {
    /// let resolved = ir.with_query_renamings();
    /// assert_eq!(resolved.vars(), ir.vars());
    /// # }
    /// ```
    #[must_use]
    pub fn with_query_renamings(&self) -> Ir {
        let slots = self.isolated_query_renaming(None).unwrap_or_default();
        self.resolve_targets(&self.targets_with_slots(slots))
    }

    fn resolve_targets(&self, targets: &BTreeMap<DeclId, Target>) -> Ir {
        if targets.is_empty() {
            return self.clone();
        }
        let mut out = self.clone();
        for node in &mut out.exprs {
            if let Expr::SubstRef { decl, primed } = node.expr
                && let Some(target) = targets.get(&decl)
            {
                node.expr = match *target {
                    Target::Var(var) => Expr::Var { var, primed },
                    // A constant is the same in either state.
                    Target::Const(c) => Expr::Const(c),
                    // A closed expression reads no substitution, so its
                    // original node is unchanged here.
                    Target::Closed(e) => self.exprs[e.index()].expr.clone(),
                };
            }
        }
        let dissolved = |e: &Expr| {
            matches!(e, Expr::Subst { bindings, .. }
                if bindings.iter().all(|b| targets.contains_key(&b.decl)))
        };
        let mut replaced = Vec::new();
        for (i, node) in out.exprs.iter().enumerate() {
            if !dissolved(&node.expr) {
                continue;
            }
            let mut body = i;
            for _ in 0..=out.exprs.len() {
                match &out.exprs[body].expr {
                    Expr::Subst { body: b, .. } if dissolved(&out.exprs[body].expr) => {
                        body = b.index();
                    }
                    _ => break,
                }
            }
            if !dissolved(&out.exprs[body].expr) {
                replaced.push((i, out.exprs[body].clone()));
            }
        }
        let mut plain = BTreeSet::new();
        for (i, node) in replaced {
            if !matches!(node.expr, Expr::Subst { .. }) {
                plain.insert(i);
            }
            out.exprs[i] = node;
        }
        for def in &mut out.defs {
            if plain.contains(&def.body.index()) {
                def.source = None;
            }
        }
        crate::analysis::compute_effects(&mut out);
        crate::analysis::compute_hashes(&mut out);
        out
    }

    /// The substituted constants that [`Ir::with_renamings_resolved`]
    /// writes as another constant, each with that constant. The resolved
    /// copy no longer reads them.
    ///
    /// ```
    /// # fn example(ir: &dive_ir::Ir) {
    /// for (renamed, target) in ir.renamed_constants() {
    ///     assert_ne!(renamed, target);
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn renamed_constants(&self) -> BTreeMap<ConstId, ConstId> {
        self.renaming_targets()
            .into_iter()
            .filter_map(|(d, t)| match (self.decls.get(d.index())?.constant, t) {
                (Some(own), Target::Const(c)) if own != c => Some((own, c)),
                _ => None,
            })
            .collect()
    }

    /// The substituted constants that [`Ir::with_renamings_resolved`]
    /// writes as a closed expression, such as `Values` under
    /// `INSTANCE M WITH Values <- Int`. The resolved copy no longer reads
    /// them, so their value cannot change its meaning.
    ///
    /// ```
    /// # fn example(ir: &dive_ir::Ir) {
    /// for unread in ir.inlined_constants() {
    ///     assert!(!ir.renamed_constants().contains_key(&unread));
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn inlined_constants(&self) -> BTreeSet<ConstId> {
        self.renaming_targets()
            .into_iter()
            .filter_map(|(d, t)| match t {
                Target::Closed(_) => self.decls.get(d.index())?.constant,
                _ => None,
            })
            .collect()
    }

    /// The slots of a module with one isolated ENABLED action. Its hidden
    /// successors can be renamed without merging two variables. Each
    /// variable must be bound to a plain variable, identical at every use. A
    /// constant can be bound to any constant-level expression, or to a
    /// parameter of the instance, which SANY gives only constant arguments in
    /// a module with variables: no step changes it. An ENABLED action can read
    /// only that module's variables and bound constants and must not capture a
    /// caller's operator or local frame. If supplied, the operand must be one
    /// of the lowered copies of the action.
    ///
    /// ```
    /// # fn show(ir: &dive_ir::Ir) {
    /// if let Some(slots) = ir.isolated_query_renaming(None) {
    ///     assert!(slots.len() <= ir.vars().len());
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn isolated_query_renaming(
        &self,
        operand: Option<ExprId>,
    ) -> Option<BTreeMap<DeclId, VarId>> {
        let mut slots = BTreeMap::new();
        let mut constants = BTreeSet::new();
        let mut module = None;
        for node in &self.exprs {
            let Expr::Subst { bindings, .. } = &node.expr else {
                continue;
            };
            let mut local = BTreeSet::new();
            for binding in bindings {
                let decl = self.decls.get(binding.decl.index())?;
                if decl.var.is_some()
                    || self.modules.get(decl.module.index())?.parent.is_some()
                    || module
                        .replace(decl.module)
                        .is_some_and(|prior| prior != decl.module)
                {
                    return None;
                }
                let Arg::Expr { expr, .. } = binding.value else {
                    return None;
                };
                if !decl.variable {
                    self.fixed_value(expr)?;
                    constants.insert(binding.decl);
                    continue;
                }
                let Expr::Var { var, primed: false } = self.exprs.get(expr.index())?.expr else {
                    return None;
                };
                if !local.insert(var)
                    || slots
                        .insert(binding.decl, var)
                        .is_some_and(|prior| prior != var)
                {
                    return None;
                }
            }
        }
        let inner = module?;
        if slots.is_empty()
            || slots.values().collect::<BTreeSet<_>>().len() != slots.len()
            || self
                .decls
                .iter()
                .filter(|d| d.module == inner && d.variable)
                .count()
                != slots.len()
        {
            return None;
        }
        // Lowering can emit another copy of the same query for the
        // instance. Check every copy and require one action definition.
        let mut query = None;
        let mut found = operand.is_none();
        for node in &self.exprs {
            match node.expr {
                Expr::Enabled(expr) => {
                    found |= Some(expr) == operand;
                    let action = self.query_action(expr, &slots, &constants)?;
                    if query.replace(action).is_some_and(|other| other != action) {
                        return None;
                    }
                }
                Expr::Wf { .. } | Expr::Sf { .. } => return None,
                _ => {}
            }
        }
        let def = self.defs.get(query?.index())?;
        if !found || def.module != inner || def.scope != crate::DefScope::TopLevel {
            return None;
        }
        self.closed_query(def.body, &slots, &constants)?;
        Some(slots)
    }

    /// Checks that the expression at `value` has one value in every state,
    /// with every definition it uses. A parameter counts as one.
    fn fixed_value(&self, value: ExprId) -> Option<()> {
        let varies = Effects::IMPURE
            .union(Effects::LIVE_TLCGET)
            .union(Effects::READS_LEVEL);
        let mut pending = vec![value];
        let mut seen = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            let node = self.exprs.get(id.index())?;
            if node.level != Level::Constant || node.effects.intersects(varies) {
                return None;
            }
            match &node.expr {
                Expr::Var { .. }
                | Expr::SubstRef { .. }
                | Expr::Subst { .. }
                | Expr::Enabled(_) => return None,
                Expr::Def(def) => pending.push(self.defs.get(def.index())?.body),
                Expr::Let { defs, .. } => {
                    for def in defs {
                        pending.push(self.defs.get(def.index())?.body);
                    }
                }
                _ => {}
            }
            for op in node.expr.op_refs() {
                match op {
                    OpRef::Def(def) => pending.push(self.defs.get(def.index())?.body),
                    OpRef::Const(_) | OpRef::Subst(_) | OpRef::Unbound(_) => return None,
                    _ => {}
                }
            }
            node.expr.for_each_child(|child| pending.push(child));
        }
        Some(())
    }

    fn query_action(
        &self,
        expr: ExprId,
        slots: &BTreeMap<DeclId, VarId>,
        constants: &BTreeSet<DeclId>,
    ) -> Option<crate::DefId> {
        let action = match &self.exprs.get(expr.index())?.expr {
            Expr::Def(def) => *def,
            Expr::Apply {
                callee: OpRef::Def(def),
                args,
            } => {
                for arg in args {
                    let Arg::Expr { expr, .. } = arg else {
                        return None;
                    };
                    let Expr::SubstRef { decl, .. } = self.exprs.get(expr.index())?.expr else {
                        return None;
                    };
                    if !slots.contains_key(&decl) && !constants.contains(&decl) {
                        return None;
                    }
                }
                *def
            }
            _ => return None,
        };
        Some(action)
    }

    // Check the actual definition graph as well as the argument list.
    // In particular a configuration can redirect a helper to a caller's
    // definition that directly mentions an outer state variable. Two
    // independently quantified successors must never share that slot.
    fn closed_query(
        &self,
        action: ExprId,
        slots: &BTreeMap<DeclId, VarId>,
        constants: &BTreeSet<DeclId>,
    ) -> Option<()> {
        let mut pending = vec![action];
        let mut seen = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            let expr = &self.exprs.get(id.index())?.expr;
            let definition = |id: &crate::DefId| Some(self.defs.get(id.index())?.body);
            match expr {
                Expr::Var { .. } | Expr::Const(_) | Expr::Subst { .. } | Expr::Enabled(_) => {
                    return None;
                }
                Expr::SubstRef { decl, .. }
                    if !slots.contains_key(decl) && !constants.contains(decl) =>
                {
                    return None;
                }
                Expr::Def(id) => pending.push(definition(id)?),
                Expr::Let { defs, .. } => {
                    for def in defs {
                        pending.push(definition(def)?);
                    }
                }
                _ => {}
            }
            for op in expr.op_refs() {
                match op {
                    OpRef::Def(id) => pending.push(definition(id)?),
                    OpRef::Const(_) | OpRef::Subst(_) | OpRef::Unbound(_) => return None,
                    _ => {}
                }
            }
            expr.for_each_child(|child| pending.push(child));
        }
        Some(())
    }

    /// The declarations that every instance binds to the root module's
    /// declaration of the same name, or a constant to one closed expression.
    /// [`Ir::with_own_state`] gives no variable of its own to these.
    ///
    /// ```
    /// # fn example(ir: &dive_ir::Ir, decl: dive_ir::DeclId) -> bool {
    /// ir.renamed().contains(&decl)
    /// # }
    /// ```
    #[must_use]
    pub fn renamed(&self) -> BTreeSet<DeclId> {
        self.renaming_targets().into_keys().collect()
    }

    fn renaming_targets(&self) -> BTreeMap<DeclId, Target> {
        self.targets_with_slots(BTreeMap::new())
    }

    /// A copy of this IR with the instance substitution `wrapper` written once
    /// more, with a variable of its own in place of each variable binding that
    /// is not a renaming ([`Ir::with_renamings_resolved`]).
    ///
    /// `ENABLED A` of an instance asks for a successor of the instance's
    /// state, whatever the root module's variables do. A consumer reads `A`
    /// under the new substitution ([`Ir::with_substitution`]), gives each new
    /// variable the value of its binding in the current state, and leaves it
    /// free in the successor. The new variables come after [`Ir::vars`] and
    /// are not declared: only such a consumer may read them. `None` when
    /// `wrapper` is no substitution.
    ///
    /// ```
    /// use dive_ir::{Expr, lower};
    /// use dive_sema::Options;
    ///
    /// let inner = "---- MODULE Inner ----\nVARIABLE x\nStep == x' = ~x\n====\n";
    /// let outer = "---- MODULE Outer ----\nVARIABLE y\nI == INSTANCE Inner WITH x <- ~y\n====\n";
    /// let dir = std::env::temp_dir().join(format!("dive-ir-own-state-{}", std::process::id()));
    /// std::fs::create_dir_all(&dir)?;
    /// std::fs::write(dir.join("Inner.tla"), inner)?;
    /// std::fs::write(dir.join("Outer.tla"), outer)?;
    /// let analysis = dive_sema::analyze_file(&dir.join("Outer.tla"), &Options::default())?;
    /// let ir = lower(&analysis).map_err(|e| format!("{e:?}"))?;
    /// let step = ir.def(ir.root_def("I!Step").ok_or("Step")?).body;
    /// let own = ir.with_own_state(step).ok_or("no substitution")?;
    /// assert_eq!(own.state.len(), 1);
    /// assert_eq!(own.state[0].var.index(), ir.vars().len());
    /// assert!(matches!(own.ir.expr(own.wrapper), Expr::Subst { .. }));
    /// # std::fs::remove_dir_all(&dir)?;
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[must_use]
    pub fn with_own_state(&self, wrapper: ExprId) -> Option<OwnState> {
        let Expr::Subst { bindings, body } = &self.exprs.get(wrapper.index())?.expr else {
            return None;
        };
        let renamed = self.renaming_targets();
        let used = self.exprs.iter().filter_map(|node| match node.expr {
            Expr::Var { var, .. } => Some(var.index() + 1),
            _ => None,
        });
        let mut next = used.max().unwrap_or(0).max(self.vars.len());
        let mut out = self.clone();
        let mut own = bindings.clone();
        let mut state = Vec::new();
        for binding in &mut own {
            let decl = binding.decl;
            let Arg::Expr { expr, .. } = &mut binding.value else {
                continue;
            };
            let declared = self.decls.get(decl.index())?;
            if !declared.variable || renamed.contains_key(&decl) {
                continue;
            }
            let var = VarId(u32::try_from(next).ok()?);
            next += 1;
            let read = out.push_like(
                *expr,
                Expr::SubstRef {
                    decl,
                    primed: false,
                },
            )?;
            let value = out.push_like(
                wrapper,
                Expr::Subst {
                    bindings: bindings.clone(),
                    body: read,
                },
            )?;
            state.push(OwnVariable {
                var,
                name: declared.name.clone(),
                value,
            });
            *expr = out.push_like(*expr, Expr::Var { var, primed: false })?;
        }
        let wrapper = out.push_like(
            wrapper,
            Expr::Subst {
                bindings: own,
                body: *body,
            },
        )?;
        crate::analysis::compute_effects(&mut out);
        crate::analysis::compute_hashes(&mut out);
        Some(OwnState {
            ir: out,
            wrapper,
            state,
        })
    }

    fn targets_with_slots(&self, hidden: BTreeMap<DeclId, VarId>) -> BTreeMap<DeclId, Target> {
        let mut resolver = Resolver {
            ir: self,
            uses: uses(self),
            memo: BTreeMap::new(),
            hidden,
        };
        let substituted: Vec<DeclId> = resolver.uses.values.keys().copied().collect();
        substituted
            .into_iter()
            .filter_map(|d| resolver.resolve(d, 0).map(|t| (d, t)))
            .collect()
    }
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "fixed test modules")]
mod tests {
    use super::Target;
    use crate::{Expr, Ir, Symbol};

    fn lower(name: &str, modules: &[(&str, &str)]) -> Ir {
        let dir = std::env::temp_dir().join(format!(
            "dive-ir-self-binding-{name}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temp dir");
        for (module, text) in modules {
            std::fs::write(dir.join(format!("{module}.tla")), text).expect("module");
        }
        let analysis = dive_sema::analyze_file(
            &dir.join(format!("{}.tla", modules[0].0)),
            &dive_sema::Options::default(),
        )
        .expect("analysis");
        assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
        let ir = crate::lower(&analysis).expect("IR");
        let _ = std::fs::remove_dir_all(&dir);
        ir
    }

    /// The declaration `name` of module `module`.
    fn decl(ir: &Ir, module: &str, name: &str) -> crate::DeclId {
        let index = ir
            .decls
            .iter()
            .position(|d| d.name == name && ir.modules[d.module.index()].name == module)
            .expect("declaration");
        crate::DeclId(u32::try_from(index).expect("index"))
    }

    /// Mid extends Base and instances Other, which extends Base too, so the
    /// instance binds Base's `N` and `x` to themselves; Top renames them.
    const TOP: &str = "---- MODULE Top ----\nCONSTANT N\nVARIABLES x, y\nINSTANCE Mid\n====\n";
    const MID: &str = "---- MODULE Mid ----\nEXTENDS Base\nVARIABLE y\nInv == x \\in N\nR == INSTANCE Other WITH z <- y\nProp == R!Q\n====\n";
    const BASE: &str = "---- MODULE Base ----\nCONSTANT N\nVARIABLE x\n====\n";
    const OTHER: &str =
        "---- MODULE Other ----\nEXTENDS Base\nVARIABLE z\nQ == z \\in N /\\ x = z\n====\n";

    #[test]
    fn a_self_binding_resolves_to_the_enclosing_target() {
        let ir = lower(
            "nested",
            &[("Top", TOP), ("Mid", MID), ("Base", BASE), ("Other", OTHER)],
        );
        let targets = ir.renaming_targets();
        let root_const = |name: &str| {
            ir.modules[ir.root.index()]
                .context
                .iter()
                .find_map(|(n, symbol)| match symbol {
                    Symbol::Decl(d) if n == name => ir.decls[d.index()].constant,
                    _ => None,
                })
                .expect("root constant")
        };
        assert_eq!(
            targets.get(&decl(&ir, "Base", "N")),
            Some(&Target::Const(root_const("N")))
        );
        assert!(matches!(
            targets.get(&decl(&ir, "Base", "x")),
            Some(Target::Var(_))
        ));
        let resolved = ir.with_renamings_resolved();
        let base: Vec<_> = ["N", "x"].iter().map(|n| decl(&ir, "Base", n)).collect();
        assert!(
            resolved.exprs.iter().all(
                |node| !matches!(&node.expr, Expr::SubstRef { decl, .. } if base.contains(decl))
            ),
            "a reference to Base's declarations is left"
        );
    }

    #[test]
    fn a_cycle_of_bindings_still_resolves_to_nothing() {
        let mut ir = lower(
            "cycle",
            &[("Top", TOP), ("Mid", MID), ("Base", BASE), ("Other", OTHER)],
        );
        let n = decl(&ir, "Base", "N");
        let y = decl(&ir, "Mid", "y");
        // Rewrite every binding of N to read y, and every binding of y to
        // read N: neither names a root symbol any more.
        let mut values = Vec::new();
        for node in &ir.exprs {
            if let Expr::Subst { bindings, .. } = &node.expr {
                for b in bindings {
                    if let crate::Arg::Expr { expr, .. } = &b.value
                        && (b.decl == n || b.decl == y)
                    {
                        values.push((*expr, if b.decl == n { y } else { n }));
                    }
                }
            }
        }
        for (expr, other) in values {
            ir.exprs[expr.index()].expr = Expr::SubstRef {
                decl: other,
                primed: false,
            };
        }
        let targets = ir.renaming_targets();
        assert_eq!(targets.get(&n), None);
        assert_eq!(targets.get(&y), None);
    }

    #[test]
    fn only_self_bindings_name_no_target() {
        let mut ir = lower(
            "only-self",
            &[("Top", TOP), ("Mid", MID), ("Base", BASE), ("Other", OTHER)],
        );
        let n = decl(&ir, "Base", "N");
        let mut values = Vec::new();
        for node in &ir.exprs {
            if let Expr::Subst { bindings, .. } = &node.expr {
                for b in bindings {
                    if let crate::Arg::Expr { expr, .. } = &b.value
                        && b.decl == n
                    {
                        values.push(*expr);
                    }
                }
            }
        }
        for expr in values {
            ir.exprs[expr.index()].expr = Expr::SubstRef {
                decl: n,
                primed: false,
            };
        }
        assert_eq!(ir.renaming_targets().get(&n), None);
    }

    #[test]
    fn hidden_queries_require_an_injective_closed_action() {
        const INNER: &str = r"---- MODULE Inner ----
VARIABLES a, b
Step(Cut) == a' \in {1, 2} /\ b' = Cut
Can == ENABLED Step(a')
====
";
        const OUTER: &str = r"---- MODULE Outer ----
VARIABLES x, y
A == INSTANCE Inner WITH a <- x, b <- y
Inv == A!Can
====
";
        let ir = lower("injective", &[("Outer", OUTER), ("Inner", INNER)]);
        assert_eq!(ir.isolated_query_renaming(None).expect("isolated").len(), 2);
        assert!(
            ir.with_renamings_resolved()
                .nodes()
                .iter()
                .any(|n| matches!(n.expr, Expr::SubstRef { .. }))
        );
        assert!(
            ir.with_query_renamings()
                .nodes()
                .iter()
                .all(|n| !matches!(n.expr, Expr::SubstRef { .. }))
        );
        let limited = INNER
            .replace("VARIABLES", "CONSTANT L\nVARIABLES")
            .replace("{1, 2}", "{1, L}");
        for (name, value, isolated) in [
            ("literal", "L <- 2", true),
            ("definition", "L <- Two", true),
            ("random", "L <- RandomElement({1, 2})", false),
        ] {
            let outer = OUTER
                .replace(
                    "VARIABLES x, y\n",
                    "EXTENDS TLC\nVARIABLES x, y\nTwo == 2\n",
                )
                .replace("b <- y", &format!("b <- y, {value}"));
            let ir = lower(name, &[("Outer", &outer), ("Inner", &limited)]);
            let found = ir.isolated_query_renaming(None).map(|slots| slots.len());
            assert_eq!(found, isolated.then_some(2), "{name}");
        }
        for (name, outer, inner) in [
            ("alias", OUTER.replace("b <- y", "b <- x"), INNER.to_owned()),
            (
                "different",
                OUTER.replace(
                    "Inv == A!Can",
                    "B == INSTANCE Inner WITH a <- y, b <- x\nInv == A!Can /\\ B!Can",
                ),
                INNER.to_owned(),
            ),
            (
                "capture",
                OUTER.to_owned(),
                INNER.replace(
                    "Can == ENABLED Step(a')",
                    "Query(p) == ENABLED Step(p)\nCan == Query(a')",
                ),
            ),
            (
                "nested",
                OUTER.to_owned(),
                INNER.replace("b' = Cut", "b' = Cut /\\ ENABLED (b' = 1)"),
            ),
        ] {
            let ir = lower(name, &[("Outer", &outer), ("Inner", &inner)]);
            assert!(ir.isolated_query_renaming(None).is_none(), "{name}");
        }
    }
}
