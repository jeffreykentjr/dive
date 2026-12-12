//! Instance renamings resolved to the names they rename.
//!
//! `INSTANCE M` without `WITH` substitutes every constant and variable of
//! `M` by the root symbol of the same name, and `WITH x <- x` does so
//! explicitly. When every substitution of a declaration in the whole
//! specification names the same plain target, the dynamic lookup of
//! [`Expr::SubstRef`] always yields that target: for a variable, also under
//! `ENABLED` and inside a primed expression, where TLC's cut-off lookup
//! falls back to the root variable of the same name.
//! [`Ir::with_renamings_resolved`] writes such references as the target
//! itself, and drops the substitution nodes whose bindings are all resolved.
//!
//! A constant that every instance substitutes by the same closed
//! constant-level expression, such as `WITH Values <- Int`, is resolved the
//! same way: its references read a copy of that expression. A closed
//! expression reads no variable, bound name, parameter, definition or
//! substituted declaration, so it has the same value in the instantiating
//! module and at every reference.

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

struct Resolver<'a> {
    ir: &'a Ir,
    uses: Uses,
    memo: BTreeMap<DeclId, Option<Target>>,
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
        let target = target?;
        // A declaration in the root module's context is also read where no
        // instance binds it, as itself. Any other one is read only inside
        // the definitions of the modules instances bind it in, and SANY
        // requires each instance to bind every declaration of its module.
        let visible = self.ir.modules.get(self.ir.root.index()).is_some_and(|m| {
            m.context
                .iter()
                .any(|(_, symbol)| *symbol == Symbol::Decl(decl))
        });
        let admitted = match target {
            // TLC's cut-off lookup reads the root variable of the
            // declaration's name, so only a renaming to that name is exact.
            Target::Var(v) => {
                d.variable
                    && (!visible || d.var == Some(v))
                    && self
                        .ir
                        .vars
                        .get(v.index())
                        .and_then(|root| self.ir.decls.get(root.index()))
                        .is_some_and(|root| root.name == d.name)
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
    /// The copy evaluates as the original under TLC's substitution rules. It
    /// is meant for consumers that do not model dynamic substitution; bind
    /// configurations against the original.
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
        let targets = self.renaming_targets();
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

    fn renaming_targets(&self) -> BTreeMap<DeclId, Target> {
        let mut resolver = Resolver {
            ir: self,
            uses: uses(self),
            memo: BTreeMap::new(),
        };
        let substituted: Vec<DeclId> = resolver.uses.values.keys().copied().collect();
        substituted
            .into_iter()
            .filter_map(|d| resolver.resolve(d, 0).map(|t| (d, t)))
            .collect()
    }
}
