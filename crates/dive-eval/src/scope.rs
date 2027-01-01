//! Scopes: where the binding stage's predicates are evaluated.
//!
//! TLC keeps every role of a model (an initial predicate, an action, an
//! invariant, an implied action, a constraint) as an `Action`: an expression
//! with the `Context` it is evaluated in (`tlc2.tool.Action`). The context is
//! what `SpecProcessor.processConfigSpec` and `Tool.getActions` built while
//! they walked down to the expression: the parameters of operators they
//! inlined (`getOpContext`, lazily), the values of the `\E` variables they
//! split on, and the instance substitutions they passed (`Specs.addSubsts`).
//!
//! A [`Scope`] is that context over dive's environments: a frame of the
//! definition the expression belongs to (with its parents) and the dynamic
//! substitutions. The binding stage builds scopes with the methods on
//! [`crate::Evaluator`] below and hands each role to the checker as an
//! expression plus a scope.

use std::sync::Arc;

use dive_ir::{Arg, ConstId, DefId, DefScope, Expr, ExprId, LocalRef, OpRef, Pass, Slot};
use dive_value::Value;

use crate::Evaluator;
use crate::env::{Dyn, Env, Ev, St, SubstLink, Sv, Thunk};
use crate::error::{EvalError, Result};

pub(crate) type BindingColumn = (Vec<usize>, bool, Arc<[Value]>);

/// TLC's `Context` of a role (see the module documentation). Cheap to clone.
#[derive(Clone, Debug)]
pub struct Scope {
    pub(crate) env: Env,
    pub(crate) owner: Arc<dive_ir::Ir>,
    pub(crate) names: Arc<dive_value::Interner>,
    pub(crate) context: std::sync::Weak<crate::core::Core>,
    /// The innermost substitution entered, whose location labels the
    /// actions found under it.
    pub(crate) wrapper: Option<ExprId>,
}

impl Scope {
    /// Whether this context retains an INSTANCE substitution. Temporal
    /// argument admission uses this to preserve the pinned reference's
    /// explicit refusal for exported parameterized INSTANCE formulas.
    #[must_use]
    pub fn has_substitutions(&self) -> bool {
        self.env.dynamic.subst.is_some()
    }

    /// The declarations that the `INSTANCE` substitutions in force replace,
    /// outermost first. One that nested instances replace again is repeated.
    ///
    /// ```
    /// # fn replaced(scope: &dive_eval::Scope) {
    /// let nested = scope.substituted().len();
    /// # let _ = nested; }
    /// ```
    #[must_use]
    pub fn substituted(&self) -> Vec<dive_ir::DeclId> {
        let mut found = Vec::new();
        let mut link = self.env.dynamic.subst.as_deref();
        while let Some(l) = link {
            found.push(l.decl);
            link = l.next.as_deref();
        }
        found.reverse();
        found
    }

    /// Whether every `INSTANCE` substitution of this scope is in force in
    /// `inner` too, by identity, outside those that `inner` adds.
    ///
    /// ```
    /// # fn nested(scope: &dive_eval::Scope) {
    /// assert!(scope.encloses_substitutions(scope));
    /// # }
    /// ```
    #[must_use]
    pub fn encloses_substitutions(&self, inner: &Self) -> bool {
        let Some(outer) = &self.env.dynamic.subst else {
            return true;
        };
        let mut link = inner.env.dynamic.subst.as_ref();
        while let Some(l) = link {
            if l.depth <= outer.depth {
                return Arc::ptr_eq(l, outer);
            }
            link = l.next.as_ref();
        }
        false
    }

    /// Whether two scopes retain the same analysis environment owners.
    ///
    /// This is an identity test for active-walk cycle detection only. It is not
    /// semantic scope equality, an atom/cache key, or an admission certificate.
    /// A negative answer does not prove inequivalence. Dynamic `@` contexts
    /// return false without inspecting, comparing or calling their values.
    ///
    /// ```
    /// # fn retained(scope: &dive_eval::Scope) {
    /// let clone = scope.clone();
    /// let same_owner = scope.same_analysis_context(&clone);
    /// # let _ = same_owner; }
    /// ```
    #[must_use]
    pub fn same_analysis_context(&self, other: &Self) -> bool {
        let same_substitution = match (&self.env.dynamic.subst, &other.env.dynamic.subst) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            _ => false,
        };
        self.env.dynamic.at.is_none()
            && other.env.dynamic.at.is_none()
            && same_substitution
            && self.env.dynamic.cut == other.env.dynamic.cut
            && self.same_lexical_owners(other)
    }

    fn same_lexical_owners(&self, other: &Self) -> bool {
        self.context.ptr_eq(&other.context)
            && Arc::ptr_eq(&self.owner, &other.owner)
            && Arc::ptr_eq(&self.names, &other.names)
            && Arc::ptr_eq(&self.env.frame, &other.env.frame)
            && self.wrapper == other.wrapper
    }

    /// Whether two retained scopes can share a successful structural walk of a pure
    /// expression within one read-only validation of one bound evaluator.
    /// Both scopes must have the identical immutable frame, evaluator and name context.
    /// Dynamic bindings, effectful captures and effectful source decline reuse.
    /// The answer covers only source inspection and scoped level classification.
    /// Truth, enabledness and values still require evaluation on the actual states.
    ///
    /// ```
    /// # fn may_share(ev: &dive_eval::Evaluator, scope: &dive_eval::Scope, expr: dive_ir::ExprId) {
    /// let eligible = scope.shares_pure_source_walk(&scope.clone(), ev, expr);
    /// # let _ = eligible;
    /// # }
    /// ```
    #[must_use]
    pub fn shares_pure_source_walk(
        &self,
        other: &Self,
        evaluator: &crate::Evaluator,
        expr: ExprId,
    ) -> bool {
        // Exhaustive on purpose: a new dynamic binding needs its own decision.
        let plain = |sc: &Self| {
            matches!(
                &sc.env.dynamic,
                crate::env::Dyn {
                    change_slot: None,
                    subst: None,
                    at: None,
                    cut: None,
                    enabled: None,
                    foreign: false
                }
            )
        };
        plain(self)
            && plain(other)
            && self.same_lexical_owners(other)
            && !evaluator.source_may_have_effects(expr)
            && !evaluator.scope_has_effects(self)
    }

    /// The definition whose frame the scope's expressions are evaluated in.
    #[must_use]
    pub fn def(&self) -> DefId {
        self.env.frame.def
    }
}

/// What a slot of a scope holds, as the binding stage needs to see it.
#[derive(Clone, Debug)]
pub enum SlotView {
    /// Nothing is bound.
    Unset,
    /// A value.
    Value(Value),
    /// A pure unknown value for conservative state-level analysis only.
    /// Forcing it is an explicit error; it is never a guessed runtime value.
    AnalysisBound,
    /// A pure unknown value of a binder over a constant domain, for
    /// constant-level analysis only. Forcing it is the explicit
    /// [`EvalError::is_analysis_only`] error; it is never a guessed value.
    AnalysisConstant,
    /// A lazy argument (`LazyValue`): the expression and the scope it is
    /// evaluated in.
    Lazy(ExprId, Scope),
    /// An actual recursive function. Callers must inspect its owned domains,
    /// captured context and body; this does not establish purity or finiteness.
    Function(Arc<crate::LazyFcn>),
    /// An operator argument or another lazy function: not an expression.
    Other,
}

/// Something a scope binds, directly or through what it binds
/// ([`Evaluator::scope_captures`]).
#[derive(Clone, Debug)]
pub enum Captured {
    /// A value.
    Value(Value),
    /// The expression of a lazy argument, whose own scope is included too.
    Expr(ExprId),
    /// An operator argument.
    Operator(dive_ir::OpRef),
    /// A lazy function or another binding with no further description.
    Other,
}

/// Whether a built-in operator is a function of its operands' values: neither
/// an action nor a temporal operator.
pub(crate) fn on_values(op: dive_ir::BuiltinOp) -> bool {
    use dive_ir::BuiltinOp;
    !matches!(
        op,
        BuiltinOp::Prime
            | BuiltinOp::Enabled
            | BuiltinOp::Unchanged
            | BuiltinOp::Cdot
            | BuiltinOp::Always
            | BuiltinOp::Eventually
            | BuiltinOp::LeadsTo
            | BuiltinOp::WhilePlus
    )
}

/// What a call of an operator declared by an instantiated module applies.
#[derive(Clone, Debug)]
pub enum SubstitutedCall {
    /// A pure standard operator that no configuration replaces.
    Standard(dive_ir::StdOp),
    /// A built-in operator of the constant level, such as `\cup`.
    Builtin(dive_ir::BuiltinOp),
    /// No substitution is in force: the constant the module declares.
    Constant(ConstId),
    /// A recursive definition that is a function of the state and reads no
    /// substitution ([`Evaluator::recursive_leaf`]), with its own level: only
    /// the actuals carry the caller's context.
    Recursive(dive_ir::Level),
    /// A user definition or `LAMBDA`, with the scope of its body, in which
    /// each actual is bound lazily.
    Definition(DefId, Scope),
}

impl Evaluator {
    /// The exact origin of a closed filter allocated by this evaluator
    /// during action splitting. An empty frame of the returned definition
    /// suffices to evaluate the expression again. Never consult a foreign
    /// provider's callbacks or inspect elements of the set.
    ///
    /// ```
    /// # fn inspect(eval: &dive_eval::Evaluator, value: &dive_value::Value) {
    /// if let Some((def, expr)) = eval.split_filter_origin(value) {
    ///     assert!(eval.ir().def(def).params.is_empty());
    ///     assert_eq!(eval.ir().node(expr).level, dive_ir::Level::Constant);
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn split_filter_origin(&self, value: &Value) -> Option<(DefId, ExprId)> {
        let (def, expr, args) = self.split_filter_parameters(value)?;
        args.is_empty().then_some((def, expr))
    }

    /// The original filter expression and the scalar parameter values of
    /// its defining frame, in declaration order. A thunk, enclosing frame,
    /// substitution or composite argument prevents this handoff.
    ///
    /// ```
    /// # fn inspect(eval: &dive_eval::Evaluator, value: &dive_value::Value) {
    /// if let Some((def, _, args)) = eval.split_filter_parameters(value) {
    ///     assert_eq!(eval.ir().def(def).params.len(), args.len());
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn split_filter_parameters(&self, value: &Value) -> Option<(DefId, ExprId, Vec<Value>)> {
        use crate::env::{StateRef, control};
        use crate::lazy::Filter;
        use dive_ir::{Effects, Level};

        let Value::Set(set) = value else { return None };
        let owner: &dyn std::any::Any = set.as_deferred()?.as_ref();
        let filter = owner.downcast_ref::<Filter>()?;
        let frame = &filter.env.frame;
        let dynamic = &filter.env.dynamic;
        if !Arc::ptr_eq(&self.core, &filter.core)
            || !matches!(filter.st.s0, StateRef::Empty)
            || !matches!(filter.st.s1, StateRef::Empty)
            || filter.st.control != control::CLEAR
            || dynamic.subst.is_some()
            || dynamic.change_slot.is_some()
            || dynamic.at.is_some()
            || dynamic.cut.is_some()
            || frame.parent.is_some()
        {
            return None;
        }
        // A particular use of a standard definition may be pure even
        // though the definition itself already has its replacement's
        // effect flags. Check the actual redirects in the source scope.
        let scope = Scope {
            env: filter.env.clone(),
            owner: self.core.ir.clone(),
            names: self.core.names.clone(),
            context: Arc::downgrade(&self.core),
            wrapper: None,
        };
        if self.impure_after_startup_in(filter.node, &scope) {
            return None;
        }
        let def = self.core.ir.def(frame.def);
        let node = self.core.ir.node(filter.node);
        let blocked = Effects::IMPURE
            .union(Effects::OPEN)
            .union(Effects::USES_ENABLED);
        let (params, locals) = frame.slots.split_at_checked(def.params.len())?;
        if def.scope != DefScope::TopLevel
            || def.params.iter().any(|param| param.arity != 0)
            || locals.iter().any(|slot| !matches!(slot, Sv::Unset))
            || node.level != Level::Constant
            || node.effects.intersects(blocked)
            || !matches!(node.expr, Expr::SetFilter { .. })
        {
            return None;
        }
        let args = params
            .iter()
            .map(|slot| match slot {
                Sv::Val(v) if !matches!(v, Value::Set(_) | Value::Fcn(_)) => Some(v.clone()),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        Some((frame.def, filter.node, args))
    }

    /// Resolves a known user operator for non-evaluating context analysis.
    ///
    /// Preserves its lexical parent and dynamic substitution context. Each
    /// ordinary value formal is bound to [`SlotView::AnalysisBound`], which is
    /// state-level for analysis and cannot be forced as a runtime value. This
    /// does not prove purity: callers must inspect the returned body and scope.
    /// Native, built-in, configured constant, unresolved, recursive, overridden
    /// and higher-order targets return `None` without evaluation or callbacks.
    /// A definition used by any configured operator constant is also refused,
    /// even when explicitly passed, because captured bindings erase its origin.
    /// Callers must also prove [`Self::scope_operator_captures`], including
    /// unused lexical/dynamic operator arguments, under their own work budget.
    /// Use [`Self::scope_apply_param`] with real arguments for execution.
    ///
    /// # Errors
    /// An invalid definition, enclosing frame or foreign captured context.
    pub fn scope_operator_analysis(
        &self,
        scope: &Scope,
        operator: &OpRef,
    ) -> Result<Option<(DefId, Scope)>> {
        self.validate_scope(scope)?;
        let value = match operator {
            OpRef::Def(def) => {
                self.admit_def(*def)?;
                let target = self.core.redirect(*def);
                self.admit_def(target)?;
                self.admit_parent(scope, target)?;
                self.core.op_value(&scope.env, operator)?
            }
            OpRef::Param(local) => {
                let Some(frame) = scope.env.frame_up(local.up) else {
                    return Ok(None);
                };
                let Some(Sv::Op(value)) = frame.slots.get(local.slot.index()) else {
                    return Ok(None);
                };
                (**value).clone()
            }
            OpRef::Subst(_) => match self.substituted_operator(scope, operator)? {
                Some(value) => value,
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        self.operator_value_analysis(scope, value)
    }

    /// Resolves an authoritative, bounded pure native operator actual.
    ///
    /// Only `Sequences!Len`, `Sequences!Head`, `Sequences!Append` and
    /// `FiniteSets!Cardinality`
    /// are admitted. This is callback-free metadata inspection, not a purity
    /// or truth certificate. Callers must prove the captured context, arity
    /// and actual expression arguments independently. Configured targets and
    /// replacements conservatively refuse, including a directly supplied
    /// same native target; opaque, builtin and other native targets refuse.
    /// Each target/configuration inspection charges `work` before access.
    ///
    /// # Errors
    /// Invalid ownership/reference or exhausted inspection work.
    pub fn scope_native_operator_analysis(
        &self,
        scope: &Scope,
        operator: &OpRef,
        work: &mut usize,
    ) -> Result<Option<dive_ir::StdOp>> {
        self.validate_scope(scope)?;
        Self::operator_capture_step(work)?;
        let value = match operator {
            OpRef::Def(def) => {
                self.admit_def(*def)?;
                let target = self.core.redirect(*def);
                self.admit_def(target)?;
                self.admit_parent(scope, target)?;
                self.core.op_value(&scope.env, operator)?
            }
            OpRef::Std(op) => crate::env::OpVal::Std(*op),
            OpRef::Param(local) => {
                let Some(frame) = scope.env.frame_up(local.up) else {
                    return Ok(None);
                };
                let Some(Sv::Op(value)) = frame.slots.get(local.slot.index()) else {
                    return Ok(None);
                };
                (**value).clone()
            }
            OpRef::Subst(_) => match self.substituted_operator(scope, operator)? {
                Some(value) => value,
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        self.native_operator_value(&value, work)
    }

    /// The operator an instance substitutes for a declared one, if any.
    fn substituted_operator(
        &self,
        scope: &Scope,
        operator: &OpRef,
    ) -> Result<Option<crate::env::OpVal>> {
        let OpRef::Subst(decl) = operator else {
            return Ok(None);
        };
        if self.core.ir.decls().get(decl.index()).is_none() {
            return Err(crate::ContextError::new(
                crate::ContextErrorKind::UnknownId,
                "substitution declaration",
            )
            .into());
        }
        Ok(match scope.env.dynamic.lookup(*decl) {
            Some(Sv::Op(value)) => Some((**value).clone()),
            _ => None,
        })
    }

    /// What `decl(args)` applies in `scope`, inside the instance that
    /// substitutes an operator for `decl`.
    ///
    /// Reads binding metadata only and evaluates nothing. A caller that
    /// proves something of the call must still inspect each actual, and the
    /// returned body in the returned scope.
    ///
    /// # Errors
    /// A foreign scope, an unknown declaration or a wrong argument count. A
    /// named refusal for an operator whose effects this cannot see through:
    /// a recursive definition, one replaced by a value, an action, temporal
    /// or impure operator, and one that reads the checker's own state.
    pub fn scope_substituted_call(
        &self,
        scope: &Scope,
        decl: dive_ir::DeclId,
        args: &[Arg],
    ) -> Result<SubstitutedCall> {
        self.validate_scope(scope)?;
        let declaration = self.core.ir.decls().get(decl.index()).ok_or_else(|| {
            crate::ContextError::new(
                crate::ContextErrorKind::UnknownId,
                "substitution declaration",
            )
        })?;
        if declaration.arity as usize != args.len()
            || args.iter().any(|arg| matches!(arg, Arg::Op { .. }))
        {
            return Err(crate::ContextError::new(
                crate::ContextErrorKind::Arity,
                "substituted operator arguments",
            )
            .into());
        }
        let refused = |what: &str| {
            Err(EvalError::unsupported(format!(
                "{what} substituted for the operator {}",
                declaration.name
            )))
        };
        let value = match scope.env.dynamic.lookup(decl) {
            Some(Sv::Op(value)) => (**value).clone(),
            None => {
                return declaration.constant.map_or_else(
                    || refused("an unbound operator"),
                    |constant| Ok(SubstitutedCall::Constant(constant)),
                );
            }
            Some(_) => return refused("an expression"),
        };
        let native = match &value {
            crate::env::OpVal::Std(op) => Some(*op),
            crate::env::OpVal::Def { def, .. } => self.admit_def(*def)?.std,
            _ => None,
        };
        let (def, parent, dynamic) = match (native, value) {
            (_, crate::env::OpVal::Def { def, .. }) if self.is_value_override(def) => {
                return refused("a definition with a configured value");
            }
            (Some(op), _) => {
                // A replaced standard operator applies its replacement.
                let Some(&target) = self.core.std_redirects.get(&op) else {
                    return if op.impure() || op.support() != dive_ir::StdSupport::Core {
                        refused(&op.qualified_name())
                    } else {
                        Ok(SubstitutedCall::Standard(op))
                    };
                };
                (target, None, None)
            }
            (
                None,
                crate::env::OpVal::Def {
                    def,
                    parent,
                    dynamic,
                },
            ) => (def, parent, dynamic),
            (None, crate::env::OpVal::Builtin(op)) => {
                return if on_values(op) {
                    Ok(SubstitutedCall::Builtin(op))
                } else {
                    refused(op.sany_name())
                };
            }
            (None, crate::env::OpVal::Const(constant)) => {
                return Ok(SubstitutedCall::Constant(constant));
            }
            (None, _) => return refused("an unbound operator"),
        };
        self.substituted_definition(scope, &declaration.name, (def, parent, dynamic), args)
    }

    /// [`Self::scope_substituted_call`] of a definition, captured with the
    /// frame around it and its substitutions.
    fn substituted_definition(
        &self,
        scope: &Scope,
        name: &str,
        (def, parent, dynamic): (
            DefId,
            Option<Arc<crate::env::Frame>>,
            Option<crate::env::Dyn>,
        ),
        args: &[Arg],
    ) -> Result<SubstitutedCall> {
        let refused = |what: &str| {
            Err(EvalError::unsupported(format!(
                "{what} substituted for the operator {name}"
            )))
        };
        let target = self.admit_def(def)?;
        if target.std.is_some() || self.is_value_override(def) {
            return refused("a replaced standard operator");
        }
        if target.recursive {
            return if self.recursive_leaf(def) {
                Ok(SubstitutedCall::Recursive(target.level))
            } else {
                refused("a recursive operator that is not a function of the state")
            };
        }
        if self
            .core
            .ir
            .node(target.body)
            .effects
            .contains(dive_ir::Effects::USES_ENABLED)
        {
            return refused("an operator that reads ENABLED");
        }
        self.admit_args(scope, def, args)?;
        Ok(SubstitutedCall::Definition(
            def,
            self.operator_scope(scope, def, parent, dynamic, args)?,
        ))
    }

    /// The scope of an operator value's body, applied to `args`.
    fn operator_scope(
        &self,
        scope: &Scope,
        def: DefId,
        parent: Option<Arc<crate::env::Frame>>,
        dynamic: Option<crate::env::Dyn>,
        args: &[Arg],
    ) -> Result<Scope> {
        let core = &self.core;
        let d = core.ir.def(def);
        let parent = match d.scope {
            DefScope::Local { .. } | DefScope::Inline { .. } => parent,
            _ => None,
        };
        let mut callee = Env::new(
            def,
            d.depth,
            d.frame.len(),
            parent,
            dynamic.map_or_else(
                || scope.env.dynamic.clone(),
                |passed| core.op_dynamic(&St::default(), &scope.env.dynamic, &passed),
            ),
        );
        for (i, a) in args.iter().enumerate() {
            let sv = match a {
                Arg::Expr { expr, .. } => Sv::Thunk(Thunk::new(*expr, scope.env.clone(), true)),
                Arg::Op { op, .. } => Sv::op(core.op_argument(&scope.env, op)?),
            };
            callee.bind(i, sv);
        }
        Ok(Scope {
            owner: core.ir.clone(),
            names: core.names.clone(),
            context: Arc::downgrade(core),
            env: callee,
            wrapper: scope.wrapper,
        })
    }

    /// A standard integer comparison captured in a split operator slot.
    /// Captured definitions and configured targets remain opaque.
    ///
    /// # Errors
    /// A foreign scope or an invalid definition index.
    pub fn split_comparison(
        &self,
        scope: &Scope,
        local: LocalRef,
    ) -> Result<Option<dive_ir::StdOp>> {
        use dive_ir::StdOp;
        self.validate_scope(scope)?;
        let Some(Sv::Op(value)) = scope
            .env
            .frame_up(local.up)
            .and_then(|frame| frame.slots.get(local.slot.index()))
        else {
            return Ok(None);
        };
        // At most one lookup of the actual and one pass over the
        // configured constants and operator definitions.
        let mut work = self
            .core
            .consts
            .len()
            .saturating_add(self.core.ir.defs().len())
            .saturating_add(1);
        self.unconfigured_native(value, &mut work, |op| {
            matches!(
                op,
                StdOp::IntegersLt
                    | StdOp::NaturalsLt
                    | StdOp::IntegersGt
                    | StdOp::NaturalsGt
                    | StdOp::IntegersGeq
                    | StdOp::NaturalsGeq
                    | StdOp::IntegersLeq
                    | StdOp::NaturalsLeq
            )
        })
    }

    fn native_operator_value(
        &self,
        value: &crate::env::OpVal,
        work: &mut usize,
    ) -> Result<Option<dive_ir::StdOp>> {
        use dive_ir::StdOp;
        self.unconfigured_native(value, work, |op| {
            matches!(
                op,
                StdOp::IntegersPlus
                    | StdOp::NaturalsPlus
                    | StdOp::SequencesLen
                    | StdOp::SequencesHead
                    | StdOp::SequencesAppend
                    | StdOp::FiniteSetsCardinality
            )
        })
    }

    fn unconfigured_native(
        &self,
        value: &crate::env::OpVal,
        work: &mut usize,
        allowed: fn(dive_ir::StdOp) -> bool,
    ) -> Result<Option<dive_ir::StdOp>> {
        let native = match value {
            crate::env::OpVal::Std(op) => *op,
            crate::env::OpVal::Def {
                def,
                parent,
                dynamic,
            } => {
                // Native calls have no lexical body. Do not discard a supplied
                // foreign/opaque lexical or dynamic capture as irrelevant.
                if parent.is_some() || dynamic.is_some() {
                    return Ok(None);
                }
                Self::operator_capture_step(work)?;
                let target = self.admit_def(*def)?;
                if self.is_value_override(*def) {
                    return Ok(None);
                }
                let Some(op) = target.std else {
                    return Ok(None);
                };
                op
            }
            _ => return Ok(None),
        };
        if !allowed(native) {
            return Ok(None);
        }
        // Native values, like user Def values, do not retain configured origin.
        for binding in &self.core.consts {
            Self::operator_capture_step(work)?;
            if let Some(crate::ConstBinding::Def(bound)) = binding {
                let target = self.admit_def(self.core.redirect(*bound))?;
                if target.std == Some(native) {
                    return Ok(None);
                }
            }
        }
        for (index, target) in self.core.ir.defs().iter().enumerate() {
            Self::operator_capture_step(work)?;
            if target.std == Some(native) {
                let def =
                    DefId(u32::try_from(index).map_err(|_| {
                        EvalError::resource_limit("native operator definition index")
                    })?);
                if self.is_value_override(def) || self.core.redirect(def) != def {
                    return Ok(None);
                }
            }
        }
        Ok(Some(native))
    }

    pub(crate) fn operator_value_analysis(
        &self,
        scope: &Scope,
        value: crate::env::OpVal,
    ) -> Result<Option<(DefId, Scope)>> {
        let crate::env::OpVal::Def {
            def,
            parent,
            dynamic,
        } = value
        else {
            return Ok(None);
        };
        let target = self.admit_def(def)?;
        // OpVal::Def does not retain configured-constant origin. Conservatively
        // refuse every such target, including an explicitly passed same def.
        if self.core.consts.iter().flatten().any(|binding| {
            matches!(binding, crate::ConstBinding::Def(bound) if self.core.redirect(*bound) == def)
        }) {
            return Ok(None);
        }
        if self.is_recursive(def)
            || target.std.is_some()
            || self.is_value_override(def)
            || target.params.iter().any(|param| param.arity != 0)
        {
            return Ok(None);
        }
        let mut env = Env::new(
            def,
            target.depth,
            target.frame.len(),
            parent,
            dynamic.unwrap_or_else(|| scope.env.dynamic.clone()),
        );
        for i in 0..target.params.len() {
            env.bind(i, Sv::AnalysisBound);
        }
        Ok(Some((
            def,
            Scope {
                owner: self.core.ir.clone(),
                names: self.core.names.clone(),
                context: Arc::downgrade(&self.core),
                env,
                wrapper: scope.wrapper,
            },
        )))
    }

    pub(crate) fn selectseq_value_analysis(
        &self,
        scope: &Scope,
        value: crate::env::OpVal,
        work: &mut usize,
    ) -> Result<Option<(DefId, Scope)>> {
        self.validate_scope(scope)?;
        *work = work
            .checked_sub(self.core.consts.len().saturating_add(1))
            .ok_or_else(|| EvalError::resource_limit("SelectSeq target work"))?;
        let crate::env::OpVal::Def {
            def,
            parent,
            dynamic: None,
        } = &value
        else {
            return Err(EvalError::unsupported(
                "SelectSeq retained dynamic/native callback",
            ));
        };
        let definition = self.admit_def(*def)?;
        match definition.scope {
            DefScope::Local { parent: owner } | DefScope::Inline { parent: owner }
                if parent.as_ref().is_none_or(|frame| {
                    frame.def != owner || frame.depth != definition.depth.saturating_sub(1)
                }) =>
            {
                return Err(EvalError::unsupported(
                    "SelectSeq incompatible lexical callback owner",
                ));
            }
            DefScope::TopLevel if parent.is_some() => {
                return Err(EvalError::unsupported(
                    "SelectSeq unexpected lexical callback owner",
                ));
            }
            _ => {}
        }
        self.operator_value_analysis(scope, value)
    }

    /// Projects every captured lazy expression and known user operator body.
    ///
    /// This performs no evaluation, normalization or callback. Returned bodies
    /// retain lexical/dynamic ownership and analysis-only ordinary formals;
    /// callers must independently prove each one, including unused captures.
    /// Opaque functions/operators and configured/recursive/native targets return
    /// `None`. Each context, substitution link and slot consumes `work` before
    /// inspection or enqueue; retained context depth is capped at 128.
    /// Stored values are not forced and this is not a value-purity certificate.
    /// Dynamic `@` bindings conservatively refuse instead of hashing values.
    ///
    /// # Errors
    /// Invalid ownership/reference or the supplied work/context depth bound.
    pub fn scope_operator_captures(
        &self,
        scope: &Scope,
        work: &mut usize,
    ) -> Result<Option<Vec<(ExprId, Scope)>>> {
        self.operator_captures(scope, work, false)
    }

    pub(crate) fn operator_captures(
        &self,
        scope: &Scope,
        work: &mut usize,
        selectseq: bool,
    ) -> Result<Option<Vec<(ExprId, Scope)>>> {
        self.validate_scope(scope)?;
        Self::operator_capture_step(work)?;
        let mut captures = Vec::new();
        let mut todo = vec![(scope.env.clone(), 0_usize)];
        let mut frames = std::collections::HashSet::new();
        let mut links = std::collections::HashSet::new();
        // Retain every traversed owner for the walk: allocation addresses must
        // not be recycled while they occur in identity keys.
        let mut owners = Vec::new();
        while let Some((env, depth)) = todo.pop() {
            if depth > 128 {
                return Err(EvalError::resource_limit("operator capture context depth"));
            }
            if env.dynamic.at.is_some() {
                return Ok(None); // No Value hash/equality is capture authority.
            }
            Self::operator_capture_step(work)?;
            owners.push(env.clone());
            let context_scope = Scope {
                env: env.clone(),
                ..scope.clone()
            };
            let mut slots = Vec::new();
            let dynamic_key = (
                env.dynamic
                    .subst
                    .as_ref()
                    .map_or(0, |head| Arc::as_ptr(head) as usize),
                env.dynamic.cut,
            );
            let frame_key = (Arc::as_ptr(&env.frame) as usize, dynamic_key);
            if !frames.contains(&frame_key) {
                Self::operator_capture_step(work)?;
                frames.insert(frame_key);
                for slot in &env.frame.slots {
                    Self::operator_capture_step(work)?;
                    slots.push(slot);
                }
                if let Some(parent) = &env.frame.parent {
                    Self::operator_capture_step(work)?;
                    todo.push((
                        Env {
                            frame: parent.clone(),
                            dynamic: env.dynamic.clone(),
                        },
                        depth + 1,
                    ));
                }
            }
            let mut link = env.dynamic.subst.as_deref();
            while let Some(binding) = link {
                let link_key = (std::ptr::from_ref(binding) as usize, dynamic_key);
                if links.contains(&link_key) {
                    break;
                }
                Self::operator_capture_step(work)?;
                links.insert(link_key);
                slots.push(&binding.val);
                link = binding.next.as_deref();
            }
            for slot in slots {
                Self::operator_capture_step(work)?;
                let (expr, source) = match slot {
                    Sv::Thunk(thunk) => {
                        self.admit_expr(thunk.expr)?;
                        (
                            thunk.expr,
                            Scope {
                                env: thunk.env.clone(),
                                ..scope.clone()
                            },
                        )
                    }
                    // It has no body and captures nothing. The actuals of its
                    // calls still require independent proof.
                    Sv::Op(operator) if self.closed_operator(operator) => continue,
                    Sv::Op(operator) => {
                        if selectseq
                            && !matches!(&**operator, crate::env::OpVal::Def { dynamic: None, .. })
                        {
                            return Ok(None);
                        }
                        let resolved = if selectseq {
                            self.selectseq_value_analysis(&context_scope, *operator.clone(), work)?
                        } else {
                            self.operator_value_analysis(&context_scope, *operator.clone())?
                        };
                        let Some((def, source)) = resolved else {
                            return Ok(None);
                        };
                        (self.core.ir.def(def).body, source)
                    }
                    Sv::Fcn(_) => return Ok(None),
                    Sv::Unset | Sv::Val(_) | Sv::AnalysisBound | Sv::AnalysisConstant => continue,
                };
                self.validate_scope(&source)?;
                Self::operator_capture_step(work)?;
                todo.push((source.env.clone(), depth + 1));
                captures.push((expr, source));
            }
        }
        Ok(Some(captures))
    }

    /// Whether an operator value is a pure operator of the language or the
    /// standard modules, unreplaced: it has no body and captures nothing.
    fn closed_operator(&self, value: &crate::env::OpVal) -> bool {
        let standard = match value {
            crate::env::OpVal::Std(op) => Some(*op),
            crate::env::OpVal::Def {
                def,
                parent: None,
                dynamic: None,
            } if !self.is_value_override(*def) => self.core.ir.def(*def).std,
            crate::env::OpVal::Builtin(op) => return on_values(*op),
            _ => None,
        };
        standard.is_some_and(|op| {
            !op.impure()
                && !op.creates_runtime_names()
                && op.support() == dive_ir::StdSupport::Core
                && !self.core.std_redirects.contains_key(&op)
        })
    }

    fn operator_capture_step(work: &mut usize) -> Result<()> {
        *work = work
            .checked_sub(1)
            .ok_or_else(|| EvalError::resource_limit("operator capture work"))?;
        Ok(())
    }

    /// Enters an application of `def` to `args` in `scope`, as TLC's
    /// `getOpContext` does: each expression argument is bound lazily (a
    /// `LazyValue` over `scope`), each operator argument to the operator.
    ///
    /// # Errors
    /// An arity mismatch or a missing enclosing frame (bugs), or an operator
    /// argument TLC cannot look up.
    pub fn scope_apply(&self, scope: &Scope, def: DefId, args: &[Arg]) -> Result<Scope> {
        self.validate_scope(scope)?;
        self.admit_args(scope, def, args)?;
        let core = &self.core;
        let d = self.admit_def(def)?;
        if args.len() != d.params.len() {
            return Err(EvalError::bug(format!(
                "{} applied to {} arguments, expects {}",
                d.name,
                args.len(),
                d.params.len()
            )));
        }
        let parent = self.admit_parent(scope, def)?;
        let mut callee = Env::new(
            def,
            d.depth,
            d.frame.len(),
            parent,
            scope.env.dynamic.clone(),
        );
        for (i, a) in args.iter().enumerate() {
            let sv = match a {
                Arg::Expr { expr, .. } => Sv::Thunk(Thunk::new(*expr, scope.env.clone(), true)),
                Arg::Op { op, .. } => Sv::op(core.op_argument(&scope.env, op)?),
            };
            callee.bind(i, sv);
        }
        Ok(Scope {
            owner: self.core.ir.clone(),
            names: self.core.names.clone(),
            context: Arc::downgrade(&self.core),
            env: callee,
            wrapper: scope.wrapper,
        })
    }

    /// Enters an application of an operator parameter: the definition TLC's
    /// lookup of the parameter gives (the operator passed for it), entered as
    /// [`Evaluator::scope_apply`] enters a definition. `None` if the
    /// parameter is not bound to a user definition.
    ///
    /// # Errors
    /// As [`Evaluator::scope_apply`].
    #[must_use]
    pub fn scope_apply_param(
        &self,
        scope: &Scope,
        r: LocalRef,
        args: &[Arg],
    ) -> Option<Result<(DefId, Scope)>> {
        if let Err(e) = self.validate_scope(scope) {
            return Some(Err(e));
        }
        let core = &self.core;
        let frame = scope.env.frame_up(r.up)?;
        let Some(Sv::Op(op)) = frame.slots.get(r.slot.index()) else {
            return None;
        };
        let crate::env::OpVal::Def {
            def,
            parent,
            dynamic,
        } = &**op
        else {
            return None;
        };
        let def = *def;
        if let Err(e) = self.admit_args(scope, def, args) {
            return Some(Err(e));
        }
        let d = core.ir.def(def);
        if args.len() != d.params.len() || core.ir.def(def).std.is_some() {
            return None;
        }
        Some(
            self.operator_scope(scope, def, parent.clone(), dynamic.clone(), args)
                .map(|called| (def, called)),
        )
    }

    /// The scope of `def`'s body with none of its parameters bound, as TLC's
    /// `getLevelBound` sees the body of an operator it looks into: a
    /// parameter it meets is not in the context. A `LET` operator or `LAMBDA`
    /// keeps `scope`'s frame as its parent; a zero-arity `LET` definition is
    /// evaluated in `scope` itself.
    ///
    /// # Errors
    /// A foreign scope, missing definition or missing enclosing frame.
    pub fn scope_unbound(&self, scope: &Scope, def: DefId) -> Result<Scope> {
        self.validate_scope(scope)?;
        let d = self.admit_def(def)?;
        let parent = self.admit_parent(scope, def)?;
        Ok(match d.scope {
            DefScope::LetValue { .. } => scope.clone(),
            DefScope::TopLevel => return self.scope(def),
            DefScope::Local { .. } | DefScope::Inline { .. } => Scope {
                owner: self.core.ir.clone(),
                names: self.core.names.clone(),
                context: Arc::downgrade(&self.core),
                env: Env::new(
                    def,
                    d.depth,
                    d.frame.len(),
                    parent,
                    scope.env.dynamic.clone(),
                ),
                wrapper: scope.wrapper,
            },
        })
    }

    /// Enters an application of `def` whose parameters are bound to values, as
    /// `Tool.getActionsAppl` does when it inlines an operator
    /// (`con1.cons(formals[i], aval)`).
    ///
    /// # Errors
    /// An arity mismatch or a missing enclosing frame (bugs).
    pub fn scope_call_values(
        &self,
        scope: &Scope,
        def: DefId,
        values: Vec<Value>,
    ) -> Result<Scope> {
        self.validate_scope(scope)?;
        let d = self.admit_def(def)?;
        if d.params.iter().any(|p| p.arity != 0) {
            return Err(crate::ContextError::new(
                crate::ContextErrorKind::Arity,
                "operator parameter requires an operator binding",
            )
            .into());
        }
        if values.len() != d.params.len() {
            return Err(crate::ContextError::new(
                crate::ContextErrorKind::Arity,
                "value argument count",
            )
            .into());
        }
        let mut s = match d.scope {
            DefScope::LetValue { .. } => return Ok(scope.clone()),
            _ => self.scope_unbound(scope, def)?,
        };
        if matches!(d.scope, DefScope::TopLevel) {
            s.env.dynamic = scope.env.dynamic.clone();
        }
        for (i, v) in values.into_iter().enumerate() {
            s.env.bind(i, Sv::Val(v));
        }
        Ok(s)
    }

    /// The scope of a zero-arity `LET` definition's body (`DefScope::LetValue`
    /// evaluates in its parent's frame) or of a definition with no parameters
    /// entered from `scope`.
    ///
    /// # Errors
    /// As [`Evaluator::scope_apply`].
    pub fn scope_enter(&self, scope: &Scope, def: DefId) -> Result<Scope> {
        self.validate_scope(scope)?;
        if matches!(self.admit_def(def)?.scope, DefScope::LetValue { .. }) {
            self.admit_parent(scope, def)?;
            return Ok(scope.clone());
        }
        self.scope_apply(scope, def, &[])
    }

    /// A fresh frame of the top-level definition `def`: the context in which
    /// `SpecProcessor` finds a configured formula's parts.
    ///
    /// # Errors
    /// A missing definition or a definition requiring an enclosing lexical frame.
    pub fn scope(&self, def: DefId) -> Result<Scope> {
        let d = self.admit_def(def)?;
        if d.scope != DefScope::TopLevel {
            return Err(crate::ContextError::new(
                crate::ContextErrorKind::Structure,
                "definition requires an enclosing lexical frame",
            )
            .into());
        }
        Ok(Scope {
            owner: self.core.ir.clone(),
            names: self.core.names.clone(),
            context: Arc::downgrade(&self.core),
            env: Env::new(def, d.depth, d.frame.len(), None, Dyn::default()),
            wrapper: None,
        })
    }

    /// `scope` under the substitutions of `subst`, an [`Expr::Subst`] node of
    /// its frame, as TLC wraps a formula found under an `INSTANCE` in a
    /// substitution (`Specs.addSubsts`) that the generator then evaluates as
    /// uncached lazy values (`Tool.java:960-990`, `:488-498`). Labels of
    /// actions in the result name the substitution's location, as TLC's
    /// wrapper does.
    ///
    /// # Errors
    /// A bug if `subst` is not a substitution; an evaluation error of a
    /// binding TLC evaluates eagerly (none: every expression binding is lazy).
    pub fn scope_subst(&self, scope: &Scope, subst: ExprId) -> Result<Scope> {
        self.admit_scoped_expr(scope, subst)?;
        self.validate_scope(scope)?;
        let Expr::Subst { bindings, .. } = &self.core.ir.node(subst).expr else {
            return Err(EvalError::bug(
                "scope_subst on a node that is not a substitution",
            ));
        };
        let env = self
            .core
            .bind_subst(&scope.env, &St::default(), bindings, false)?;
        Ok(Scope {
            owner: self.core.ir.clone(),
            names: self.core.names.clone(),
            context: Arc::downgrade(&self.core),
            env,
            wrapper: Some(subst),
        })
    }

    /// The instances whose substitutions are in force in `scope`, outermost
    /// first: each was entered where only those before it were. `None` without
    /// a substitution and where a binding other than a literal was evaluated
    /// on entry.
    ///
    /// A consumer that writes an expression of `scope` out elsewhere puts
    /// these substitutions around it, the last one innermost.
    #[must_use]
    pub fn scope_instances(&self, scope: &Scope) -> Option<Vec<ExprId>> {
        self.validate_scope(scope).ok()?;
        let nodes = self.core.ir.nodes();
        let mut found = Vec::new();
        let mut link = scope.env.dynamic.subst.as_ref();
        while link.is_some() {
            // `wrapper` is not reset where a lazy actual leaves the instance,
            // so the links decide. Two instances that bind the same are one.
            let (instance, outer) = scope
                .wrapper
                .into_iter()
                .chain((0_u32..).zip(nodes).map(|(i, _)| ExprId(i)))
                .find_map(|e| Some((e, self.entered(e, link)?)))?;
            found.push(instance);
            link = outer;
        }
        found.reverse();
        (!found.is_empty()).then_some(found)
    }

    /// The context of a call `apply` (an application of a user definition)
    /// made in `scope`: a fresh frame of the definition with its arguments
    /// bound as uncached lazy values (`getOpContext(..., false)`, as
    /// `SpecProcessor.processConfigSpec` inlines a parameterized formula).
    /// Returns the definition called.
    ///
    /// # Errors
    /// A bug if `apply` is not such an application.
    pub fn scope_call(&self, scope: &Scope, apply: ExprId) -> Result<(Scope, DefId)> {
        self.admit_scoped_expr(scope, apply)?;
        self.validate_scope(scope)?;
        let (d, args): (&DefId, &[Arg]) = match &self.core.ir.node(apply).expr {
            Expr::Apply {
                callee: OpRef::Def(d),
                args,
            } => (d, args),
            Expr::Def(d) => (d, &[]),
            _ => return Err(EvalError::bug("scope_call on a node that is not a call")),
        };
        let d = self.core.redirect(*d);
        self.admit_args(scope, d, args)?;
        let def = self.admit_def(d)?;
        let parent = self.admit_parent(scope, d)?;
        let mut env = Env::new(
            d,
            def.depth,
            def.frame.len(),
            parent,
            scope.env.dynamic.clone(),
        );
        for (i, a) in args.iter().enumerate() {
            let sv = match a {
                Arg::Expr { expr, pass } => match pass {
                    Pass::Strict => Sv::from(self.core.eval(
                        &mut scope.env.clone(),
                        &St::constant(),
                        *expr,
                    )?),
                    Pass::Lazy | Pass::Direct => {
                        Sv::Thunk(Thunk::new(*expr, scope.env.clone(), false))
                    }
                },
                Arg::Op { op, .. } => Sv::op(self.core.op_argument(&scope.env, op)?),
            };
            env.bind(i, sv);
        }
        Ok((
            Scope {
                owner: self.core.ir.clone(),
                names: self.core.names.clone(),
                context: Arc::downgrade(&self.core),
                env,
                wrapper: scope.wrapper,
            },
            d,
        ))
    }

    /// Binds the zero-arity definitions of a `LET` (an [`Expr::Let`]) in
    /// `scope`, so that its body can be evaluated there. TLC does not bind
    /// them when it walks a specification (`processConfigSpec`, `getActions`):
    /// it finds each definition by its node and evaluates its body at every
    /// use. The thunks are therefore not cached, which is indistinguishable
    /// from TLC.
    ///
    /// # Errors
    /// If `let_expr` is not a `LET`.
    pub fn scope_let(&self, scope: &Scope, let_expr: ExprId) -> Result<Scope> {
        self.scope_let_mode(scope, let_expr, false)
    }

    /// Enters a LET reached during actual expression/query evaluation. Each
    /// zero-arity value retains its lexical creation context and TLC cachability;
    /// no body is evaluated. Structural planning uses [`Self::scope_let`].
    ///
    /// # Errors
    /// A foreign scope or an expression that is not an admitted LET.
    pub fn scope_eval_let(&self, scope: &Scope, let_expr: ExprId) -> Result<Scope> {
        self.scope_let_mode(scope, let_expr, true)
    }

    fn scope_let_mode(&self, scope: &Scope, let_expr: ExprId, cachable: bool) -> Result<Scope> {
        self.admit_scoped_expr(scope, let_expr)?;
        self.validate_scope(scope)?;
        let core = &self.core;
        let Expr::Let { defs, .. } = core.ir.expr(let_expr) else {
            return Err(EvalError::bug("scope_let on a node that is not a LET"));
        };
        let mut env = scope.env.clone();
        for &d in defs {
            if let DefScope::LetValue { slot, .. } = core.ir.def(d).scope {
                let body = core.ir.def(d).body;
                let value = if cachable {
                    Thunk::new(body, env.clone(), true)
                } else {
                    Thunk::temporal_let(body, env.clone())
                };
                env.bind(slot.index(), Sv::Thunk(value));
            }
        }
        Ok(Scope {
            owner: self.core.ir.clone(),
            names: self.core.names.clone(),
            context: Arc::downgrade(&self.core),
            env,
            wrapper: scope.wrapper,
        })
    }

    /// The scope without its instance substitutions: what TLC's context holds
    /// while `processConfigProps` walks under a substitution (TLC keeps the
    /// substitutions apart, to wrap them around what it finds).
    ///
    /// # Errors
    /// A foreign scope or inadmissible captured value.
    pub fn scope_without_substs(&self, scope: &Scope) -> Result<Scope> {
        self.validate_scope(scope)?;
        let mut env = scope.env.clone();
        env.dynamic.subst = None;
        Ok(Scope {
            owner: self.core.ir.clone(),
            names: self.core.names.clone(),
            context: Arc::downgrade(&self.core),
            env,
            wrapper: scope.wrapper,
        })
    }

    /// Binds a slot of the scope's own frame to a value: a variable of a split
    /// `\E`, or a parameter of an operator inlined with its value
    /// (`Tool.getActionsAppl`).
    ///
    /// # Errors
    /// A foreign scope, unknown slot or inadmissible value.
    pub fn scope_bind(&self, scope: &Scope, slot: Slot, v: Value) -> Result<Scope> {
        self.validate_scope(scope)?;
        if slot.index() >= scope.env.frame.slots.len() {
            return Err(crate::ContextError::new(
                crate::ContextErrorKind::UnknownId,
                "scope binding slot",
            )
            .into());
        }
        if self
            .admit_def(scope.def())?
            .params
            .get(slot.index())
            .is_some_and(|p| p.arity != 0)
        {
            return Err(crate::ContextError::new(
                crate::ContextErrorKind::Arity,
                "operator parameter requires an operator binding",
            )
            .into());
        }
        let mut env = scope.env.clone();
        env.bind(slot.index(), Sv::Val(v));
        Ok(Scope {
            owner: self.core.ir.clone(),
            names: self.core.names.clone(),
            context: Arc::downgrade(&self.core),
            env,
            wrapper: scope.wrapper,
        })
    }

    /// The values bound to the parameters of `def` in the innermost frame of
    /// `def` in `scope` (walking out through enclosing frames), in parameter
    /// order; `None` for a parameter bound to anything but a value. This is
    /// what TLC prints in an action's label (`Action.getLocation`).
    #[must_use]
    pub fn scope_params(&self, scope: &Scope, def: DefId) -> Vec<Option<Value>> {
        if self.validate_scope(scope).is_err() {
            return Vec::new();
        }
        let Some(d) = self.core.ir.defs().get(def.index()) else {
            return Vec::new();
        };
        let n = d.params.len();
        let mut f = Some(&scope.env.frame);
        while let Some(frame) = f {
            if frame.def == def {
                return (0..n)
                    .map(|i| match frame.slots.get(i) {
                        Some(Sv::Val(v)) => Some(v.clone()),
                        _ => None,
                    })
                    .collect();
            }
            f = frame.parent.as_ref();
        }
        vec![None; n]
    }

    /// Branches at the current dynamic depth for one ENABLED query.
    /// Captured older scopes and bindings entered later retain their own cutoffs.
    ///
    /// # Errors
    /// A foreign scope.
    pub fn scope_enabled(&self, scope: &Scope) -> Result<Scope> {
        self.validate_scope(scope)?;
        let mut result = scope.clone();
        result.env.dynamic.branch();
        Ok(result)
    }

    /// Looks up an actual substitution under the supplied evaluation control.
    /// `None` means absent; `Some(SlotView::Unset)` means explicitly unbound.
    /// Variable cutoff applies to primed reads inside ENABLED and all reads in
    /// its primed successor; constants are never hidden by that cutoff.
    ///
    /// # Errors
    /// A foreign scope/state or an unknown declaration.
    pub fn scope_substitution(
        &self,
        scope: &Scope,
        decl: dive_ir::DeclId,
        st: &St,
        primed: bool,
    ) -> Result<Option<SlotView>> {
        self.validate_scope(scope)?;
        self.validate_state_context(st)?;
        let declaration = self.core.ir.decls().get(decl.index()).ok_or_else(|| {
            crate::ContextError::new(
                crate::ContextErrorKind::UnknownId,
                "substitution declaration",
            )
        })?;
        let cutoff = declaration.variable
            && (st.is(crate::env::control::PRIMED)
                || (primed && st.is(crate::env::control::ENABLED)));
        Ok(scope
            .env
            .dynamic
            .lookup_cut(decl, cutoff)
            .map(|slot| match slot {
                Sv::Unset => SlotView::Unset,
                Sv::Val(value) => SlotView::Value(value.clone()),
                Sv::AnalysisBound => SlotView::AnalysisBound,
                Sv::AnalysisConstant => SlotView::AnalysisConstant,
                Sv::Thunk(thunk) => SlotView::Lazy(
                    thunk.expr,
                    Scope {
                        owner: self.core.ir.clone(),
                        names: self.core.names.clone(),
                        context: Arc::downgrade(&self.core),
                        env: thunk.env.clone(),
                        wrapper: scope.wrapper,
                    },
                ),
                Sv::Fcn(function) if function.rec_slot.is_some() && function.excepts.is_empty() => {
                    SlotView::Function(function.clone())
                }
                Sv::Fcn(_) | Sv::Op(_) => SlotView::Other,
            }))
    }

    /// The uncaptured top-level definition substituted for an operator.
    ///
    /// This only reads binding metadata. It does not execute the operator or
    /// prove its body pure. Lexical or dynamic captures and native/built-in
    /// operator values return `None`; a compiler must retain its named refusal
    /// for those contexts instead of dropping them.
    ///
    /// # Errors
    /// A foreign scope, unknown declaration, or inconsistent operator arity.
    pub fn scope_subst_operator(
        &self,
        scope: &Scope,
        decl: dive_ir::DeclId,
    ) -> Result<Option<DefId>> {
        self.validate_scope(scope)?;
        let declaration = self.core.ir.decls().get(decl.index()).ok_or_else(|| {
            crate::ContextError::new(
                crate::ContextErrorKind::UnknownId,
                "substitution declaration",
            )
        })?;
        let Some(Sv::Op(operator)) = scope.env.dynamic.lookup(decl) else {
            return Ok(None);
        };
        let crate::env::OpVal::Def {
            def,
            parent: None,
            dynamic: None,
        } = &**operator
        else {
            return Ok(None);
        };
        let target = self.admit_def(*def)?;
        if target.scope != DefScope::TopLevel || target.std.is_some() {
            return Ok(None);
        }
        if target.params.len() != declaration.arity as usize {
            return Err(crate::ContextError::new(
                crate::ContextErrorKind::Arity,
                "substituted operator argument count",
            )
            .into());
        }
        Ok(Some(*def))
    }

    /// The operator that the innermost substitution of `decl` in `scope`
    /// passes: its reference, with the scope of the frame it was written in
    /// for a `LAMBDA` or `LET` operator. `None` when `decl` has no operator
    /// bound to it.
    ///
    /// # Errors
    /// A foreign scope or an invalid definition index.
    pub fn scope_passed_operator(
        &self,
        scope: &Scope,
        decl: dive_ir::DeclId,
    ) -> Result<Option<(OpRef, Option<Scope>)>> {
        use crate::env::OpVal;
        self.validate_scope(scope)?;
        let Some(Sv::Op(operator)) = scope.env.dynamic.lookup(decl) else {
            return Ok(None);
        };
        let (op, parent) = match &**operator {
            OpVal::Def { def, parent, .. } => {
                let nested = self.admit_def(*def)?.scope != DefScope::TopLevel;
                (OpRef::Def(*def), parent.clone().filter(|_| nested))
            }
            OpVal::Std(op) => (OpRef::Std(*op), None),
            OpVal::Builtin(op) => (OpRef::Builtin(*op), None),
            OpVal::Const(c) => (OpRef::Const(*c), None),
            OpVal::Unbound(_) => return Ok(None),
        };
        let written = parent.map(|frame| Scope {
            owner: self.core.ir.clone(),
            names: self.core.names.clone(),
            context: Arc::downgrade(&self.core),
            env: Env {
                frame,
                ..scope.env.clone()
            },
            wrapper: scope.wrapper,
        });
        Ok(Some((op, written)))
    }

    /// What the innermost substitution of `decl` in `scope` holds, if any.
    #[must_use]
    pub fn scope_subst_slot(&self, scope: &Scope, decl: dive_ir::DeclId) -> SlotView {
        if self.validate_scope(scope).is_err() {
            return SlotView::Other;
        }
        match scope.env.dynamic.lookup(decl) {
            None | Some(Sv::Unset) => SlotView::Unset,
            Some(Sv::Val(v)) => SlotView::Value(v.clone()),
            Some(Sv::AnalysisBound) => SlotView::AnalysisBound,
            Some(Sv::AnalysisConstant) => SlotView::AnalysisConstant,
            Some(Sv::Thunk(t)) => SlotView::Lazy(
                t.expr,
                Scope {
                    owner: self.core.ir.clone(),
                    names: self.core.names.clone(),
                    context: Arc::downgrade(&self.core),
                    env: t.env.clone(),
                    wrapper: scope.wrapper,
                },
            ),
            Some(_) => SlotView::Other,
        }
    }

    /// Everything `scope` binds: its slots, those of the frames around it and
    /// the instance substitutions, with what those bind in turn. Nothing is
    /// evaluated.
    ///
    /// ```
    /// # fn example(ev: &dive_eval::Evaluator, scope: &dive_eval::Scope) {
    /// if ev.scope_captures(scope).is_empty() {
    ///     // Only definitions and constants supply values here.
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn scope_captures(&self, scope: &Scope) -> Vec<Captured> {
        if self.validate_scope(scope).is_err() {
            return vec![Captured::Other];
        }
        crate::env::captures(&scope.env)
    }

    /// What a local reference in `scope` holds.
    #[must_use]
    pub fn scope_slot(&self, scope: &Scope, r: LocalRef) -> SlotView {
        if self.validate_scope(scope).is_err() {
            return SlotView::Other;
        }
        let Some(frame) = scope.env.frame_up(r.up) else {
            return SlotView::Unset;
        };
        let slot = frame.slots.get(r.slot.index());
        match slot.map(|sv| sv.read_in(scope.env.dynamic.cut.is_some())) {
            None | Some(Sv::Unset) => SlotView::Unset,
            Some(Sv::Val(v)) => SlotView::Value(v.clone()),
            Some(Sv::AnalysisBound) => SlotView::AnalysisBound,
            Some(Sv::AnalysisConstant) => SlotView::AnalysisConstant,
            Some(Sv::Thunk(t)) => SlotView::Lazy(
                t.expr,
                Scope {
                    owner: self.core.ir.clone(),
                    names: self.core.names.clone(),
                    context: Arc::downgrade(&self.core),
                    env: t.env.clone(),
                    wrapper: scope.wrapper,
                },
            ),
            Some(Sv::Fcn(function))
                if function.rec_slot.is_some() && function.excepts.is_empty() =>
            {
                SlotView::Function(function.clone())
            }
            Some(_) => SlotView::Other,
        }
    }

    /// Whether the argument `expr`, written in `scope`, has to stay unevaluated
    /// even if it is constant, because the operator it is passed to could ask
    /// `ENABLED` about it. An instance binds the variable `v` to 0. Then `v`
    /// is 0, but `v'` under the instance's own `ENABLED` is an unknown, and
    /// the value 0 no longer tells which. Only the default profile keeps the
    /// two apart (`crate::enabled_scope`).
    ///
    /// Unsure cases are "yes": an unevaluated argument has the same value.
    #[must_use]
    pub fn scope_keeps_argument(&self, scope: &Scope, expr: ExprId) -> bool {
        const WORK: usize = 4096;
        if !self.core.isolates_enabled || self.validate_scope(scope).is_err() {
            return false;
        }
        let ir = &self.core.ir;
        // A tree, its scope, and whether the scope holds the names it reads.
        // It does not inside a definition the tree uses, whose arguments are
        // in the tree too.
        let mut todo = vec![(expr, scope.clone(), true)];
        let mut defs = std::collections::HashSet::new();
        for _ in 0..WORK {
            let Some((expr, scope, names)) = todo.pop() else {
                return false;
            };
            let Some(node) = ir.nodes().get(expr.index()) else {
                return true;
            };
            match &node.expr {
                Expr::SubstRef { decl, .. } if ir.decl(*decl).variable => return true,
                // A constant of the instance stands for its value.
                Expr::SubstRef { decl, .. } => {
                    if let SlotView::Lazy(value, written) = self.scope_subst_slot(&scope, *decl) {
                        todo.push((value, written, true));
                    }
                }
                Expr::Local(local) if names => {
                    if let SlotView::Lazy(value, written) = self.scope_slot(&scope, *local) {
                        todo.push((value, written, true));
                    }
                }
                Expr::Subst { .. } => return true,
                Expr::Def(def) if defs.insert(*def) => {
                    todo.push((ir.def(*def).body, scope.clone(), false));
                }
                Expr::Let { defs: local, .. } => {
                    todo.extend(
                        local
                            .iter()
                            .map(|def| (ir.def(*def).body, scope.clone(), names)),
                    );
                }
                _ => {}
            }
            for op in node.expr.op_refs() {
                if let OpRef::Def(def) = op
                    && defs.insert(*def)
                {
                    todo.push((ir.def(*def).body, scope.clone(), false));
                }
            }
            node.expr
                .for_each_child(|child| todo.push((child, scope.clone(), names)));
        }
        true
    }

    /// The bindings of a bounded `\E` (an [`Expr::Quant`]) in `scope`, in
    /// TLC's enumeration order (`ContextEnumerator`, first variable fastest):
    /// one scope per binding, each with the variables bound. The domains are
    /// evaluated in `st` (TLC's `getActions` uses the empty state).
    ///
    /// # Errors
    /// Any error evaluating or enumerating a domain.
    pub fn scope_bindings(&self, scope: &Scope, quant: ExprId, st: &St) -> Result<Vec<Scope>> {
        self.admit_scoped_expr(scope, quant)?;
        self.validate_scope(scope)?;
        self.validate_state_context(st)?;
        let core = &self.core;
        let Expr::Quant { bounds, .. } = core.ir.expr(quant) else {
            return Err(EvalError::bug(
                "scope_bindings on a node that is not a quantifier",
            ));
        };
        let mut env = scope.env.clone();
        let mut out = Vec::new();
        core.for_each_context(&mut env, st, bounds, quant, &mut |_, env| {
            out.push(Scope {
                owner: self.core.ir.clone(),
                names: self.core.names.clone(),
                context: Arc::downgrade(&self.core),
                env: env.clone(),
                wrapper: scope.wrapper,
            });
            Ok(true)
        })?;
        Ok(out)
    }

    /// Enumerates finite bindings of a quantifier, set filter/map or function
    /// constructor with entry-count bounds.
    /// Explicit sets, intervals and structurally finite lazy constructors are
    /// supported. Domain entries, materialized component/value slots and
    /// Cartesian bindings are each bounded by `limit`, before retaining
    /// them. Pure captured filters over bounded structural inputs are admitted;
    /// infinite, opaque and unresolved-effect domains remain explicit refusals.
    /// Order is the profile's exploration order, first variable fastest.
    /// This is expression binding, not successor generation.
    ///
    /// # Errors
    /// Missing/nonfinite bounds, domain evaluation or tuple-pattern errors,
    /// and explicit domain/binding resource limits.
    pub fn scope_bindings_bounded(
        &self,
        scope: &Scope,
        quant: ExprId,
        st: &St,
        limit: usize,
    ) -> Result<Vec<Scope>> {
        let columns = self.bounded_binding_columns(scope, quant, st, limit)?;
        self.bounded_body_contexts(scope, quant, &columns, limit)
    }

    // All domain evaluation, bounded-domain inspection and enumeration remains
    // before any body. The public eager API and private cursor share this order.
    fn bounded_binding_columns(
        &self,
        scope: &Scope,
        quant: ExprId,
        st: &St,
        limit: usize,
    ) -> Result<Vec<BindingColumn>> {
        self.admit_scoped_expr(scope, quant)?;
        self.validate_scope(scope)?;
        self.validate_state_context(st)?;
        let core = &self.core;
        let bounds: &[dive_ir::Bound] = match core.ir.expr(quant) {
            Expr::Quant { bounds, .. }
            | Expr::SetMap { bounds, .. }
            | Expr::FcnCons { bounds, .. } => bounds,
            Expr::SetFilter { bound, .. } => std::slice::from_ref(bound),
            _ => return Err(EvalError::bug("bounded bindings require a finite binder")),
        };
        let mut columns = Vec::new();
        let mut entries = 0_usize;
        let mut budget = crate::bounded_domain::Budget::new(limit, core.opts.max_depth, core.ctx);
        for b in bounds {
            let dom = b
                .domain
                .ok_or_else(|| EvalError::unsupported("unbounded quantifier"))?;
            let Value::Set(set) = self.eval_scoped(scope, dom, st)? else {
                return Err(EvalError::unsupported("quantifier domain is not a set"));
            };
            budget.set(&set, 0)?;
            let size = usize::try_from(set.size(core.ctx)?)
                .map_err(|_| EvalError::resource_limit("quantifier domain entries"))?;
            entries = entries
                .checked_add(size)
                .filter(|n| *n <= limit)
                .ok_or_else(|| EvalError::resource_limit("quantifier domain entries"))?;
            let values = core.explore(&set)?;
            if b.tuple {
                columns.push((
                    b.vars.iter().map(|slot| slot.index()).collect(),
                    true,
                    values,
                ));
            } else {
                for &v in &b.vars {
                    columns.push((vec![v.index()], false, values.clone()));
                }
            }
        }
        Ok(columns)
    }

    fn bounded_binding_count(columns: &[BindingColumn], limit: usize) -> Result<usize> {
        columns
            .iter()
            .try_fold(1_usize, |n, (_, _, ds)| n.checked_mul(ds.len()))
            .filter(|n| *n <= limit)
            .ok_or_else(|| EvalError::resource_limit("quantifier bindings"))
    }

    pub(crate) fn bounded_body_contexts(
        &self,
        scope: &Scope,
        quant: ExprId,
        columns: &[BindingColumn],
        limit: usize,
    ) -> Result<Vec<Scope>> {
        let count = Self::bounded_binding_count(columns, limit)?;
        let mut result = Vec::with_capacity(count);
        for i in 0..count {
            let mut scope = scope.clone();
            let mut quotient = i;
            for (slots, tuple, values) in columns {
                let value = &values[quotient % values.len()];
                quotient /= values.len();
                self.core
                    .bind_one(&mut scope.env, slots, *tuple, value, quant)?;
            }
            result.push(scope);
        }
        Ok(result)
    }

    /// Binds each finite constructor/quantifier variable to a pure unknown.
    /// This context is only for conservative level and purity analysis of
    /// state-dependent domains. It does not evaluate a domain, assume it is
    /// finite, or choose a sample value. Every slot is conservatively state
    /// level and cannot be forced by the interpreter. Runtime evaluation
    /// must use the original scope with concrete bounded domain bindings.
    ///
    /// # Errors
    /// A non-binder expression or an unbounded domain.
    pub fn scope_binder_analysis(&self, scope: &Scope, expr: ExprId) -> Result<Scope> {
        self.binder_analysis(scope, expr, &Sv::AnalysisBound)
    }

    /// Binds each variable of a finite non-recursive binder over a constant
    /// domain to a pure constant-level unknown ([`SlotView::AnalysisConstant`]).
    ///
    /// Static level and purity analysis visits the body once in this context
    /// instead of once per binding: a bound value is a constant that cannot
    /// change the body's effects or the level of anything but itself. The
    /// domain is not evaluated, assumed finite or sampled; forcing a slot is
    /// the [`EvalError::is_analysis_only`] refusal. The caller must have
    /// established that every domain is constant level and pure. Runtime
    /// evaluation must use the original scope with concrete bindings.
    ///
    /// # Errors
    /// A non-binder or recursive-function expression, or an unbounded domain.
    pub fn scope_constant_binder_analysis(&self, scope: &Scope, expr: ExprId) -> Result<Scope> {
        self.admit_scoped_expr(scope, expr)?;
        if matches!(self.core.ir.expr(expr), Expr::RecFcn { .. }) {
            return Err(EvalError::bug(
                "constant binder analysis of a recursive function",
            ));
        }
        self.binder_analysis(scope, expr, &Sv::AnalysisConstant)
    }

    fn binder_analysis(&self, scope: &Scope, expr: ExprId, unknown: &Sv) -> Result<Scope> {
        self.admit_scoped_expr(scope, expr)?;
        self.validate_scope(scope)?;
        let bounds: &[dive_ir::Bound] = match self.core.ir.expr(expr) {
            Expr::Quant { bounds, .. }
            | Expr::SetMap { bounds, .. }
            | Expr::FcnCons { bounds, .. }
            | Expr::RecFcn { bounds, .. } => bounds,
            Expr::SetFilter { bound, .. } => std::slice::from_ref(bound),
            _ => return Err(EvalError::bug("analysis scope requires a finite binder")),
        };
        let mut result = scope.clone();
        if let Expr::RecFcn { name, .. } = self.core.ir.expr(expr) {
            result.env.bind(name.index(), Sv::AnalysisBound);
        }
        for bound in bounds {
            if bound.domain.is_none() {
                return Err(EvalError::unsupported("unbounded analysis domain"));
            }
            for slot in &bound.vars {
                result.env.bind(slot.index(), unknown.clone());
            }
        }
        Ok(result)
    }

    /// Evaluates `expr` in `scope`.
    ///
    /// # Errors
    /// Any evaluation error, refusal or resource limit.
    pub fn eval_scoped(&self, scope: &Scope, expr: ExprId, st: &St) -> Result<Value> {
        self.admit_scoped_expr(scope, expr)?;
        self.validate_scope(scope)?;
        self.validate_state_context(st)?;
        let mut env = scope.env.clone();
        env.dynamic.change_slot = crate::concrete_update::concrete_slot(st);
        let ev = self.core.eval(&mut env, st, expr)?;
        self.core.force_fcn(ev)
    }

    /// The Boolean values that `expr` may still have in `scope`, where
    /// [`Self::eval_scoped`] failed: an operand before the failure may be one
    /// dive cannot decide, and decide the whole. None for an expression with
    /// an effect.
    ///
    /// # Errors
    /// A bug in dive. A part that meets a limit adds no value.
    pub fn possible_scoped(&self, scope: &Scope, expr: ExprId, st: &St) -> Result<crate::Possible> {
        self.admit_scoped_expr(scope, expr)?;
        self.validate_scope(scope)?;
        self.validate_state_context(st)?;
        let mut env = scope.env.clone();
        env.dynamic.change_slot = crate::concrete_update::concrete_slot(st);
        self.core.possible(&env, st, expr)
    }

    /// Evaluates an argument of an operator application in `scope`, as TLC's
    /// `getActionsAppl` does before it inlines the operator
    /// (`this.eval(args[i], con, TLCState.Empty)`).
    ///
    /// # Errors
    /// Any evaluation error; an operator argument is not a value.
    pub fn eval_arg(&self, scope: &Scope, arg: &Arg, st: &St) -> Result<Value> {
        self.validate_scope(scope)?;
        self.validate_state_context(st)?;
        match arg {
            Arg::Expr { expr, .. } => self.eval_scoped(scope, *expr, st),
            Arg::Op { .. } => Err(EvalError::unsupported(
                "an operator argument where TLC expects a value",
            )),
        }
    }

    /// Evaluates the body of a zero-arity definition at start-up and keeps
    /// the value for every later use, as `SpecProcessor.processConstantDefns`
    /// does (`WorkerValue.demux(opDefEvaluator, opDef.getBody())`, then
    /// `opDef.setToolObject(toolId, val)`). The body is evaluated every time
    /// this is called, as TLC evaluates it every time it meets it; the first
    /// value is kept (TLC keeps the last, which is the same value unless the
    /// definition draws random values). On failure nothing is kept and the
    /// definition stays lazy; TLC swallows the error.
    ///
    /// A function TLC would keep as a lambda (`FcnLambdaValue`) is not kept:
    /// the definition stays lazy, and `Ok(None)` is returned. dive has no
    /// value form for such a function, and re-evaluating it is
    /// indistinguishable unless it is impure.
    ///
    /// Nor is the value of a definition that reads `TLCGet("level")`
    /// ([`dive_ir::Effects::READS_LEVEL`]), which differs between states
    /// (D-086). TLC's level bound misses a read through an operator
    /// argument, so TLC keeps the value it has at level 1.
    ///
    /// # Errors
    /// The evaluation error, which the binding stage swallows as TLC does.
    pub fn precompute(&self, def: DefId) -> Result<Option<Value>> {
        let core = &self.core;
        let d = self.admit_def(def)?;
        let mut env = Env::new(def, d.depth, d.frame.len(), None, Dyn::default());
        let st = St::constant()
            .with_control(crate::env::control::CONST | crate::env::control::PRECOMPUTE);
        // Pure calls repeated within this evaluation are evaluated once
        // (`crate::startup_calls`); their results last only as long as it.
        let lock = || {
            core.startup_calls
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
        };
        *lock() = Some(crate::startup_calls::StartupCalls::default());
        let ev = core.eval(&mut env, &st, d.body);
        if let Some(calls) = lock().take() {
            core.startup_call_hits
                .fetch_add(calls.hits, std::sync::atomic::Ordering::Relaxed);
        }
        let ev = ev?;
        let Ev::V(v) = ev else {
            return Ok(None);
        };
        if d.effects.intersects(dive_ir::Effects::READS_LEVEL) {
            return Ok(None);
        }
        if let Some(cell) = core.startup.get(def.index()) {
            let _ = cell.set(v.clone());
        }
        Ok(Some(v))
    }

    /// The value [`Evaluator::precompute`] kept for a definition.
    #[must_use]
    pub fn precomputed(&self, def: DefId) -> Option<Value> {
        self.core
            .startup
            .get(def.index())
            .and_then(|c| c.get())
            .cloned()
    }

    /// The substitutions around the instance at `e`, when its bindings are
    /// the innermost ones of `link` and each was made under those around it.
    #[allow(
        clippy::option_option,
        reason = "no such instance, one around none and one around another are three cases"
    )]
    fn entered<'a>(
        &self,
        e: ExprId,
        link: Option<&'a Arc<SubstLink>>,
    ) -> Option<Option<&'a Arc<SubstLink>>> {
        let Expr::Subst { bindings, .. } = &self.core.ir.nodes().get(e.index())?.expr else {
            return None;
        };
        if bindings.is_empty() {
            return None;
        }
        let mut outer = link;
        for binding in bindings.iter().rev() {
            let bound = outer?;
            if bound.decl != binding.decl {
                return None;
            }
            outer = bound.next.as_ref();
        }
        let within = |dynamic: &Dyn| match (&dynamic.subst, outer) {
            (None, None) => true,
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            _ => false,
        };
        let mut inner = link;
        for binding in bindings.iter().rev() {
            let bound = inner?;
            let same = match (&binding.value, &bound.val) {
                (Arg::Expr { expr, .. }, Sv::Thunk(thunk)) => {
                    thunk.expr == *expr && within(&thunk.env.dynamic)
                }
                (Arg::Expr { expr, .. }, Sv::Val(value)) => self.is_literal(*expr, value),
                (Arg::Op { op, .. }, Sv::Op(value)) => self.is_operator(op, value, outer, &within),
                _ => false,
            };
            if !same {
                return None;
            }
            inner = bound.next.as_ref();
        }
        Some(outer)
    }

    /// Whether `e` is a literal with the value `value`.
    fn is_literal(&self, e: ExprId, value: &Value) -> bool {
        matches!(self.core.lits.get(e.index()), Some(crate::core::Lit::Val(known)) if known == value)
    }

    /// Whether an instance entered under the substitutions `outer` binds the
    /// operator `op` as `value`.
    fn is_operator(
        &self,
        op: &OpRef,
        value: &crate::env::OpVal,
        outer: Option<&Arc<SubstLink>>,
        within: &dyn Fn(&Dyn) -> bool,
    ) -> bool {
        use crate::env::OpVal;
        match (op, value) {
            (OpRef::Def(d), OpVal::Def { def, dynamic, .. }) => {
                self.core.redirect(*d) == *def && dynamic.as_ref().is_none_or(within)
            }
            (OpRef::Std(a), OpVal::Std(b)) => a == b,
            (OpRef::Builtin(a), OpVal::Builtin(b)) => a == b,
            (OpRef::Const(a), OpVal::Const(b)) => a == b,
            (OpRef::Const(c), OpVal::Def { def, .. }) => matches!(
                self.constant_binding(*c),
                Some(crate::ConstBinding::Def(d)) if self.core.redirect(d) == *def
            ),
            // It is passed on as the enclosing instance binds it.
            (OpRef::Subst(decl), value) => {
                let mut link = outer;
                while let Some(bound) = link {
                    if bound.decl == *decl {
                        return matches!(&bound.val, Sv::Op(outer) if same_operator(outer, value));
                    }
                    link = bound.next.as_ref();
                }
                false
            }
            _ => false,
        }
    }
}

impl crate::core::Core {
    /// Binds `bindings` (an instance's substitutions) over `env`: lazy values
    /// over the outer context, cached or not as TLC creates them.
    pub(crate) fn bind_subst(
        self: &Arc<Self>,
        env: &Env,
        st: &St,
        bindings: &[dive_ir::SubstBinding],
        cachable: bool,
    ) -> Result<Env> {
        let outer = env.clone();
        let mut env1 = env.clone();
        for b in bindings {
            let val = match &b.value {
                Arg::Expr { expr, pass } => match pass {
                    Pass::Strict => Sv::from(self.eval(&mut outer.clone(), st, *expr)?),
                    Pass::Lazy | Pass::Direct => {
                        Sv::Thunk(Thunk::new(*expr, outer.clone(), cachable))
                    }
                },
                Arg::Op { op, .. } => Sv::op(self.op_argument(&outer, op)?),
            };
            env1.dynamic.push(b.decl, val);
        }
        Ok(env1)
    }
}

/// Whether `a` and `b` are one operator passed from one context.
fn same_operator(a: &crate::env::OpVal, b: &crate::env::OpVal) -> bool {
    use crate::env::OpVal;
    match (a, b) {
        (
            OpVal::Def { def, dynamic, .. },
            OpVal::Def {
                def: other,
                dynamic: around,
                ..
            },
        ) => {
            let link = |dynamic: &Option<Dyn>| dynamic.as_ref().and_then(|d| d.subst.clone());
            def == other
                && match (link(dynamic), link(around)) {
                    (None, None) => true,
                    (Some(a), Some(b)) => Arc::ptr_eq(&a, &b),
                    _ => false,
                }
        }
        (OpVal::Std(a), OpVal::Std(b)) => a == b,
        (OpVal::Builtin(a), OpVal::Builtin(b)) => a == b,
        (OpVal::Const(a), OpVal::Const(b)) => a == b,
        _ => false,
    }
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "owned capture-identity fixtures")]
mod operator_capture_tests {
    use super::*;
    use crate::env::OpVal;

    #[test]
    fn split_operator_metadata_rejects_foreign_and_captured_contexts() {
        let analysis = dive_sema::analyze_source(
            "SplitOperator.tla",
            "---- MODULE SplitOperator ----\nCONSTANT F(_)\nTarget(v)==v\nRoot==TRUE\n====\n",
            &dive_sema::Options::default(),
        );
        assert!(analysis.accepted());
        let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
        let ev = Evaluator::new(crate::Model::new(ir.clone()), crate::Options::default())
            .expect("evaluator");
        let def = ir.root_def("Target").expect("Target");
        let root = ir.root_def("Root").expect("Root");
        let decl = ir.consts()[0];
        let mut scope = ev.scope(root).expect("scope");
        scope.env.dynamic.push(
            decl,
            Sv::op(OpVal::Def {
                def,
                parent: None,
                dynamic: None,
            }),
        );
        assert_eq!(
            ev.scope_subst_operator(&scope, decl).expect("metadata"),
            Some(def)
        );
        let other = Evaluator::new(crate::Model::new(ir.clone()), crate::Options::default())
            .expect("other evaluator");
        assert!(other.scope_subst_operator(&scope, decl).is_err());
        assert!(
            ev.scope_subst_operator(&scope, dive_ir::DeclId(u32::MAX))
                .is_err()
        );
        for (parent, dynamic) in [
            (Some(scope.env.frame.clone()), None),
            (None, Some(Dyn::default())),
        ] {
            let mut retained = scope.clone();
            retained.env.dynamic.push(
                decl,
                Sv::op(OpVal::Def {
                    def,
                    parent,
                    dynamic,
                }),
            );
            assert!(
                ev.scope_subst_operator(&retained, decl)
                    .expect("captured metadata")
                    .is_none()
            );
        }
    }

    #[test]
    fn pure_source_walk_requires_the_original_frozen_bindings() {
        let analysis = dive_sema::analyze_source(
            "PureWalk.tla",
            "---- MODULE PureWalk ----\nEXTENDS TLC\nGood == TRUE\nBad == PrintT(TRUE)\n====\n",
            &dive_sema::Options::default(),
        );
        let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
        let evaluator = || {
            Evaluator::new(crate::Model::new(ir.clone()), crate::Options::default())
                .expect("evaluator")
        };
        let ev = evaluator();
        let good = ir.root_def("Good").expect("good");
        let expr = ir.def(good).body;
        let sc = ev.scope(good).expect("scope");
        assert!(sc.shares_pure_source_walk(&sc.clone(), &ev, expr));
        assert!(!sc.shares_pure_source_walk(&sc, &evaluator(), expr));
        assert!(!sc.shares_pure_source_walk(
            &sc,
            &ev,
            ir.def(ir.root_def("Bad").expect("bad")).body
        ));
        let mut changed = sc.clone();
        changed.env.dynamic.change_slot = Some(Arc::default());
        assert!(!sc.shares_pure_source_walk(&changed, &ev, expr));
        assert!(!changed.shares_pure_source_walk(&changed, &ev, expr));
    }

    #[test]
    fn same_lexical_frame_is_inspected_under_each_dynamic_context() {
        let analysis = dive_sema::analyze_source(
            "CaptureIdentity.tla",
            "---- MODULE CaptureIdentity ----\nEXTENDS TLC\nCONSTANT A(_)\nGood(v)==v\nEvil(v)==PrintT(v)\nProbe(v)==A(v)\nHolder(F(_),saved)==TRUE\nRoot(a,b)==TRUE\n====\n",
            &dive_sema::Options::default(),
        );
        assert!(analysis.accepted());
        let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
        let ev = Evaluator::new(crate::Model::new(ir.clone()), crate::Options::default())
            .expect("evaluator");
        let def = |name| ir.root_def(name).expect("definition");
        let operator = |def| {
            Sv::op(OpVal::Def {
                def,
                parent: None,
                dynamic: None,
            })
        };
        let mut shared = ev.scope(def("Holder")).expect("holder").env;
        shared.bind(0, operator(def("Probe")));
        shared.bind(1, Sv::AnalysisBound);
        let decl = ir
            .decls()
            .iter()
            .position(|d| d.name.as_str() == "A")
            .map(|i| dive_ir::DeclId(u32::try_from(i).expect("decl")))
            .expect("A");
        let contexts: Vec<_> = ["Good", "Evil"]
            .into_iter()
            .map(|name| {
                let mut env = shared.clone();
                env.dynamic.push(decl, operator(def(name)));
                env
            })
            .collect();
        assert!(Arc::ptr_eq(&contexts[0].frame, &contexts[1].frame));
        let mut scope = ev.scope(def("Root")).expect("root");
        for (i, env) in contexts.into_iter().enumerate() {
            scope.env.bind(
                i,
                Sv::Thunk(Thunk::new(ir.def(def("Root")).body, env, false)),
            );
        }
        let projected = ev
            .scope_operator_captures(&scope, &mut 1_000)
            .expect("ownership and work")
            .expect("known user targets");
        assert!(
            projected
                .iter()
                .any(|(expr, _)| *expr == ir.def(def("Evil")).body)
        );
        let probe_contexts: Vec<_> = projected
            .iter()
            .filter(|(expr, _)| *expr == ir.def(def("Probe")).body)
            .collect();
        assert_eq!(probe_contexts.len(), 2);
        let bindings: Vec<_> = probe_contexts
            .iter()
            .map(
                |(_, context)| match context.env.dynamic.lookup(decl).expect("substitution") {
                    Sv::Op(op) => match &**op {
                        OpVal::Def { def, .. } => *def,
                        _ => def("Root"),
                    },
                    _ => def("Root"),
                },
            )
            .collect();
        assert!(bindings.contains(&def("Good")) && bindings.contains(&def("Evil")));
        let mut at = scope.clone();
        at.env.dynamic.at = Some(true.into());
        assert!(
            ev.scope_operator_captures(&at, &mut 1_000)
                .expect("at refusal")
                .is_none()
        );
        assert_eq!(ev.take_output(), Vec::<String>::new());
    }
}

#[cfg(test)]
mod bounded_count_tests {
    use super::*;

    #[test]
    fn no_columns_is_one_binding_but_empty_domain_is_zero_even_at_zero_limit() {
        assert_eq!(Evaluator::bounded_binding_count(&[], 1), Ok(1));
        assert_eq!(
            Evaluator::bounded_binding_count(&[], 0),
            Err(EvalError::resource_limit("quantifier bindings"))
        );
        let columns = vec![(vec![0], false, Arc::<[Value]>::from([]))];
        assert_eq!(Evaluator::bounded_binding_count(&columns, 0), Ok(0));
    }
}
