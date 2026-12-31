//! Side effects that remain after start-up.
//!
//! The binder evaluates each zero-arity constant-level definition once at
//! start-up and keeps its value, as TLC's `SpecProcessor.processConstantDefns`
//! does; a configured `Op = v` likewise replaces a definition by a value.
//! Checking then reads the kept value and never evaluates the body again, so
//! a `RandomElement` in such a body draws once, from the run's start-up
//! stream (reported with its seed), and never while checking. The IR's
//! syntactic [`Effects::IMPURE`] flag cannot see this: it propagates through
//! every reference. [`Evaluator::impure_after_startup`] answers the same
//! question with the fixed definitions as values, and is conservative in
//! every case it does not resolve.

use std::collections::HashMap;
use std::sync::OnceLock;

use dive_ir::{Arg, DefId, DefScope, Effects, Expr, ExprId, OpRef, SlotKind, StdOp};
use dive_value::Value;

use crate::env::{Env, Sv};
use crate::{ConstBinding, Evaluator, Scope};

impl crate::core::Core {
    /// Whether some configured redirect evaluates a body whose IR effects
    /// are impure. The IR's flags propagate through syntactic references
    /// only, so a node that reaches such a redirect can look pure.
    pub(crate) fn impure_redirect(&self) -> bool {
        let impure = |t: DefId| {
            self.ir
                .defs()
                .get(self.redirect(t).index())
                .is_none_or(|d| {
                    d.effects.intersects(Effects::IMPURE) || d.std.is_some_and(StdOp::impure)
                })
        };
        self.redirects.iter().any(|(&s, &t)| s != t && impure(t))
            || self.consts.iter().flatten().any(|b| match b {
                ConstBinding::Def(t) => impure(*t),
                ConstBinding::Value(_) => false,
            })
    }
}

impl Evaluator {
    /// Whether start-up fixed the value of `def` for the whole run: it was
    /// precomputed to an eager value, or the configuration assigns it a
    /// value, it is not redirected to another definition, and no configured
    /// redirect ([`Self::redirect_target`]) evaluates its body.
    ///
    /// A precomputed value that holds a deferred set anywhere inside it
    /// (`{x \in S : P}` or `{e : x \in S}` kept lazy) is not fixed: each
    /// membership test or enumeration evaluates its predicate or map again
    /// while checking, so its body still runs after start-up.
    ///
    /// ```
    /// # fn example(ev: &dive_eval::Evaluator, d: dive_ir::DefId) {
    /// if ev.startup_fixed(d) {
    ///     assert!(ev.precomputed(d).is_some() || ev.is_value_override(d));
    ///     assert!(!ev.redirect_target(d));
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn startup_fixed(&self, def: DefId) -> bool {
        self.redirected(def) == def
            && (self.precomputed_eager(def) || self.is_value_override(def))
            && !self.redirect_target(def)
    }

    /// Whether `def` has a precomputed value with no deferred set anywhere
    /// inside it. The answer is kept once the value is set, which start-up
    /// does at most once.
    fn precomputed_eager(&self, def: DefId) -> bool {
        let core = &self.core;
        let (Some(value), Some(eager)) = (
            core.startup.get(def.index()).and_then(OnceLock::get),
            core.startup_eager.get(def.index()),
        ) else {
            return false;
        };
        *eager.get_or_init(|| no_deferred_set(value))
    }

    /// Whether a configured redirect evaluates `def`'s body at each use,
    /// whatever value start-up gave `def` itself: it is the target of an
    /// `Op <- def` override (of a definition or of a Java-implemented
    /// operator), or of a constant bound by `C <- def`
    /// (`SpecProcessor.java:276-316`).
    ///
    /// ```
    /// # fn example(ev: &dive_eval::Evaluator, d: dive_ir::DefId) {
    /// if ev.redirect_target(d) {
    ///     assert!(!ev.startup_fixed(d));
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn redirect_target(&self, def: DefId) -> bool {
        let core = &self.core;
        core.redirects
            .iter()
            .any(|(&s, &t)| s != t && core.redirect(t) == def)
            || core.consts.iter().flatten().any(|b| match b {
                ConstBinding::Def(t) => core.redirect(*t) == def,
                ConstBinding::Value(_) => false,
            })
    }

    /// The definition a constant bound by `C <- D` evaluates at each use.
    fn bound_def(&self, c: dive_ir::ConstId) -> Option<DefId> {
        match self.core.consts.get(c.index()) {
            Some(Some(ConstBinding::Def(d))) => Some(*d),
            _ => None,
        }
    }

    pub(crate) fn impure_redirect(&self) -> bool {
        self.core.impure_redirect()
    }

    /// Project known plain scalar assignments through INSTANCE and operator
    /// arguments with the same effect propagation as source lowering. Configured
    /// redirects can introduce effects absent from the source inventory.
    pub(crate) fn configured_effects(&self) -> Option<&[Effects]> {
        self.core
            .configured_effects
            .get_or_init(|| {
                let ir = self.ir();
                let mut fixed = std::collections::BTreeSet::new();
                for (&id, value) in &self.core.def_values {
                    let def = ir.defs().get(id.index())?;
                    if matches!(value, Value::Str(_) | Value::Bool(_) | Value::Int(_))
                        && def.std.is_none()
                        && def.params.is_empty()
                        && def.effects.intersects(Effects::IMPURE)
                        && self.redirected(id) == id
                        && !self.redirect_target(id)
                    {
                        fixed.insert(id);
                    }
                }
                if fixed.is_empty() || self.impure_redirect() {
                    return None;
                }
                Some(ir.effects_with_fixed_definitions(&fixed))
            })
            .as_deref()
    }

    /// The effects of each expression when every definition whose value
    /// start-up fixed ([`Self::startup_fixed`]) is that value. A definition
    /// that reads `TLCGet("level")` is not fixed (D-086), unless the
    /// configuration gives its value.
    pub(crate) fn effects_after_startup(&self) -> &[Effects] {
        self.core.effects_after_startup.get_or_init(|| {
            let ir = self.ir();
            let fixed: std::collections::BTreeSet<DefId> = ir
                .defs()
                .iter()
                .enumerate()
                .filter(|(_, def)| {
                    def.std.is_none()
                        && def.params.is_empty()
                        && def.effects.intersects(Effects::CHANGES)
                })
                .filter_map(|(i, _)| u32::try_from(i).ok().map(DefId))
                .filter(|&id| self.startup_fixed(id))
                .collect();
            if fixed.is_empty() {
                return ir.nodes().iter().map(|node| node.effects).collect();
            }
            ir.effects_with_fixed_definitions(&fixed)
        })
    }

    /// Which of [`Effects::CHANGES`] the source expression `expr` has once
    /// start-up is over: a definition whose value start-up fixed is a value.
    /// What the names bound around it hold is not looked at
    /// ([`Self::keeps_value`]). Call it after start-up.
    #[must_use]
    pub fn changes_after_startup(&self, expr: ExprId) -> Effects {
        self.effects_after_startup()
            .get(expr.index())
            .map_or(Effects::CHANGES, |effects| effects.host())
    }

    /// Whether the source expression is marked impure after accounting for
    /// plain scalar configuration assignments. Use the evaluator's separate
    /// scope and callable checks for dynamically supplied arguments.
    ///
    /// ```
    /// # fn example(ev: &dive_eval::Evaluator, e: dive_ir::ExprId, scope: &dive_eval::Scope) {
    /// let may_run_effect = ev.source_may_have_effects(e) || ev.scope_shares_side_effects(scope);
    /// # let _ = may_run_effect;
    /// # }
    /// ```
    #[must_use]
    pub fn source_may_have_effects(&self, expr: ExprId) -> bool {
        self.configured_effects()
            .and_then(|es| es.get(expr.index()).copied())
            .or_else(|| self.ir().nodes().get(expr.index()).map(|n| n.effects))
            .is_none_or(|flags| flags.intersects(Effects::IMPURE))
    }

    /// Whether evaluating `expr` while checking can have a side effect
    /// (output, registers, randomness, time, I/O or checker state): its
    /// IR [`Effects::IMPURE`] flag, except that a definition
    /// [`Self::startup_fixed`] is a value, and that a configured redirect
    /// (`Op <- D`, `C <- D`) reaches `D`'s body. When some redirect reaches
    /// an impure body, the IR's flags, which follow syntactic references
    /// only, are not trusted and the walk visits every reachable node. A read
    /// of a bound variable is a value. A read of a definition's own parameter
    /// is a value when the walk reaches the definition only as the callee of
    /// calls it visits, so that it also visits every argument the parameter
    /// can be bound to. A read of an instance declaration runs one of the
    /// expressions some `INSTANCE` substitutes for it, so it is a value when
    /// every such expression is, walked without a known frame. Every source
    /// the walk does not resolve (operator parameters and operator
    /// substitutions, `LET` reads, a parameter of a definition passed as an
    /// operator argument or of an unknown frame, an unknown node) counts as
    /// impure.
    ///
    /// ```
    /// # fn example(ev: &dive_eval::Evaluator, e: dive_ir::ExprId) {
    /// if !ev.impure_after_startup(e) {
    ///     // Evaluating `e` while checking has no side effect.
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn impure_after_startup(&self, expr: ExprId) -> bool {
        self.startup_walk(expr, Ctx::Unknown, false)
    }

    /// [`Self::impure_after_startup`] for `expr` evaluated in `scope`: a
    /// read of a parameter of a frame in `scope` is a value when the slot
    /// holds a value, and otherwise runs its argument, which the walk
    /// follows in the argument's own scope. `LET` reads still count as
    /// impure. The caller still checks
    /// [`Self::scope_shares_side_effects`].
    ///
    /// ```
    /// # fn example(ev: &dive_eval::Evaluator, e: dive_ir::ExprId, scope: &dive_eval::Scope) {
    /// if !ev.impure_after_startup_in(e, scope) {
    ///     // Evaluating `e` in `scope` while checking has no side effect.
    /// }
    /// # }
    /// ```
    #[must_use]
    pub fn impure_after_startup_in(&self, expr: ExprId, scope: &Scope) -> bool {
        self.validate_scope(scope).is_err()
            || self.startup_walk(expr, Ctx::Env(scope.env.clone()), false)
    }

    /// Like [`Self::impure_after_startup`], also refusing checker queries
    /// such as `TLCGet("level")`. A recorded state has no live search host
    /// from which to recover these values.
    ///
    /// ```
    /// # fn example(ev: &dive_eval::Evaluator, id: dive_ir::DefId) {
    /// let needs_host = ev.impure_on_trace(id);
    /// # let _ = needs_host;
    /// # }
    /// ```
    #[must_use]
    pub fn impure_on_trace(&self, id: DefId) -> bool {
        self.ir().defs().get(id.index()).is_none_or(|def| {
            !def.params.is_empty() || self.startup_walk(def.body, Ctx::Def(id), true)
        })
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one worklist walk; its cases share the reach closure and the work list"
    )]
    fn startup_walk(&self, expr: ExprId, root: Ctx, trace: bool) -> bool {
        let ir = self.ir();
        let core = &self.core;
        // A literal level query is pure during a search. For a trace,
        // walk even statically pure nodes and withhold the literal-key
        // exemption in `opref_impure`.
        let trust = !trace && !self.impure_redirect();
        let impure = |e: ExprId| {
            !trust
                || ir
                    .nodes()
                    .get(e.index())
                    .is_none_or(|n| n.effects.intersects(Effects::IMPURE))
        };
        if trust && !self.source_may_have_effects(expr) {
            return false;
        }
        let mut seen_defs = vec![false; ir.defs().len()];
        // Nodes seen with a known frame owner, and without one. Nodes under
        // a runtime scope are not deduplicated (the same node can run in
        // different scopes); a budget bounds them instead.
        let mut seen = [vec![false; ir.nodes().len()], vec![false; ir.nodes().len()]];
        let mut scoped_budget = SCOPED_WALK_BUDGET;
        // Definitions passed as an operator argument: a call the walk does
        // not visit can bind their parameters.
        let mut passed = vec![false; ir.defs().len()];
        // Definitions whose own parameters the walk read as values.
        let mut param_reads = Vec::new();
        // A definition's body runs in its own frame.
        let mut work: Work = vec![(expr, root)];
        // A definition the walk reaches: its body, and its redirect target.
        let mut reach = |d: DefId, as_arg: bool, work: &mut Work| -> bool {
            for d in [d, self.redirected(d)] {
                if as_arg && let Some(slot) = passed.get_mut(d.index()) {
                    *slot = true;
                }
                if self.startup_fixed(d) {
                    continue;
                }
                let Some(slot) = seen_defs.get_mut(d.index()) else {
                    return true;
                };
                if *slot {
                    continue;
                }
                *slot = true;
                let Some(def) = ir.defs().get(d.index()) else {
                    return true;
                };
                if trust && !def.effects.intersects(Effects::IMPURE) {
                    continue;
                }
                if let Some(op) = def.std {
                    if trust || op.impure() {
                        return true;
                    }
                    continue;
                }
                // A zero-arity `LET` body runs in the frame around it, which
                // the walk does not track.
                let owner = match def.scope {
                    DefScope::LetValue { parent, .. } if trace => Ctx::Def(parent),
                    DefScope::LetValue { .. } => Ctx::Unknown,
                    _ => Ctx::Def(d),
                };
                work.push((def.body, owner));
            }
            false
        };
        while let Some((e, owner)) = work.pop() {
            let seen = match &owner {
                Ctx::Def(_) => seen[0].get_mut(e.index()),
                Ctx::Unknown => seen[1].get_mut(e.index()),
                Ctx::Env(_) => {
                    let Some(left) = scoped_budget.checked_sub(1) else {
                        return true;
                    };
                    scoped_budget = left;
                    None
                }
            };
            match seen {
                Some(s) if !*s => *s = true,
                Some(_) => continue,
                None if matches!(owner, Ctx::Env(_)) => {}
                None => return true,
            }
            if !impure(e) {
                continue;
            }
            let node = ir.node(e);
            match &node.expr {
                Expr::Def(d) if reach(*d, false, &mut work) => return true,
                Expr::Const(c)
                    if self
                        .bound_def(*c)
                        .is_some_and(|d| reach(d, false, &mut work)) =>
                {
                    return true;
                }
                // A bound variable or a recursive function's name reads a
                // value its binder computed from expressions this walk
                // visits; the IR gives exactly that read no effects.
                Expr::Local(_) if node.effects == Effects::NONE => continue,
                // A read of the frame owner's own parameter runs an argument
                // of a call this walk visits, unless the owner is also passed
                // as an operator argument; that is settled once the walk ends.
                Expr::Local(r)
                    if r.up == 0
                        && let Ctx::Def(d) = owner
                        && ir
                            .defs()
                            .get(d.index())
                            .and_then(|def| def.frame.get(r.slot.index()))
                            .is_some_and(|slot| slot.kind == SlotKind::Param) =>
                {
                    param_reads.push(d);
                    continue;
                }
                // A parameter of a frame in a runtime scope holds a value or
                // its argument with the argument's scope.
                Expr::Local(r) if let Ctx::Env(env) = &owner => {
                    let Some(frame) = env.frame_up(r.up) else {
                        return true;
                    };
                    let param = ir
                        .defs()
                        .get(frame.def.index())
                        .and_then(|def| def.frame.get(r.slot.index()))
                        .is_some_and(|slot| slot.kind == SlotKind::Param);
                    match frame.slots.get(r.slot.index()) {
                        Some(Sv::Val(_) | Sv::AnalysisBound | Sv::AnalysisConstant) if param => {}
                        Some(Sv::Thunk(thunk)) if param => {
                            work.push((thunk.expr, Ctx::Env(thunk.env.clone())));
                        }
                        _ => return true,
                    }
                    continue;
                }
                // TLA+ substitution replaces the declaration by an
                // expression, so a read of it runs one of the substituted
                // expressions in its instantiating context, whose frame the
                // walk does not know.
                Expr::SubstRef { decl, .. } => {
                    let Some(Some(values)) = self.subst_bindings().get(decl) else {
                        return true;
                    };
                    work.extend(values.iter().map(|&v| (v, Ctx::Unknown)));
                    continue;
                }
                // A named trace expression starts in its own frame, so
                // follow an exact LET slot to its thunk and check the RHS.
                Expr::Local(r)
                    if trace
                        && r.up == 0
                        && let Ctx::Def(d) = owner
                        && let Some(SlotKind::LetValue(id)) =
                            ir.def(d).frame.get(r.slot.index()).map(|s| &s.kind) =>
                {
                    if reach(*id, false, &mut work) {
                        return true;
                    }
                    continue;
                }
                Expr::Local(_) => return true,
                // The substituted expressions are children; an operator
                // substitution is passed on like an operator argument.
                Expr::Subst { bindings, .. } => {
                    for b in bindings {
                        if let Arg::Op { op, .. } = &b.value
                            && opref_impure(op, None, &mut work, &mut |d, work| {
                                reach(d, true, work)
                            })
                        {
                            return true;
                        }
                    }
                }
                Expr::Apply { callee, args } => {
                    let key = args.first().and_then(|a| match a {
                        Arg::Expr { expr, .. } => Some(ir.expr(*expr)),
                        Arg::Op { .. } => None,
                    });
                    let mut src = |op: &OpRef, key, as_arg, work: &mut Work| match op {
                        OpRef::Const(c) => {
                            self.bound_def(*c).is_some_and(|d| reach(d, as_arg, work))
                        }
                        // `Java <- D` replaces the Java method by `D`.
                        OpRef::Std(op) if core.std_redirects.contains_key(op) => core
                            .std_redirects
                            .get(op)
                            .is_none_or(|&d| reach(d, as_arg, work)),
                        op => opref_impure(op, key, work, &mut |d, work| reach(d, as_arg, work)),
                    };
                    if src(callee, if trace { None } else { key }, false, &mut work) {
                        return true;
                    }
                    for a in args {
                        if let Arg::Op { op, .. } = a
                            && src(op, None, true, &mut work)
                        {
                            return true;
                        }
                    }
                }
                Expr::Let { defs, .. } => {
                    for d in defs {
                        if reach(*d, false, &mut work) {
                            return true;
                        }
                    }
                }
                _ => {}
            }
            node.expr.for_each_child(|c| work.push((c, owner.clone())));
        }
        param_reads
            .iter()
            .any(|d| passed.get(d.index()).is_none_or(|&p| p))
    }
}

impl Evaluator {
    /// Each instance declaration's substituted expressions across the IR, or
    /// `None` when some substitution passes it an operator.
    fn subst_bindings(&self) -> &HashMap<dive_ir::DeclId, Option<Vec<ExprId>>> {
        self.core.subst_bindings.get_or_init(|| {
            let mut out: HashMap<dive_ir::DeclId, Option<Vec<ExprId>>> = HashMap::new();
            for node in self.ir().nodes() {
                if let Expr::Subst { bindings, .. } = &node.expr {
                    for b in bindings {
                        let entry = out.entry(b.decl).or_insert_with(|| Some(Vec::new()));
                        match (&b.value, entry.as_mut()) {
                            (Arg::Expr { expr, .. }, Some(values)) => values.push(*expr),
                            (Arg::Op { .. }, _) => *entry = None,
                            (Arg::Expr { .. }, None) => {}
                        }
                    }
                }
            }
            out
        })
    }
}

/// The frame a node of the start-up effect walk runs in.
#[derive(Clone)]
enum Ctx {
    /// Not known: every parameter read counts as impure.
    Unknown,
    /// A definition's own frame, entered through calls the walk visits.
    Def(DefId),
    /// A runtime scope a caller supplied, or an argument's scope.
    Env(Env),
}

/// How many nodes the walk visits under runtime scopes before it counts the
/// expression as impure.
const SCOPED_WALK_BUDGET: usize = 1 << 16;

/// The walk's work list: a node and the frame it runs in.
type Work = Vec<(ExprId, Ctx)>;

/// Whether an operator reference is itself an impure source; a definition
/// is walked instead.
fn opref_impure(
    op: &OpRef,
    key: Option<&Expr>,
    work: &mut Work,
    reach: &mut impl FnMut(DefId, &mut Work) -> bool,
) -> bool {
    match op {
        OpRef::Def(d) => reach(*d, work),
        OpRef::Std(StdOp::TlcTLCGet) => match key {
            Some(Expr::Str(k)) => dive_ir::effects::tlcget_string_is_live(k),
            _ => true,
        },
        OpRef::Std(op) => op.impure(),
        // Operator parameters and substitutions carry the effects of any
        // operator passed as an argument anywhere.
        OpRef::Param(_) | OpRef::Subst(_) => true,
        OpRef::Builtin(_) | OpRef::Const(_) | OpRef::Unbound(_) => false,
    }
}

/// Whether `value` holds no deferred set anywhere: in set elements, in the
/// components of a lazy set (`SUBSET S`, `[S -> T]`, `S \X T`, records,
/// `Seq(S)`), or in function keys and values. The walk reads stored
/// structure only and never invokes a deferred provider.
pub(crate) fn no_deferred_set(value: &Value) -> bool {
    let mut work = vec![value.clone()];
    while let Some(value) = work.pop() {
        match value {
            Value::Set(set) => {
                if set.as_deferred().is_some() {
                    return false;
                }
                if let Some(elements) = set.stored_elements() {
                    work.extend(elements.iter().cloned());
                }
                work.extend(set.components().into_iter().map(|(_, c)| c));
            }
            Value::Fcn(f) => {
                for i in 0..f.len() {
                    if let Some((key, val)) = f.entry_cow(i) {
                        work.push(key.into_owned());
                        work.push(val.clone());
                    }
                }
            }
            Value::Bool(_) | Value::Int(_) | Value::BigInt(_) | Value::Str(_) | Value::Model(_) => {
            }
        }
    }
    true
}
