//! Environments: frames of slots, thunks, operator values, the dynamic
//! substitution context, and the states an expression is evaluated in.
//!
//! TLC binds names in an immutable linked `Context` (`tlc2.util.Context`) and
//! looks them up by semantic node. dive resolves names to frame slots when
//! lowering, so an [`Env`] is a frame of slots plus TLC's
//! dynamically scoped part: instance substitutions and `@`.
//!
//! **Persistence.** A thunk, a lazy set or a lazy function captures the
//! environment it was created in, as TLC's `LazyValue` captures its
//! `Context`. Frames are therefore copy-on-write: binding a slot clones the
//! frame only if something captured it ([`Arc::make_mut`]), so a quantifier
//! that rebinds its variable never changes what an earlier capture sees.

use std::sync::{Arc, Mutex, PoisonError};

use dive_ir::{BuiltinOp, ConstId, DeclId, DefId, ExprId, StdOp};
use dive_value::Value;

use crate::enabled_scope::EnabledScope;
use crate::lazy::LazyFcn;

/// TLC's `EvalControl` flags.
pub(crate) mod control {
    /// `KeepLazy`: function constructors stay lambdas.
    pub(crate) const KEEP_LAZY: u8 = 1;
    /// `Primed`.
    pub(crate) const PRIMED: u8 = 1 << 1;
    /// `Enabled`.
    pub(crate) const ENABLED: u8 = 1 << 2;
    /// `Init`.
    pub(crate) const INIT: u8 = 1 << 3;
    /// `Const`.
    pub(crate) const CONST: u8 = 1 << 4;
    /// Source attachment by the diagnostic tool. This changes error provenance,
    /// never a specification's value or the ordinary evaluation controls.
    pub(crate) const DIAGNOSTIC: u8 = 1 << 5;
    /// Startup pre-evaluation has no running checker register writer. This
    /// private stage is distinct from ordinary constant-level ASSUMEs.
    pub(crate) const PRECOMPUTE: u8 = 1 << 6;
    /// Inside an `ENABLED` of an initial predicate. The state being built is
    /// the query's current state, at `TLCState.INIT_LEVEL`.
    pub(crate) const INITIAL_QUERY: u8 = 1 << 7;
    /// `EvalControl.Clear`.
    pub(crate) const CLEAR: u8 = 0;

    /// `EvalControl.semanticallyEquivalent`: equal up to `KeepLazy`, `Init`
    /// and `Const`.
    pub(crate) fn equivalent(a: u8, b: u8) -> bool {
        let mask = !(KEEP_LAZY | INIT | CONST | DIAGNOSTIC);
        a & mask == b & mask
    }
}

/// A state as the evaluator sees it: TLC's `TLCState.Null` (no state),
/// `TLCState.Empty` (a state with no variable assigned), or the values of the
/// root module's variables by [`dive_ir::VarId`], `None` where unassigned.
/// Existential queries can instead retain hidden assignments by canonical name.
#[derive(Clone, Debug, Default)]
pub enum StateRef {
    /// `TLCState.Null`.
    Null,
    /// `TLCState.Empty`.
    #[default]
    Empty,
    /// A (possibly partial) state.
    Vals(Arc<[Option<Value>]>),
    /// A query-local partial assignment indexed by canonical variable name.
    Named(Arc<crate::NamedState>),
}

impl StateRef {
    /// The replay cache must not reuse a result when a query's
    /// hidden assignments have changed (D-027). The pinned TLC profile
    /// and ordinary evaluator keep their root-only cache inclusion.
    fn replay_agrees(&self, cached: &Self) -> bool {
        let (Self::Named(now), Self::Named(before)) = (self, cached) else {
            return true;
        };
        Arc::ptr_eq(now, before)
            || now.context.upgrade().is_some_and(|core| core.opts.is_tlc())
            || before
                .assignments()
                .all(|(name, value)| now.get(name) == Some(value))
    }

    /// TLC's `TLCState.isSubset`: assigned root variables in the cached state
    /// have the same value here. Hidden query names do not invalidate a lazy
    /// value; this observable cache behavior matters across ENABLED candidates.
    /// Mixed indexed/named representations never establish cache inclusion.
    pub(crate) fn includes(&self, cached: &Self) -> bool {
        match (self, cached) {
            (_, Self::Null | Self::Empty) => true,
            (Self::Vals(s), Self::Vals(c)) => {
                Arc::ptr_eq(s, c)
                    || c.iter().enumerate().all(|(i, cv)| {
                        cv.as_ref()
                            .is_none_or(|cv| s.get(i).and_then(Option::as_ref) == Some(cv))
                    })
            }
            (Self::Named(s), Self::Named(c)) => {
                std::sync::Weak::ptr_eq(&s.context, &c.context)
                    && (Arc::ptr_eq(s, c)
                        || s.context.upgrade().is_some_and(|core| {
                            core.ir.vars().iter().all(|decl| {
                                let name = core.ir.decl(*decl).name.as_str();
                                c.get(name).is_none_or(|value| s.get(name) == Some(value))
                            })
                        }))
            }
            (Self::Null | Self::Empty, Self::Vals(c)) => c.iter().all(Option::is_none),
            _ => false,
        }
    }

    /// [`Self::includes`], and the names that are not root variables agree
    /// too. An `ENABLED` in a renamed instance assigns those for each
    /// candidate, and a captured expression can read them (D-081).
    fn includes_names(&self, cached: &Self) -> bool {
        self.includes(cached)
            && match (self, cached) {
                (Self::Named(s), Self::Named(c)) => {
                    Arc::ptr_eq(s, c)
                        || c.assignments()
                            .all(|(name, value)| s.get(name) == Some(value))
                }
                _ => true,
            }
    }
}

/// The states and control flags an expression is evaluated under: TLC's
/// `(s0, s1, control)`.
#[derive(Clone, Debug, Default)]
pub struct St {
    /// The current state (`s0`).
    pub s0: StateRef,
    /// The successor (`s1`).
    pub s1: StateRef,
    pub(crate) control: u8,
    /// The `ENABLED` being decided, where the default profile keeps the
    /// variables of a renamed instance apart (`crate::enabled_scope`).
    pub(crate) enabled: Option<Arc<EnabledScope>>,
}

impl St {
    /// Re-evaluates this context with TLC's diagnostic source-attachment hook.
    ///
    /// Only receivers actually constructed in the evaluation acquire a source;
    /// previously computed or stored values retain their original provenance.
    #[must_use]
    pub fn diagnostic(&self) -> Self {
        self.with_control(self.control | control::DIAGNOSTIC)
    }

    /// Constant-level evaluation, as TLC evaluates `ASSUME`s
    /// (`Tool.isValid(expr)`: `Empty`, `Empty`, `EvalControl.Const`).
    #[must_use]
    pub fn constant() -> Self {
        Self {
            s0: StateRef::Empty,
            s1: StateRef::Empty,
            control: control::CONST,
            enabled: None,
        }
    }

    /// TLC's `(TLCState.Empty, TLCState.Empty, EvalControl.Clear)`: what
    /// `Tool.getActions` evaluates the arguments of inlined operators and the
    /// domains of split `\E`s in.
    #[must_use]
    pub fn empty() -> Self {
        Self {
            s0: StateRef::Empty,
            s1: StateRef::Empty,
            control: control::CLEAR,
            enabled: None,
        }
    }

    /// A state predicate in `state` (`Empty` successor, `Clear`).
    #[must_use]
    pub fn state(state: Arc<[Option<Value>]>) -> Self {
        Self {
            s0: StateRef::Vals(state),
            s1: StateRef::Empty,
            control: control::CLEAR,
            enabled: None,
        }
    }

    /// An initial predicate on a supplied state (`Empty` successor, `Init`).
    ///
    /// Unlike ordinary state checks, this evaluates `TLCGet("level")` as 0.
    /// Use [`Self::state`] for invariants and implied initial properties,
    /// which are checked after the initial state has been generated.
    ///
    /// ```
    /// use dive_eval::St;
    /// use std::sync::Arc;
    /// let initial = St::initial(Arc::from([Some(0.into())]));
    /// ```
    #[must_use]
    pub fn initial(state: Arc<[Option<Value>]>) -> Self {
        Self {
            control: control::INIT,
            ..Self::state(state)
        }
    }

    /// An action between `s0` and `s1` (`Clear`).
    #[must_use]
    pub fn action(s0: Arc<[Option<Value>]>, s1: Arc<[Option<Value>]>) -> Self {
        Self {
            s0: StateRef::Vals(s0),
            s1: StateRef::Vals(s1),
            control: control::CLEAR,
            enabled: None,
        }
    }

    /// Evaluates a query relation in the supplied partial named successor while
    /// retaining the current state.
    #[must_use]
    pub fn enabled_candidate(&self, successor: Arc<crate::NamedState>) -> Self {
        Self {
            s1: StateRef::Named(successor),
            control: self.query_control(),
            ..self.clone()
        }
    }

    /// Reads the current side of an ENABLED query, preserving its cutoff control.
    #[must_use]
    pub fn enabled_current(&self) -> Self {
        Self {
            s1: StateRef::Empty,
            control: self.query_control(),
            ..self.clone()
        }
    }

    /// Moves the whole successor into the current position for primed evaluation.
    /// Hidden named assignments are retained.
    #[must_use]
    pub fn primed_successor(&self) -> Self {
        Self {
            s0: self.s1.clone(),
            s1: StateRef::Null,
            control: Self::primed_if_enabled(self.control),
            enabled: self.enabled.clone(),
        }
    }

    pub(crate) fn with_control(&self, control: u8) -> Self {
        Self {
            control,
            ..self.clone()
        }
    }

    pub(crate) fn keep_lazy(&self) -> Self {
        self.with_control(self.control | control::KEEP_LAZY)
    }

    /// The control flags inside an `ENABLED` evaluated here.
    pub(crate) fn query_control(&self) -> u8 {
        if self.is(control::INIT | control::INITIAL_QUERY) {
            control::ENABLED | control::INITIAL_QUERY
        } else {
            control::ENABLED
        }
    }

    pub(crate) fn is(&self, flag: u8) -> bool {
        self.control & flag != 0
    }

    /// `EvalControl.setPrimedIfEnabled`.
    pub(crate) fn primed_if_enabled(control: u8) -> u8 {
        if control & control::ENABLED != 0 {
            control | control::PRIMED
        } else {
            control
        }
    }
}

/// The result of evaluating an expression: a value, or a function TLC keeps
/// as a lambda (`FcnLambdaValue`).
#[derive(Clone, Debug)]
pub enum Ev {
    /// A value.
    V(Value),
    /// A lazy function.
    F(Arc<LazyFcn>),
}

impl From<Value> for Ev {
    fn from(v: Value) -> Self {
        Self::V(v)
    }
}

/// An operator value: what an operator parameter, an operator argument or a
/// substituted constant operator is bound to.
#[derive(Clone, Debug)]
pub(crate) enum OpVal {
    /// A user definition. For a `LET` operator or `LAMBDA`, `parent` is the
    /// frame it closes over.
    Def {
        def: DefId,
        parent: Option<Arc<Frame>>,
        /// The dynamic context it was passed in (TLC's `OpLambdaValue` keeps
        /// its context), where its body is evaluated.
        dynamic: Option<Dyn>,
    },
    /// A Java override.
    Std(StdOp),
    /// A built-in operator.
    Builtin(BuiltinOp),
    /// A constant operator bound by the configuration.
    Const(ConstId),
    /// A declaration with no binding (`TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`).
    Unbound(Arc<str>),
}

/// What a slot or a substitution holds.
#[derive(Clone, Debug, Default)]
pub(crate) enum Sv {
    /// Not bound yet.
    #[default]
    Unset,
    /// A value.
    Val(Value),
    /// A pure unknown binder value used only by static level/purity analysis.
    AnalysisBound,
    /// A pure unknown constant-level binder value (a binder over a constant
    /// domain) used only by static level/purity analysis.
    AnalysisConstant,
    /// A lazy function.
    Fcn(Arc<LazyFcn>),
    /// A `LazyValue`.
    Thunk(Arc<Thunk>),
    /// An operator, boxed so that a slot stays as small as a value.
    Op(Box<OpVal>),
}

impl Sv {
    /// A slot holding the operator `op`.
    pub(crate) fn op(op: OpVal) -> Self {
        Self::Op(Box::new(op))
    }

    /// What a read of this slot gives inside (`enabled`) or outside an
    /// `ENABLED`. Every read of a name goes through it.
    pub(crate) fn read_in(&self, enabled: bool) -> &Self {
        match self {
            Self::Thunk(t) if enabled => t.within_enabled.as_deref().unwrap_or(self),
            _ => self,
        }
    }
}

impl From<Ev> for Sv {
    fn from(ev: Ev) -> Self {
        match ev {
            Ev::V(v) => Self::Val(v),
            Ev::F(f) => Self::Fcn(f),
        }
    }
}

// A slot is no larger than a value plus its tag: frames copy and free slots
// on every call, so their size is on the hot path.
const _: () = assert!(std::mem::size_of::<Sv>() <= 24);

/// The number of slots a frame stores inline, in the frame's own allocation.
/// Most activations (operator parameters, a quantifier's variables, a few
/// `LET` definitions) fit; larger frames keep their slots on the heap.
const INLINE_SLOTS: usize = 4;

/// The slots of a frame: inline up to [`INLINE_SLOTS`], so that a call
/// allocates its frame once, and on the heap beyond.
#[derive(Clone, Debug)]
pub(crate) enum Slots {
    Inline { len: u8, items: [Sv; INLINE_SLOTS] },
    Heap(Vec<Sv>),
}

impl Slots {
    /// `n` unbound slots.
    fn unset(n: usize) -> Self {
        match u8::try_from(n) {
            Ok(len) if n <= INLINE_SLOTS => Self::Inline {
                len,
                items: Default::default(),
            },
            _ => Self::Heap(vec![Sv::Unset; n]),
        }
    }

    /// Grows to at least `n` slots, binding the new ones to [`Sv::Unset`].
    fn ensure_len(&mut self, n: usize) {
        if n <= self.len() {
            return;
        }
        match self {
            Self::Inline { len, .. } if n <= INLINE_SLOTS => {
                // `n <= INLINE_SLOTS`, which fits in a `u8`.
                *len = u8::try_from(n).unwrap_or(u8::MAX);
            }
            Self::Inline { len, items } => {
                let mut v: Vec<Sv> = items[..usize::from(*len)]
                    .iter_mut()
                    .map(std::mem::take)
                    .collect();
                v.resize(n, Sv::Unset);
                *self = Self::Heap(v);
            }
            Self::Heap(v) => v.resize(n, Sv::Unset),
        }
    }
}

impl std::ops::Deref for Slots {
    type Target = [Sv];
    fn deref(&self) -> &[Sv] {
        match self {
            Self::Inline { len, items } => &items[..usize::from(*len)],
            Self::Heap(v) => v,
        }
    }
}

impl std::ops::DerefMut for Slots {
    fn deref_mut(&mut self) -> &mut [Sv] {
        match self {
            Self::Inline { len, items } => &mut items[..usize::from(*len)],
            Self::Heap(v) => v,
        }
    }
}

impl<'a> IntoIterator for &'a Slots {
    type Item = &'a Sv;
    type IntoIter = std::slice::Iter<'a, Sv>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// A frame: the slots of one definition's activation.
#[derive(Clone, Debug)]
pub(crate) struct Frame {
    /// The definition whose frame this is.
    pub(crate) def: DefId,
    /// Its frame depth ([`dive_ir::Def::depth`]).
    pub(crate) depth: u32,
    pub(crate) slots: Slots,
    /// The frame a `LET` operator or `LAMBDA` closes over.
    pub(crate) parent: Option<Arc<Frame>>,
}

/// One instance substitution in the dynamic context.
#[derive(Debug)]
pub(crate) struct SubstLink {
    pub(crate) decl: DeclId,
    pub(crate) val: Sv,
    /// The number of links up to and including this one.
    pub(crate) depth: usize,
    pub(crate) next: Option<Arc<SubstLink>>,
}

/// TLC's dynamically scoped bindings: instance substitutions and `@`.
#[derive(Clone, Debug, Default)]
pub(crate) struct Dyn {
    pub(crate) change_slot: Option<crate::concrete_update::ChangeSlot>,
    pub(crate) subst: Option<Arc<SubstLink>>,
    pub(crate) at: Option<Value>,
    /// `ENABLED` evaluates its body in `Context.branch(c)`: a lookup with
    /// TLC's `cutoff` flag (primed evaluation of a variable, and the
    /// enumerator's `getVar`) stops there, so substitutions made outside the
    /// `ENABLED`, those at depth `<=` this, are hidden from it.
    pub(crate) cut: Option<usize>,
    /// The `ENABLED` this context is inside, as far as
    /// `crate::enabled_scope` has brought it.
    pub(crate) enabled: Option<Arc<EnabledScope>>,
    /// The context is an argument from outside the instance whose `ENABLED`
    /// that is, so its primed variables are not the instance's.
    pub(crate) foreign: bool,
}

impl Dyn {
    pub(crate) fn lookup(&self, decl: DeclId) -> Option<&Sv> {
        self.lookup_cut(decl, false)
    }

    /// `Context.lookup(var, cutoff)`.
    pub(crate) fn lookup_cut(&self, decl: DeclId, cutoff: bool) -> Option<&Sv> {
        let floor = if cutoff { self.cut.unwrap_or(0) } else { 0 };
        let mut cur = self.subst.as_deref();
        while let Some(link) = cur {
            if link.depth <= floor {
                return None;
            }
            if link.decl == decl {
                return Some(&link.val);
            }
            cur = link.next.as_deref();
        }
        None
    }

    /// Conses a substitution onto the context.
    pub(crate) fn push(&mut self, decl: DeclId, val: Sv) {
        let next = self.subst.take();
        let depth = next.as_ref().map_or(0, |l| l.depth) + 1;
        self.subst = Some(Arc::new(SubstLink {
            decl,
            val,
            depth,
            next,
        }));
    }

    /// `Context.branch`: marks the current depth.
    pub(crate) fn branch(&mut self) {
        self.cut = Some(self.subst.as_ref().map_or(0, |l| l.depth));
    }
}

/// An environment: the current frame and the dynamic context.
#[derive(Clone, Debug)]
pub(crate) struct Env {
    pub(crate) frame: Arc<Frame>,
    pub(crate) dynamic: Dyn,
}

impl Env {
    /// A fresh frame for definition `def` with `slots` slots.
    pub(crate) fn new(
        def: DefId,
        depth: u32,
        slots: usize,
        parent: Option<Arc<Frame>>,
        dynamic: Dyn,
    ) -> Self {
        Self {
            frame: Arc::new(Frame {
                def,
                depth,
                slots: Slots::unset(slots),
                parent,
            }),
            dynamic,
        }
    }

    /// Binds a slot of the current frame (copy-on-write).
    pub(crate) fn bind(&mut self, slot: usize, v: Sv) {
        let frame = Arc::make_mut(&mut self.frame);
        frame.slots.ensure_len(slot + 1);
        if let Some(target) = frame.slots.get_mut(slot) {
            *target = v;
        }
    }

    /// The frame `up` levels out.
    pub(crate) fn frame_up(&self, up: u32) -> Option<&Arc<Frame>> {
        let mut f = &self.frame;
        for _ in 0..up {
            f = f.parent.as_ref()?;
        }
        Some(f)
    }

    /// The frame at nesting depth `depth`, walking outwards.
    pub(crate) fn frame_at_depth(&self, depth: u32) -> Option<&Arc<Frame>> {
        let mut f = &self.frame;
        while f.depth > depth {
            f = f.parent.as_ref()?;
        }
        (f.depth == depth).then_some(f)
    }
}

/// A forced thunk's value and the circumstances it was computed under.
#[derive(Debug)]
pub(crate) struct Cached {
    pub(crate) val: Ev,
    pub(crate) s0: StateRef,
    pub(crate) s1: StateRef,
    pub(crate) control: u8,
    /// The [`crate::Host::expression_cache_domain`] it was computed under.
    pub(crate) domain: u64,
    /// The `ENABLED` it was computed in ([`St::enabled`]).
    pub(crate) enabled: Option<Arc<EnabledScope>>,
    /// The run under an assumed reading it was computed in
    /// ([`crate::eq3::reading_run`]). What that reading identifies must not
    /// leak into another.
    reading: u64,
}

/// TLC's `LazyValue`: an expression with its environment, forced at most once
/// under TLC's caching rule (`LazyValue.getCachedValue`).
///
/// Ordinary evaluation (cache domain 0) uses `cache`. Evaluation under a host
/// with its own cache domain (independent replay) uses `foreign`, which never
/// supplies a value to, or receives one from, another domain.
#[derive(Debug)]
pub(crate) struct Thunk {
    pub(crate) expr: ExprId,
    pub(crate) env: Env,
    pub(crate) cachable: bool,
    /// For a temporal formula's `LET` value, what an `ENABLED` that reads its
    /// name gets instead ([`Sv::read_in`]).
    within_enabled: Option<Box<Sv>>,
    pub(crate) cache: Mutex<Option<Cached>>,
    foreign: Mutex<Option<Cached>>,
}

impl Thunk {
    // Metadata inspection must check both original computation and warm values,
    // without consulting getCachedValue or keeping the cache lock while walking.
    pub(crate) fn stored_caches(&self) -> [Option<(Ev, StateRef, StateRef)>; 2] {
        let snapshot = |slot: &Mutex<Option<Cached>>| {
            slot.lock()
                .unwrap_or_else(PoisonError::into_inner)
                .as_ref()
                .map(|cached| (cached.val.clone(), cached.s0.clone(), cached.s1.clone()))
        };
        [snapshot(&self.cache), snapshot(&self.foreign)]
    }

    pub(crate) fn new(expr: ExprId, env: Env, cachable: bool) -> Arc<Self> {
        Arc::new(Self {
            expr,
            env,
            cachable,
            within_enabled: None,
            cache: Mutex::new(None),
            foreign: Mutex::new(None),
        })
    }

    /// A `LET` value of a temporal formula. TLC does not bind it: it finds
    /// the definition by its node and evaluates the body in the context that
    /// reads the name. That context differs from the binding one only inside
    /// an `ENABLED`, which hides the substitutions made around it. A name
    /// passed as an argument is read where the argument is written, outside
    /// the `ENABLED` of the operator it is passed to.
    pub(crate) fn temporal_let(expr: ExprId, env: Env) -> Arc<Self> {
        let within_enabled =
            (env.dynamic.subst.is_some() && env.dynamic.cut.is_none()).then(|| {
                let mut hidden = env.clone();
                hidden.dynamic.branch();
                Box::new(Sv::Thunk(Self::new(expr, hidden, false)))
            });
        Arc::new(Self {
            expr,
            env,
            cachable: false,
            within_enabled,
            cache: Mutex::new(None),
            foreign: Mutex::new(None),
        })
    }

    fn slot(&self, domain: u64) -> &Mutex<Option<Cached>> {
        if domain == 0 {
            &self.cache
        } else {
            &self.foreign
        }
    }

    /// `LazyValue.getCachedValue`, for evaluation in cache `domain`.
    pub(crate) fn cached(&self, st: &St, domain: u64) -> Option<Ev> {
        if !self.cachable {
            return None;
        }
        let cache = self
            .slot(domain)
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let c = cache.as_ref()?;
        let includes = if st.enabled.is_some() {
            StateRef::includes_names
        } else {
            StateRef::includes
        };
        (c.domain == domain
            && (c.reading == 0 || c.reading == crate::eq3::reading_run())
            && includes(&st.s0, &c.s0)
            && includes(&st.s1, &c.s1)
            && (domain == 0 || (st.s0.replay_agrees(&c.s0) && st.s1.replay_agrees(&c.s1)))
            && control::equivalent(st.control, c.control)
            && crate::enabled_scope::same(st.enabled.as_ref(), c.enabled.as_ref()))
        .then(|| c.val.clone())
    }

    /// Records a value forced in cache `domain`.
    pub(crate) fn store(&self, st: &St, val: &Ev, domain: u64) {
        if !self.cachable {
            return;
        }
        let mut cache = self
            .slot(domain)
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        *cache = Some(Cached {
            val: val.clone(),
            s0: st.s0.clone(),
            s1: st.s1.clone(),
            control: st.control,
            domain,
            enabled: st.enabled.clone(),
            reading: crate::eq3::reading_run(),
        });
    }
}

/// Whether `env` holds, directly or through the values it binds, a cached
/// thunk or a lazy function whose expression has side effects
/// (`Effects::IMPURE`). See `Evaluator::scope_shares_side_effects`.
pub(crate) fn shares_side_effects(
    ir: &dive_ir::Ir,
    env: &Env,
    effects: Option<&[dive_ir::Effects]>,
) -> bool {
    captures_with_effects(ir, env, dive_ir::Effects::IMPURE, false, None, effects)
}

/// Captured operators are opaque here: callers can supply them through the
/// Rust scope API without a corresponding statically analyzed IR call site.
/// All thunks/functions must also have closed effects before filter execution.
pub(crate) fn filter_has_unproved_captures(
    ir: &dive_ir::Ir,
    env: &Env,
    forbidden: dive_ir::Effects,
) -> bool {
    captures_with_effects(ir, env, forbidden, true, None, None)
}

/// Checks retained executable contexts, including actual captured callables,
/// without evaluating them or walking arbitrary stored values.
pub(crate) fn scope_has_effects(
    ir: &dive_ir::Ir,
    env: &Env,
    forbidden: dive_ir::Effects,
    callable_effects: &dyn Fn(&OpVal) -> bool,
) -> bool {
    captures_with_effects(ir, env, forbidden, false, Some(callable_effects), None)
}

/// Whether `expr`, read in `env`, has none of [`dive_ir::Effects::CHANGES`],
/// neither of its own nor through a name it reads. `effects` are the effects
/// of each expression.
pub(crate) fn keeps_value(
    ir: &dive_ir::Ir,
    expr: ExprId,
    env: &Env,
    callable_effects: &dyn Fn(&OpVal) -> bool,
    effects: &[dive_ir::Effects],
) -> bool {
    let changes = |frames, svs, dyns| {
        captures_from(
            ir,
            (frames, svs, dyns),
            dive_ir::Effects::CHANGES,
            false,
            Some(callable_effects),
            Some(effects),
        )
    };
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![(expr, env)];
    while let Some((expr, env)) = todo.pop() {
        if effects
            .get(expr.index())
            .is_none_or(|e| e.intersects(dive_ir::Effects::CHANGES))
            || changes(vec![], vec![], vec![&env.dynamic])
        {
            return false;
        }
        let Some(names) = ir.outer_names(env.frame.def, expr) else {
            if changes(vec![&env.frame], vec![], vec![]) {
                return false;
            }
            continue;
        };
        for r in &names {
            let Some(slot) = env
                .frame_up(r.up)
                .and_then(|frame| frame.slots.get(r.slot.index()))
            else {
                return false;
            };
            match slot {
                // Names can share an argument: each is followed once.
                Sv::Thunk(t) => {
                    if seen.insert(Arc::as_ptr(t)) {
                        todo.push((t.expr, &t.env));
                    }
                }
                Sv::Fcn(_) | Sv::Op(_) => {
                    if changes(vec![], vec![slot], vec![]) {
                        return false;
                    }
                }
                Sv::Unset | Sv::Val(_) | Sv::AnalysisBound | Sv::AnalysisConstant => {}
            }
        }
    }
    true
}

/// Everything `env` binds, through its frames and its dynamic context.
pub(crate) fn captures(env: &Env) -> Vec<crate::Captured> {
    use crate::Captured;
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut frames: Vec<&Arc<Frame>> = vec![&env.frame];
    let mut svs: Vec<&Sv> = Vec::new();
    let mut dyns: Vec<&Dyn> = vec![&env.dynamic];
    loop {
        if let Some(f) = frames.pop() {
            if seen.insert(Arc::as_ptr(f) as usize) {
                svs.extend(f.slots.iter());
                frames.extend(&f.parent);
            }
        } else if let Some(d) = dyns.pop() {
            out.extend(d.at.clone().map(Captured::Value));
            if d.change_slot.is_some() {
                out.push(Captured::Other);
            }
            let mut cur = d.subst.as_deref();
            while let Some(link) = cur {
                if !seen.insert(std::ptr::from_ref(link) as usize) {
                    break;
                }
                svs.push(&link.val);
                cur = link.next.as_deref();
            }
        } else if let Some(sv) = svs.pop() {
            match sv {
                Sv::Unset => {}
                Sv::Val(v) => out.push(Captured::Value(v.clone())),
                Sv::Thunk(t) => {
                    if seen.insert(Arc::as_ptr(t) as usize) {
                        out.push(Captured::Expr(t.expr));
                        svs.extend(t.within_enabled.as_deref());
                        frames.push(&t.env.frame);
                        dyns.push(&t.env.dynamic);
                    }
                }
                Sv::Op(op) => match &**op {
                    OpVal::Def {
                        def,
                        parent,
                        dynamic,
                    } => {
                        out.push(Captured::Operator(dive_ir::OpRef::Def(*def)));
                        frames.extend(parent);
                        dyns.extend(dynamic);
                    }
                    OpVal::Std(op) => out.push(Captured::Operator(dive_ir::OpRef::Std(*op))),
                    OpVal::Const(id) => out.push(Captured::Operator(dive_ir::OpRef::Const(*id))),
                    OpVal::Builtin(_) => {}
                    OpVal::Unbound(_) => out.push(Captured::Other),
                },
                Sv::Fcn(_) | Sv::AnalysisBound | Sv::AnalysisConstant => out.push(Captured::Other),
            }
        } else {
            return out;
        }
    }
}

fn captures_with_effects(
    ir: &dive_ir::Ir,
    env: &Env,
    forbidden: dive_ir::Effects,
    reject_operators: bool,
    callable_effects: Option<&dyn Fn(&OpVal) -> bool>,
    effects: Option<&[dive_ir::Effects]>,
) -> bool {
    let from = (vec![&env.frame], Vec::new(), vec![&env.dynamic]);
    captures_from(
        ir,
        from,
        forbidden,
        reject_operators,
        callable_effects,
        effects,
    )
}

fn captures_from<'a>(
    ir: &dive_ir::Ir,
    (mut frames, mut svs, mut dyns): (Vec<&'a Arc<Frame>>, Vec<&'a Sv>, Vec<&'a Dyn>),
    forbidden: dive_ir::Effects,
    reject_operators: bool,
    callable_effects: Option<&dyn Fn(&OpVal) -> bool>,
    effects: Option<&[dive_ir::Effects]>,
) -> bool {
    let mut seen = std::collections::HashSet::new();
    let impure = |e: ExprId| {
        effects
            .and_then(|es| es.get(e.index()).copied())
            .or_else(|| ir.nodes().get(e.index()).map(|n| n.effects))
            .map_or(reject_operators, |flags| flags.intersects(forbidden))
    };
    loop {
        if let Some(f) = frames.pop() {
            if seen.insert(Arc::as_ptr(f) as usize) {
                svs.extend(f.slots.iter());
                if let Some(p) = &f.parent {
                    frames.push(p);
                }
            }
        } else if let Some(d) = dyns.pop() {
            let mut cur = d.subst.as_deref();
            while let Some(link) = cur {
                if !seen.insert(std::ptr::from_ref(link) as usize) {
                    break;
                }
                svs.push(&link.val);
                cur = link.next.as_deref();
            }
        } else if let Some(sv) = svs.pop() {
            match sv {
                Sv::Thunk(t) => {
                    if seen.insert(Arc::as_ptr(t) as usize) {
                        if (reject_operators || callable_effects.is_some() || t.cachable)
                            && impure(t.expr)
                        {
                            return true;
                        }
                        frames.push(&t.env.frame);
                        dyns.push(&t.env.dynamic);
                    }
                }
                Sv::Fcn(f) => {
                    if seen.insert(Arc::as_ptr(f) as usize) {
                        if impure(f.body) {
                            return true;
                        }
                        frames.push(&f.env.frame);
                        dyns.push(&f.env.dynamic);
                    }
                }
                Sv::Op(op)
                    if reject_operators || callable_effects.is_some_and(|effects| effects(op)) =>
                {
                    return true;
                }
                Sv::Op(op) => {
                    if let OpVal::Def {
                        parent, dynamic, ..
                    } = &**op
                    {
                        if let Some(p) = parent {
                            frames.push(p);
                        }
                        if let Some(d) = dynamic {
                            dyns.push(d);
                        }
                    }
                }
                Sv::Unset | Sv::Val(_) | Sv::AnalysisBound | Sv::AnalysisConstant => {}
            }
        } else {
            return false;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{INLINE_SLOTS, Slots, Sv};
    use dive_value::Value;

    #[test]
    fn slots_grow_from_inline_to_heap_keeping_bindings() {
        let mut slots = Slots::unset(1);
        assert!(matches!(slots, Slots::Inline { len: 1, .. }));
        slots[0] = Sv::Val(Value::Int(7));
        slots.ensure_len(INLINE_SLOTS);
        assert!(matches!(slots, Slots::Inline { .. }));
        assert_eq!(slots.len(), INLINE_SLOTS);
        slots.ensure_len(INLINE_SLOTS + 2);
        assert!(matches!(slots, Slots::Heap(_)));
        assert_eq!(slots.len(), INLINE_SLOTS + 2);
        assert!(matches!(&slots[0], Sv::Val(Value::Int(7))));
        assert!(slots[1..].iter().all(|s| matches!(s, Sv::Unset)));
        slots.ensure_len(1);
        assert_eq!(slots.len(), INLINE_SLOTS + 2);
        assert!(matches!(Slots::unset(INLINE_SLOTS + 1), Slots::Heap(_)));
    }
}
