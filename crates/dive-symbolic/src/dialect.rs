//! The hooks a model kind overrides.
//!
//! The Python engine specializes `SourceModel` by subclassing: `PermutedModel`
//! for value-permutation symmetry, `PropertyModel` for property proofs,
//! `InductionModel` for named induction, `PathModel` for symbolic paths and
//! `FiniteProof` (on `PermutedModel`) for orbit proofs.
//! [`Dialect`] has one hook for every method any of them overrides. A hook
//! that returns `None` (or `false`) leaves the work to the base body, which
//! is what [`Base`] does for all of them.
//!
//! `FiniteValueModel` is not a dialect: it never runs the base constructor
//! and has a manager and evaluator of its own, ported as [`crate::whole`].
//! Its overrides (`node`, `branches`, `decode`, `check`) are bodies of that
//! model. `tests/fragment.rs` scans the Python source and checks that every
//! override has its hook here or its home in [`crate::whole`].
//!
//! # Calling convention
//!
//! - Engine code calls the function of this module (or [`crate::eval::eval`])
//!   named after the method. It asks the dialect first and falls back to the
//!   base body. This is Python's `self.method(...)`.
//! - A dialect that wants `super().method(...)` calls the base body directly:
//!   [`crate::eval::base`], [`crate::ops::contains`] and so on.
//! - Hooks take `&self`, and the context carries the outermost dialect, so a
//!   dialect that wraps another one (named induction wraps the property
//!   dialect) still sees its own overrides on recursive calls. A dialect
//!   keeps its mutable state in cells.
//!
//! Python generators (`branches`, `bindings`, `initial_choices`) become
//! walks that call `emit` once per item, in the same order and as lazily: a
//! refusal raised by the consumer stops the walk exactly where Python stops
//! the generator.

use std::any::Any;

use dive_ir::ExprId;
use num_bigint::BigUint;

use crate::bdd::Bdd;
use crate::branches;
use crate::count;
use crate::encode;
use crate::error::Error;
use crate::eval;
use crate::input::Constant;
use crate::layout;
use crate::model::{Assigned, Bits, Bound, Counts, Cx, Env, Path, Point, Types};
use crate::ops;
use crate::ordered::OrderedMap;
use crate::pyrepr::Key;
use crate::recheck;
use crate::report::Ending;
use crate::value::Value;
use crate::witness::{self, StateValues, Trace};

/// Receives one witness of a `branches` walk: its guard and the variables
/// assigned on it.
pub type EmitBranch<'f> = dyn FnMut(&mut Cx<'_>, Bdd, &Assigned) -> Result<(), Error> + 'f;

/// Receives one `Init` choice: the condition under which it is offered and
/// the value.
pub type EmitChoice<'f> = dyn FnMut(&mut Cx<'_>, Bdd, Value) -> Result<(), Error> + 'f;

/// Receives one binding of a binder: the bound keys (one per slot, or the
/// single tuple key of a tuple pattern), the condition under which they are
/// in the domains, and the extended environment.
pub type EmitBinding<'f> = dyn FnMut(&mut Cx<'_>, &[Key], Bdd, &Env) -> Result<(), Error> + 'f;

/// The binders of a quantifier, function constructor or set comprehension.
#[derive(Clone, Copy, Debug)]
pub struct Binder<'a> {
    /// The bounds, as written.
    pub bounds: &'a [dive_ir::Bound],
    /// Whether more than one bound variable is allowed.
    pub multiple: bool,
    /// The domains, when the caller has already evaluated them.
    pub known_domains: Option<&'a [Value]>,
    /// Whether the caller reads a member from the extended environment and not
    /// from its key, so that a set of functions without keys can be bound. The
    /// key such a member is emitted with gives its place among the others.
    pub by_value: bool,
}

/// The hooks a model kind overrides. Every default defers to the base body.
pub trait Dialect {
    /// The model kind, by name: `source`, `permuted`,
    /// `property`, `induction`, `path` or `orbit`.
    fn kind(&self) -> &'static str;

    /// The dialect as its own type, for a comparison with the dialect of the
    /// previous revision.
    fn as_any(&self) -> &dyn Any;

    /// Whether layout ordering looks inside record keys for a cluster index
    /// (`cluster_record_fields`).
    fn cluster_record_fields(&self) -> bool {
        false
    }

    /// Whether an inferred layout keeps a field of sequences as its length
    /// and positions ([`SeqSpace`](crate::value::SeqSpace)) rather than as
    /// whole tuple alternatives (`structural_sequences`).
    fn structural_sequences(&self) -> bool {
        false
    }

    /// Whether a constant the configuration leaves unassigned binds to no
    /// value instead of refusing the document (`literal`). Only an orbit
    /// proof admits one; it refuses every read of it.
    fn admits_unbound_constants(&self) -> bool {
        false
    }

    /// Whether `Quant` tries the pair-exclusion shortcut (`pair_exclusion`).
    /// An orbit proof never does.
    fn pair_exclusion(&self) -> bool {
        true
    }

    /// Whether a partial operator that fails while the constraints, the
    /// invariants or `Next` are read is recorded on its states, for a check
    /// against every state the search reaches, instead of refused at once
    /// ([`crate::ops::reached`]). The source, property, induction and path
    /// models say yes: every route over them checks the recorded states
    /// against the states it reasons about ([`crate::model::Model::check_partials`])
    /// or refuses a model that has any. A symmetry proof, which compares the
    /// relation on every legal state, says no.
    fn defers_partials(&self) -> bool {
        false
    }

    /// Whether `left` equals `right`.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn same(&self, cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Option<Bdd>, Error> {
        let _ = (cx, left, right);
        Ok(None)
    }

    /// The expression that declares the layout named `name`.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn layout_expression(&self, cx: &mut Cx<'_>, name: &str) -> Result<Option<ExprId>, Error> {
        let _ = (cx, name);
        Ok(None)
    }

    /// The finite bound of every state variable.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn layout_types(&self, cx: &mut Cx<'_>, name: Option<&str>) -> Result<Option<Types>, Error> {
        let _ = (cx, name);
        Ok(None)
    }

    /// Completes the bounds read from the layout. `true` when handled.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn complete_layout(&self, cx: &mut Cx<'_>, found: &mut Types) -> Result<bool, Error> {
        let _ = (cx, found);
        Ok(false)
    }

    /// Accounts for an assignment that leaves the layout at `path`: the
    /// escaping alternatives with their conditions, under `guard` (none while
    /// reading `Init`). `true` when handled.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn layout_escape(
        &self,
        cx: &mut Cx<'_>,
        path: &Path,
        outside: &OrderedMap<Key, Bdd>,
        guard: Option<&Bdd>,
        reason: &'static str,
    ) -> Result<bool, Error> {
        let _ = (cx, path, outside, guard, reason);
        Ok(false)
    }

    /// A mark of the values this dialect caches while expressions are read
    /// ([`Dialect::cache_rewind`]).
    fn cache_mark(&self) -> usize {
        0
    }

    /// Forgets the values cached since `mark`: a `LET` value read eagerly
    /// and then made lazy drops what its reading recorded, so a value
    /// cached with those records must be read again
    /// ([`crate::eval::comprehension::let_scope`]).
    fn cache_rewind(&self, mark: usize) {
        let _ = mark;
    }

    /// The value of an expression.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn eval(
        &self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        let _ = (cx, expr, env, assigned);
        Ok(None)
    }

    /// Told of each expression a refusal leaves, innermost first. `within`
    /// is `true` when an expression read as part of `expr` was refused too.
    fn left_by(&self, cx: &Cx<'_>, expr: ExprId, refusal: &Error, within: bool) {
        let _ = (cx, expr, refusal, within);
    }

    /// The witnesses of an action or of `Init`. `true` when handled.
    ///
    /// # Errors
    ///
    /// A refusal of the request, or `emit`'s error.
    fn branches(
        &self,
        cx: &mut Cx<'_>,
        call: &branches::Call<'_>,
        emit: &mut EmitBranch<'_>,
    ) -> Result<bool, Error> {
        let _ = (cx, call, emit);
        Ok(false)
    }

    /// The bits of a complete assignment: of `Init` with no guard, of an
    /// action under its guard.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn encode(
        &self,
        cx: &mut Cx<'_>,
        assigned: &Assigned,
        guard: Option<&Bdd>,
    ) -> Result<Option<Bits>, Error> {
        let _ = (cx, assigned, guard);
        Ok(None)
    }

    /// The domain a binder or an `Init` membership ranges over.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn member_domain(
        &self,
        cx: &mut Cx<'_>,
        expr: ExprId,
        env: &Env,
        assigned: &Assigned,
    ) -> Result<Option<Value>, Error> {
        let _ = (cx, expr, env, assigned);
        Ok(None)
    }

    /// The values `x \in domain` offers in `Init`. `true` when handled.
    ///
    /// # Errors
    ///
    /// A refusal of the request, or `emit`'s error.
    fn initial_choices(
        &self,
        cx: &mut Cx<'_>,
        domain: &Value,
        emit: &mut EmitChoice<'_>,
    ) -> Result<bool, Error> {
        let _ = (cx, domain, emit);
        Ok(false)
    }

    /// The bindings of a binder. `true` when handled.
    ///
    /// # Errors
    ///
    /// A refusal of the request, or `emit`'s error.
    fn bindings(
        &self,
        cx: &mut Cx<'_>,
        binder: &Binder<'_>,
        env: &Env,
        assigned: &Assigned,
        emit: &mut EmitBinding<'_>,
    ) -> Result<bool, Error> {
        let _ = (cx, binder, env, assigned, emit);
        Ok(false)
    }

    /// The members of a constant set in `repr` order.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn static_set(&self, cx: &mut Cx<'_>, value: &Value) -> Result<Option<Vec<Key>>, Error> {
        let _ = (cx, value);
        Ok(None)
    }

    /// `value` as a Boolean expression.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn boolean(&self, cx: &mut Cx<'_>, value: &Value) -> Result<Option<Bdd>, Error> {
        let _ = (cx, value);
        Ok(None)
    }

    /// Adds one ground `Init` witness. `true` when handled.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn record_initial(&self, cx: &mut Cx<'_>, cube: &Bdd) -> Result<bool, Error> {
        let _ = (cx, cube);
        Ok(false)
    }

    /// Whether the base `Init` builder may build an exact predicate in
    /// place of enumerating the witnesses. Only a dialect that hooks none
    /// of `initial_choices`, `record_initial` and the encoding of `Init`
    /// says yes.
    fn initial_predicate(&self) -> bool {
        false
    }

    /// Builds the initial states from `Init`. `true` when handled.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn build_initial(&self, cx: &mut Cx<'_>, init: ExprId) -> Result<bool, Error> {
        let _ = (cx, init);
        Ok(false)
    }

    /// The values of the state at `point`.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn decode(&self, cx: &mut Cx<'_>, point: &Point) -> Result<Option<StateValues>, Error> {
        let _ = (cx, point);
        Ok(None)
    }

    /// A path through `layers` that ends in `target`.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn witness(
        &self,
        cx: &mut Cx<'_>,
        layers: &[Bdd],
        target: &Bdd,
        ending: &Ending,
    ) -> Result<Option<Trace>, Error> {
        let _ = (cx, layers, target, ending);
        Ok(None)
    }

    /// The distinct and generated counts of `states`.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn counts(
        &self,
        cx: &mut Cx<'_>,
        states: &Bdd,
        symmetry: bool,
        initial_generated: &BigUint,
    ) -> Result<Option<Counts>, Error> {
        let _ = (cx, states, symmetry, initial_generated);
        Ok(None)
    }

    /// Whether the model has the encoding and the admitted states of the
    /// previous revision's.
    ///
    /// # Errors
    ///
    /// A refusal of the request.
    fn same_encoding_and_admission(
        &self,
        cx: &mut Cx<'_>,
        other: &Bound,
    ) -> Result<Option<bool>, Error> {
        let _ = (cx, other);
        Ok(None)
    }
}

/// The dialect of the plain source model: no overrides.
///
/// ```
/// use dive_symbolic::dialect::{Base, Dialect};
///
/// assert_eq!(Base.kind(), "source");
/// assert!(!Base.cluster_record_fields() && !Base.admits_unbound_constants());
/// assert!(Base.pair_exclusion());
/// assert!(Base.as_any().is::<Base>());
/// ```
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Base;

impl Dialect for Base {
    fn defers_partials(&self) -> bool {
        true
    }

    fn kind(&self) -> &'static str {
        "source"
    }

    fn initial_predicate(&self) -> bool {
        true
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// `self.literal(value)` for one entry of the document's constants: its
/// value, or `None` for an unassigned constant of a dialect that admits one.
///
/// # Errors
///
/// The base body's refusal, or the refusal of an unassigned constant.
pub fn constant(cx: &mut Cx<'_>, constant: &Constant) -> Result<Option<Value>, Error> {
    match constant {
        Constant::Value(value) => ops::literal(cx, value).map(Some),
        Constant::Unbound { .. } if cx.dialect.admits_unbound_constants() => Ok(None),
        Constant::Unbound { .. } => Err(Error::refusal(
            "configured value outside model-value or finite set fragment",
        )),
    }
}

/// `self.same(left, right)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn same(cx: &mut Cx<'_>, left: &Value, right: &Value) -> Result<Bdd, Error> {
    let dialect = cx.dialect;
    match dialect.same(cx, left, right)? {
        Some(equal) => Ok(equal),
        None => ops::same(cx, left, right),
    }
}

/// `self.layout_expression(name)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn layout_expression(cx: &mut Cx<'_>, name: &str) -> Result<ExprId, Error> {
    let dialect = cx.dialect;
    match dialect.layout_expression(cx, name)? {
        Some(expr) => Ok(expr),
        None => layout::layout_expression(cx, name),
    }
}

/// `self.layout_types(name)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn layout_types(cx: &mut Cx<'_>, name: Option<&str>) -> Result<Types, Error> {
    let dialect = cx.dialect;
    match dialect.layout_types(cx, name)? {
        Some(types) => Ok(types),
        None => layout::layout_types(cx, name),
    }
}

/// `self.complete_layout(found)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn complete_layout(cx: &mut Cx<'_>, found: &mut Types) -> Result<(), Error> {
    let dialect = cx.dialect;
    if dialect.complete_layout(cx, found)? {
        return Ok(());
    }
    layout::complete_layout(cx, found)
}

/// `self.layout_escape(path, outside, guard, reason)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn layout_escape(
    cx: &mut Cx<'_>,
    path: &Path,
    outside: &OrderedMap<Key, Bdd>,
    guard: Option<&Bdd>,
    reason: &'static str,
) -> Result<(), Error> {
    let dialect = cx.dialect;
    if dialect.layout_escape(cx, path, outside, guard, reason)? {
        return Ok(());
    }
    encode::layout_escape(cx, path, outside, guard, reason)
}

/// `self.branches(...)`.
///
/// # Errors
///
/// The hook's or the base body's refusal, or `emit`'s error.
pub fn branches(
    cx: &mut Cx<'_>,
    call: &branches::Call<'_>,
    emit: &mut EmitBranch<'_>,
) -> Result<(), Error> {
    let dialect = cx.dialect;
    cx.reading(call.expr, |cx| {
        if dialect.branches(cx, call, emit)? {
            return Ok(());
        }
        branches::base(cx, call, emit)
    })
}

/// `self.encode(assigned, guard)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn encode(cx: &mut Cx<'_>, assigned: &Assigned, guard: Option<&Bdd>) -> Result<Bits, Error> {
    let dialect = cx.dialect;
    match dialect.encode(cx, assigned, guard)? {
        Some(bits) => Ok(bits),
        None => encode::encode(cx, assigned, guard),
    }
}

/// `self.member_domain(expr, env, assigned)`. The base body evaluates the
/// expression.
///
/// # Errors
///
/// The hook's or the evaluator's refusal.
pub fn member_domain(
    cx: &mut Cx<'_>,
    expr: ExprId,
    env: &Env,
    assigned: &Assigned,
) -> Result<Value, Error> {
    let dialect = cx.dialect;
    let value = match dialect.member_domain(cx, expr, env, assigned)? {
        Some(domain) => domain,
        None => eval::eval(cx, expr, env, assigned)?,
    };
    crate::eval::families::sets::required_set(cx, value)
}

/// `self.initial_choices(domain)`.
///
/// # Errors
///
/// The hook's or the base body's refusal, or `emit`'s error.
pub fn initial_choices(
    cx: &mut Cx<'_>,
    domain: &Value,
    emit: &mut EmitChoice<'_>,
) -> Result<(), Error> {
    let dialect = cx.dialect;
    if dialect.initial_choices(cx, domain, emit)? {
        return Ok(());
    }
    branches::initial_choices(cx, domain, emit)
}

/// `self.bindings(q, env, assigned, ...)`. Each binding is emitted with
/// the evaluation context narrowed by its guard: TLC evaluates the body of
/// a binder only for the members its domain holds, so a partial operator
/// in the body counts only there.
///
/// # Errors
///
/// The hook's or the base body's refusal, or `emit`'s error.
pub fn bindings(
    cx: &mut Cx<'_>,
    binder: &Binder<'_>,
    env: &Env,
    assigned: &Assigned,
    emit: &mut EmitBinding<'_>,
) -> Result<(), Error> {
    let mut member = |cx: &mut Cx<'_>, keys: &[Key], guard: Bdd, scope: &Env| {
        let when = guard.clone();
        ops::narrowed(cx, &when, |cx| emit(cx, keys, guard, scope))
    };
    let dialect = cx.dialect;
    if dialect.bindings(cx, binder, env, assigned, &mut member)? {
        return Ok(());
    }
    eval::core::bindings(cx, binder, env, assigned, &mut member)
}

/// `self.static_set(value)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn static_set(cx: &mut Cx<'_>, value: &Value) -> Result<Vec<Key>, Error> {
    let dialect = cx.dialect;
    match dialect.static_set(cx, value)? {
        Some(keys) => Ok(keys),
        None => ops::static_set(cx, value),
    }
}

/// `self.boolean(value)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn boolean(cx: &mut Cx<'_>, value: &Value) -> Result<Bdd, Error> {
    let dialect = cx.dialect;
    match dialect.boolean(cx, value)? {
        Some(function) => Ok(function),
        None => ops::boolean(cx, value),
    }
}

/// `self.record_initial(cube)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn record_initial(cx: &mut Cx<'_>, cube: &Bdd) -> Result<(), Error> {
    let dialect = cx.dialect;
    if dialect.record_initial(cx, cube)? {
        return Ok(());
    }
    encode::record_initial(cx, cube)
}

/// `self.build_initial(init)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn build_initial(cx: &mut Cx<'_>, init: ExprId) -> Result<(), Error> {
    let dialect = cx.dialect;
    if dialect.build_initial(cx, init)? {
        return Ok(());
    }
    encode::build_initial(cx, init)
}

/// `self.decode(point)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn decode(cx: &mut Cx<'_>, point: &Point) -> Result<StateValues, Error> {
    let dialect = cx.dialect;
    match dialect.decode(cx, point)? {
        Some(values) => Ok(values),
        None => witness::decode(cx, point),
    }
}

/// `self.witness(layers, target, ending)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn witness(
    cx: &mut Cx<'_>,
    layers: &[Bdd],
    target: &Bdd,
    ending: &Ending,
) -> Result<Trace, Error> {
    let dialect = cx.dialect;
    match dialect.witness(cx, layers, target, ending)? {
        Some(trace) => Ok(trace),
        None => witness::witness(cx, layers, target, ending),
    }
}

/// `self.counts(states, symmetry, initial_generated)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn counts(
    cx: &mut Cx<'_>,
    states: &Bdd,
    symmetry: bool,
    initial_generated: &BigUint,
) -> Result<Counts, Error> {
    let dialect = cx.dialect;
    match dialect.counts(cx, states, symmetry, initial_generated)? {
        Some(counts) => Ok(counts),
        None => count::counts(cx, states, symmetry, initial_generated),
    }
}

/// `self.same_encoding_and_admission(other)`.
///
/// # Errors
///
/// The hook's or the base body's refusal.
pub fn same_encoding_and_admission(cx: &mut Cx<'_>, other: &Bound) -> Result<bool, Error> {
    let dialect = cx.dialect;
    match dialect.same_encoding_and_admission(cx, other)? {
        Some(same) => Ok(same),
        None => recheck::same_encoding_and_admission(cx, other),
    }
}
