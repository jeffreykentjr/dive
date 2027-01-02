//! `--comparisons=tla` (the default): `=` and `\in` answered as TLA+ defines them for functions
//! (including tuples and records) and sets, symmetrically and independently of
//! element order.
//!
//! The rules:
//! - Two scalars of the same kind (booleans, integers, strings, model values)
//!   compare by value.
//! - Comparisons go through the three-valued kernel of ADR 0172
//!   ([`crate::eq3`]): an answer every model of TLA+ agrees on stands
//!   (`[a |-> 1, b |-> 1] = <<1>>` and `{1} = 1` are `FALSE`), and an answer
//!   that depends on an equality TLA+ leaves open (`1 = "a"`,
//!   `<<1>> \in [a : {1}]`, which holds iff `1 = "a"`) is the
//!   `unspecified-value` error. Model values keep TLC's rules: an untyped one
//!   is unequal to everything else, a typed one outside its type is TLC's
//!   error.
//! - Canonical identity demands a materialized value tree. Symbolic operator
//!   membership stays lazy; unproved symbolic equality refuses explicitly.

use dive_value::{Set, SetKind, Value, tlc};

use crate::core::Core;
use crate::eq3::{Kernel, Poll, Shape, settle, show};
use crate::error::Result;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Scalar(u8),
    Set,
    Fcn,
}

fn class(v: &Value) -> Class {
    match v {
        Value::Bool(_) => Class::Scalar(0),
        Value::Int(_) | Value::BigInt(_) => Class::Scalar(1),
        Value::Str(_) => Class::Scalar(2),
        Value::Model(_) => Class::Scalar(3),
        Value::Set(_) => Class::Set,
        Value::Fcn(_) => Class::Fcn,
    }
}

fn equality_operand(core: &Core, value: &Value) -> Result<Value> {
    // Intervals have exact scalar bounds. Equality compares their bounds or
    // streams one against an already materialized set, without structural
    // fallback for symbolic children.
    if matches!(value, Value::Set(set) if set.as_interval().is_some()) {
        return Ok(value.clone());
    }
    if let Value::Set(set) = value
        && let Some(set) = decided_by_empty_axis(core, set)?
    {
        return Ok(set);
    }
    materialized(core, value)
}

/// `value` with its sets listed, ended at the run's stop.
fn materialized(core: &Core, value: &Value) -> Result<Value> {
    let listed = polled(core, |proceed| {
        value.materialized_for_equality_controlled(core.ctx, proceed)
    });
    if listed.is_err() && !dive_value::quiet_operation_active() {
        // A failed inspection may have been the stop of a provider.
        core.host.check_control()?;
    }
    listed
}

/// Runs `run`, which keeps no state, so that the run's stop ends the
/// comparisons in it too ([`dive_value::stop`]).
pub(crate) fn stoppable<T>(core: &Core, run: impl FnOnce() -> Result<T>) -> Result<T> {
    let host: std::sync::Arc<dyn dive_value::stop::Ask> = core.host.clone();
    dive_value::stop::stoppable(&host, run).unwrap_or_else(|| Err(core.host.stopped()))
}

/// Whether `v` is nested three deep, so that a walk through it may be longer
/// than the value: its parts may share theirs.
fn nested(v: &Value) -> bool {
    holds(v, &|part| {
        holds(part, &|v| matches!(v, Value::Set(_) | Value::Fcn(_)))
    })
}

/// Whether `test` holds for an element, argument or value of `v`, or `v` is a
/// set whose elements are not listed.
fn holds(v: &Value, test: &dyn Fn(&Value) -> bool) -> bool {
    match v {
        Value::Set(s) => unbuilt_elements(s)
            .or_else(|| s.stored_elements())
            .is_none_or(|elems| elems.iter().any(test)),
        Value::Fcn(f) => f.iter().any(|(k, x)| test(&k) || test(x)),
        _ => false,
    }
}

/// Runs an operation on values that checks in at each step, ended at the
/// run's stop.
pub(crate) fn polled<T>(
    core: &Core,
    run: impl FnOnce(&mut dyn FnMut() -> bool) -> std::result::Result<T, dive_value::ConstructionError>,
) -> Result<T> {
    polled_every(1 << 14, &|| core.host.check_worked(), run)
}

/// [`polled`] for a scan that checks in once for 64 comparisons, or a sort. It
/// asks the host after `1 << 18` comparisons whether the run is to stop, which
/// is not a step of the work that a replay may do ([`HostControl::stopping`]).
///
/// [`HostControl::stopping`]: crate::HostControl::stopping
pub(crate) fn polled_scan<T>(
    core: &Core,
    run: impl FnOnce(&mut dyn FnMut() -> bool) -> std::result::Result<T, dive_value::ConstructionError>,
) -> Result<T> {
    polled_every(1 << 12, &|| core.host.check_stopping(), run)
}

fn polled_every<T>(
    interval: u32,
    ask: &dyn Fn() -> Result<()>,
    run: impl FnOnce(&mut dyn FnMut() -> bool) -> std::result::Result<T, dive_value::ConstructionError>,
) -> Result<T> {
    use dive_value::{ConstructionError, ErrorKind, ValueError};
    let quiet = dive_value::quiet_operation_active();
    let (mut work, mut stopped) = (0_u32, None);
    let result = run(&mut || {
        work = work.wrapping_add(1);
        if !quiet && work.is_multiple_of(interval) {
            stopped = ask().err();
        }
        stopped.is_none()
    });
    match (result, stopped) {
        (_, Some(stop)) => Err(stop),
        (Ok(value), None) => Ok(value),
        (Err(ConstructionError::Value(error)), None) => Err(error.into()),
        (Err(error), None) => Err(ValueError::new(ErrorKind::DiveLimit, error.to_string()).into()),
    }
}

/// The set an empty axis decides, whatever the other axes are: the empty set,
/// or the set of the function with the empty domain.
fn decided_by_empty_axis(core: &Core, set: &Set) -> Result<Option<Value>> {
    if set.kind() != SetKind::FcnSet {
        return Ok(core.empty_axis(set)?.then(|| Value::empty_set(core.ctx)));
    }
    let empty = |set: &Value| -> Result<bool> {
        let empty = tlc::is_empty(set, core.ctx).map_err(crate::EvalError::from);
        Ok(crate::core::unless_stopped(empty)?.unwrap_or(false))
    };
    if empty(&Value::Set(set.clone()))? {
        return Ok(Some(Value::empty_set(core.ctx)));
    }
    if let Some((_, domain)) = set.components().first()
        && empty(domain)?
    {
        let function = Value::tuple_fcn(Vec::new());
        return Ok(Some(Value::set(vec![function], core.ctx)?));
    }
    Ok(None)
}

/// `a = b`.
pub(crate) fn equals(core: &Core, a: &Value, b: &Value) -> Result<bool> {
    let (ca, cb) = (class(a), class(b));
    if ca == Class::Scalar(3) || cb == Class::Scalar(3) {
        // Model values: TLC's answer or TLC's error.
        return Ok(crate::eq3::reading_joins(a, b) || tlc::equals(a, b, core.ctx)?);
    }
    if nested(a) && nested(b) {
        return stoppable(core, || equal_values(core, a, b));
    }
    equal_values(core, a, b)
}

/// [`equals`] for values that are not model values.
fn equal_values(core: &Core, a: &Value, b: &Value) -> Result<bool> {
    let (ca, cb) = (class(a), class(b));
    let (a, b) = (kernel_operand(core, a)?, kernel_operand(core, b)?);
    if a == b {
        return Ok(true);
    }
    if ca == cb && matches!(ca, Class::Scalar(_)) {
        return Ok(false);
    }
    let poll = || core.host.check_control();
    let mut kernel = Kernel::with_poll(core.ctx, &poll);
    let form = kernel.eq(&a, &b)?;
    settle(&mut kernel, &form, &|| {
        format!("{} = {}", show(&a, core.ctx), show(&b, core.ctx))
    })
}

/// [`equality_operand`], except that a value holding an unbuilt literal
/// stays as written where materializing it would demand that literal's
/// identity: the kernel compares it as written (ADR 0172), its identity,
/// domains, sizes and inclusions deciding what they can.
fn kernel_operand(core: &Core, v: &Value) -> Result<Value> {
    match equality_operand(core, v) {
        Err(error) if crate::eq3::is_open(&error) && has_unbuilt(v, 0) => Ok(v.clone()),
        other => other,
    }
}

/// Whether `v` holds an unbuilt literal ([`Unbuilt`]) at some depth of
/// explicit sets and functions.
fn has_unbuilt(v: &Value, depth: u32) -> bool {
    if depth > 64 {
        return false;
    }
    if !holds(v, &|part| matches!(part, Value::Set(_) | Value::Fcn(_))) {
        return part_has_unbuilt(v, depth);
    }
    once(WRITTEN_UNBUILT, v, || Ok(part_has_unbuilt(v, depth))).unwrap_or(false)
}

fn part_has_unbuilt(v: &Value, depth: u32) -> bool {
    match v {
        Value::Set(s) => {
            unbuilt_elements(s).is_some()
                || s.stored_elements()
                    .is_some_and(|elems| elems.iter().any(|e| has_unbuilt(e, depth + 1)))
        }
        Value::Fcn(f) => f
            .iter()
            .any(|(k, x)| has_unbuilt(&k, depth + 1) || has_unbuilt(x, depth + 1)),
        _ => false,
    }
}

/// `x \in` the sorted explicit elements `elems`, through the kernel. An
/// element that is `x` itself is found without reading the others.
pub(crate) fn member_of(core: &Core, x: &Value, elems: &[Value]) -> Result<bool> {
    if nested(x) {
        return stoppable(core, || member_of_values(core, x, elems));
    }
    member_of_values(core, x, elems)
}

fn member_of_values(core: &Core, x: &Value, elems: &[Value]) -> Result<bool> {
    let order = core.ctx.order;
    if elems.binary_search_by(|e| e.cmp_with(x, order)).is_ok() {
        return Ok(true);
    }
    let poll = || core.host.check_control();
    let mut kernel = Kernel::with_poll(core.ctx, &poll);
    let form = kernel.member_sorted(x, elems)?;
    settle(&mut kernel, &form, &|| {
        let shown: Vec<String> = elems.iter().take(8).map(|e| show(e, core.ctx)).collect();
        format!("{} \\in {{{}}}", show(x, core.ctx), shown.join(", "))
    })
}

/// [`Value::set_canonical`], ended at the run's stop.
fn canonical(core: &Core, values: Vec<Value>) -> Result<Value> {
    polled(core, |proceed| {
        Value::set_canonical_controlled(values, core.ctx, proceed)
    })
}

/// A set built canonically from `values`, refused when its identity
/// depends on an equality TLA+ leaves open (ADR 0172 rule 1).
pub(crate) fn checked_set(core: &Core, values: Vec<Value>) -> Result<Value> {
    if values.iter().any(nested) {
        return stoppable(core, || checked_values(core, values));
    }
    checked_values(core, values)
}

fn checked_values(core: &Core, values: Vec<Value>) -> Result<Value> {
    let set = canonical(core, values)?;
    if let Value::Set(s) = &set
        && let Some(elems) = s.stored_elements()
        && let Some(kept) = crate::eq3::check_identity(elems, core.ctx, &|| core.loop_work())?
    {
        return canonical(core, kept);
    }
    Ok(set)
}

/// A function with the given pairs, as [`Value::fcn`] builds it, except
/// under a reading that keeps its arguments apart: their kinds may then
/// differ, as `1` and `"a"` do under `"a" # 1`, and the domain is sorted in
/// dive's canonical order instead of TLC's, which cannot compare them.
pub(crate) fn reading_fcn(pairs: Vec<(Value, Value)>, ctx: dive_value::Ctx) -> Result<Value> {
    if crate::eq3::reading_active() {
        let keys: Vec<Value> = pairs.iter().map(|(k, _)| k.clone()).collect();
        if let Ok(kept) = crate::eq3::check_identity(&keys, ctx, &crate::eq3::unpolled)
            && kept.as_ref().is_none_or(|kept| kept.len() == keys.len())
        {
            return Ok(Value::fcn_canonical(pairs, ctx)?);
        }
    }
    Ok(Value::fcn(pairs, ctx)?)
}

/// A set literal `{e1, ..., en}`: built as [`checked_set`] does, or, when its
/// identity depends on an equality TLA+ leaves open or the user's typing
/// forbids, left unbuilt (ADR 0172 rule 1).
pub(crate) fn literal_set(core: &Core, values: Vec<Value>) -> Result<Value> {
    if values.iter().any(nested) {
        return stoppable(core, || literal_values(core, values));
    }
    literal_values(core, values)
}

fn literal_values(core: &Core, mut values: Vec<Value>) -> Result<Value> {
    let ctx = core.ctx;
    if values.iter().any(|v| has_unbuilt(v, 0)) {
        // An element holding an unbuilt literal is kept as written, and so
        // is the set: building it canonically would demand that literal's
        // identity.
        values.sort_by(|a, b| a.cmp_with(b, ctx.order));
        values.dedup_by(|a, b| a.cmp_with(b, ctx.order) == std::cmp::Ordering::Equal);
        return Ok(Value::deferred(
            std::sync::Arc::new(Unbuilt {
                elems: values.into(),
                host: core.host.clone(),
                failed: std::sync::OnceLock::new(),
            }),
            ctx,
        ));
    }
    let set = canonical(core, values)?;
    let Value::Set(s) = &set else {
        return Ok(set);
    };
    let Some(elems) = s.stored_elements() else {
        return Ok(set);
    };
    match crate::eq3::check_identity(elems, ctx, &|| core.loop_work()) {
        Ok(None) => return Ok(set),
        Ok(Some(kept)) => return canonical(core, kept),
        Err(error) if error.interruption().is_some() => return Err(error),
        Err(_) => {}
    }
    Ok(Value::deferred(
        std::sync::Arc::new(Unbuilt {
            elems: elems.into(),
            host: core.host.clone(),
            failed: std::sync::OnceLock::new(),
        }),
        ctx,
    ))
}

/// A set literal whose element identity TLA+ leaves open (ADR 0172 rule 1).
/// Membership and `\A`/`\E` use its elements as written, which needs no
/// identity between them; any other use asks for its elements, which fails
/// with the identity's error.
pub(crate) struct Unbuilt {
    /// The written elements, distinct as values, in canonical order.
    pub(crate) elems: Box<[Value]>,
    /// What may stop the run while the elements are compared.
    host: std::sync::Arc<crate::host::HostSlot>,
    /// Why it has no elements, outside a reading. A set that holds such sets
    /// asks each of them many times.
    failed: std::sync::OnceLock<crate::error::EvalError>,
}

impl std::fmt::Debug for Unbuilt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Unbuilt")
            .field("len", &self.elems.len())
            .finish_non_exhaustive()
    }
}

impl dive_value::DeferredSet for Unbuilt {
    fn kind(&self) -> dive_value::DeferredKind {
        dive_value::DeferredKind::Map
    }

    fn elements(&self, ctx: dive_value::Ctx) -> dive_value::Result<Vec<Value>> {
        let reading = crate::eq3::reading_active();
        if reading {
            // The elements depend on the assumed reading.
            dive_value::readings::note_uncacheable();
        } else if let Some(error) = self.failed.get() {
            return Err(crate::lazy::to_value_error(error.clone()));
        }
        match crate::eq3::check_identity(&self.elems, ctx, &crate::eq3::unpolled) {
            Err(error) => {
                if !reading && crate::eq3::is_open(&error) {
                    self.failed.get_or_init(|| error.clone());
                }
                Err(crate::lazy::to_value_error(error))
            }
            Ok(None) => Ok(self.elems.to_vec()),
            Ok(Some(kept)) => Ok(kept),
        }
    }

    fn member(&self, elem: &Value, ctx: dive_value::Ctx) -> Option<dive_value::Result<bool>> {
        if self.elems.iter().any(|e| e == elem) {
            return Some(Ok(true));
        }
        let mut kernel = Kernel::new(ctx);
        let answer = kernel.member(elem, &self.elems).and_then(|form| {
            settle(&mut kernel, &form, &|| {
                let shown: Vec<String> = self.elems.iter().take(8).map(|e| show(e, ctx)).collect();
                format!("{} \\in {{{}}}", show(elem, ctx), shown.join(", "))
            })
        });
        Some(answer.map_err(crate::lazy::to_value_error))
    }

    fn ask(&self) -> Option<std::sync::Arc<dyn dive_value::stop::Ask>> {
        Some(self.host.clone())
    }

    /// [`Self::elements`] has decided which elements are one value. TLC's
    /// comparison would order them by the size of an open set they hold, or
    /// fail for a function beside a set.
    fn identity_settled(&self) -> bool {
        true
    }

    fn key(&self) -> Vec<Value> {
        self.elems.to_vec()
    }

    fn as_any(&self) -> Option<&dyn std::any::Any> {
        Some(self)
    }
}

/// The least size of a set whose [`Shape`] is worth keeping with it.
const SHAPED: usize = 32;

/// What reading a stored set of at least [`SHAPED`] elements once has shown.
struct Read {
    /// The shape of all of its elements.
    shape: Option<Shape>,
    /// Set when it is explicit in all its parts, so that it is its own
    /// [`materialized`] value.
    explicit: std::sync::OnceLock<()>,
}

/// Counts the elements that a membership test reads.
#[inline]
pub(crate) fn note_read(elements: usize) {
    #[cfg(test)]
    tests::READ.with(|read| read.set(read.get() + elements));
    #[cfg(not(test))]
    let _ = elements;
}

/// `x \in s` settled by value, without reading all of `s`: for a stored set
/// whose elements, and `x`, have one shape. `None` for any other operands.
pub(crate) fn shaped_member(core: &Core, x: &Value, s: &Set) -> Result<Option<bool>> {
    if s.kind() != SetKind::Enum {
        return Ok(None);
    }
    let Some(elems) = s.stored_elements().filter(|elems| elems.len() >= SHAPED) else {
        return Ok(None);
    };
    if s.note::<Read>().is_none() {
        note_read(elems.len());
        s.keep_note(Read {
            shape: crate::eq3::common_shape(elems, &|| core.loop_work())?,
            explicit: std::sync::OnceLock::new(),
        });
    }
    let shape = s.note::<Read>().and_then(|read| read.shape.as_ref());
    Ok(match shape {
        Some(shape) if shape.fits(x, &|| core.loop_work())? => Some(s.stores(x)),
        _ => None,
    })
}

const INTEGER: Class = Class::Scalar(1);
/// Any total order serves [`Alike`], and integers have the same one in every
/// order of names.
const ORDER: dive_value::ValueOrder = dive_value::ValueOrder::Canonical;

/// `x \in s` for an integer `x` and a stored set `s` of integers, without
/// reading all of `s`; `None` for any other operands.
fn integer_member(x: &Value, s: &Set) -> Option<bool> {
    if s.kind() != SetKind::Enum || class(x) != INTEGER {
        return None;
    }
    let elems = s.stored_elements()?;
    // Stored elements are sorted, and the order keeps integers together.
    let (first, last) = (elems.first()?, elems.last()?);
    (class(first) == INTEGER && class(last) == INTEGER)
        .then(|| elems.binary_search_by(|e| e.cmp_with(x, ORDER)).is_ok())
}

/// The elements of a set as the set operators read it (ADR 0172 rule 1):
/// an unbuilt literal's as written, a stored or raw set's own. `None` for
/// any other set.
pub(crate) fn written_elements(v: &Value) -> Option<Vec<Value>> {
    let Value::Set(s) = v else {
        return None;
    };
    unbuilt_elements(s)
        .or_else(|| s.stored_elements())
        .or_else(|| s.raw_elements())
        .map(<[Value]>::to_vec)
}

/// Whether `v` is an unbuilt literal ([`Unbuilt`]).
pub(crate) fn is_unbuilt(v: &Value) -> bool {
    matches!(v, Value::Set(s) if unbuilt_elements(s).is_some())
}

/// The unbuilt literal `set` ([`Unbuilt`]) built canonically, where a use
/// needs its identity: the `unspecified-value` error or a named refusal when
/// that identity depends on an equality TLA+ leaves open.
pub(crate) fn built(set: &dive_value::Set, ctx: dive_value::Ctx) -> Result<Value> {
    let Some(elems) = unbuilt_elements(set) else {
        return Ok(Value::Set(set.clone()));
    };
    let kept = crate::eq3::check_identity(elems, ctx, &crate::eq3::unpolled)?
        .unwrap_or_else(|| elems.to_vec());
    Ok(Value::set_canonical(kept, ctx)?)
}

/// The axes of a product, record set or function set whose value is empty
/// whatever an unbuilt axis's identity (ADR 0172 rule 1), with each unbuilt
/// axis built as written: the lazy set's enumeration and size then need no
/// identity. `{1, TRUE} \X {}` and `[a : {1, TRUE}, b : {}]` are empty, and
/// `[{} -> {1, TRUE}]` is `{<<>>}`; an unbuilt literal is never empty.
pub(crate) fn settle_empty_axes(
    axes: &mut [&mut Value],
    function_set: bool,
    ctx: dive_value::Ctx,
) -> Result<()> {
    let unbuilt = |v: &Value| matches!(v, Value::Set(s) if unbuilt_elements(s).is_some());
    if !axes.iter().any(|v| unbuilt(v)) {
        return Ok(());
    }
    let known_empty = |v: &Value| match v {
        Value::Set(s) if s.stored_elements().is_some_and(<[Value]>::is_empty) => true,
        Value::Set(s) if s.kind() == SetKind::Interval => tlc::is_empty(v, ctx).unwrap_or(false),
        _ => false,
    };
    let empty = if function_set {
        // Only the domain's emptiness, or the range's under a nonempty domain.
        axes.first().is_some_and(|d| known_empty(d))
            || (axes.get(1).is_some_and(|r| known_empty(r))
                && axes.first().is_some_and(|d| unbuilt(d)))
    } else {
        axes.iter().any(|v| known_empty(v))
    };
    if !empty {
        return Ok(());
    }
    for axis in axes.iter_mut() {
        if let Value::Set(s) = &**axis
            && let Some(elems) = unbuilt_elements(s)
        {
            **axis = Value::set_canonical(elems.to_vec(), ctx)?;
        }
    }
    Ok(())
}

/// Whether any value built since the process started holds an unbuilt
/// literal ([`Unbuilt`]) below its top level: a record field or a lazy
/// set's axis. Until one does, storing a state needs no identity walk.
static NESTED_UNBUILT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Records that a value now holds an unbuilt literal below its top level.
pub(crate) fn note_nested_unbuilt(v: &Value) {
    if matches!(v, Value::Set(s) if unbuilt_elements(s).is_some()) {
        NESTED_UNBUILT.store(true, std::sync::atomic::Ordering::Relaxed);
    }
}

/// Records that a value now holds a lazy set over an unbuilt literal below
/// its top level.
pub(crate) fn note_holds_unbuilt() {
    NESTED_UNBUILT.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// A record field: as [`Core::embed`] builds it, except that a literal
/// whose identity TLA+ leaves open stays unbuilt (ADR 0172 rule 1), so
/// field access and membership still answer.
pub(crate) fn field_value(set: &dive_value::Set, ctx: dive_value::Ctx) -> Result<Value> {
    match built(set, ctx) {
        Err(error) if crate::eq3::is_open(&error) => {
            NESTED_UNBUILT.store(true, std::sync::atomic::Ordering::Relaxed);
            Ok(Value::Set(set.clone()))
        }
        other => other,
    }
}

/// Requires the identity of every value a state stores: an unbuilt literal
/// anywhere inside it fails with the identity's error, as building it does.
/// Free until some value has held an unbuilt literal below its top level.
pub(crate) fn require_stored_identity(
    values: &[Option<Value>],
    ctx: dive_value::Ctx,
) -> Result<()> {
    if !NESTED_UNBUILT.load(std::sync::atomic::Ordering::Relaxed) {
        return Ok(());
    }
    for v in values.iter().flatten() {
        require_identity(v, ctx, 0, IdentitySource::Evaluation)?;
    }
    Ok(())
}

/// Requires the identity of `v`, as storing it does: an unbuilt literal
/// anywhere inside it fails with the identity's error.
pub(crate) fn require_value_identity(v: &Value, ctx: dive_value::Ctx) -> Result<()> {
    require_identity(v, ctx, 0, IdentitySource::Evaluation)
}

/// Decoded states have canonical value order but carry no proof of set identity.
pub(crate) fn require_decoded_state_identity(
    values: &[Option<Value>],
    ctx: dive_value::Ctx,
) -> Result<()> {
    for value in values.iter().flatten() {
        require_identity(value, ctx, 0, IdentitySource::Decoded)?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum IdentitySource {
    Evaluation,
    Decoded,
}

fn require_identity(
    v: &Value,
    ctx: dive_value::Ctx,
    depth: u32,
    source: IdentitySource,
) -> Result<()> {
    if depth > 256 {
        return Err(crate::EvalError::unsupported(
            "unbuilt-literal-depth: the identity of a value nested more than 256 levels deep",
        ));
    }
    match v {
        Value::Set(s) => {
            if unbuilt_elements(s).is_some() {
                built(s, ctx)?;
                return Ok(());
            }
            if let Some(elems) = s.stored_elements().or_else(|| s.raw_elements()) {
                for e in elems {
                    require_identity(e, ctx, depth + 1, source)?;
                }
                if matches!(source, IdentitySource::Decoded) {
                    crate::eq3::check_identity(elems, ctx, &crate::eq3::unpolled)?;
                }
                return Ok(());
            }
            if s.as_deferred().is_none() {
                for (_, c) in s.components() {
                    require_identity(&c, ctx, depth + 1, source)?;
                }
            }
            Ok(())
        }
        Value::Fcn(f) => {
            for (k, x) in f.iter() {
                require_identity(&k, ctx, depth + 1, source)?;
                require_identity(x, ctx, depth + 1, source)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// `Cardinality` of a function, record or product set whose size the
/// function-set rule settles without an unbuilt domain's identity:
/// `|[S -> T]|` is 1 when `|T| = 1` and 0 when `T` is empty, for an unbuilt
/// (so nonempty) `S`. `None` when no unbuilt literal is involved or the
/// size needs one's identity.
pub(crate) fn unbuilt_size(
    set: &dive_value::Set,
    ctx: dive_value::Ctx,
    poll: Poll<'_>,
) -> Result<Option<u64>> {
    if !involves_unbuilt(set) {
        return Ok(None);
    }
    rule_size(set, ctx, poll)
}

/// Whether `v` is a function, record or product set with an unbuilt literal
/// ([`Unbuilt`]) among its axes, at any depth.
pub(crate) fn holds_unbuilt(v: &Value) -> bool {
    matches!(v, Value::Set(s) if unbuilt_elements(s).is_none() && involves_unbuilt(s))
}

/// Whether `v` is an unbuilt literal ([`Unbuilt`]) or a set over one.
pub(crate) fn stays_unbuilt(v: &Value) -> bool {
    matches!(v, Value::Set(s) if involves_unbuilt(s))
}

/// The questions that a walk over shared parts asks once of each
/// ([`once`]).
pub(crate) const FINITE: u8 = 0;
pub(crate) const FINITE_EMPTY: u8 = 1;
pub(crate) const HOLDS_LAZY: u8 = 2;
const UNBUILT: u8 = 3;
const RULE_SIZE: u8 = 4;
const WRITTEN_UNBUILT: u8 = 5;
pub(crate) const SIZED: u8 = 6;
pub(crate) const LISTED: u8 = 7;
const EMPTY_PART: u8 = 8;

/// What `run` finds about `value`, asked once in a walk
/// ([`dive_value::walk`]).
pub(crate) fn once(
    question: u8,
    value: &Value,
    run: impl FnOnce() -> Result<bool>,
) -> Result<bool> {
    let question = dive_value::walk::Question::Asked(question);
    Ok(dive_value::walk::ask(question, value, || run().map(|yes| Some(yes.into())))? == Some(1))
}

fn involves_unbuilt(set: &dive_value::Set) -> bool {
    if unbuilt_elements(set).is_some() {
        return true;
    }
    if !matches!(
        set.kind(),
        SetKind::FcnSet | SetKind::RcdSet | SetKind::Product | SetKind::Subset
    ) {
        return false;
    }
    let in_part = || {
        let parts = set.components();
        Ok(parts
            .iter()
            .any(|(_, c)| matches!(c, Value::Set(s) if involves_unbuilt(s))))
    };
    once(UNBUILT, &Value::Set(set.clone()), in_part).unwrap_or(false)
}

fn rule_size(set: &dive_value::Set, ctx: dive_value::Ctx, poll: Poll<'_>) -> Result<Option<u64>> {
    let question = dive_value::walk::Question::Asked(RULE_SIZE);
    let size = dive_value::walk::ask(question, &Value::Set(set.clone()), || {
        part_rule_size(set, ctx, poll).map(|size| size.map(u128::from))
    })?;
    Ok(size.and_then(|size| u64::try_from(size).ok()))
}

fn part_rule_size(
    set: &dive_value::Set,
    ctx: dive_value::Ctx,
    poll: Poll<'_>,
) -> Result<Option<u64>> {
    if let Some(elems) = unbuilt_elements(set) {
        // Written elements whose identity is determined are distinct, so
        // they count as written; an open identity is the literal's error.
        let kept = crate::eq3::check_identity(elems, ctx, poll)?;
        return Ok(u64::try_from(kept.map_or(elems.len(), |k| k.len())).ok());
    }
    if !involves_unbuilt(set) {
        return Ok(Some(set.size(ctx)?));
    }
    if let Some((domain, Value::Set(range))) = set.as_fcn_set() {
        let Value::Set(d) = domain else {
            return Ok(None);
        };
        if unbuilt_elements(d).is_none() {
            return Ok(None);
        }
        return Ok(match rule_size(range, ctx, poll)? {
            Some(0) => Some(0),
            Some(1) => Some(1),
            _ => None,
        });
    }
    if !matches!(set.kind(), SetKind::RcdSet | SetKind::Product) {
        return Ok(None);
    }
    let mut size = 1u64;
    for (_, c) in set.components() {
        let Value::Set(cs) = &c else {
            return Ok(None);
        };
        let Some(n) = rule_size(cs, ctx, poll)? else {
            return Ok(None);
        };
        let Some(product) = size.checked_mul(n) else {
            return Ok(None);
        };
        size = product;
    }
    Ok(Some(size))
}

/// The least and greatest sizes a finite set may have whatever TLA+ leaves
/// open (ADR 0172): exact for a built set, [`crate::eq3::size_bounds`] for an
/// unbuilt literal, and the operands' bounds combined for products, record
/// sets, function sets and powersets. `None` when no bound is known.
///
/// # Errors
/// The error of `poll`.
pub(crate) fn size_bounds(
    v: &Value,
    ctx: dive_value::Ctx,
    poll: Poll<'_>,
) -> Result<Option<(u64, u64)>> {
    let stopped = std::cell::RefCell::new(None);
    let bounds = bounds_at(v, ctx, 0, &|elems| {
        crate::eq3::size_bounds(elems, true, poll)
            .map_err(|error| *stopped.borrow_mut() = Some(error))
            .ok()
    });
    stopped.into_inner().map_or(Ok(bounds), Err)
}

/// The bounds of an unbuilt literal's elements, or `None` after a stop.
type UnbuiltBounds<'a> = &'a dyn Fn(&[Value]) -> Option<(usize, usize)>;

fn bounds_at(
    v: &Value,
    ctx: dive_value::Ctx,
    depth: u32,
    unbuilt: UnbuiltBounds<'_>,
) -> Option<(u64, u64)> {
    let Value::Set(s) = v else {
        return None;
    };
    if depth > 16 {
        return None;
    }
    if let Some(elems) = unbuilt_elements(s) {
        let (lo, hi) = unbuilt(elems)?;
        return Some((u64::try_from(lo).ok()?, u64::try_from(hi).ok()?));
    }
    let product = |sets: &mut dyn Iterator<Item = Value>| {
        let (mut lo, mut hi) = (1u64, 1u64);
        for c in sets {
            let (l, h) = bounds_at(&c, ctx, depth + 1, unbuilt)?;
            lo = lo.checked_mul(l)?;
            hi = hi.checked_mul(h)?;
        }
        Some((lo, hi))
    };
    match s.kind() {
        SetKind::Enum | SetKind::Interval => {
            let n = s.size(ctx).ok()?;
            Some((n, n))
        }
        SetKind::Product | SetKind::RcdSet => {
            product(&mut s.components().into_iter().map(|(_, c)| c))
        }
        SetKind::FcnSet => {
            let (d, r) = s.as_fcn_set()?;
            let (dl, dh) = bounds_at(d, ctx, depth + 1, unbuilt)?;
            let (rl, rh) = bounds_at(r, ctx, depth + 1, unbuilt)?;
            if rl == 1 && rh == 1 {
                return Some((1, 1));
            }
            // `|R|^|D|` is monotone in each once `R` is nonempty.
            if rl == 0 {
                return None;
            }
            let (dl, dh) = (u32::try_from(dl).ok()?, u32::try_from(dh).ok()?);
            Some((rl.checked_pow(dl)?, rh.checked_pow(dh)?))
        }
        SetKind::Subset => {
            let comps = s.components();
            let (_, base) = comps.first()?;
            let (bl, bh) = bounds_at(base, ctx, depth + 1, unbuilt)?;
            let two = 2u64;
            Some((
                two.checked_pow(u32::try_from(bl).ok()?)?,
                two.checked_pow(u32::try_from(bh).ok()?)?,
            ))
        }
        _ => None,
    }
}

/// The written elements of an unbuilt set literal ([`Unbuilt`]), for the
/// evaluator: none under an assumed reading, which decides the literal's
/// identity, so every use builds it.
pub(crate) fn unbuilt_elements(set: &dive_value::Set) -> Option<&[Value]> {
    if crate::eq3::reading_active() {
        return None;
    }
    unbuilt_raw(set)
}

/// The written elements of an unbuilt set literal ([`Unbuilt`]), as the
/// kernel compares them.
pub(crate) fn unbuilt_raw(set: &dive_value::Set) -> Option<&[Value]> {
    // The blanket `Any` identity first, so an unknown provider's
    // overridable `as_any` is never called.
    set.as_deferred()
        .filter(|source| {
            std::any::Any::type_id(source.as_ref()) == std::any::TypeId::of::<Unbuilt>()
        })
        .and_then(|source| source.as_any())
        .and_then(|any| any.downcast_ref::<Unbuilt>())
        .map(|unbuilt| &*unbuilt.elems)
}

/// `elem \in set` for the stored elements of the set `s`, read as they are
/// where their identity is known or open, else materialized.
fn stored_member(core: &Core, elem: &Value, set: &Value, s: &dive_value::Set) -> Result<bool> {
    let elem = kernel_operand(core, elem)?;
    let read = s.note::<Read>();
    if read.is_some_and(|read| read.explicit.get().is_some())
        && let Some(elems) = s.stored_elements()
    {
        return member_of(core, &elem, elems);
    }
    if has_unbuilt(set, 0)
        && let Some(elems) = s.stored_elements()
    {
        if elems.iter().any(|e| e == &elem) {
            return Ok(true);
        }
        return member_of(core, &elem, elems);
    }
    note_read(s.stored_elements().map_or(0, <[_]>::len));
    set.require_materialized(core.ctx)?;
    let materialized = materialized(core, set)?;
    let Value::Set(materialized_set) = &materialized else {
        return Err(crate::EvalError::bug("materialized set changed value kind"));
    };
    let elems = materialized_set.elements(core.ctx)?;
    if let Some(read) = read
        && s.stored_elements()
            .is_some_and(|stored| std::ptr::eq(stored, &raw const *elems))
    {
        let _ = read.explicit.set(());
    }
    member_of(core, &elem, &elems)
}

/// `elem \in set`.
pub(crate) fn member(core: &Core, elem: &Value, set: &Value) -> Result<bool> {
    let Value::Set(s) = set else {
        return Ok(tlc::member(elem, set, core.ctx)?);
    };
    match s.kind() {
        SetKind::Strings if matches!(elem, Value::Fcn(f) if f.is_empty()) => Ok(true),
        SetKind::FcnSet | SetKind::RcdSet | SetKind::Product | SetKind::Seq => {
            if matches!(elem, Value::Model(_)) {
                return Ok(tlc::member(elem, set, core.ctx)?);
            }
            if class(elem) != Class::Fcn {
                let what = match s.kind() {
                    SetKind::FcnSet => "a set of functions",
                    SetKind::RcdSet => "a set of records",
                    SetKind::Product => "a set of tuples",
                    _ => "a set of sequences",
                };
                return open_kind_member(core, elem, set, what, crate::eq3::Apart::Function);
            }
            if crate::eq3::reading_active() {
                return structural_member(core, elem, set);
            }
            dive_value::walk::member_once(core.ctx, elem, set, || {
                structural_member(core, elem, set)
            })
        }
        SetKind::Subset => {
            if let Value::Model(m) = elem {
                // An untyped model value is unequal to every set.
                if m.mv_type().is_none() {
                    return Ok(false);
                }
                return Ok(tlc::member(elem, set, core.ctx)?);
            }
            if class(elem) != Class::Set {
                return open_kind_member(core, elem, set, "a powerset", crate::eq3::Apart::Set);
            }
            let comps = s.components();
            let Some((_, base)) = comps.first() else {
                return Ok(false);
            };
            let Value::Set(es) = elem else {
                return Ok(false);
            };
            for x in es.elements(core.ctx)?.iter() {
                core.loop_work()?;
                if !core.member(x, base)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        SetKind::Enum | SetKind::Raw => {
            if let Some(held) = integer_member(elem, s) {
                return Ok(held);
            }
            if let Some(held) = shaped_member(core, elem, s)? {
                return Ok(held);
            }
            stored_member(core, elem, set, s)
        }
        SetKind::Interval | SetKind::Nat | SetKind::Int
            if !matches!(elem, Value::Int(_) | Value::BigInt(_) | Value::Model(_)) =>
        {
            int_member(core, elem, set, s)
        }
        SetKind::Deferred => {
            if let Some(elems) = unbuilt_elements(s) {
                let elem = kernel_operand(core, elem)?;
                return member_of(core, &elem, elems);
            }
            if let Some(answer) = scalar_record_union(core, elem, s) {
                return Ok(answer);
            }
            if let Some(answer) = set_op_member(core, elem, s) {
                return answer;
            }
            Ok(tlc::member(elem, set, core.ctx)?)
        }
        _ => Ok(tlc::member(elem, set, core.ctx)?),
    }
}

/// `x \in S` where `x` is of another kind than every element of `S` (a
/// value that is not a function in a set of functions, or not a set in
/// `SUBSET T`): FALSE when `S` is empty, otherwise `unspecified-value`,
/// since `x` may be one of the elements or none of them. A string, or a set
/// that holds a function or a string through a chain of set memberships
/// (which foundation may separate from an element), is left to the
/// readings ([`reading_kind_member`]). Core decides the same.
fn open_kind_member(
    core: &Core,
    x: &Value,
    set: &Value,
    what: &str,
    kind: crate::eq3::Apart,
) -> Result<bool> {
    if set_empty(core, set, 0)? {
        return Ok(false);
    }
    if crate::eq3::reading_active() {
        return reading_kind_member(core, x, set, what, kind);
    }
    let shown = show(x, core.ctx);
    if matches!(x, Value::Str(_)) || holds_fcn_or_str(x, 0) {
        return Err(crate::eq3::undecided(&format!(
            "membership of {shown} in {what}"
        )));
    }
    let noun = match kind {
        crate::eq3::Apart::Function => "function",
        crate::eq3::Apart::Set => "set",
    };
    Err(crate::eq3::unspecified(&format!(
        "membership of {shown} in {what} is TRUE if {shown}, which is not a {noun}, equals one of its elements and FALSE otherwise; TLA+ does not say which"
    )))
}

/// [`open_kind_member`] under an assumed reading, which decides whether `x`
/// is each element of the nonempty `set`. Past a list of elements that is
/// not complete (`Seq(S)`, or more than 64 elements), a run that freely
/// decides `x` is not an element assumes `x` is of no such kind at all, as
/// `x \in Nat` assumes `x` is no integer: a partial run, which can witness
/// an unspecified value but not an agreement. Core decides the same.
fn reading_kind_member(
    core: &Core,
    x: &Value,
    set: &Value,
    what: &str,
    kind: crate::eq3::Apart,
) -> Result<bool> {
    const LISTED: u64 = 64;
    let shown = show(x, core.ctx);
    let undecided = || crate::eq3::undecided(&format!("membership of {shown} in {what}"));
    let Value::Set(s) = set else {
        return Err(undecided());
    };
    let (candidates, complete) = match s.kind() {
        // `Seq({})` is `{<<>>}`.
        SetKind::Seq => {
            let comps = s.components();
            let only_empty = match comps.first() {
                Some((_, base)) => set_empty(core, base, 0)?,
                None => false,
            };
            (vec![Value::tuple(Vec::new())], only_empty)
        }
        SetKind::Subset if s.is_infinite() => (vec![Value::empty_set(core.ctx)], false),
        _ if s.is_infinite() => return Err(undecided()),
        _ => match s.size(core.ctx) {
            Ok(n) if n <= LISTED => (s.elements(core.ctx)?.to_vec(), true),
            _ => return Err(undecided()),
        },
    };
    let none = match kind {
        crate::eq3::Apart::Function => format!("{shown} is no function"),
        crate::eq3::Apart::Set => format!("{shown} is no set"),
    };
    if !complete {
        if crate::eq3::assumed(&none) {
            return Ok(false);
        }
        if crate::eq3::identified_inside(x) {
            return Err(undecided());
        }
    }
    for k in candidates {
        let mut kernel = Kernel::new(core.ctx);
        let form = kernel.eq(x, &k)?;
        match form {
            crate::eq3::Form::F => continue,
            crate::eq3::Form::T => return Ok(true),
            _ => {}
        }
        let before = crate::eq3::decision_count();
        if settle(&mut kernel, &form, &|| {
            format!("{shown} = {}", show(&k, core.ctx))
        })? {
            return Ok(true);
        }
        if !complete && crate::eq3::free_since(before) {
            crate::eq3::assume_apart(x, kind, none);
            return Ok(false);
        }
    }
    if complete {
        Ok(false)
    } else {
        Err(undecided())
    }
}

/// Whether the set `v` holds a function or a string through a chain of set
/// memberships; TRUE for a set whose elements are not stored.
fn holds_fcn_or_str(v: &Value, depth: u8) -> bool {
    let Value::Set(s) = v else {
        return false;
    };
    match s.kind() {
        SetKind::Interval | SetKind::Nat | SetKind::Int => false,
        _ => match unbuilt_raw(s).or_else(|| s.stored_elements()) {
            Some(elems) if depth < 64 => elems.iter().any(|e| {
                matches!(e, Value::Fcn(_) | Value::Str(_)) || holds_fcn_or_str(e, depth + 1)
            }),
            _ => true,
        },
    }
}

/// Whether the set `v` is empty, for [`open_kind_member`]: from the
/// operands of a function, record, product, sequence or powerset set,
/// otherwise from its elements.
fn set_empty(core: &Core, v: &Value, depth: u8) -> Result<bool> {
    let Value::Set(s) = v else {
        return Ok(false);
    };
    if depth >= 64 {
        return Err(crate::eq3::undecided(
            "the emptiness of a deeply nested set",
        ));
    }
    match s.kind() {
        SetKind::Nat | SetKind::Int | SetKind::Strings | SetKind::Seq | SetKind::Subset => {
            Ok(false)
        }
        SetKind::Interval => Ok(s.as_interval().is_some_and(|(lo, hi)| hi < lo)),
        SetKind::FcnSet => {
            let Some((d, r)) = s.as_fcn_set() else {
                return Ok(false);
            };
            once(EMPTY_PART, v, || {
                Ok(!set_empty(core, d, depth + 1)? && set_empty(core, r, depth + 1)?)
            })
        }
        SetKind::Product | SetKind::RcdSet => once(EMPTY_PART, v, || {
            for (_, factor) in s.components() {
                if set_empty(core, &factor, depth + 1)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }),
        _ => match unbuilt_raw(s).or_else(|| s.stored_elements()) {
            Some(elems) => Ok(elems.is_empty()),
            None => Ok(s.elements(core.ctx)?.is_empty()),
        },
    }
}

/// `x \in S` for an integer set `S` and a value `x` that is not an integer:
/// `unspecified-value` when `x` may be one of the integers in `S`, FALSE
/// when foundation separates it from all of them.
fn int_member(core: &Core, x: &Value, set: &Value, s: &dive_value::Set) -> Result<bool> {
    let (lo, hi) = match s.kind() {
        SetKind::Interval => {
            let Some((lo, hi)) = s.as_interval() else {
                return Ok(tlc::member(x, set, core.ctx)?);
            };
            if lo > hi {
                return Ok(false);
            }
            (lo.to_i64(), hi.to_i64())
        }
        _ => (Some(0), None),
    };
    let Some(lo) = lo else {
        return Err(crate::eq3::undecided(&format!(
            "{} \\in {}",
            show(x, core.ctx),
            show(set, core.ctx)
        )));
    };
    let last = lo.saturating_add(63);
    let top = hi.map_or(last, |hi| hi.min(last));
    if crate::eq3::reading_active() {
        // Where it makes `x` an integer, the set is asked for that.
        let equal = crate::eq3::reading_equals(x);
        let integer = |v: &&Value| matches!(v, Value::Int(_) | Value::BigInt(_));
        if let Some(integer) = equal.iter().find(integer) {
            return member(core, integer, set);
        }
        // The reading decides whether `x` is each candidate. Past a list
        // that is not complete, a run that freely decides `x` is not a
        // candidate assumes `x` is no integer at all, which some model
        // realizes when nothing identifies `x` with another value: a
        // partial run, which can witness an unspecified value but not an
        // agreement. A candidate the reading already rules out is skipped.
        // Core decides the same.
        if hi.is_none_or(|hi| hi > last) {
            let what = || format!("{} \\in {}", show(x, core.ctx), show(set, core.ctx));
            let none = format!("{} is no integer", show(x, core.ctx));
            if crate::eq3::assumed(&none) {
                return Ok(false);
            }
            if crate::eq3::identified_inside(x) {
                return Err(crate::eq3::undecided(&what()));
            }
            for k in lo..=top {
                let candidate = Value::Int(k);
                let mut kernel = Kernel::new(core.ctx);
                let form = kernel.eq(x, &candidate)?;
                match form {
                    crate::eq3::Form::F => continue,
                    crate::eq3::Form::T => return Ok(true),
                    _ => {}
                }
                let before = crate::eq3::decision_count();
                if settle(&mut kernel, &form, &|| {
                    format!("{} = {k}", show(x, core.ctx))
                })? {
                    return Ok(true);
                }
                if crate::eq3::free_since(before) {
                    crate::eq3::assume_no_integer(x, none);
                    return Ok(false);
                }
            }
            return Err(crate::eq3::undecided(&what()));
        }
        for k in lo..=top {
            let candidate = Value::Int(k);
            let mut kernel = Kernel::new(core.ctx);
            let form = kernel.eq(x, &candidate)?;
            if form == crate::eq3::Form::F {
                continue;
            }
            if settle(&mut kernel, &form, &|| {
                format!("{} = {k}", show(x, core.ctx))
            })? {
                return Ok(true);
            }
        }
        return Ok(false);
    }
    let mut kernel = Kernel::new(core.ctx);
    for k in lo..=top {
        let candidate = Value::Int(k);
        if let crate::eq3::Form::Atom(_) = kernel.eq(x, &candidate)? {
            let shown = show(x, core.ctx);
            return Err(crate::eq3::unspecified(&format!(
                "{shown} \\in {} is TRUE if {shown} = {k} and FALSE if {shown} is no integer; TLA+ does not say which",
                show(set, core.ctx)
            )));
        }
    }
    if hi.is_some_and(|hi| hi <= last) {
        return Ok(false);
    }
    Err(crate::eq3::undecided(&format!(
        "{} \\in {}",
        show(x, core.ctx),
        show(set, core.ctx)
    )))
}

/// `x \in A \cup B`, `x \in A \cap B` or `x \in A \ B` for one of this
/// evaluator's lazy set operations, with each operand's membership through
/// the kernel and combined as a strong-Kleene OR or AND (ADR 0172): a
/// determined side decides where it can, and an open side's error stands
/// only where it matters. `None` for other sets.
fn set_op_member(core: &Core, elem: &Value, set: &dive_value::Set) -> Option<Result<bool>> {
    set_op_asked(core, elem, set, &mut Asked::new())
}

/// The answers for one value of the set operations inside the one it is asked
/// of. One may stand there more than once, as in `LET d == A \cup B IN d \ d`.
type Asked = std::collections::HashMap<usize, Result<bool>>;

/// [`set_op_member`] with the answers known so far.
fn set_op_asked(
    core: &Core,
    elem: &Value,
    set: &dive_value::Set,
    asked: &mut Asked,
) -> Option<Result<bool>> {
    use dive_value::DeferredKind as K;
    let provider: &dyn std::any::Any = set.as_deferred()?.as_ref();
    let op = provider.downcast_ref::<crate::lazy::SetOp>()?;
    if !std::ptr::eq(core, op.core.as_ref()) || !matches!(op.kind, K::Cup | K::Cap | K::Diff) {
        return None;
    }
    // A side's answer, or its open error; any other error is final.
    let mut side = |s: &Value| -> Result<Result<bool>> {
        let part = match s {
            Value::Set(part) if crate::lazy::set_op(part).is_some() => Some(part),
            _ => None,
        };
        let known = part.and_then(|part| asked.get(&part.addr()).cloned());
        let answer = match (part, known) {
            (None, _) => member(core, elem, s),
            (Some(_), Some(answer)) => answer,
            (Some(part), None) => {
                let answer = match scalar_record_union(core, elem, part) {
                    Some(held) => Ok(held),
                    None => set_op_asked(core, elem, part, asked)
                        .unwrap_or_else(|| member(core, elem, s)),
                };
                asked.insert(part.addr(), answer.clone());
                answer
            }
        };
        match answer {
            Ok(b) => Ok(Ok(b)),
            Err(error) if crate::eq3::is_open(&error) => Ok(Err(error)),
            Err(error) => Err(error),
        }
    };
    // `or`: TRUE on either side decides; otherwise FALSE on either side.
    let combine = |a: Result<bool>, b: Result<bool>, or: bool| -> Result<bool> {
        match (a, b) {
            (Ok(x), _) | (_, Ok(x)) if x == or => Ok(or),
            (Ok(_), Ok(_)) => Ok(!or),
            (Err(error), _) | (_, Err(error)) => Err(error),
        }
    };
    let answer = (|| {
        let a = side(&op.a)?;
        // A side that decides needs no other side, as in Core.
        match (op.kind, &a) {
            (K::Cup, Ok(true)) => return Ok(true),
            (K::Cap | K::Diff, Ok(false)) => return Ok(false),
            _ => {}
        }
        let b = side(&op.b)?;
        match op.kind {
            K::Cup => combine(a, b, true),
            K::Cap => combine(a, b, false),
            _ => combine(a, b.map(|n| !n), false),
        }
    })();
    Some(beside_typed(op, elem, answer))
}

/// The `answer` of `elem \in A \cup B`, `A \cap B` or `A \ B`, except where it
/// is the error of a typed model value that does not count (D-062): a union
/// holds `elem` when an operand does, as `{1} \in SUBSET {1} \cup {A_x}`, and a
/// typed model value is in no empty set. Core lists a small set first.
pub(crate) fn beside_typed(
    op: &crate::lazy::SetOp,
    elem: &Value,
    answer: Result<bool>,
) -> Result<bool> {
    use dive_value::DeferredKind as K;
    let Err(error) = &answer else {
        return answer;
    };
    let typed = matches!(elem, Value::Model(m) if m.mv_type().is_some());
    if !typed && op.kind != K::Cup {
        return answer;
    }
    if op.kind == K::Cup {
        let counts = !typed && !error.message().contains("typed model value");
        let holds = |s: &Value| matches!(member(&op.core, elem, s), Ok(true));
        return if !counts && (holds(&op.a) || holds(&op.b)) {
            Ok(true)
        } else {
            answer
        };
    }
    // No element of the small set `from` is left when each is in `other`, or not.
    let none_left = |from: &Value, other: &Value, held: bool| {
        let Value::Set(set) = from else { return false };
        set.enumeration_bound(op.core.ctx)
            .is_some_and(|n| n <= 1 << 12)
            && op.core.explore_unsized(set).is_ok_and(|elems| {
                let mut elems = elems.iter();
                elems.all(|x| matches!(member(&op.core, x, other), Ok(is) if is == held))
            })
    };
    let empty = match op.kind {
        K::Cap => none_left(&op.a, &op.b, false) || none_left(&op.b, &op.a, false),
        _ => none_left(&op.a, &op.b, true),
    };
    if empty {
        return Ok(false);
    }
    answer
}

/// Inside a concrete record, values of different scalar kinds are unequal.
/// An owned union of two such record domains can be checked field by field
/// without TLC's direct comparison of unrelated scalar payloads.
fn scalar_record_union(core: &Core, elem: &Value, set: &dive_value::Set) -> Option<bool> {
    let provider: &dyn std::any::Any = set.as_deferred()?.as_ref();
    let op = provider.downcast_ref::<crate::lazy::SetOp>()?;
    if op.kind != dive_value::DeferredKind::Cup || !std::ptr::eq(core, op.core.as_ref()) {
        return None;
    }
    let Value::Fcn(record) = elem else {
        return None;
    };
    let fields = record.as_record()?;
    let scalar = |v: &Value| {
        matches!(
            v,
            Value::Bool(_) | Value::Int(_) | Value::BigInt(_) | Value::Str(_)
        )
    };
    if !fields.iter().all(|(_, v)| scalar(v)) {
        return None;
    }
    let arm = |value: &Value| -> Option<bool> {
        let Value::Set(domain) = value else {
            return None;
        };
        let shape = domain.as_rcd_set()?;
        let mut fits = shape.len() == fields.len();
        for (name, ty) in shape {
            let Value::Set(ty) = ty else { return None };
            let field = fields.iter().find(|(n, _)| n == name).map(|(_, v)| v);
            // A field of another kind than the field's set leaves the
            // membership to the kernel.
            if let Some((lo, hi)) = ty.as_interval() {
                if field.is_some_and(|v| v.as_int().is_none()) {
                    return None;
                }
                fits &= field
                    .and_then(Value::as_int)
                    .is_some_and(|n| lo <= &n && &n <= hi);
            } else {
                let allowed = ty.stored_elements()?;
                if !allowed.iter().all(scalar) {
                    return None;
                }
                if let Some(v) = field
                    && allowed
                        .iter()
                        .any(|a| std::mem::discriminant(a) != std::mem::discriminant(v))
                {
                    return None;
                }
                fits &= field.is_some_and(|v| allowed.contains(v));
            }
        }
        Some(fits)
    };
    let (a, b) = (arm(&op.a)?, arm(&op.b)?);
    Some(a || b)
}

/// Membership of a function in `[S -> T]`, `[a : S, ...]`, `S1 \X ... \X Sn`
/// or `Seq(S)`: the domain must be the set's, and each value a member.
/// Whether every `x` is in its `set`, as a Kleene AND: a FALSE point
/// decides FALSE even when another point is `unspecified-value`, whose
/// error stands only when no point is FALSE (ADR 0172).
fn all_members<'v>(
    core: &Core,
    points: impl IntoIterator<Item = (&'v Value, &'v Value)>,
) -> Result<bool> {
    let mut open = None;
    for (x, set) in points {
        match core.member(x, set) {
            Ok(true) => {}
            Ok(false) => return Ok(false),
            Err(error) if open.is_none() && crate::eq3::is_open(&error) => open = Some(error),
            Err(error) if crate::eq3::is_open(&error) => {}
            Err(error) => return Err(error),
        }
    }
    open.map_or(Ok(true), Err)
}

fn structural_member(core: &Core, elem: &Value, set: &Value) -> Result<bool> {
    let (Value::Fcn(f), Value::Set(s)) = (elem, set) else {
        return Ok(false);
    };
    match s.kind() {
        SetKind::RcdSet => {
            let Some(comps) = s.as_rcd_set() else {
                return Ok(false);
            };
            let Some(fields) = f.as_record() else {
                let names: Vec<Value> = comps.iter().map(|(n, _)| Value::Str(n.clone())).collect();
                return open_member(core, f, &names, &|i| comps[i].1.clone(), "a set of records");
            };
            if fields.len() != comps.len() {
                return Ok(false);
            }
            let mut pairs = Vec::with_capacity(comps.len());
            for (name, sub) in comps {
                let Some((_, v)) = fields.iter().find(|(a, _)| a == name) else {
                    return Ok(false);
                };
                pairs.push((v, sub));
            }
            all_members(core, pairs)
        }
        SetKind::Product => {
            let Some(comps) = s.as_product() else {
                return Ok(false);
            };
            let Some(t) = f.as_tuple() else {
                return open_member(
                    core,
                    f,
                    &ints(comps.len()),
                    &|i| comps[i].clone(),
                    "a set of tuples",
                );
            };
            if t.len() != comps.len() {
                return Ok(false);
            }
            all_members(core, t.iter().zip(comps))
        }
        SetKind::Seq => {
            let comps = s.components();
            let Some((_, range)) = comps.first() else {
                return Ok(false);
            };
            let Some(t) = f.as_tuple() else {
                return open_member(core, f, &ints(f.len()), &|_| range.clone(), "Seq");
            };
            all_members(core, t.iter().map(|x| (x, range)))
        }
        SetKind::FcnSet => {
            let Some((dom, range)) = s.as_fcn_set() else {
                return Ok(false);
            };
            // `DOMAIN f = dom` without building the domain set where the
            // answer is certain; otherwise as TLA+ defines it, through the set.
            let certain = dom.as_set().and_then(|d| f.domain_equals(d));
            let same = if certain == Some(true) {
                true
            } else if let Value::Set(d) = dom
                && (matches!(d.kind(), SetKind::Enum | SetKind::Raw)
                    || certain == Some(false) && may_be_domain(core, f, d))
            {
                // The domains may be one set only under an identification
                // TLA+ leaves open (`<<1>> \in [{"a"} -> {1}]`).
                let names = d.elements(core.ctx)?.to_vec();
                return open_member(core, f, &names, &|_| range.clone(), "a set of functions");
            } else if let Some(same) = certain {
                same
            } else if let Some(same) = difference_domain(core, f, dom)? {
                same
            } else {
                let fdom = Value::set_canonical(f.iter().map(|(d, _)| d).collect(), core.ctx)?;
                equals(core, &fdom, dom)?
            };
            if !same {
                return Ok(false);
            }
            for v in f.values() {
                if !core.member(v, range)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// Whether the interval or product `dom`, which TLC tells apart from the
/// domain of `f`, may still be that domain: both have one size, and an
/// argument of `f` is of another kind than the elements of `dom`
/// (`[a |-> 3] \in [1..1 -> {3}]` holds iff `"a" = 1`).
fn may_be_domain(core: &Core, f: &dive_value::Fcn, dom: &dive_value::Set) -> bool {
    let size = u64::try_from(f.len()).ok();
    match dom.kind() {
        SetKind::Interval => {
            size.is_some_and(|n| dom.size(core.ctx).is_ok_and(|m| m == n))
                && f.iter()
                    .any(|(key, _)| !matches!(key, Value::Int(_) | Value::BigInt(_)))
        }
        SetKind::Product => size.is_some_and(|n| dom.size(core.ctx).is_ok_and(|m| m == n)),
        _ => false,
    }
}

/// Whether the domain of the function `f`, which has finitely many
/// arguments, is `dom`, for a set built on a difference `A \ B` whose `A`
/// cannot be enumerated; `None` for any other set. The size of `dom` decides,
/// or an argument outside it.
///
/// # Errors
/// A named refusal when neither decides.
fn difference_domain(core: &Core, f: &dive_value::Fcn, dom: &Value) -> Result<Option<bool>> {
    if !holds_difference(dom) {
        return Ok(None);
    }
    if let Some(empty) = difference_is_empty(core, dom) {
        return Ok(Some(empty && f.is_empty()));
    }
    for (argument, _) in f.iter() {
        if !member(core, &argument, dom)? {
            return Ok(Some(false));
        }
    }
    Err(crate::EvalError::unsupported(
        "comparing the domain of a function with a difference of infinite sets",
    ))
}

/// Whether `set` is a difference `A \ B` whose `A` cannot be enumerated, or a
/// lazy set operation on one.
fn holds_difference(set: &Value) -> bool {
    let Value::Set(s) = set else {
        return false;
    };
    crate::lazy::set_op(s).is_some_and(|(kind, a, b)| {
        kind == dive_value::DeferredKind::Diff && !crate::core::is_enumerable(a)
            || holds_difference(a)
            || kind != dive_value::DeferredKind::Diff && holds_difference(b)
    })
}

/// For `Nat` or `Int` without some sets: TRUE when it is surely empty, FALSE
/// when it is surely infinite, and `None` for anything else.
fn difference_is_empty(core: &Core, set: &Value) -> Option<bool> {
    let is = |v: &Value, kind: SetKind| matches!(v, Value::Set(s) if s.kind() == kind);
    let mut base = set;
    let mut removed = Vec::new();
    while let Value::Set(s) = base
        && let Some((dive_value::DeferredKind::Diff, a, b)) = crate::lazy::set_op(s)
    {
        removed.push(b);
        base = a;
    }
    let naturals = is(base, SetKind::Nat);
    if !naturals && !is(base, SetKind::Int) {
        return None;
    }
    if removed
        .iter()
        .any(|b| is(b, SetKind::Int) || naturals && is(b, SetKind::Nat))
    {
        return Some(true);
    }
    // `Int` without `Nat` still has every negative integer.
    removed
        .iter()
        .all(|b| is(b, SetKind::Nat) || core.is_finite_set(b).unwrap_or(false))
        .then_some(false)
}

/// `1..n` as values.
fn ints(n: usize) -> Vec<Value> {
    (1..=n)
        .filter_map(|i| i64::try_from(i).ok().map(Value::Int))
        .collect()
}

/// `f \in S` for a set `S` of functions on the domain `names` whose value
/// at `names[i]` lies in `set_at(i)`: the domains are equal, and wherever a
/// key of `f` is one of the names its value lies in that name's set. The
/// domains may be equal only under an identification TLA+ leaves open
/// (`<<1>> \in [a : {1}]` holds iff `1 = "a"`), which the kernel settles.
fn open_member(
    core: &Core,
    f: &dive_value::Fcn,
    names: &[Value],
    set_at: &dyn Fn(usize) -> Value,
    what: &str,
) -> Result<bool> {
    use crate::eq3::Form;
    let entries: Vec<(Value, Value)> = f.iter().map(|(k, v)| (k, v.clone())).collect();
    if entries.len() != names.len() {
        return Ok(false);
    }
    let poll = || core.host.check_control();
    let mut kernel = Kernel::with_poll(core.ctx, &poll);
    let mut matrix = vec![vec![Form::F; names.len()]; entries.len()];
    for (j, (k, _)) in entries.iter().enumerate() {
        for (i, n) in names.iter().enumerate() {
            if !Kernel::quick_unequal(k, n) {
                matrix[j][i] = kernel.eq(k, n)?;
            }
        }
    }
    let mut parts = Vec::new();
    for row in &matrix {
        parts.push(Form::or(row.clone()));
    }
    for i in 0..names.len() {
        parts.push(Form::or(matrix.iter().map(|row| row[i].clone()).collect()));
    }
    let domain = Form::and(parts);
    if domain == Form::F {
        return Ok(false);
    }
    let mut parts = vec![domain];
    for (j, row) in matrix.into_iter().enumerate() {
        for (i, k) in row.into_iter().enumerate() {
            if k == Form::F {
                continue;
            }
            let inside = core.member(&entries[j].1, &set_at(i))?;
            parts.push(Form::or(vec![k.negate(), Form::of(inside)]));
        }
    }
    let form = Form::and(parts);
    let shown = Value::Fcn(f.clone());
    settle(&mut kernel, &form, &|| {
        format!("{} \\in {what}", show(&shown, core.ctx))
    })
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "finite assertions")]
pub(crate) mod tests {
    use std::cell::Cell;
    use std::sync::Arc;

    use dive_value::Value;

    thread_local! {
        /// The elements of the sets that a membership test read in full.
        pub(crate) static READ: Cell<usize> = const { Cell::new(0) };
    }

    /// Values of every kind, with strings beside functions, typed model
    /// values, and equal values written in two ways.
    fn values(ctx: dive_value::Ctx) -> dive_value::Result<Vec<Value>> {
        let names = dive_value::Interner::default();
        let (one, two) = (Value::Int(1), Value::Int(2));
        let text = |s: &str| Value::string(&names, s);
        let (d, typed) = (Value::model(&names, "d"), Value::model(&names, "A_x"));
        let record = |fields: &[(&str, &Value)]| {
            let fields = fields.iter().map(|&(k, v)| (names.intern(k), v.clone()));
            Value::record(fields.collect(), ctx)
        };
        let set =
            |elems: &[&Value]| Value::set_canonical(elems.iter().copied().cloned().collect(), ctx);
        let tuple = |elems: &[&Value]| Value::tuple(elems.iter().copied().cloned().collect());
        Ok(vec![
            Value::TRUE,
            one.clone(),
            two.clone(),
            text(""),
            text("a"),
            d.clone(),
            typed.clone(),
            tuple(&[]),
            tuple(&[&one]),
            tuple(&[&text("a")]),
            tuple(&[&d]),
            tuple(&[&one, &two]),
            tuple(&[&one, &d]),
            tuple(&[&typed, &two]),
            record(&[("a", &one)])?,
            record(&[("a", &text("a"))])?,
            record(&[("b", &one)])?,
            record(&[("a", &one), ("b", &d)])?,
            Value::fcn(vec![(two.clone(), one.clone())], ctx)?,
            set(&[])?,
            set(&[&one])?,
            set(&[&one, &two])?,
            Value::interval(1.into(), 2.into(), ctx),
            set(&[&text("a")])?,
            set(&[&d])?,
            set(&[&set(&[])?])?,
            set(&[&tuple(&[&one])])?,
        ])
    }

    /// What a shape settles, the comparison kernel settles alike.
    #[test]
    fn a_shape_settles_membership_as_the_kernel_does() {
        let ctx = dive_value::Ctx::dive();
        let values = values(ctx).expect("values");
        let (mut held, mut absent) = (0, 0);
        for a in &values {
            for b in &values {
                for c in &values {
                    let set = Value::set_canonical(vec![a.clone(), b.clone(), c.clone()], ctx);
                    let Value::Set(set) = set.expect("set") else {
                        continue;
                    };
                    let elems = set.stored_elements().expect("stored");
                    let shape = crate::eq3::common_shape(elems, &crate::eq3::unpolled);
                    let Some(shape) = shape.expect("no stop") else {
                        continue;
                    };
                    let fits = |x: &&Value| shape.fits(x, &crate::eq3::unpolled).expect("no stop");
                    for x in values.iter().filter(fits) {
                        if elems.contains(x) {
                            assert!(set.stores(x), "{x:?} in {elems:?}");
                            held += 1;
                        } else {
                            assert!(!set.stores(x), "{x:?} in {elems:?}");
                            let form = crate::eq3::Kernel::new(ctx).member(x, elems);
                            let form = form.expect("decided");
                            assert!(form == crate::eq3::Form::F, "{x:?} in {elems:?}");
                            absent += 1;
                        }
                    }
                }
            }
        }
        assert!(held > 1000 && absent > 1000, "{held} held, {absent} absent");
    }

    /// A sorted set answers as one that is read element by element, with the
    /// same open equalities in the same order.
    #[test]
    fn a_sorted_set_answers_as_a_list_does() {
        use crate::eq3::{Kernel, settle};
        let ctx = dive_value::Ctx::dive();
        let values = values(ctx).expect("values");
        let agree = |x: &Value, elems: &[Value]| {
            let found = elems.binary_search_by(|e| e.cmp_with(x, ctx.order)).is_ok();
            assert_eq!(found, elems.contains(x), "{x:?} in {elems:?}");
            if found {
                return;
            }
            let (mut sorted, mut list) = (Kernel::new(ctx), Kernel::new(ctx));
            let answers = [
                sorted
                    .member_sorted(x, elems)
                    .and_then(|form| settle(&mut sorted, &form, &|| "x".to_owned())),
                list.member(x, elems)
                    .and_then(|form| settle(&mut list, &form, &|| "x".to_owned())),
            ]
            .map(|answer| answer.map_err(|error| error.message().to_owned()));
            assert_eq!(answers[0], answers[1], "{x:?} in {elems:?}");
        };
        let sorted = |mut elems: Vec<Value>| {
            elems.sort_by(|a, b| a.cmp_with(b, ctx.order));
            elems.dedup();
            elems
        };
        for a in &values {
            for b in &values {
                for c in &values {
                    let elems = sorted(vec![a.clone(), b.clone(), c.clone()]);
                    for x in &values {
                        agree(x, &elems);
                    }
                }
            }
        }
        let names = dive_value::Interner::default();
        for (ints, texts) in [(100, 1), (1, 100), (7, 7), (63, 64), (70, 70)] {
            let ints = (0..ints).map(|i| Value::Int(2 * i));
            let texts = (0..texts).map(|i| Value::string(&names, &format!("s{i}")));
            let numbers: Vec<Value> = ints.chain(texts).collect();
            for more in &values {
                let elems = sorted(numbers.iter().chain([more]).cloned().collect());
                for x in values.iter().chain([&Value::Int(4)]) {
                    agree(x, &elems);
                }
            }
        }
    }

    /// Reading the set for each of its elements would be quadratic.
    #[test]
    fn a_set_used_twice_is_not_read_for_each_element() {
        let source = "---- MODULE Twice ----\nEXTENDS Naturals, FiniteSets\n\
             D == {} \\cup {y \\in 0..1000 : y > 0}\n\
             P == {<<y, \"a\">> : y \\in D}\n\
             I == Cardinality(D \\cap D) + Cardinality(D \\ D)\n\
             J == Cardinality({z \\in 0..1000 : z \\in D})\n\
             K == Cardinality(P \\cap P) + Cardinality(P \\ P)\n\
             R == {[a |-> y, b |-> {y}] : y \\in D}\n\
             L == Cardinality({z \\in R : z \\in R}) + Cardinality(R \\ R)\n====\n";
        let analysis =
            dive_sema::analyze_source("Twice.tla", source, &dive_sema::Options::default());
        let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
        let ev = crate::Evaluator::new(crate::Model::new(ir), crate::Options::dive())
            .expect("evaluator");
        READ.with(|read| read.set(0));
        for name in ["I", "J", "K", "L"] {
            let def = ev.ir().root_def(name).expect("definition");
            let value = ev.eval_in(def, ev.ir().def(def).body, &crate::St::constant());
            assert_eq!(value.expect(name), Value::Int(1000), "{name}");
        }
        let read = READ.with(Cell::get);
        assert!(read < 10_000, "{read} elements read");
    }
}
