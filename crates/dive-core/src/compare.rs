//! Equality, membership and set-construction rules of the default profile
//! (TLA+ comparisons, `--comparisons=tla`), as `dive-eval`'s `tla_cmp`
//! module applies them.
//!
//! - Two values of the same class (boolean, integer, string, set, function)
//!   compare extensionally; inside sets and functions, values of different
//!   classes are unequal.
//! - A direct comparison of values of different classes (`1 = "a"`,
//!   `{1} = 1`, `<<1>> = {1}`) is TLC's error.
//! - Membership that fails to find the element raises TLC's error when the
//!   set holds a scalar of another class than the element: TLC compares them
//!   on its way and fails.
//! - Core finite-set construction is canonical. Nominal
//!   compat retains existing checked-comparison refusals instead of reproducing
//!   TLC's mutable construction history.
//!
//! Model values follow TLC's `ModelValue` (as `dive-value`'s `tlc` module does):
//! - an untyped model value is unequal to every other value, without error,
//!   and is never a member of a set of another kind;
//! - a typed model value (`A_x`: more than two characters, the second `_`)
//!   compares only with model values of its own type or untyped ones; any
//!   other comparison is TLC's error.

use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use crate::Error;
use crate::handle::{Handle, Tag};
use crate::heap::Heap;
use crate::node::Kind;
use crate::walk::Question;

/// The materialized-tree invariant required by mathematical identity consumers.
pub(crate) fn materialized(heap: &Heap, value: Handle, depth: u8) -> Result<bool, Error> {
    materialized_in(heap, value, depth, false)
}

/// [`materialized`], also accepting (`unbuilt`) a set literal TLA+ leaves
/// unbuilt ([`Kind::SetEnum`], ADR 0172 rule 1) whose written elements are
/// materialized: the default profile's kernel compares it as written.
fn materialized_in(heap: &Heap, value: Handle, depth: u8, unbuilt: bool) -> Result<bool, Error> {
    heap.work_poll()?;
    if depth == 64 || value.is_empty() {
        return Ok(false);
    }
    if !value.is_compound() {
        return Ok(value
            .as_str_id()
            .or_else(|| value.as_model_id())
            .is_none_or(|id| heap.known_name(id)));
    }
    let view = heap.view(value);
    if view.flags & crate::node::flags::CONCRETE != 0 {
        return Ok(true);
    }
    if view.is_lazy()
        || !(matches!(
            view.kind,
            Kind::Set | Kind::IntFcn | Kind::Fcn | Kind::BigInt
        ) || (unbuilt && view.kind == Kind::SetEnum))
    {
        return Ok(false);
    }
    if view.kind == Kind::BigInt {
        return Ok(true);
    }
    let deep = view.data.iter().any(|child| child.is_compound());
    let question = Question::Materialized(unbuilt);
    if deep && let Some(known) = heap.walks.enter(question, value) {
        return Ok(known);
    }
    let mut all = Ok(true);
    for &child in view.data {
        all = materialized_in(heap, child, depth + 1, unbuilt);
        if !matches!(all, Ok(true)) {
            break;
        }
    }
    if deep {
        // A value too deep at one place need not be at another.
        let known = all.as_ref().ok().filter(|&&all| all);
        heap.walks.leave(question, value, known);
    }
    all
}

/// [`require_materialized`], except that the default profile also accepts
/// an unbuilt literal ([`Kind::SetEnum`], ADR 0172 rule 1), which its
/// kernel compares as written.
pub(crate) fn require_comparable(heap: &Heap, values: &[Handle]) -> Result<(), Error> {
    let unbuilt = !heap.store().semantics().tlc_comparisons;
    for &value in values {
        if !materialized_in(heap, value, 0, unbuilt)? {
            return Err(Error::unsupported(
                "mathematical identity of a symbolic or unclosed value (including nested set/function children)",
            ));
        }
    }
    Ok(())
}

/// Requires mathematical identities rather than structural symbolic fallback.
pub(crate) fn require_materialized(heap: &Heap, values: &[Handle]) -> Result<(), Error> {
    for &value in values {
        if !materialized(heap, value, 0)? {
            return Err(Error::unsupported(
                "mathematical identity of a symbolic or unclosed value (including nested set/function children)",
            ));
        }
    }
    Ok(())
}

/// The comparison class of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Class {
    Model,
    Bool,
    Int,
    Str,
    Set,
    Fcn,
}

impl Class {
    pub(crate) const fn is_scalar(self) -> bool {
        matches!(self, Self::Bool | Self::Int | Self::Str)
    }

    const fn noun(self) -> &'static str {
        match self {
            Self::Model => "model value",
            Self::Bool => "boolean",
            Self::Int => "integer",
            Self::Str => "string",
            Self::Set => "set",
            Self::Fcn => "function",
        }
    }

    /// The noun with its indefinite article.
    const fn a(self) -> &'static str {
        match self {
            Self::Model => "a model value",
            Self::Bool => "a boolean",
            Self::Int => "an integer",
            Self::Str => "a string",
            Self::Set => "a set",
            Self::Fcn => "a function",
        }
    }
}

/// The class of a handle.
pub(crate) fn class(heap: &Heap, h: Handle) -> Class {
    match h.tag() {
        Tag::Bool => Class::Bool,
        Tag::Int => Class::Int,
        Tag::Str => Class::Str,
        Tag::Model => Class::Model,
        Tag::Persistent | Tag::Transient | Tag::Empty => {
            if !h.is_compound() {
                return Class::Set;
            }
            match heap.view(h).kind {
                Kind::BigInt => Class::Int,
                k if k.is_fcn() => Class::Fcn,
                _ => Class::Set,
            }
        }
    }
}

/// The lowest and the highest class among the sorted `elems`, which hold no
/// model value; `None` when there are none. The order keeps each class
/// together, except that `<<>>` stands where `""` does ([`Heap::cmp`]): it is
/// the first element, or directly after `""`.
fn end_classes(heap: &Heap, elems: &[Handle]) -> Option<(Class, Class)> {
    let (&first, &last) = (elems.first()?, elems.last()?);
    let second = elems.get(1).map(|&e| class(heap, e));
    Some(match (class(heap, first), second) {
        (Class::Fcn, Some(next)) => (next, Class::Fcn),
        (Class::Str, Some(Class::Fcn)) => (Class::Str, Class::Fcn),
        (lowest, _) => (lowest, class(heap, last)),
    })
}

fn mismatch(a: Class, b: Class) -> Error {
    // `Assert.fail(EC.GENERAL)` in the values' `equals`/`compareTo`.
    Error::eval_class(
        crate::TlcClass::GENERAL,
        format!(
            "Attempted to check equality of {} with a non-{} value: {}",
            a.a(),
            a.noun(),
            b.a()
        ),
    )
}

/// TLC's type of a model value: the first character of a name of more than
/// two UTF-16 units whose second unit is `_` (`ModelValue`'s constructor).
/// `None` for an untyped model value or a value that is not one.
pub(crate) fn mv_type(heap: &Heap, h: Handle) -> Option<u16> {
    heap.model_type(h.as_model_id()?)
}

/// Whether TLC can compare `a` and `b` when either is a model value
/// (`ModelValue.compareTo`/`equals`): `None` when neither is one.
pub(crate) fn mv_comparable(heap: &Heap, a: Handle, b: Handle) -> Option<bool> {
    let (ma, mb) = (a.as_model_id().is_some(), b.as_model_id().is_some());
    if !ma && !mb {
        return None;
    }
    let (ta, tb) = (mv_type(heap, a), mv_type(heap, b));
    Some(match (ma, mb) {
        (true, true) => ta.is_none() || tb.is_none() || ta == tb,
        (true, false) => ta.is_none(),
        _ => tb.is_none(),
    })
}

pub(crate) fn mv_error(heap: &Heap, a: Handle, b: Handle) -> Error {
    let both = a.as_model_id().is_some() && b.as_model_id().is_some();
    let name = |h: Handle| {
        h.as_model_id()
            .and_then(|id| heap.store().strings().text(id))
            .map_or_else(String::new, |t| t.to_string())
    };
    let text = if both {
        format!(
            "Attempted to check equality of the differently-typed model values {} and {}",
            name(a),
            name(b)
        )
    } else {
        let m = if a.as_model_id().is_some() { a } else { b };
        format!(
            "Attempted to check equality of typed model value {} and non-model value",
            name(m)
        )
    };
    Error::eval_class(crate::TlcClass::GENERAL, text)
}

/// `a = b` on normalized handles.
///
/// # Errors
/// TLC's error for values of different classes.
pub(crate) fn equals(heap: &Heap, a: Handle, b: Handle) -> Result<bool, Error> {
    if !heap.store().semantics().tlc_comparisons {
        // The kernel compares an unbuilt literal as written: identity,
        // domains, sizes and both inclusions decide what they can.
        require_comparable(heap, &[a, b])?;
        if a == b {
            return Ok(true);
        }
        if differ_early(heap, a, b) {
            return Ok(false);
        }
        return heap.stoppable(&[a, b], || equals3(heap, a, b));
    }
    require_materialized(heap, &[a, b])?;
    if a == b {
        return Ok(true);
    }
    match mv_comparable(heap, a, b) {
        Some(true) => return Ok(false),
        Some(false) => return Err(mv_error(heap, a, b)),
        None => {}
    }
    let (ca, cb) = (class(heap, a), class(heap, b));
    if ca != cb {
        return Err(mismatch(ca, cb));
    }
    let eq = heap.eq(a, b);
    if !eq && !ca.is_scalar() {
        guard_equals(heap, a, b)?;
    }
    Ok(eq)
}

/// After a miss of `x` in the enumerated set with sorted elements `elems`:
/// TLC's error if it would have compared `x` with a scalar of another class.
///
/// Elements are sorted by class (booleans, integers, strings, then
/// compounds), so the lowest and highest class decide ([`end_classes`]).
pub(crate) fn miss(heap: &Heap, x: Handle, elems: &[Handle]) -> Result<(), Error> {
    if !heap.store().semantics().tlc_comparisons {
        if member3(heap, x, elems)? {
            return Err(identified(heap, x));
        }
        return Ok(());
    }
    guard_member(heap, x, elems)?;
    miss_scalars(heap, x, elems)
}

/// Under an assumed reading ([`crate::eq3::reading_active`]), the position
/// of the key among `keys` that the reading makes equal to `x`, which a
/// lookup by representation missed; `None` outside a reading or when no key
/// is equal.
///
/// # Errors
/// As [`member3`].
pub(crate) fn reading_key(heap: &Heap, x: Handle, keys: &[Handle]) -> Result<Option<usize>, Error> {
    heap.stoppable(&[x], || reading_key_values(heap, x, keys))
}

fn reading_key_values(heap: &Heap, x: Handle, keys: &[Handle]) -> Result<Option<usize>, Error> {
    if !crate::eq3::reading_active() {
        return Ok(None);
    }
    let probe = crate::eq3::Kernel::new(heap);
    for (i, &k) in keys.iter().enumerate() {
        if probe.quick_unequal(x, k) {
            continue;
        }
        let mut kernel = crate::eq3::Kernel::within(heap);
        let form = kernel.eq(x, k)?;
        let what = || {
            format!(
                "{} = {}",
                crate::eq3::show(heap, x),
                crate::eq3::show(heap, k)
            )
        };
        if settle(&mut kernel, &form, &what, crate::TlcClass::GENERAL)? {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

/// The refusal for a value TLA+ proves equal to a stored value of another
/// representation (`""` and `<<>>`, until they share one).
fn identified(heap: &Heap, x: Handle) -> Error {
    Error::unsupported(format!(
        "a lookup of {} where TLA+ identifies it with a differently represented value",
        crate::eq3::show(heap, x)
    ))
}

/// Settles a kernel formula about `what` into a Boolean, or the
/// `unspecified-value` error in TLC's class `tlc`.
pub(crate) fn settle(
    kernel: &mut crate::eq3::Kernel<'_>,
    form: &crate::eq3::Form,
    what: &dyn Fn() -> String,
    tlc: crate::TlcClass,
) -> Result<bool, Error> {
    use crate::eq3::Resolved;
    if let Some(b) = form.constant() {
        return Ok(b);
    }
    let text = what();
    match kernel.resolve(form, &text)? {
        Resolved::Bool(b) => Ok(b),
        Resolved::Unspecified { yes, no } => Err(crate::eq3::unspecified(
            tlc,
            &kernel.explain(&text, yes, no, "TRUE", "FALSE"),
        )),
    }
}

/// Whether two functions with one domain of integers or strings hold
/// different integers at the first point where their values are not one
/// handle. [`equals3`] then finds them different, whatever follows.
fn differ_early(heap: &Heap, a: Handle, b: Handle) -> bool {
    if !a.is_compound() || !b.is_compound() {
        return false;
    }
    let (a, b) = (heap.view(a), heap.view(b));
    let one_domain = match (a.kind, b.kind) {
        (Kind::IntFcn, Kind::IntFcn) => a.lo == b.lo && a.data.len() == b.data.len(),
        (Kind::Fcn, Kind::Fcn) => {
            a.keys() == b.keys() && a.keys().iter().all(|k| k.as_str_id().is_some())
        }
        _ => false,
    };
    one_domain
        && a.values()
            .iter()
            .zip(b.values())
            .find(|(x, y)| x != y)
            .is_some_and(|(x, y)| x.as_int().is_some() && y.as_int().is_some())
}

/// `a = b` in the default profile, through the three-valued kernel
/// (ADR 0172): TRUE or FALSE where TLA+ decides it, otherwise the
/// `unspecified-value` error or a named refusal.
fn equals3(heap: &Heap, a: Handle, b: Handle) -> Result<bool, Error> {
    if heap.eq(a, b) {
        return Ok(true);
    }
    if a.as_model_id().is_none() && b.as_model_id().is_none() {
        let (ca, cb) = (class(heap, a), class(heap, b));
        if ca == cb && ca.is_scalar() {
            return Ok(false);
        }
    }
    let mut kernel = crate::eq3::Kernel::new(heap);
    let form = kernel.eq(a, b)?;
    settle(
        &mut kernel,
        &form,
        &|| {
            format!(
                "{} = {}",
                crate::eq3::show(heap, a),
                crate::eq3::show(heap, b)
            )
        },
        crate::TlcClass::GENERAL,
    )
}

/// Whether `x` is equal to one of `elems` (a canonical set's sorted
/// elements or a function's sorted keys) that is not its identical value,
/// in the default profile: FALSE when TLA+ proves it different from all of
/// them, otherwise through the kernel. The caller has already looked `x` up
/// by identity.
///
/// # Errors
/// `unspecified-value` when membership depends on an equality TLA+ leaves
/// open, a named refusal when the kernel cannot decide, or TLC's error for
/// a typed model value outside its type.
pub(crate) fn member3(heap: &Heap, x: Handle, elems: &[Handle]) -> Result<bool, Error> {
    heap.stoppable(&[x], || member3_values(heap, x, elems))
}

fn member3_values(heap: &Heap, x: Handle, elems: &[Handle]) -> Result<bool, Error> {
    if let Some(answer) = scalar_miss(heap, x, elems) {
        return Ok(answer);
    }
    let mut kernel = crate::eq3::Kernel::new(heap);
    let form = kernel.member(x, elems)?;
    settle(
        &mut kernel,
        &form,
        &|| {
            format!(
                "{} \\in {}",
                crate::eq3::show(heap, x),
                show_set(heap, elems)
            )
        },
        crate::TlcClass::GENERAL,
    )
}

/// Reuses a successful membership miss's tuple comparison proof for a
/// materialized, persistent set of tuples and scalars. With a proved shape,
/// all comparisons agree with identity and the previous lookup settles
/// membership.
///
/// # Errors
/// The errors and refusals of [`member3`].
pub(crate) fn member3_cached(
    heap: &Heap,
    memo: &mut crate::memo::Memo,
    x: Handle,
    set: Handle,
    elems: &[Handle],
) -> Result<bool, Error> {
    if !memo.members_active()
        || !set.is_persistent()
        || !(4..=64).contains(&elems.len())
        || !x.is_compound()
        || crate::eq3::reading_active()
    {
        return member3(heap, x, elems);
    }
    let query = heap.view(x);
    if query.kind != Kind::IntFcn || query.lo != 1 || !bounded_tuple_tree(heap, x, &mut 64) {
        return member3(heap, x, elems);
    }
    if let Some(witness) = memo.member_witness(heap.store(), set) {
        return if tuple_proof(heap, x, witness) {
            heap.work_poll()?;
            Ok(false)
        } else {
            member3(heap, x, elems)
        };
    }
    let answer = member3(heap, x, elems)?;
    if !answer
        && elems
            .iter()
            .all(|&member| bounded_tuple_tree(heap, member, &mut 64))
        && let Some(witness) = member_witness(heap, elems)
        && tuple_proof(heap, x, witness)
    {
        memo.remember_member(heap.store(), set, witness);
    }
    Ok(answer)
}

/// `x \in S` for an integer set `S` and a value `x` that is not an
/// integer, in the default profile. `x` may be any of the integers in
/// `candidates` (a prefix of `S`, all of it when `complete`) unless
/// foundation separates them, so the answer is `unspecified-value` as soon
/// as one candidate is open, and FALSE when every one of a complete list is
/// separated.
///
/// # Errors
/// `unspecified-value` in TLC's class `tlc`, or a named refusal.
pub(crate) fn int_member3(
    heap: &Heap,
    x: Handle,
    candidates: impl Iterator<Item = Handle>,
    set: &str,
    complete: bool,
    tlc: crate::TlcClass,
) -> Result<bool, Error> {
    require_materialized(heap, &[x])?;
    if crate::eq3::reading_active() {
        // The reading decides whether `x` is each candidate. Past a list
        // that is not complete, a run that freely decides `x` is not a
        // candidate assumes `x` is no integer at all, which some model
        // realizes when nothing identifies `x` with another value: a
        // partial run, which can witness an unspecified value but not an
        // agreement. A candidate the reading already rules out is skipped.
        if !complete {
            let what = || format!("{} \\in {set}", crate::eq3::show(heap, x));
            let none = format!("{} is no integer", crate::eq3::show(heap, x));
            if crate::eq3::assumed(&none) {
                return Ok(false);
            }
            if crate::eq3::identified_inside(heap, x) {
                return Err(crate::eq3::undecided(&what()));
            }
            for k in candidates {
                let mut kernel = crate::eq3::Kernel::new(heap);
                let form = kernel.eq(x, k)?;
                match form.constant() {
                    Some(false) => continue,
                    Some(true) => return Ok(true),
                    None => {}
                }
                let atom = || {
                    format!(
                        "{} = {}",
                        crate::eq3::show(heap, x),
                        crate::eq3::show(heap, k)
                    )
                };
                let before = crate::eq3::decision_count();
                if settle(&mut kernel, &form, &atom, tlc)? {
                    return Ok(true);
                }
                if crate::eq3::free_since(before) {
                    crate::eq3::assume_no_integer(x, none);
                    return Ok(false);
                }
            }
            return Err(crate::eq3::undecided(&what()));
        }
        for k in candidates {
            let mut kernel = crate::eq3::Kernel::new(heap);
            let form = kernel.eq(x, k)?;
            if form.constant() == Some(false) {
                continue;
            }
            let what = || {
                format!(
                    "{} = {}",
                    crate::eq3::show(heap, x),
                    crate::eq3::show(heap, k)
                )
            };
            if settle(&mut kernel, &form, &what, tlc)? {
                return Ok(true);
            }
        }
        return Ok(false);
    }
    let mut kernel = crate::eq3::Kernel::new(heap);
    for k in candidates {
        if let crate::eq3::Form::Atom(_) = kernel.eq(x, k)? {
            let shown = crate::eq3::show(heap, x);
            return Err(crate::eq3::unspecified(
                tlc,
                &format!(
                    "{shown} \\in {set} is TRUE if {shown} = {} and FALSE if {shown} is no integer; TLA+ does not say which",
                    crate::eq3::show(heap, k)
                ),
            ));
        }
    }
    if complete {
        return Ok(false);
    }
    Err(crate::eq3::undecided(&format!(
        "{} \\in {set}",
        crate::eq3::show(heap, x)
    )))
}

/// A miss the sorted order alone settles: an untyped model value, or a
/// scalar among elements of its own kind and untyped model values only.
fn scalar_miss(heap: &Heap, x: Handle, elems: &[Handle]) -> Option<bool> {
    if x.as_model_id().is_some() {
        return mv_type(heap, x).is_none().then_some(false);
    }
    let k = elems.partition_point(|e| e.as_model_id().is_some());
    let (mvs, rest) = elems.split_at(k);
    if mvs.iter().any(|&m| mv_type(heap, m).is_some()) {
        return None;
    }
    let cx = class(heap, x);
    if !cx.is_scalar() {
        return None;
    }
    match end_classes(heap, rest) {
        None => Some(false),
        Some(ends) => (ends == (cx, cx)).then_some(false),
    }
}

fn show_set(heap: &Heap, elems: &[Handle]) -> String {
    let mut out = String::from("{");
    for (i, &e) in elems.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        if i == 8 {
            out.push_str("...");
            break;
        }
        out.push_str(&crate::eq3::show(heap, e));
    }
    out.push('}');
    out
}

/// The fail-closed canonical builder check of the default profile
/// (ADR 0172 rule 1): refuses a set whose element identity depends on an
/// equality TLA+ leaves open, such as `{TRUE, 1}` (one element if
/// `TRUE = 1`, two otherwise). `elems` are the sorted, distinct elements.
///
/// Under an assumed reading ([`crate::eq3::reading_active`]) the reading
/// decides every pair, and the result is the elements that stay apart: the
/// least of each class, when some are one value (`Some`).
///
/// # Errors
/// `unspecified-value` naming the pair, a named refusal when the kernel
/// cannot decide or two representations are equal in TLA+. A typed model
/// value beside a value outside its type leaves the size open too.
pub(crate) fn check_identity(heap: &Heap, elems: &[Handle]) -> Result<Option<Vec<Handle>>, Error> {
    heap.stoppable(elems, || check_identity_values(heap, elems))
}

fn check_identity_values(heap: &Heap, elems: &[Handle]) -> Result<Option<Vec<Handle>>, Error> {
    if elems.len() < 2 {
        return Ok(None);
    }
    let k = elems.partition_point(|e| e.as_model_id().is_some());
    let (mvs, rest) = elems.split_at(k);
    let typed = mvs.iter().any(|&m| mv_type(heap, m).is_some());
    if typed && rest.is_empty() {
        let mut kinds = mvs.iter().filter_map(|&m| mv_type(heap, m));
        let first = kinds.next();
        if kinds.all(|ty| Some(ty) == first) {
            return Ok(None);
        }
    }
    if !typed {
        // Untyped model values differ from everything; one scalar kind
        // settles every pair by value.
        match end_classes(heap, rest) {
            None => return Ok(None),
            Some((first, last)) if first.is_scalar() && first == last => return Ok(None),
            Some(_) => {}
        }
        // Elements whose comparison shapes unify are compared within one
        // kind at every position, so no pair is open.
        if scalar_function_shapes(heap, rest[0], &rest[1..])
            || scalar_fields(heap, rest)
            || Groups::of(heap, rest).is_some()
        {
            return Ok(None);
        }
        let unified = || {
            let mut acc = Shape::Hole;
            for &e in rest {
                include_shape(heap, &mut acc, e)?;
            }
            Some(acc)
        };
        match sized_groups(heap, rest) {
            Sized::Apart => return Ok(None),
            Sized::Other if unified().is_some() => return Ok(None),
            Sized::Other | Sized::Mixed => {}
        }
    }
    if crate::eq3::reading_active() {
        return reading_classes(heap, elems);
    }
    let probe = crate::eq3::Kernel::new(heap);
    let mut run = 0;
    for (i, &a) in elems.iter().enumerate() {
        heap.work_poll()?;
        for &b in &elems[after_integers(elems, i, &mut run)..] {
            heap.work_poll()?;
            if probe.quick_unequal(a, b) {
                continue;
            }
            let mut kernel = crate::eq3::Kernel::within(heap);
            let form = kernel.eq(a, b)?;
            let what = || {
                format!(
                    "whether the set {} has one element or two for {} and {}",
                    show_set(heap, elems),
                    crate::eq3::show(heap, a),
                    crate::eq3::show(heap, b)
                )
            };
            if let Some(false) = form.constant() {
                continue;
            }
            let text = what();
            match kernel.resolve(&form, &text)? {
                crate::eq3::Resolved::Bool(false) => {}
                // Two representations of one value (`""` and `<<>>`): the
                // set keeps the least of each class, as under a reading.
                crate::eq3::Resolved::Bool(true) => return reading_classes(heap, elems),
                crate::eq3::Resolved::Unspecified { yes, no } => {
                    let error = crate::eq3::unspecified(
                        crate::TlcClass::GENERAL,
                        &format!(
                            "the set {} has no determined size: {} and {} are one element if {} and two if {}; TLA+ does not say which",
                            show_set(heap, elems),
                            crate::eq3::show(heap, a),
                            crate::eq3::show(heap, b),
                            kernel.describe(yes),
                            kernel.describe(no)
                        ),
                    );
                    return Err(error);
                }
            }
        }
    }
    Ok(None)
}

/// The first of the distinct `elems` after `i` that `elems[i]` has to be
/// compared with: integers differ from each other, and there may be millions.
/// `run` is the end of the integers seen last.
fn after_integers(elems: &[Handle], i: usize, run: &mut usize) -> usize {
    if elems[i].as_int().is_none() {
        return i + 1;
    }
    if *run <= i {
        let integers = elems[i..].iter().take_while(|e| e.as_int().is_some());
        *run = i + integers.count();
    }
    *run
}

/// [`check_identity`] under an assumed reading: the least element of each
/// class of the sorted `elems` the reading makes one value, or `None` when
/// all stay apart.
fn reading_classes(heap: &Heap, elems: &[Handle]) -> Result<Option<Vec<Handle>>, Error> {
    let probe = crate::eq3::Kernel::new(heap);
    let mut root: Vec<usize> = (0..elems.len()).collect();
    let mut merged = false;
    let mut run = 0;
    for (i, &a) in elems.iter().enumerate() {
        heap.work_poll()?;
        if root[i] != i {
            continue;
        }
        let from = after_integers(elems, i, &mut run);
        for (j, &b) in elems.iter().enumerate().skip(from) {
            heap.work_poll()?;
            if root[j] != j || probe.quick_unequal(a, b) {
                continue;
            }
            let mut kernel = crate::eq3::Kernel::within(heap);
            let form = kernel.eq(a, b)?;
            if form.constant() == Some(false) {
                continue;
            }
            let what = || {
                format!(
                    "whether {} and {} are one element",
                    crate::eq3::show(heap, a),
                    crate::eq3::show(heap, b)
                )
            };
            if settle(&mut kernel, &form, &what, crate::TlcClass::GENERAL)? {
                root[j] = i;
                merged = true;
            }
        }
    }
    Ok(merged.then(|| {
        elems
            .iter()
            .enumerate()
            .filter(|&(i, _)| root[i] == i)
            .map(|(_, &e)| e)
            .collect()
    }))
}

/// A demanded explicit-set miss. A certificate replaces the complete shape
/// guard with its exact witness, but never the scalar/model-value checks.
pub(crate) fn miss_cached(
    heap: &Heap,
    memo: &mut crate::memo::Memo,
    x: Handle,
    set: Handle,
    elems: &[Handle],
) -> Result<(), Error> {
    if !memo.members_active()
        || !heap.store().semantics().tlc_comparisons
        || !x.is_compound()
        || !set.is_persistent()
        || heap.view(set).kind != Kind::Set
        || elems.is_empty()
    {
        return miss(heap, x, elems);
    }
    if let Some(witness) = memo.member_witness(heap.store(), set) {
        // A failed proof always takes the original full path. In particular,
        // no cached shape certificate changes the refusal or its demand site.
        if tuple_proof(heap, x, witness) || guard_member(heap, x, &[witness]).is_ok() {
            return miss_scalars(heap, x, elems);
        }
        return miss(heap, x, elems);
    }
    // Admission happens only after the demanded original miss succeeds.
    miss(heap, x, elems)?;
    if let Some(witness) = member_witness(heap, elems) {
        memo.remember_member(heap.store(), set, witness);
    }
    Ok(())
}

fn miss_scalars(heap: &Heap, x: Handle, elems: &[Handle]) -> Result<(), Error> {
    // Model values sort first. Which of them TLC compares `x` with depends
    // on its search, so any incomparable pair is refused.
    let k = elems.partition_point(|e| e.as_model_id().is_some());
    let (mvs, elems) = elems.split_at(k);
    if x.as_model_id().is_some() {
        if mv_type(heap, x).is_none() {
            return Ok(());
        }
        if mvs
            .iter()
            .any(|&m| mv_comparable(heap, x, m) == Some(false))
            || !elems.is_empty()
        {
            return Err(Error::unsupported(
                "a membership test of a typed model value in a set holding values it cannot be compared with (C1, D3)",
            ));
        }
        return Ok(());
    }
    if mvs.iter().any(|&m| mv_type(heap, m).is_some()) {
        return Err(Error::unsupported(
            "a membership test in a set holding a typed model value (C1, D3)",
        ));
    }
    let Some((cf, cl)) = end_classes(heap, elems) else {
        return Ok(());
    };
    let cx = class(heap, x);
    let clash = if cx.is_scalar() {
        if cf == cx {
            (cl != cx).then_some(cl)
        } else {
            Some(cf)
        }
    } else {
        cf.is_scalar().then_some(cf)
    };
    match clash {
        Some(c) => Err(mismatch(cx, c)),
        None => Ok(()),
    }
}

/// Whether a function is record-like (string keys) rather than tuple-like
/// (an integer domain), for TLC's asymmetric record/tuple order.
fn record_like(heap: &Heap, f: Handle) -> bool {
    let v = heap.view(f);
    v.kind == Kind::Fcn && v.keys().first().is_some_and(|k| k.as_str_id().is_some())
}

/// Refuses a set, given its sorted elements, whose elements TLC cannot all
/// compare: values of different classes, records with tuples, or compound
/// elements whose nested comparisons are not proved safe.
///
/// # Errors
/// [`crate::ErrorKind::Unsupported`], naming the mixture.
pub(crate) fn check_set(heap: &Heap, elems: &[Handle]) -> Result<(), Error> {
    // Model values sort first. Untyped ones compare with everything; a
    // typed one only with model values of its type or untyped ones.
    let k = elems.partition_point(|e| e.as_model_id().is_some());
    let (mvs, elems) = elems.split_at(k);
    let mut ty = None;
    for &m in mvs {
        if let Some(t) = mv_type(heap, m) {
            if !elems.is_empty() || ty.is_some_and(|u| u != t) {
                return Err(Error::unsupported(
                    "a set mixing a typed model value with values it cannot be compared with: whether and how TLC fails on it depends on when it normalizes the set (C1, C2)",
                ));
            }
            ty = Some(t);
        }
    }
    let (Some(&first), Some(&last)) = (elems.first(), elems.last()) else {
        return Ok(());
    };
    if elems.len() < 2 {
        return Ok(());
    }
    // Model values are holes or refused above.
    let tlc = heap.store().semantics().tlc_comparisons;
    if tlc {
        guard_set(heap, elems)?;
    }
    let (cf, cl) = end_classes(heap, elems).unwrap_or((Class::Set, Class::Set));
    let refuse = |a: Class, b: Class| {
        Err(Error::unsupported(format!(
            "a set mixing {} and {}: whether and how TLC fails on it depends on when it normalizes the set (C1, C2)",
            a.a(),
            b.a()
        )))
    };
    if cf != cl {
        return refuse(cf, cl);
    }
    match cf {
        // Finite sets sort before functions and infinite sets after them.
        Class::Set if heap.view(last).kind.is_symbolic() => {
            if elems.iter().any(|&e| class(heap, e) == Class::Fcn) {
                return refuse(Class::Set, Class::Fcn);
            }
            Ok(())
        }
        Class::Fcn => {
            let rec = record_like(heap, first);
            if elems.iter().any(|&e| record_like(heap, e) != rec) {
                return Err(Error::unsupported(
                    "a set mixing records and other functions: TLC's order between them is asymmetric (C2, C5)",
                ));
            }
            Ok(())
        }
        _ => Ok(()),
    }?;
    // TLA+ comparisons change equality and membership, not normalization. Keep
    // the default profile's existing class/record refusals above, then prove
    // nested comparisons safe. Scalar sets need no recursive shape walk.
    if !tlc && !cf.is_scalar() {
        guard_set(heap, elems)?;
    }
    Ok(())
}

// ----------------------------------------------------------------------
// Comparison shape guards (set normalization applies in both profiles)
// ----------------------------------------------------------------------

/// The comparison shape of a value under TLC's comparisons: what any
/// `equals` or `compareTo` TLC runs on it could inspect. Two values whose
/// shapes unify cannot make TLC fail, in any order of comparison, and then
/// TLC's answers are TLA+'s, which the core computes. Where they do not
/// unify, TLC may fail, or answer by its asymmetric record/tuple rules, and
/// the core refuses until TLC's checked
/// comparisons are ported.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Shape {
    /// No constraint: an untyped model value, or the element of an empty
    /// set.
    Hole,
    Bool,
    Int,
    Str,
    /// A typed model value of the given type.
    Typed(u16),
    /// A finite set, with its elements' unified shape.
    Set(Arc<Shape>),
    /// The empty function (`<<>>`).
    EmptyFcn,
    /// A function over strings (a record), by field.
    Rec(BTreeMap<u32, Arc<Shape>>),
    /// A function over integers (a tuple or sequence), by index.
    IntKeyed(BTreeMap<i64, Arc<Shape>>),
    /// Any other function: its keys' and its values' unified shapes.
    Gen(Arc<Shape>, Arc<Shape>),
}

/// The nodes of a value that are read along every path to them. Past these,
/// the value's shared parts are looked for: `<<v, v>>`, repeated, has 2^n.
const PLAIN_TREE: usize = 1 << 18;

/// As [`PLAIN_TREE`] for one value added to a shape. A set of sets, and so on,
/// adds its elements at each level.
const PLAIN_PART: usize = 1 << 15;

/// The shape of `h`, or `None` for a value whose comparisons the guard
/// does not model (a symbolic set or a lazy value). Parts that the value
/// shares, its shape shares.
fn shape(heap: &Heap, h: Handle) -> Option<Shape> {
    shared_shape(heap, h).map(Arc::unwrap_or_clone)
}

fn shared_shape(heap: &Heap, h: Handle) -> Option<Arc<Shape>> {
    match h.tag() {
        Tag::Bool => return Some(Arc::new(Shape::Bool)),
        Tag::Int => return Some(Arc::new(Shape::Int)),
        Tag::Str => return Some(Arc::new(Shape::Str)),
        Tag::Model => {
            let shape = mv_type(heap, h).map_or(Shape::Hole, Shape::Typed);
            return Some(Arc::new(shape));
        }
        Tag::Persistent | Tag::Transient | Tag::Empty => {}
    }
    if !h.is_compound() {
        return Some(Arc::new(Shape::Set(Arc::new(Shape::Hole))));
    }
    if let Some(known) = heap.walks.enter(Question::Shape, h) {
        return Some(known);
    }
    let found = compound_shape(heap, h).map(Arc::new);
    heap.walks.leave(Question::Shape, h, found.as_ref());
    found
}

fn compound_shape(heap: &Heap, h: Handle) -> Option<Shape> {
    let v = heap.view(h);
    match v.kind {
        Kind::BigInt => Some(Shape::Int),
        Kind::Set => {
            let mut acc = Arc::new(Shape::Hole);
            for &e in v.data {
                let mut left = PLAIN_PART;
                include_part(heap, &mut acc, e, &mut left)?;
            }
            Some(Shape::Set(acc))
        }
        Kind::Interval | Kind::BigRange => Some(Shape::Set(Arc::new(Shape::Int))),
        Kind::IntFcn if v.data.is_empty() => Some(Shape::EmptyFcn),
        Kind::IntFcn => {
            let mut m = BTreeMap::new();
            for (i, &e) in (v.lo..).zip(v.data) {
                m.insert(i, shared_shape(heap, e)?);
            }
            Some(Shape::IntKeyed(m))
        }
        Kind::Fcn => {
            let (keys, vals) = (v.keys(), v.values());
            if keys.is_empty() {
                return Some(Shape::EmptyFcn);
            }
            if keys.iter().all(|k| k.as_str_id().is_some()) {
                let mut m = BTreeMap::new();
                for (k, &e) in keys.iter().zip(vals) {
                    m.insert(k.as_str_id()?, shared_shape(heap, e)?);
                }
                return Some(Shape::Rec(m));
            }
            if keys.iter().all(|k| k.as_int().is_some()) {
                let mut m = BTreeMap::new();
                for (k, &e) in keys.iter().zip(vals) {
                    m.insert(k.as_int()?, shared_shape(heap, e)?);
                }
                return Some(Shape::IntKeyed(m));
            }
            let (mut ks, mut vs) = (Arc::new(Shape::Hole), Arc::new(Shape::Hole));
            for (&k, &e) in keys.iter().zip(vals) {
                let mut left = PLAIN_PART;
                include_part(heap, &mut ks, k, &mut left)?;
                include_part(heap, &mut vs, e, &mut left)?;
            }
            Some(Shape::Gen(ks, vs))
        }
        _ => None,
    }
}

/// The pairs of parts that one [`unify`] has joined, by address. Its operands
/// hold the parts for as long.
#[derive(Default)]
struct Joined {
    pairs: HashMap<(usize, usize), Arc<Shape>>,
    read: u32,
}

impl Joined {
    /// The pairs joined before any is kept.
    const PLAIN: u32 = 64;

    /// [`unify`]; an operand that is the result is returned itself.
    fn join(&mut self, a: &Arc<Shape>, b: &Arc<Shape>) -> Option<Arc<Shape>> {
        use Shape as S;
        if Arc::ptr_eq(a, b) {
            return Some(Arc::clone(a));
        }
        let key = (Arc::as_ptr(a) as usize, Arc::as_ptr(b) as usize);
        let either = |joined: &[Arc<Shape>], left: &[&Arc<Shape>], right: &[&Arc<Shape>]| {
            let is = |side: &[&Arc<Shape>]| {
                joined.len() == side.len()
                    && joined.iter().zip(side).all(|(x, y)| Arc::ptr_eq(x, y))
            };
            if is(left) {
                Some(Arc::clone(a))
            } else if is(right) {
                Some(Arc::clone(b))
            } else {
                None
            }
        };
        let joined = match (&**a, &**b) {
            // `<<>>` against a record is TLC's asymmetric case, so the empty
            // function unifies with the other non-record functions only.
            (_, S::Hole)
            | (S::EmptyFcn | S::IntKeyed(_) | S::Gen(..), S::EmptyFcn)
            | (S::Bool, S::Bool)
            | (S::Int, S::Int)
            | (S::Str, S::Str) => return Some(Arc::clone(a)),
            (S::Hole, _) | (S::EmptyFcn, S::IntKeyed(_) | S::Gen(..)) => {
                return Some(Arc::clone(b));
            }
            (S::Typed(x), S::Typed(y)) => return (x == y).then(|| Arc::clone(a)),
            _ if self.read > Self::PLAIN && self.pairs.contains_key(&key) => {
                return self.pairs.get(&key).cloned();
            }
            (S::Set(x), S::Set(y)) => {
                self.read += 1;
                let part = self.join(x, y)?;
                either(std::slice::from_ref(&part), &[x], &[y])
                    .unwrap_or_else(|| Arc::new(S::Set(part)))
            }
            (S::Gen(k1, v1), S::Gen(k2, v2)) => {
                self.read += 1;
                let parts = [self.join(k1, k2)?, self.join(v1, v2)?];
                either(&parts, &[k1, v1], &[k2, v2]).unwrap_or_else(|| {
                    let [keys, values] = parts;
                    Arc::new(S::Gen(keys, values))
                })
            }
            (S::Rec(x), S::Rec(y)) => {
                self.read += 1;
                let (map, same) = self.join_maps(x, y)?;
                if same {
                    Arc::clone(a)
                } else {
                    Arc::new(S::Rec(map))
                }
            }
            (S::IntKeyed(x), S::IntKeyed(y)) => {
                self.read += 1;
                let (map, same) = self.join_maps(x, y)?;
                if same {
                    Arc::clone(a)
                } else {
                    Arc::new(S::IntKeyed(map))
                }
            }
            _ => return None,
        };
        if self.read > Self::PLAIN {
            self.pairs.insert(key, Arc::clone(&joined));
        }
        Some(joined)
    }

    /// The fields of both, joined where both have one, and whether they are
    /// those of `a`.
    fn join_maps<K: Ord + Copy>(
        &mut self,
        a: &BTreeMap<K, Arc<Shape>>,
        b: &BTreeMap<K, Arc<Shape>>,
    ) -> Option<(BTreeMap<K, Arc<Shape>>, bool)> {
        let (mut map, mut same) = (a.clone(), true);
        for (k, y) in b {
            let part = if let Some(x) = a.get(k) {
                let part = self.join(x, y)?;
                same &= Arc::ptr_eq(&part, x);
                part
            } else {
                same = false;
                Arc::clone(y)
            };
            map.insert(*k, part);
        }
        Some((map, same))
    }
}

/// The most specific shape compatible with both, or `None` when TLC could
/// fail comparing values of the two shapes.
fn unify(a: Shape, b: Shape) -> Option<Shape> {
    let (a, b) = (Arc::new(a), Arc::new(b));
    let joined = Joined::default().join(&a, &b)?;
    drop((a, b));
    Some(Arc::unwrap_or_clone(joined))
}

/// How the elements of a set fall into groups by domain size
/// ([`sized_groups`]).
#[derive(PartialEq, Eq)]
enum Sized {
    /// Every element is a record or tuple, and each group's shapes unify.
    Apart,
    /// Some element is no record or tuple.
    Other,
    /// Some group's shapes do not unify, so neither does the whole set's.
    Mixed,
}

/// Whether `elems` are records and tuples that fall into groups by domain
/// size, where each group's shapes unify: no pair inside a group is open,
/// as with one unified shape, and two functions whose domains differ in
/// size differ (ADR 0172 rule 8). A set mixing tuples `<<a, b, v>>` and
/// records `[acc |-> a, b |-> b]` is checked so without comparing pairs.
/// The validator's `sized_groups_apart` decides the same.
fn sized_groups(heap: &Heap, elems: &[Handle]) -> Sized {
    const GROUPS: usize = 16;
    let mut groups: Vec<(usize, Shape)> = Vec::new();
    for &e in elems {
        if !e.is_compound() {
            return Sized::Other;
        }
        let v = heap.view(e);
        let size = match v.kind {
            Kind::IntFcn if !v.is_lazy() => v.data.len(),
            Kind::Fcn if !v.is_lazy() => {
                let keys = v.keys();
                if !(keys.iter().all(|k| k.as_str_id().is_some())
                    || keys.iter().all(|k| k.as_int().is_some()))
                {
                    return Sized::Other;
                }
                keys.len()
            }
            _ => return Sized::Other,
        };
        let g = match groups.iter().position(|(n, _)| *n == size) {
            Some(g) => g,
            None if groups.len() < GROUPS => {
                groups.push((size, Shape::Hole));
                groups.len() - 1
            }
            None => return Sized::Other,
        };
        if include_shape(heap, &mut groups[g].1, e).is_none() {
            return Sized::Mixed;
        }
    }
    Sized::Apart
}

/// Whether `a` is `b`: each already has every constraint of the other.
fn same_shape(a: Shape, b: &Arc<Shape>) -> bool {
    let a = Arc::new(a);
    let adds = |x: &Arc<Shape>, y: &Arc<Shape>| {
        Joined::default()
            .join(x, y)
            .is_none_or(|joined| !Arc::ptr_eq(&joined, x))
    };
    !adds(&a, b) && !adds(b, &a)
}

/// Adds a value's comparison constraints to one accumulated shape. This is
/// `unify(acc, shape(value))` without constructing a second tree or removing
/// and reinserting keys already present in the accumulator.
fn include_shape(heap: &Heap, acc: &mut Shape, h: Handle) -> Option<()> {
    let mut left = PLAIN_PART;
    heap.walks
        .whole(|| include(heap, acc, h, &mut left).is_some())
        .then_some(())
}

/// [`include_shape`] for a part of the accumulator. `left` counts the nodes
/// still read without regard to sharing; after them, and in a part that is
/// itself shared, the two shapes are joined.
fn include_part(heap: &Heap, acc: &mut Arc<Shape>, h: Handle, left: &mut usize) -> Option<()> {
    let scalar = match h.tag() {
        Tag::Bool => Some(Shape::Bool),
        Tag::Int => Some(Shape::Int),
        Tag::Str => Some(Shape::Str),
        _ => None,
    };
    if let Some(scalar) = scalar
        && !matches!(**acc, Shape::Hole)
    {
        return (**acc == scalar).then_some(());
    }
    if *left > 0
        && let Some(own) = Arc::get_mut(acc)
    {
        *left -= 1;
        return include(heap, own, h, left);
    }
    if *left == 0 {
        heap.walks.keep_all();
    }
    *acc = Joined::default().join(acc, &shared_shape(heap, h)?)?;
    Some(())
}

fn include(heap: &Heap, acc: &mut Shape, h: Handle, left: &mut usize) -> Option<()> {
    use Shape as S;
    let hole = || Arc::new(S::Hole);
    // The first value supplies the tree. An empty function can acquire the
    // shape of a non-record function, exactly as in `unify`.
    if matches!(acc, S::Hole | S::EmptyFcn) {
        let incoming = shape(heap, h)?;
        let old = std::mem::replace(acc, S::Hole);
        *acc = if old == S::Hole {
            incoming
        } else {
            unify(old, incoming)?
        };
        return Some(());
    }
    match h.tag() {
        Tag::Bool | Tag::Int | Tag::Str | Tag::Model => {
            let incoming = shape(heap, h)?;
            return (incoming == S::Hole || *acc == incoming).then_some(());
        }
        Tag::Persistent | Tag::Transient | Tag::Empty => {}
    }
    if !h.is_compound() {
        return matches!(acc, S::Set(_)).then_some(());
    }
    let v = heap.view(h);
    match v.kind {
        Kind::BigInt => matches!(acc, S::Int).then_some(()),
        Kind::Set => {
            let S::Set(inner) = acc else {
                return None;
            };
            for &e in v.data {
                include_part(heap, inner, e, left)?;
            }
            Some(())
        }
        Kind::Interval | Kind::BigRange => {
            let S::Set(inner) = acc else {
                return None;
            };
            if **inner == S::Hole {
                *inner = Arc::new(S::Int);
            }
            matches!(**inner, S::Int).then_some(())
        }
        Kind::IntFcn if v.data.is_empty() => {
            matches!(acc, S::IntKeyed(_) | S::Gen(..)).then_some(())
        }
        Kind::IntFcn => {
            let S::IntKeyed(fields) = acc else {
                return None;
            };
            for (i, &e) in (v.lo..).zip(v.data) {
                include_part(heap, fields.entry(i).or_insert_with(hole), e, left)?;
            }
            Some(())
        }
        Kind::Fcn => {
            let (keys, vals) = (v.keys(), v.values());
            if keys.is_empty() {
                return matches!(acc, S::IntKeyed(_) | S::Gen(..)).then_some(());
            }
            if keys.iter().all(|k| k.as_str_id().is_some()) {
                let S::Rec(fields) = acc else {
                    return None;
                };
                for (k, &e) in keys.iter().zip(vals) {
                    let field = fields.entry(k.as_str_id()?).or_insert_with(hole);
                    include_part(heap, field, e, left)?;
                }
                return Some(());
            }
            if keys.iter().all(|k| k.as_int().is_some()) {
                let S::IntKeyed(fields) = acc else {
                    return None;
                };
                for (k, &e) in keys.iter().zip(vals) {
                    let field = fields.entry(k.as_int()?).or_insert_with(hole);
                    include_part(heap, field, e, left)?;
                }
                return Some(());
            }
            let S::Gen(ks, vs) = acc else {
                return None;
            };
            for (&k, &e) in keys.iter().zip(vals) {
                include_part(heap, ks, k, left)?;
                include_part(heap, vs, e, left)?;
            }
            Some(())
        }
        _ => None,
    }
}

/// Finds a persistent member whose exact shape is the join of all members.
/// The partial join is associative: holes add no constraint, function maps
/// join independently at each key, and incompatible constructors stay
/// incompatible. Thus joining a query with this witness succeeds exactly
/// when joining the query with every member succeeds. Merely compatible
/// witnesses are insufficient: an empty function, for example, must not
/// represent a collection containing nonempty tuples. The equality below
/// checks the complete recursive shape, never a hash or a value kind.
fn member_witness(heap: &Heap, elems: &[Handle]) -> Option<Handle> {
    let aggregate = elems
        .iter()
        .try_fold(Shape::Hole, |acc, &e| unify(acc, shape(heap, e)?))
        .map(Arc::new)?;
    elems.iter().copied().find(|&e| {
        e.is_persistent()
            && shape(heap, e).is_some_and(|candidate| same_shape(candidate, &aggregate))
    })
}

/// A success-only proof against a witness whose complete shape is known to
/// exist from its certificate. It constructs no temporary Shape trees.
///
/// Identity is safe only under that witness-validity precondition. Model
/// holes remove constraints, but a hole in the witness does not establish
/// that the query has a shape: that case validates the supported query tree.
/// Tuple domains must match, except that an empty query adds no constraints
/// to a known-valid nonrecord tuple witness. Any unknown or mismatch returns
/// false to request the original witness/full guards, never a refusal or a
/// membership result.
fn tuple_proof(heap: &Heap, query: Handle, witness: Handle) -> bool {
    let mut left = PLAIN_TREE;
    bounded_tuple_proof(heap, query, witness, &mut left)
}

fn bounded_tuple_proof(heap: &Heap, query: Handle, witness: Handle, left: &mut usize) -> bool {
    if query == witness {
        return true;
    }
    match (query.tag(), witness.tag()) {
        (Tag::Model, _) => {
            let Some(ty) = mv_type(heap, query) else {
                return true;
            };
            return witness.tag() == Tag::Model
                && mv_type(heap, witness).is_none_or(|other| ty == other);
        }
        (_, Tag::Model) => {
            return mv_type(heap, witness).is_none() && tuple_tree_valid(heap, query);
        }
        (Tag::Bool, Tag::Bool) | (Tag::Int, Tag::Int) | (Tag::Str, Tag::Str) => return true,
        _ => {}
    }
    if !query.is_compound() || !witness.is_compound() {
        return false;
    }
    let Some(rest) = left.checked_sub(1) else {
        return false;
    };
    *left = rest;
    let (a, b) = (heap.view(query), heap.view(witness));
    if a.kind != Kind::IntFcn || b.kind != Kind::IntFcn || a.lo != 1 || b.lo != 1 {
        return false;
    }
    a.data.is_empty()
        || (a.data.len() == b.data.len()
            && a.data
                .iter()
                .zip(b.data)
                .all(|(&x, &y)| bounded_tuple_proof(heap, x, y, left)))
}

/// Whether the value contains only inline scalars and tuples, when it is no
/// larger than [`PLAIN_TREE`]. Used when a witness model value adds no shape
/// constraints.
fn tuple_tree_valid(heap: &Heap, query: Handle) -> bool {
    let mut remaining = PLAIN_TREE;
    bounded_tuple_tree(heap, query, &mut remaining)
}

/// Checks every node, including repeated subtrees, against a work budget.
fn bounded_tuple_tree(heap: &Heap, query: Handle, remaining: &mut usize) -> bool {
    let Some(rest) = remaining.checked_sub(1) else {
        return false;
    };
    *remaining = rest;
    match query.tag() {
        Tag::Bool | Tag::Int | Tag::Str | Tag::Model => true,
        Tag::Persistent | Tag::Transient => {
            let value = heap.view(query);
            value.kind == Kind::IntFcn
                && value.lo == 1
                && !value.is_lazy()
                && value
                    .data
                    .iter()
                    .all(|&field| bounded_tuple_tree(heap, field, remaining))
        }
        Tag::Empty => false,
    }
}

/// Whether every pair of `elems` is decided by domains and scalar values:
/// each is a nonempty function over keys of one scalar kind (all integers or
/// all strings), and every key carries a scalar of one kind in every element
/// that has it. Two such functions with different key sets have different
/// domains, and two with the same keys differ or agree at each key by value,
/// so no pair is open (records of several shapes, such as message sets).
fn scalar_fields(heap: &Heap, elems: &[Handle]) -> bool {
    const KEYS: usize = 32;

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Key {
        Int(i64),
        Str(u32),
    }

    // Every string handle is an interned id, so equal ids are equal texts.
    fn scalar(h: Handle) -> bool {
        matches!(h.tag(), Tag::Bool | Tag::Int | Tag::Str)
    }

    fn note(fields: &mut Vec<(Key, Tag)>, key: Key, value: Tag) -> bool {
        match fields.iter().find(|(k, _)| *k == key) {
            Some(&(_, t)) => t == value,
            None if fields.len() < KEYS => {
                fields.push((key, value));
                true
            }
            None => false,
        }
    }

    let mut fields: Vec<(Key, Tag)> = Vec::new();
    let mut strings = None;
    for &h in elems {
        if !h.is_compound() {
            return false;
        }
        let v = heap.view(h);
        if !v.kind.is_fcn()
            || v.flags
                & !(crate::node::flags::RECORD
                    | crate::node::flags::TUPLE
                    | crate::node::flags::CONCRETE)
                != 0
            || v.is_empty()
            || !v.values().iter().all(|&x| scalar(x))
        {
            return false;
        }
        match v.kind {
            Kind::IntFcn => {
                if *strings.get_or_insert(false) {
                    return false;
                }
                for (i, &x) in (v.lo..).zip(v.values()) {
                    if !note(&mut fields, Key::Int(i), x.tag()) {
                        return false;
                    }
                }
            }
            Kind::Fcn => {
                for (&k, &x) in v.keys().iter().zip(v.values()) {
                    let key = match (k.as_int(), k.as_str_id()) {
                        (Some(i), _) if !*strings.get_or_insert(false) => Key::Int(i),
                        (None, Some(id)) if *strings.get_or_insert(true) => Key::Str(id),
                        _ => return false,
                    };
                    if !note(&mut fields, key, x.tag()) {
                        return false;
                    }
                }
            }
            _ => return false,
        }
    }
    true
}

/// A success-only alternative to building `Shape::IntKeyed` maps. Every
/// function has the same integer domain and the same scalar class at each
/// key, so all of their complete shapes are equal. This proves the original
/// join succeeds; it supplies neither a comparison result nor TLC history.
///
/// The shared entry budget bounds unsuccessful probes too. Unknown keys,
/// nested values, model values, raw views and unsupported kinds return false
/// to leave the original guard and its exact refusal unchanged. In particular,
/// even identical handles are inspected: identity is not a shape certificate.
fn scalar_function_shapes(heap: &Heap, first: Handle, rest: &[Handle]) -> bool {
    const WORK: usize = 64;

    fn scalar(heap: &Heap, h: Handle) -> bool {
        match h.tag() {
            Tag::Bool | Tag::Int => true,
            Tag::Str => h
                .as_str_id()
                .is_some_and(|id| heap.store().strings().text(id).is_some()),
            _ => false,
        }
    }

    fn function(heap: &Heap, h: Handle) -> Option<crate::node::View<'_>> {
        if !h.is_compound() {
            return None;
        }
        let v = heap.view(h);
        if !v.kind.is_fcn()
            || v.flags & !(crate::node::flags::TUPLE | crate::node::flags::CONCRETE) != 0
        {
            return None;
        }
        Some(v)
    }

    let Some(base) = function(heap, first) else {
        return false;
    };
    let mut remaining = WORK;
    if base.len() >= remaining {
        return false;
    }
    remaining -= base.len() + 1;
    match base.kind {
        Kind::IntFcn => {
            if !base.data.is_empty()
                && i64::try_from(base.len() - 1)
                    .ok()
                    .and_then(|n| base.lo.checked_add(n))
                    .is_none()
            {
                return false;
            }
        }
        Kind::Fcn => {
            let mut previous = None;
            for &key in base.keys() {
                let Some(key) = key.as_int() else {
                    return false;
                };
                if previous.is_some_and(|p| p >= key) {
                    return false;
                }
                previous = Some(key);
            }
        }
        _ => return false,
    }
    if !base.values().iter().all(|&h| scalar(heap, h)) {
        return false;
    }
    for &h in rest {
        let Some(other) = function(heap, h) else {
            return false;
        };
        if other.kind != base.kind
            || other.len() != base.len()
            || other.lo != base.lo
            || other.len() >= remaining
        {
            return false;
        }
        remaining -= other.len() + 1;
        if other.keys() != base.keys()
            || !base
                .values()
                .iter()
                .zip(other.values())
                .all(|(&a, &b)| a.tag() == b.tag() && scalar(heap, b))
        {
            return false;
        }
    }
    true
}

fn guard_refusal(what: &str) -> Error {
    Error::unsupported(format!(
        "{what} under --compat=tlc, where TLC's checked comparison may fail or answer by its asymmetric rules (C1–C5; the exact port is not built)"
    ))
}

/// Under TLC's comparisons, refuses `a = b` on two compound values unless
/// TLC cannot fail on them. The caller has handled identical handles,
/// model values and different classes.
fn guard_equals(heap: &Heap, a: Handle, b: Handle) -> Result<(), Error> {
    if !heap.store().semantics().tlc_comparisons {
        return Ok(());
    }
    if scalar_function_shapes(heap, a, &[b]) {
        return Ok(());
    }
    let ok = shape(heap, a).is_some_and(|mut acc| include_shape(heap, &mut acc, b).is_some());
    if ok {
        Ok(())
    } else {
        Err(guard_refusal(
            "an equality between values of different shapes",
        ))
    }
}

/// Under TLC's comparisons, refuses a membership miss of the compound `x`
/// among `elems` (a set's elements or a function's keys) unless TLC cannot
/// fail comparing `x` with any of them.
fn guard_member(heap: &Heap, x: Handle, elems: &[Handle]) -> Result<(), Error> {
    if !heap.store().semantics().tlc_comparisons || !x.is_compound() || elems.is_empty() {
        return Ok(());
    }
    if scalar_function_shapes(heap, x, elems) {
        return Ok(());
    }
    let ok = (|| {
        let mut acc = shape(heap, x)?;
        for &e in elems {
            include_shape(heap, &mut acc, e)?;
        }
        Some(acc)
    })()
    .is_some();
    if ok {
        Ok(())
    } else {
        Err(guard_refusal(
            "a membership test of a value of another shape",
        ))
    }
}

/// In either profile, refuses a set whose elements TLC could fail to sort:
/// their shapes must unify.
fn guard_set(heap: &Heap, elems: &[Handle]) -> Result<(), Error> {
    if elems.len() < 2 {
        return Ok(());
    }
    if scalar_function_shapes(heap, elems[0], &elems[1..]) {
        return Ok(());
    }
    let tlc = heap.store().semantics().tlc_comparisons;
    let ok = (|| {
        let mut acc = Shape::Hole;
        for &e in elems {
            include_shape(heap, &mut acc, e)?;
        }
        Some(acc)
    })()
    .is_some();
    if ok {
        Ok(())
    } else if tlc {
        Err(guard_refusal("a set of values of different shapes"))
    } else {
        Err(Error::unsupported(
            "a set of values of different shapes: TLC's checked normalization may fail (C1, C2; the exact comparison order is not built)",
        ))
    }
}

/// Refuses a `UNION` of the sets `sets` that TLC could fail to sort: one is
/// infinite, or their elements have shapes that do not unify.
pub(crate) fn guard_union(heap: &Heap, sets: &[Handle]) -> Result<(), Error> {
    guard_shapes(sets.iter().map(|&s| set_shape(heap, s)))
}

/// [`guard_union`] of sets of the given shapes, `None` for one without.
pub(crate) fn guard_shapes(mut shapes: impl Iterator<Item = Option<Shape>>) -> Result<(), Error> {
    let all = shapes.try_fold(Shape::Hole, |all, s| all.unify(s?));
    if all.is_some() {
        Ok(())
    } else {
        Err(guard_refusal(
            "a UNION of sets that cannot be enumerated or have elements of different shapes",
        ))
    }
}

impl Shape {
    /// The shape of values of both shapes, when TLC can compare them.
    pub(crate) fn unify(self, other: Self) -> Option<Self> {
        unify(self, other)
    }

    /// Whether TLC can compare values of the two shapes.
    pub(crate) fn unifies(self, other: Self) -> bool {
        unify(self, other).is_some()
    }
}

/// Whether `h` is a set whose parts are sets, finite or not, so that testing
/// an element finds every error of TLC's.
pub(crate) fn is_written_set(heap: &Heap, h: Handle) -> bool {
    if !h.is_compound() {
        return set_shape(heap, h).is_some();
    }
    let v = heap.view(h);
    match v.kind {
        Kind::Set | Kind::Interval | Kind::BigRange | Kind::Nat | Kind::Int => true,
        Kind::SeqSet | Kind::Subset | Kind::Product | Kind::FcnSet => {
            v.data.iter().all(|&s| is_written_set(heap, s))
        }
        Kind::RecSet => v.data[v.data.len() / 2..]
            .iter()
            .all(|&s| is_written_set(heap, s)),
        _ => false,
    }
}

/// The elements of an enumerated set or a short interval, or `None`.
fn short_elements(heap: &Heap, h: Handle) -> Option<Vec<Handle>> {
    if !h.is_compound() {
        return None;
    }
    let v = heap.view(h);
    match v.kind {
        Kind::Set => Some(v.data.to_vec()),
        Kind::Interval => {
            let hi = v.data[0].as_int()?;
            if hi.checked_sub(v.lo)? > 1 << 10 {
                return None;
            }
            (v.lo..=hi).map(Handle::int).collect()
        }
        _ => None,
    }
}

/// The shape of the functions from the set `domain` to a set of shape `range`.
pub(crate) fn functions_shape(heap: &Heap, domain: Handle, range: &Shape) -> Option<Shape> {
    let Shape::Set(value) = range else {
        return None;
    };
    let keys = short_elements(heap, domain)?;
    let functions = if keys.is_empty() {
        Shape::EmptyFcn
    } else if keys.iter().all(|k| k.as_str_id().is_some()) {
        let fields = keys
            .iter()
            .map(|k| Some((k.as_str_id()?, Arc::clone(value))));
        Shape::Rec(fields.collect::<Option<_>>()?)
    } else if keys.iter().all(|k| k.as_int().is_some()) {
        let fields = keys.iter().map(|k| Some((k.as_int()?, Arc::clone(value))));
        Shape::IntKeyed(fields.collect::<Option<_>>()?)
    } else {
        Shape::Gen(element_shape(heap, domain)?, Arc::clone(value))
    };
    Some(Shape::Set(Arc::new(functions)))
}

/// The shape of a finite set, also of one that is not enumerated, or `None`.
pub(crate) fn set_shape(heap: &Heap, h: Handle) -> Option<Shape> {
    shared_set_shape(heap, h).map(Arc::unwrap_or_clone)
}

/// The shape of the elements of the set `h`.
fn element_shape(heap: &Heap, h: Handle) -> Option<Arc<Shape>> {
    match &*shared_set_shape(heap, h)? {
        Shape::Set(element) => Some(Arc::clone(element)),
        _ => None,
    }
}

fn shared_set_shape(heap: &Heap, h: Handle) -> Option<Arc<Shape>> {
    if !h.is_compound() || !heap.is_finite(h) {
        return shared_shape(heap, h).filter(|s| matches!(**s, Shape::Set(_)));
    }
    if let Some(known) = heap.walks.enter(Question::SetShape, h) {
        return Some(known);
    }
    let found = finite_set_shape(heap, h);
    heap.walks.leave(Question::SetShape, h, found.as_ref());
    found
}

fn finite_set_shape(heap: &Heap, h: Handle) -> Option<Arc<Shape>> {
    let set = |e: Arc<Shape>| Some(Arc::new(Shape::Set(e)));
    let v = heap.view(h);
    match v.kind {
        Kind::Subset => set(shared_set_shape(heap, v.data[0])?),
        Kind::Product => {
            let items = (1..)
                .zip(v.data)
                .map(|(i, &s)| Some((i, element_shape(heap, s)?)));
            set(Arc::new(Shape::IntKeyed(items.collect::<Option<_>>()?)))
        }
        Kind::RecSet => {
            let (names, sets) = v.data.split_at(v.data.len() / 2);
            let fields = names
                .iter()
                .zip(sets)
                .map(|(n, &s)| Some((n.as_str_id()?, element_shape(heap, s)?)));
            set(Arc::new(Shape::Rec(fields.collect::<Option<_>>()?)))
        }
        Kind::FcnSet => {
            let range = shared_set_shape(heap, v.data[1])?;
            functions_shape(heap, v.data[0], &range).map(Arc::new)
        }
        Kind::Union => {
            let mut all = Arc::new(Shape::Hole);
            for &s in v.data {
                all = Joined::default().join(&all, &shared_set_shape(heap, s)?)?;
            }
            Some(all)
        }
        _ => shared_shape(heap, h).filter(|s| matches!(**s, Shape::Set(_))),
    }
}

/// Under TLC's comparisons, refuses an answer the default profile gives
/// with TLA+ comparisons where TLC's own `member` may fail instead.
pub(crate) fn guard_kind_member(heap: &Heap, what: &str) -> Result<(), Error> {
    if heap.store().semantics().tlc_comparisons {
        return Err(guard_refusal(what));
    }
    Ok(())
}

/// A key of a flat function in a [`Groups`] summary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlatKey {
    Int(i64),
    Str(u32),
}

/// One domain size of a [`Groups`] summary: the key kind every function of
/// that size uses, and the scalar tag each key carries (`None` while only
/// untyped model values have been seen there).
#[derive(Clone, Debug)]
struct FlatGroup {
    size: usize,
    strings: bool,
    fields: Vec<(FlatKey, Option<Tag>)>,
}

/// A proof, built in one pass and extended element by element, that no
/// pair of a set's elements is open: every element is a
/// nonempty eager function whose keys are all integers or all strings and
/// whose values are scalars or untyped model values, and among the
/// functions of one domain size, all use one key kind and each key carries
/// one scalar kind. It is the case of [`sized_groups`] where every value is
/// flat: two functions whose domains differ in size differ, two of one size
/// with different key sets have different domains, and two with the same
/// keys are decided at each key by value or because an untyped model value
/// differs from every other value (ADR 0172 rule 8). Where it holds,
/// [`check_identity`] answers `Ok(None)` through [`sized_groups`] too.
#[derive(Clone, Debug, Default)]
pub(crate) struct Groups(Vec<FlatGroup>);

impl Groups {
    const GROUPS: usize = 16;
    const KEYS: usize = 32;

    /// The summary of the sorted elements `elems`, or `None` when some
    /// element is not such a flat function or two disagree.
    fn of(heap: &Heap, elems: &[Handle]) -> Option<Self> {
        let mut groups = Self::default();
        for &e in elems {
            groups.include(heap, e)?;
        }
        Some(groups)
    }

    fn group(&mut self, size: usize, strings: bool) -> Option<&mut FlatGroup> {
        let g = match self.0.iter().position(|g| g.size == size) {
            Some(g) => g,
            None if self.0.len() < Self::GROUPS => {
                self.0.push(FlatGroup {
                    size,
                    strings,
                    fields: Vec::new(),
                });
                self.0.len() - 1
            }
            None => return None,
        };
        let group = &mut self.0[g];
        (group.strings == strings).then_some(group)
    }

    fn note(group: &mut FlatGroup, key: FlatKey, tag: Option<Tag>) -> Option<()> {
        match group.fields.iter().position(|(k, _)| *k == key) {
            Some(i) => match (group.fields[i].1, tag) {
                (_, None) => Some(()),
                (None, Some(t)) => {
                    group.fields[i].1 = Some(t);
                    Some(())
                }
                (Some(s), Some(t)) => (s == t).then_some(()),
            },
            None if group.fields.len() < Self::KEYS => {
                group.fields.push((key, tag));
                Some(())
            }
            None => None,
        }
    }

    /// The tag a flat value contributes: its scalar kind, [`Tag::Model`]
    /// for an untyped model value (which constrains nothing), and no
    /// summary for anything else.
    fn tag(heap: &Heap, h: Handle) -> Option<Tag> {
        match h.tag() {
            t @ (Tag::Bool | Tag::Int | Tag::Str) => Some(t),
            Tag::Model => mv_type(heap, h).is_none().then_some(Tag::Model),
            Tag::Persistent | Tag::Transient | Tag::Empty => None,
        }
    }

    /// The flat function `h` as its domain size, key kind and key/tag
    /// pairs, or `None` when it is not one.
    fn flat(heap: &Heap, h: Handle) -> Option<(usize, bool, crate::node::View<'_>)> {
        if !h.is_compound() {
            return None;
        }
        let v = heap.view(h);
        if v.is_empty()
            || v.flags
                & !(crate::node::flags::RECORD
                    | crate::node::flags::TUPLE
                    | crate::node::flags::CONCRETE)
                != 0
        {
            return None;
        }
        match v.kind {
            Kind::IntFcn => Some((v.data.len(), false, v)),
            Kind::Fcn => {
                let strings = v.keys().first()?.as_str_id().is_some();
                Some((v.keys().len(), strings, v))
            }
            _ => None,
        }
    }

    /// Calls `f` with each key and tag of the flat function `v` (`None`
    /// for an untyped model value); `None` at the first key or value that
    /// is not flat, or when `f` returns `None`.
    fn each(
        heap: &Heap,
        strings: bool,
        v: &crate::node::View<'_>,
        mut f: impl FnMut(FlatKey, Option<Tag>) -> Option<()>,
    ) -> Option<()> {
        let wild = |t: Tag| (t != Tag::Model).then_some(t);
        if v.kind == Kind::IntFcn {
            for (i, &x) in (v.lo..).zip(v.data) {
                f(FlatKey::Int(i), wild(Self::tag(heap, x)?))?;
            }
            return Some(());
        }
        for (&k, &x) in v.keys().iter().zip(v.values()) {
            let key = match (strings, k.as_int(), k.as_str_id()) {
                (false, Some(i), _) => FlatKey::Int(i),
                (true, None, Some(id)) => FlatKey::Str(id),
                _ => return None,
            };
            f(key, wild(Self::tag(heap, x)?))?;
        }
        Some(())
    }

    /// Whether [`Self::include`] of `h` would succeed, leaving `self` as it
    /// is.
    fn admits(&self, heap: &Heap, h: Handle) -> bool {
        let Some((size, strings, v)) = Self::flat(heap, h) else {
            return false;
        };
        let group = self.0.iter().find(|g| g.size == size);
        if group.is_some_and(|g| g.strings != strings)
            || (group.is_none() && self.0.len() >= Self::GROUPS)
        {
            return false;
        }
        let mut new = group.map_or(0, |g| g.fields.len());
        Self::each(heap, strings, &v, |key, tag| {
            match group.and_then(|g| g.fields.iter().find(|(k, _)| *k == key)) {
                Some(&(_, Some(seen))) if tag.is_some_and(|t| t != seen) => return None,
                Some(_) => {}
                None => new += 1,
            }
            Some(())
        })
        .is_some()
            && new <= Self::KEYS
    }

    fn include(&mut self, heap: &Heap, h: Handle) -> Option<()> {
        let (size, strings, v) = Self::flat(heap, h)?;
        let group = self.group(size, strings)?;
        Self::each(heap, strings, &v, |key, tag| Self::note(group, key, tag))
    }

    /// Makes `self` a copy of `other`, reusing its allocations.
    fn copy_from(&mut self, other: &Self) {
        self.0.truncate(other.0.len());
        for (i, g) in other.0.iter().enumerate() {
            match self.0.get_mut(i) {
                Some(d) => {
                    d.size = g.size;
                    d.strings = g.strings;
                    d.fields.clone_from(&g.fields);
                }
                None => self.0.push(g.clone()),
            }
        }
    }
}

/// The [`Groups`] summaries of the last persistent sets a machine has
/// unioned, so that a union with a stored set (`msgs \cup {m}` for each
/// action from one state) reads only the other operand (ADR 0172 rule 8).
/// A persistent handle names one node for the life of its store (the store
/// is append-only and hash-consed), so an entry stays true while the store
/// does; the entries are dropped when the store changes.
#[derive(Debug, Default)]
pub(crate) struct UnionMemo {
    store: usize,
    sets: Vec<(Handle, Option<Groups>)>,
    next: usize,
    scratch: Groups,
}

impl UnionMemo {
    const ENTRIES: usize = 8;

    /// The kept summary of the stored eager set `set`, made when missing;
    /// `None` when it has none.
    fn stored(&mut self, heap: &Heap, set: Handle) -> Option<&Groups> {
        let store = std::sync::Arc::as_ptr(heap.store()).addr();
        if self.store != store {
            self.sets.clear();
            self.next = 0;
            self.store = store;
        }
        let slot = if let Some(slot) = self.sets.iter().position(|(h, _)| *h == set) {
            slot
        } else {
            let entry = (set, Groups::of(heap, heap.view(set).data));
            if self.sets.len() < Self::ENTRIES {
                self.sets.push(entry);
                self.sets.len() - 1
            } else {
                let slot = self.next;
                self.next = (slot + 1) % Self::ENTRIES;
                self.sets[slot] = entry;
                slot
            }
        };
        self.sets[slot].1.as_ref()
    }
}

/// Whether the union of the eager sets `x` and `y` is settled by [`Groups`]
/// summaries, in the default profile outside an assumed reading: then
/// [`check_identity`] of the union answers `Ok(None)`, and the caller keeps
/// the union as built. The summary of a stored `x` is kept, so only the
/// elements of `y` are read. `false` leaves the union to
/// [`check_identity`].
pub(crate) fn union_settled(heap: &Heap, memo: &mut UnionMemo, x: Handle, y: Handle) -> bool {
    if heap.store().semantics().tlc_comparisons || crate::eq3::reading_active() {
        return false;
    }
    let (x, y) = if !x.is_persistent() && y.is_persistent() {
        (y, x)
    } else {
        (x, y)
    };
    let elems = heap.view(y).data;
    if x.is_persistent() {
        let Some(kept) = memo.stored(heap, x) else {
            return false;
        };
        if let [e] = *elems {
            return kept.admits(heap, e);
        }
        let mut scratch = std::mem::take(&mut memo.scratch);
        if let Some(kept) = memo.stored(heap, x) {
            scratch.copy_from(kept);
        }
        let settled = elems.iter().all(|&e| scratch.include(heap, e).is_some());
        memo.scratch = scratch;
        return settled;
    }
    let scratch = &mut memo.scratch;
    scratch.0.clear();
    heap.view(x)
        .data
        .iter()
        .chain(elems)
        .all(|&e| scratch.include(heap, e).is_some())
}

#[cfg(test)]
mod tests {
    #![allow(
        clippy::unwrap_used,
        clippy::many_single_char_names,
        reason = "tests over short value names"
    )]
    use std::sync::Arc;

    use super::*;
    use crate::store::Store;

    fn heap() -> Heap {
        Heap::new(Arc::new(Store::default()), false, false)
    }

    fn original_guard_member(heap: &Heap, x: Handle, elems: &[Handle]) -> Result<(), Error> {
        if !heap.store().semantics().tlc_comparisons || !x.is_compound() || elems.is_empty() {
            return Ok(());
        }
        let ok = (|| {
            let mut acc = shape(heap, x)?;
            for &e in elems {
                acc = unify(acc, shape(heap, e)?)?;
            }
            Some(acc)
        })()
        .is_some();
        if ok {
            Ok(())
        } else {
            Err(guard_refusal(
                "a membership test of a value of another shape",
            ))
        }
    }

    fn original_miss(heap: &Heap, x: Handle, elems: &[Handle]) -> Result<(), Error> {
        original_guard_member(heap, x, elems)?;
        miss_scalars(heap, x, elems)
    }

    fn shape_values(h: &mut Heap) -> Vec<Handle> {
        let one = Handle::int(1).unwrap();
        let three = Handle::int(3).unwrap();
        let a = h.string("a").unwrap();
        let b = h.string("b").unwrap();
        let mv = |name| Handle::model(h.store().strings().intern(name).unwrap());
        let mut values = vec![
            Handle::TRUE,
            one,
            a,
            mv("u"),
            mv("t_a"),
            mv("t_b"),
            mv("s_c"),
            h.int_from_i64(i64::MAX),
            h.tuple(&[]),
            h.tuple(&[one]),
            h.tuple(&[one, a]),
            h.int_fcn(-2, &[one, a]),
            h.fcn_sorted(&[one, three], &[one, a]),
            h.record(&[a], &[one]),
            h.record(&[a, b], &[one, a]),
            h.fcn_sorted(&[Handle::FALSE, Handle::TRUE], &[one, one]),
            h.fcn_sorted(&[one, a], &[one, one]),
            h.set_from(&mut vec![]),
            h.set_from(&mut vec![one, a]),
            h.interval(1, 3),
            h.set_enum(&[one, three]),
            h.symbolic(Kind::Nat, 0, &[]),
            h.symbolic(Kind::SeqSet, 0, &[one]),
        ];
        let previous = values.clone();
        for v in previous {
            values.push(h.tuple(&[v]));
            values.push(h.record(&[a], &[v]));
            values.push(h.set_from(&mut vec![v]));
        }
        values
    }

    #[test]
    fn an_early_difference_is_what_the_kernel_finds() {
        let mut h = heap();
        let n = |i| Handle::int(i).unwrap();
        let a = h.string("a").unwrap();
        let b = h.string("b").unwrap();
        let typed = Handle::model(h.store().strings().intern("t_a").unwrap());
        let mut values = shape_values(&mut h);
        for (x, y) in [(1, 2), (1, 3), (2, 2)] {
            values.extend([
                h.tuple(&[n(x), n(y)]),
                h.int_fcn(0, &[n(x), n(y)]),
                h.tuple(&[n(x), typed]),
                h.tuple(&[typed, n(y)]),
                h.record(&[a, b], &[n(x), n(y)]),
                h.fcn_sorted(&[n(1), a], &[n(x), n(y)]),
            ]);
        }
        let mut early = 0;
        for &x in &values {
            for &y in &values {
                if differ_early(&h, x, y) {
                    early += 1;
                    assert!(matches!(equals3(&h, x, y), Ok(false)));
                }
            }
        }
        let (one_two, one_three) = (h.tuple(&[n(1), n(2)]), h.tuple(&[n(1), n(3)]));
        assert!(differ_early(&h, one_two, one_three));
        let (typed_one, typed_two) = (h.tuple(&[typed, n(1)]), h.tuple(&[Handle::TRUE, n(2)]));
        assert!(!differ_early(&h, typed_one, typed_two));
        assert!(early >= 18, "{early}");
    }

    fn original_guard_set(heap: &Heap, elems: &[Handle]) -> Result<(), Error> {
        if elems.len() < 2 {
            return Ok(());
        }
        let ok = elems
            .iter()
            .try_fold(Shape::Hole, |acc, &h| unify(acc, shape(heap, h)?))
            .is_some();
        if ok {
            Ok(())
        } else if heap.store().semantics().tlc_comparisons {
            Err(guard_refusal("a set of values of different shapes"))
        } else {
            Err(Error::unsupported(
                "a set of values of different shapes: TLC's checked normalization may fail (C1, C2; the exact comparison order is not built)",
            ))
        }
    }

    #[test]
    fn scalar_function_proofs_preserve_original_guards_in_both_profiles() {
        for semantics in [crate::Semantics::default(), crate::Semantics::tlc()] {
            let store = Arc::new(Store::with_semantics(true, semantics));
            let mut h = Heap::new(store, false, false);
            let mut values = shape_values(&mut h);
            let one = Handle::int(1).unwrap();
            let three = Handle::int(3).unwrap();
            let text = h.string("a").unwrap();
            values.extend([
                h.tuple_literal(&[one, Handle::TRUE, text]),
                h.tuple(&[three, Handle::FALSE, text]),
                h.fcn_sorted(&[one, three], &[Handle::TRUE, one]),
                h.fcn_sorted(&[one, three], &[Handle::FALSE, three]),
                h.fcn_sorted(&[one, Handle::int(4).unwrap()], &[Handle::TRUE, one]),
                h.set_enum(&[one, Handle::TRUE, one]),
            ]);
            let persistent: Vec<_> = values.iter().map(|&v| h.intern_exact(v).unwrap()).collect();
            values.extend(persistent);
            let mut proved = 0;
            for &a in &values {
                for &b in &values {
                    let pair = [a, b];
                    if scalar_function_shapes(&h, a, &[b]) {
                        proved += 1;
                        assert_eq!(shape(&h, a), shape(&h, b));
                        assert!(original_guard_set(&h, &pair).is_ok());
                    }
                    assert_eq!(guard_set(&h, &pair), original_guard_set(&h, &pair));
                    assert_eq!(
                        guard_member(&h, a, &[b]),
                        original_guard_member(&h, a, &[b])
                    );
                    let expected = if !semantics.tlc_comparisons
                        || shape(&h, a)
                            .is_some_and(|s| shape(&h, b).and_then(|t| unify(s, t)).is_some())
                    {
                        Ok(())
                    } else {
                        Err(guard_refusal(
                            "an equality between values of different shapes",
                        ))
                    };
                    assert_eq!(guard_equals(&h, a, b), expected);
                }
            }
            assert!(proved > 20, "exercise successful proofs: {proved}");
            assert!(!h.poisoned());
        }
    }

    #[test]
    fn scalar_function_proof_bounds_work_and_checks_every_field_and_member() {
        let store = Arc::new(Store::with_semantics(true, crate::Semantics::tlc()));
        let mut h = Heap::new(store, false, false);
        let one = Handle::int(1).unwrap();
        let text = h.string("owned").unwrap();
        let a = h.tuple(&[one, Handle::TRUE, text]);
        let b = h.tuple(&[Handle::int(2).unwrap(), Handle::FALSE, text]);
        assert!(scalar_function_shapes(&h, a, &[b, a]));
        let wrong = h.tuple(&[one, Handle::TRUE, one]);
        assert!(!scalar_function_shapes(&h, a, &[b, wrong]));
        assert_eq!(
            guard_set(&h, &[a, b, wrong]),
            original_guard_set(&h, &[a, b, wrong])
        );
        let raw = h.set_enum(&[one, Handle::TRUE]);
        let nested = h.tuple(&[raw]);
        assert!(!scalar_function_shapes(&h, nested, &[nested]));
        assert!(guard_set(&h, &[nested, nested]).is_err());
        let unknown = h.tuple(&[Handle::string(u32::MAX)]);
        assert!(!scalar_function_shapes(&h, unknown, &[unknown]));
        let large = h.tuple(&[one; 64]);
        assert!(!scalar_function_shapes(&h, large, &[large]));
        assert_eq!(
            guard_set(&h, &[large, large]),
            original_guard_set(&h, &[large, large])
        );
        assert!(!scalar_function_shapes(&h, a, &[b; 16]));
        assert_eq!(
            guard_member(&h, a, &[b; 16]),
            original_guard_member(&h, a, &[b; 16])
        );
        // A shared invalid canonical subtree also cannot acquire a proof.
        let invalid = h.set_from(&mut vec![one, Handle::TRUE]);
        let invalid = h.intern_exact(invalid).unwrap();
        let nested = h.tuple(&[invalid]);
        assert!(!scalar_function_shapes(&h, nested, &[nested]));
        assert!(guard_set(&h, &[nested, nested]).is_err());
        assert!(!h.poisoned());
    }

    #[test]
    fn scalar_function_proof_rejects_foreign_and_stale_handles() {
        let one = Handle::int(1).unwrap();
        let mut source = heap();
        let value = source.tuple(&[one]);
        let foreign = source.intern_exact(value).unwrap();
        let other = heap();
        assert!(!scalar_function_shapes(&other, foreign, &[foreign]));
        assert!(other.poisoned(), "the original ownership check is consumed");
        source.reset();
        assert!(!scalar_function_shapes(&source, value, &[value]));
        assert!(source.poisoned(), "the original stale check is consumed");
    }

    #[test]
    fn shape_join_regrouping_preserves_success_and_complete_constraints() {
        let mut h = heap();
        let shapes: Vec<_> = shape_values(&mut h)
            .iter()
            .filter_map(|&v| shape(&h, v))
            .collect();
        for a in &shapes {
            for b in &shapes {
                for c in &shapes {
                    let left = unify(a.clone(), b.clone()).and_then(|ab| unify(ab, c.clone()));
                    let right = unify(b.clone(), c.clone()).and_then(|bc| unify(a.clone(), bc));
                    assert_eq!(left, right, "{a:?}; {b:?}; {c:?}");
                }
            }
        }
    }

    #[test]
    fn tuple_proof_successes_match_the_original_guard_for_valid_witnesses() {
        let store = Arc::new(Store::with_semantics(true, crate::Semantics::tlc()));
        let mut h = Heap::new(store, false, false);
        let mut values = shape_values(&mut h);
        let persistent: Vec<_> = values.iter().map(|&v| h.intern_exact(v).unwrap()).collect();
        values.extend(persistent);
        let mut proved = 0;
        let mut checked = 0;
        for &witness in &values {
            if shape(&h, witness).is_none() {
                continue;
            }
            for &query in &values {
                checked += 1;
                if tuple_proof(&h, query, witness) {
                    proved += 1;
                    assert!(
                        original_guard_member(&h, query, &[witness]).is_ok(),
                        "invalid success for {query:?}, {witness:?}"
                    );
                    assert!(
                        unify(shape(&h, query).unwrap(), shape(&h, witness).unwrap()).is_some()
                    );
                }
            }
        }
        assert!(proved > 0);
        assert!(proved < checked, "unknown cases must retain the old guard");
        eprintln!("tuple proof coverage: {proved} successes / {checked} valid-witness pairs");
    }

    #[test]
    fn tuple_proof_covers_sailfish_vertex_and_edge_shapes() {
        let store = Arc::new(Store::with_semantics(true, crate::Semantics::tlc()));
        let mut h = Heap::new(store, false, false);
        let genesis = h.tuple(&[]);
        let mut vertices = vec![genesis];
        for name in ["n1", "n2", "n3"] {
            let node = Handle::model(h.store().strings().intern(name).unwrap());
            for round in 1..=5 {
                vertices.push(h.tuple(&[node, Handle::int(round).unwrap()]));
            }
        }
        let witness = vertices[1];
        let edge_witness = h.tuple(&[witness, witness]);
        let mut proved = 0;
        for &query in &vertices {
            assert!(tuple_proof(&h, query, witness));
            assert!(original_guard_member(&h, query, &[witness]).is_ok());
            proved += 1;
        }
        for &source in &vertices[1..] {
            for &target in &vertices {
                let query = h.tuple(&[source, target]);
                assert!(tuple_proof(&h, query, edge_witness));
                assert!(original_guard_member(&h, query, &[edge_witness]).is_ok());
                proved += 1;
            }
        }
        assert_eq!(proved, 256);
        eprintln!("Sailfish-shaped tuple proof coverage: {proved} successes / 256 pairs");
    }

    #[test]
    fn tuple_proof_leaves_domains_and_holes_do_not_hide_refusals() {
        let store = Arc::new(Store::with_semantics(true, crate::Semantics::tlc()));
        let mut h = Heap::new(store, false, false);
        let one = Handle::int(1).unwrap();
        let two = Handle::int(2).unwrap();
        let text = h.string("a").unwrap();
        let untyped = Handle::model(h.store().strings().intern("u").unwrap());
        let typed_a = Handle::model(h.store().strings().intern("A_x").unwrap());
        let typed_b = Handle::model(h.store().strings().intern("B_x").unwrap());
        assert!(tuple_proof(&h, typed_a, untyped));
        assert!(tuple_proof(&h, untyped, typed_a));
        assert!(!tuple_proof(&h, typed_a, typed_b));
        assert!(!tuple_proof(&h, typed_a, one));
        assert!(!tuple_proof(&h, one, typed_a));
        assert!(!tuple_proof(&h, Handle::TRUE, one));
        assert!(!tuple_proof(&h, one, text));
        let invalid = h.set_from(&mut vec![one, text]);
        let empty = h.tuple(&[]);
        let witness = h.tuple(&[one]);
        let query = h.tuple(&[two]);
        assert!(tuple_proof(&h, query, witness));
        assert!(tuple_proof(&h, empty, witness));
        assert!(!tuple_proof(&h, query, empty));
        let different_domain = h.int_fcn(0, &[one]);
        assert!(!tuple_proof(&h, different_domain, witness));
        let invalid_extra_position = h.tuple(&[one, invalid]);
        assert!(!tuple_proof(&h, invalid_extra_position, witness));
        assert!(original_guard_member(&h, invalid_extra_position, &[witness]).is_err());
        let record = h.record(&[text], &[one]);
        assert!(!tuple_proof(&h, empty, record));
        let hole_witness = h.tuple(&[untyped]);
        let invalid_query = h.tuple(&[invalid]);
        assert!(!tuple_proof(&h, invalid_query, hole_witness));
        assert!(original_guard_member(&h, invalid_query, &[hole_witness]).is_err());
        let nested_query = h.tuple(&[query]);
        assert!(tuple_proof(&h, nested_query, hole_witness));
    }

    #[test]
    fn uncertified_shared_invalid_subtrees_cannot_use_tuple_identity_proofs() {
        let store = Arc::new(Store::with_semantics(true, crate::Semantics::tlc()));
        let mut h = Heap::new(store, false, false);
        let one = Handle::int(1).unwrap();
        let two = Handle::int(2).unwrap();
        let text = h.string("a").unwrap();
        let invalid = h.set_from(&mut vec![one, text]);
        let invalid = h.intern_exact(invalid).unwrap();
        let witness = h.tuple(&[invalid, one]);
        let set = h.set_from(&mut vec![witness]);
        let set = h.intern_exact(set).unwrap();
        let query = h.tuple(&[invalid, two]);
        let elems = h.view(set).data;
        let expected = original_miss(&h, query, elems);
        assert!(expected.is_err());
        let mut memo = crate::memo::Memo::new(&[]);
        memo.reserve_members(true);
        for _ in 0..2 {
            assert_eq!(miss_cached(&h, &mut memo, query, set, elems), expected);
            assert_eq!(memo.member_witness(h.store(), set), None);
        }
        assert!(!h.poisoned());
    }

    #[test]
    fn exact_witnesses_handle_genesis_positions_and_reject_partial_constraints() {
        let store = Arc::new(Store::with_semantics(true, crate::Semantics::tlc()));
        let mut h = Heap::new(store, false, false);
        let one = Handle::int(1).unwrap();
        let u = Handle::model(h.store().strings().intern("u").unwrap());
        let genesis = h.tuple(&[]);
        let genesis = h.intern_exact(genesis).unwrap();
        let vertex = h.tuple(&[u, one]);
        let vertex = h.intern_exact(vertex).unwrap();
        for elems in [[genesis, vertex], [vertex, genesis]] {
            assert_eq!(member_witness(&h, &elems), Some(vertex));
        }
        assert_eq!(
            member_witness(&h, &[genesis, vertex, genesis]),
            Some(vertex)
        );
        let left = h.tuple(&[one, u]);
        let left = h.intern_exact(left).unwrap();
        let right = h.tuple(&[u, one]);
        let right = h.intern_exact(right).unwrap();
        assert_eq!(member_witness(&h, &[left, right]), None);
        let query = h.tuple(&[one, Handle::TRUE]);
        assert!(original_guard_member(&h, query, &[right]).is_err());
        assert!(original_guard_member(&h, query, &[left]).is_ok());
        assert!(original_guard_member(&h, query, &[left, right]).is_err());
        // A kind-only or merely compatible witness would hide the failure.
        assert_eq!(h.view(left).kind, h.view(right).kind);
        assert_eq!(member_witness(&h, &[genesis, left, right]), None);
    }

    #[test]
    fn cold_and_warm_membership_certificates_match_the_full_miss() {
        for hashcons in [true, false] {
            let store = Arc::new(Store::with_semantics(hashcons, crate::Semantics::tlc()));
            let mut h = Heap::new(store, false, false);
            let mut probes = shape_values(&mut h);
            let exact: Vec<_> = probes.iter().map(|&v| h.intern_exact(v).unwrap()).collect();
            probes.extend(exact.iter().copied());
            let mut memo = crate::memo::Memo::new(&[]);
            memo.set_cap(512);
            memo.reserve_members(true);
            let mut admitted = 0;
            for &a in &exact {
                for &b in &exact {
                    let set = h.set_from(&mut vec![a, b]);
                    let set = h.intern_exact(set).unwrap();
                    let elems = h.view(set).data;
                    for &x in &probes {
                        memo.clear();
                        let expected = original_miss(&h, x, elems);
                        assert_eq!(miss_cached(&h, &mut memo, x, set, elems), expected);
                        assert_eq!(miss_cached(&h, &mut memo, x, set, elems), expected);
                        admitted += usize::from(memo.member_witness(h.store(), set).is_some());
                    }
                }
            }
            assert!(admitted > 0, "exercise hits, not only the fallback");
            assert!(!h.poisoned());
        }
    }

    #[test]
    fn lazy_queries_preserve_cold_refusals_and_failed_warm_proofs() {
        let store = Arc::new(Store::with_semantics(true, crate::Semantics::tlc()));
        let mut h = Heap::new(store, false, false);
        let one = Handle::int(1).unwrap();
        let two = Handle::int(2).unwrap();
        let vertex = h.tuple(&[one]);
        let set = h.set_from(&mut vec![vertex]);
        let set = h.intern_exact(set).unwrap();
        let domain = h.interval(1, 2);
        let lambda = h.lambda(0, domain, &[]);
        let predicate = h.set_pred(0, domain, &[]);
        let persistent_lambda = h.intern_const(lambda).unwrap();
        let persistent_predicate = h.intern_const(predicate).unwrap();
        for query in [lambda, predicate, persistent_lambda, persistent_predicate] {
            let mut memo = crate::memo::Memo::new(&[]);
            memo.reserve_members(true);
            let elems = h.view(set).data;
            let expected = original_miss(&h, query, elems);
            assert!(expected.is_err());
            assert_eq!(miss_cached(&h, &mut memo, query, set, elems), expected);
            assert_eq!(memo.bytes(), 0, "a refusal does not admit a certificate");
            let compatible = h.tuple(&[two]);
            let elems = h.view(set).data;
            assert_eq!(miss_cached(&h, &mut memo, compatible, set, elems), Ok(()));
            assert!(memo.member_witness(h.store(), set).is_some());
            assert_eq!(miss_cached(&h, &mut memo, query, set, elems), expected);
        }
        assert!(!h.poisoned(), "comparison proofs do not force lazy values");
    }

    #[test]
    fn model_values_follow_tlcs_rules() {
        let h = heap();
        let mv = |t: &str| Handle::model(h.store().strings().intern(t).unwrap());
        let (u, v, ta, tb, sb) = (mv("u"), mv("v"), mv("t_a"), mv("t_b"), mv("s_b"));
        let one = Handle::int(1).unwrap();
        assert_eq!(mv_type(&h, u), None);
        assert_eq!(mv_type(&h, ta), Some(u16::from(b't')));
        assert_eq!(mv_type(&h, mv("t_")), None, "two units are untyped");
        assert!(!equals(&h, u, v).unwrap());
        assert!(!equals(&h, u, one).unwrap(), "untyped: unequal, no error");
        assert!(!equals(&h, one, u).unwrap());
        assert!(!equals(&h, ta, tb).unwrap());
        assert!(!equals(&h, ta, u).unwrap());
        assert!(equals(&h, ta, one).is_err());
        assert!(equals(&h, ta, sb).is_err(), "different types");
        assert!(check_set(&h, &[u, one]).is_ok());
        assert!(check_set(&h, &[ta, one]).is_err());
        assert!(check_set(&h, &[sb, ta]).is_err());
        assert!(miss(&h, u, &[one]).is_ok());
        assert!(miss(&h, one, &[u]).is_ok());
        assert!(miss(&h, ta, &[one]).is_err());
        assert!(h.cmp(u, Handle::FALSE).is_lt(), "model values sort first");
    }

    #[test]
    fn different_classes_are_an_error_and_same_classes_compare() {
        let mut h = heap();
        let one = Handle::int(1).unwrap();
        let a = h.string("a").unwrap();
        let s = h.set_from(&mut vec![one]);
        let t = h.tuple(&[one]);
        assert!(equals(&h, one, a).is_err());
        // Foundation (ADR 0172, owner ruling 3): `{1} = 1` is FALSE.
        assert!(!equals(&h, s, one).unwrap());
        assert!(equals(&h, t, s).is_err());
        assert_eq!(
            equals(&h, one, a).unwrap_err().tlc(),
            Some(crate::TlcClass::GENERAL)
        );
        assert!(equals(&h, Handle::TRUE, one).is_err());
        assert!(equals(&h, one, one).unwrap());
        let sa = h.set_from(&mut vec![a]);
        // `{1} = {"a"}` holds iff `1 = "a"`, which TLA+ leaves open.
        let open = equals(&h, s, sa).unwrap_err();
        assert!(
            open.message().starts_with("unspecified-value: "),
            "{open:?}"
        );
    }

    #[test]
    fn a_miss_against_another_scalar_class_is_an_error() {
        let mut h = heap();
        let (one, two) = (Handle::int(1).unwrap(), Handle::int(2).unwrap());
        let a = h.string("a").unwrap();
        let s = h.set_from(&mut vec![one]);
        assert!(miss(&h, a, &[one, two]).is_err());
        assert!(miss(&h, s, &[one, two]).is_err());
        assert!(miss(&h, Handle::int(3).unwrap(), &[one, two]).is_ok());
        // Foundation: 1 is not `{1}`.
        assert!(miss(&h, one, &[s]).is_ok());
        let t = h.tuple(&[one]);
        // Whether `<<1>>` is `{1}` is left open by TLA+.
        assert!(miss(&h, t, &[s]).is_err());
        assert!(miss(&h, a, &[]).is_ok());
    }

    #[test]
    fn tlc_comparisons_refuse_shapes_tlc_could_fail_on() {
        let store = Arc::new(Store::with_semantics(true, crate::Semantics::tlc()));
        let mut h = Heap::new(store, false, false);
        let one = Handle::int(1).unwrap();
        let a = h.string("a").unwrap();
        let t = h.tuple(&[one]);
        let t2 = h.tuple(&[one, one]);
        let r = h.fcn_sorted(&[a], &[one]);
        let ra = h.fcn_sorted(&[a], &[a]);
        assert!(!equals(&h, t, t2).unwrap(), "tuples of any length compare");
        assert!(
            equals(&h, t, r).is_err(),
            "a tuple with a record is refused"
        );
        assert!(equals(&h, r, ra).is_err(), "a field of another class");
        let s1 = h.set_from(&mut vec![one]);
        let sa = h.set_from(&mut vec![a]);
        assert!(equals(&h, s1, sa).is_err(), "TLC compares 1 with \"a\"");
        let empty = h.set_from(&mut vec![]);
        assert!(!equals(&h, s1, empty).unwrap());
        assert!(check_set(&h, &[t, t2]).is_ok());
        let mut v = vec![s1, sa];
        let ss = h.set_from(&mut v);
        let elems = h.view(ss).data.to_vec();
        assert!(
            check_set(&h, &elems).is_err(),
            "{{1}} and {{\"a\"}} in one set"
        );
        assert!(miss(&h, t2, &[t]).is_ok());
        assert!(miss(&h, r, &[t]).is_err());
        // The default profile answers by D-009.
        let mut d = heap();
        let one = Handle::int(1).unwrap();
        let a = d.string("a").unwrap();
        let t = d.tuple(&[one]);
        let r = d.fcn_sorted(&[a], &[one]);
        // ADR 0172: `<<1>> = [a |-> 1]` holds iff `1 = "a"`.
        let open = equals(&d, t, r).unwrap_err();
        assert!(
            open.message().starts_with("unspecified-value: "),
            "{open:?}"
        );
        let s1 = d.set_from(&mut vec![one]);
        let sa = d.set_from(&mut vec![a]);
        assert!(equals(&d, s1, sa).is_err());
        let b = d.string("b").unwrap();
        let r2 = d.fcn_sorted(&[a, b], &[one, one]);
        assert!(!equals(&d, t, r2).unwrap(), "domain sizes differ");
    }

    #[test]
    fn compound_set_normalization_is_guarded_in_both_profiles() {
        for semantics in [crate::Semantics::default(), crate::Semantics::tlc()] {
            let store = Arc::new(Store::with_semantics(true, semantics));
            let mut h = Heap::new(store, false, false);
            let one = Handle::int(1).unwrap();
            let two = Handle::int(2).unwrap();
            let yes = Handle::bool(true);
            let field = h.string("a").unwrap();
            let t = h.tuple(&[one, one]);
            let other = h.tuple(&[yes, two]);
            let later = h.tuple(&[one, yes]);
            let r = h.fcn_sorted(&[field], &[one]);
            let rb = h.fcn_sorted(&[field], &[yes]);
            let s = h.set_from(&mut vec![one]);
            let sb = h.set_from(&mut vec![yes]);
            for pair in [[t, other], [t, later], [r, rb], [s, sb]] {
                let set = h.set_from(&mut pair.to_vec());
                let err = check_set(&h, h.view(set).data).unwrap_err();
                assert_eq!(err.kind(), crate::ErrorKind::Unsupported);
            }
            let compatible = h.tuple(&[two, two]);
            let set = h.set_from(&mut vec![t, compatible]);
            assert!(check_set(&h, h.view(set).data).is_ok());
        }
    }

    #[test]
    fn streaming_shape_constraints_match_the_original_guard() {
        let mut h = heap();
        let (one, two, three) = (
            Handle::int(1).unwrap(),
            Handle::int(2).unwrap(),
            Handle::int(3).unwrap(),
        );
        let (a, b) = (h.string("a").unwrap(), h.string("b").unwrap());
        let mv = |name| Handle::model(h.store().strings().intern(name).unwrap());
        let mut values = vec![
            Handle::TRUE,
            Handle::FALSE,
            one,
            two,
            a,
            b,
            mv("u"),
            mv("v"),
            mv("t_a"),
            mv("t_b"),
            mv("s_c"),
            h.int_from_i64(i64::MAX),
            h.tuple(&[]),
            h.tuple(&[one]),
            h.tuple(&[one, a]),
            h.int_fcn(-2, &[one, a]),
            h.fcn_sorted(&[one, three], &[one, a]),
            h.record(&[a], &[one]),
            h.record(&[a, b], &[one, a]),
            h.fcn_sorted(&[Handle::FALSE, Handle::TRUE], &[one, two]),
            h.fcn_sorted(&[one, a], &[one, two]),
            h.set_from(&mut vec![]),
            h.set_from(&mut vec![one, a]),
            h.interval(1, 3),
            h.set_enum(&[one, two]),
            h.symbolic(Kind::Nat, 0, &[]),
            h.symbolic(Kind::SeqSet, 0, &[one]),
        ];
        // Include nested disagreements, empty holes, different tuple lengths,
        // record fields and generic-function domains, and exact persistent
        // copies alongside transient values and literal views.
        for _ in 0..2 {
            let previous = values.clone();
            for &v in &previous {
                values.push(h.tuple(&[v]));
                values.push(h.record(&[a], &[v]));
                values.push(h.set_from(&mut vec![v]));
            }
        }
        let exact: Vec<_> = values.iter().map(|&v| h.intern_exact(v).unwrap()).collect();
        values.extend(exact);
        let original = |items: &[Handle]| {
            items
                .iter()
                .try_fold(Shape::Hole, |acc, &v| unify(acc, shape(&h, v)?))
        };
        let streaming = |items: &[Handle]| {
            let mut acc = Shape::Hole;
            for &v in items {
                include_shape(&h, &mut acc, v)?;
            }
            Some(acc)
        };
        for &a in &values {
            for &b in &values {
                assert_eq!(streaming(&[a, b]), original(&[a, b]), "{a:?}, {b:?}");
            }
        }
        // Longer input orders exercise partial unification and late refusals.
        let mut seed = 0x588_593_u64;
        for _ in 0..4096 {
            let mut items = Vec::new();
            for _ in 0..5 {
                seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                let index = usize::try_from(seed >> 32).unwrap() % values.len();
                items.push(values[index]);
            }
            assert_eq!(streaming(&items), original(&items), "{items:?}");
        }
    }

    #[test]
    fn mixed_sets_are_refused() {
        let mut h = heap();
        let one = Handle::int(1).unwrap();
        let a = h.string("a").unwrap();
        let mut v = vec![one, a];
        let s = h.set_from(&mut v);
        let elems = h.view(s).data.to_vec();
        assert!(check_set(&h, &elems).is_err());
        let t = h.tuple(&[one]);
        let r = h.fcn_sorted(&[a], &[one]);
        let mut v = vec![t, r];
        let s = h.set_from(&mut v);
        let elems = h.view(s).data.to_vec();
        assert!(check_set(&h, &elems).is_err());
        let t2 = h.tuple(&[one, one]);
        let mut v = vec![t, t2];
        let s = h.set_from(&mut v);
        let elems = h.view(s).data.to_vec();
        assert!(check_set(&h, &elems).is_ok());
    }

    #[test]
    fn a_settled_union_is_one_check_identity_settles() {
        let mut h = heap();
        let int = |n| Handle::int(n).unwrap();
        let (one, two) = (int(1), int(2));
        let text = h.string("s").unwrap();
        let [ka, kb] = ["a", "b"].map(|k| h.string(k).unwrap());
        let mv = |h: &Heap, name| Handle::model(h.store().strings().intern(name).unwrap());
        let (u, typed) = (mv(&h, "u"), mv(&h, "A_x"));
        let inner = h.set_from(&mut vec![one]);
        let pool = [
            h.record(&[ka], &[one]),
            h.record(&[ka], &[text]),
            h.record(&[ka], &[u]),
            h.record(&[ka, kb], &[one, two]),
            h.record(&[ka, kb], &[u, text]),
            h.tuple(&[one]),
            h.tuple(&[text]),
            h.tuple(&[u, one, two]),
            h.tuple(&[one, two]),
            h.fcn_sorted(&[two], &[one]),
            h.tuple(&[typed]),
            h.tuple(&[inner]),
            h.tuple(&[Handle::TRUE]),
        ];
        let mut memo = UnionMemo::default();
        let mut settled = 0;
        for (i, &a) in pool.iter().enumerate() {
            for &b in &pool[i + 1..] {
                for &c in &pool {
                    let x = h.set_from(&mut vec![a, b]);
                    let y = h.set_from(&mut vec![c]);
                    if !x.is_compound() || !y.is_compound() || h.view(x).len() < 2 {
                        continue;
                    }
                    let mut grown = Groups::of(&h, h.view(x).data);
                    let admitted = grown.as_ref().is_some_and(|g| g.admits(&h, c));
                    let grown = grown.as_mut().is_some_and(|g| g.include(&h, c).is_some());
                    assert_eq!(admitted, grown, "{}", show_set(&h, &[a, b, c]));
                    if !union_settled(&h, &mut memo, x, y) {
                        continue;
                    }
                    settled += 1;
                    let union = h.set_from(&mut vec![a, b, c]);
                    let elems = h.view(union).data.to_vec();
                    assert!(
                        matches!(check_identity(&h, &elems), Ok(None)),
                        "{}",
                        show_set(&h, &elems)
                    );
                }
            }
        }
        assert!(settled > 0);
        let set = |h: &mut Heap, v: &[Handle]| h.set_from(&mut v.to_vec());
        // Message records of two shapes, and the tuples and records of a
        // vote set, are settled.
        let (r1, r2) = (pool[0], pool[3]);
        let (x, y) = (set(&mut h, &[r1, pool[2]]), set(&mut h, &[r2]));
        assert!(union_settled(&h, &mut memo, x, y));
        let (x, y) = (set(&mut h, &[pool[7], r1]), set(&mut h, &[pool[4]]));
        assert!(union_settled(&h, &mut memo, x, y));
        // A stored operand's summary is kept, past more stored sets than
        // the memo holds.
        let stored: Vec<Handle> = (0..12)
            .map(|n| {
                let r = h.record(&[ka], &[int(n)]);
                let s = set(&mut h, &[r, pool[3]]);
                h.intern(s).unwrap()
            })
            .collect();
        assert!(stored.iter().all(|s| s.is_persistent()));
        let (fits, clash) = (set(&mut h, &[pool[2]]), set(&mut h, &[pool[4]]));
        for _ in 0..2 {
            for &s in &stored {
                assert!(union_settled(&h, &mut memo, s, fits));
                assert!(union_settled(&h, &mut memo, fits, s));
                assert!(!union_settled(&h, &mut memo, s, clash));
            }
        }
        // A stored set rebuilt with one more element is another handle,
        // summarized on its own.
        let mut grown = h.view(stored[0]).data.to_vec();
        grown.push(pool[4]);
        let rebuilt = h.set_from(&mut grown);
        let rebuilt = h.intern(rebuilt).unwrap();
        assert!(rebuilt.is_persistent() && rebuilt != stored[0]);
        assert!(!union_settled(&h, &mut memo, rebuilt, fits));
        assert!(union_settled(&h, &mut memo, stored[0], fits));
        let pair = set(&mut h, &[pool[2], pool[7]]);
        let clashing_pair = set(&mut h, &[pool[2], pool[4]]);
        assert!(union_settled(&h, &mut memo, stored[0], pair));
        assert!(!union_settled(&h, &mut memo, stored[0], clashing_pair));
        // A tuple and a record of one size, a key holding two kinds, a
        // typed model value and a nested set are left to the full check.
        for (a, b) in [
            (pool[8], pool[3]),
            (pool[5], pool[6]),
            (pool[0], pool[1]),
            (pool[5], pool[10]),
            (pool[5], pool[11]),
            (pool[5], pool[12]),
        ] {
            let (x, y) = (set(&mut h, &[a, pool[9]]), set(&mut h, &[b]));
            assert!(
                !union_settled(&h, &mut memo, x, y),
                "{}",
                show_set(&h, &[a, b])
            );
        }
    }
}
