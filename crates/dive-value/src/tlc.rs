//! TLC's checked comparison, equality and membership.
//!
//! These are ports of `compareTo`, `equals` and `member` of the classes in
//! `tlc2.value.impl` (and `tlc2.module.Naturals`, `Integers`, `Strings`,
//! `Sequences`), tlaplus `94d0c50`. They raise the errors TLC raises, with TLC's
//! messages. TLC dispatches on the class of the left operand (`this`); so do these
//! functions, mapping dive's representation to TLC's class:
//!
//! | dive | TLC |
//! |---|---|
//! | enumerated set | `SetEnumValue` |
//! | `a..b` | `IntervalValue` |
//! | `SUBSET S` | `SubsetValue` |
//! | `[S -> T]` | `SetOfFcnsValue` |
//! | `[a : S]` | `SetOfRcdsValue` |
//! | `S \X T` | `SetOfTuplesValue` |
//! | `Nat`, `Int`, `STRING`, `Seq(S)` | `UserValue` |
//! | tuple | `TupleValue` |
//! | record literal (`[f \|-> e]`, elements of `[f : S]`) | `RecordValue` |
//! | function with a string domain (`:>`, `@@`, `[x \in S \|-> e]`) | `FcnRcdValue` with an explicit domain |
//! | general function | `FcnRcdValue` with an explicit domain |

#![allow(
    clippy::many_single_char_names,
    reason = "ports keep short operand names (a, b, s, t, x, y)"
)]

use std::borrow::Cow;
use std::cmp::Ordering;
use std::sync::Arc;

use crate::atom::Atom;
use crate::ctx::Ctx;
use crate::depth::Guard;
use crate::error::{ErrorKind, Result, ValueError};
use crate::int::Int;
use crate::print::{brief, describe, to_tlc_string_lenient};
use crate::stream::elems_in;
use crate::value::{Fcn, FcnRepr, Set, SetRepr, Value};
use crate::walk::{Both, Question, once, pair};

/// `Values.ppr(v.toString())`.
fn p(v: &Value, ctx: Ctx) -> String {
    describe(v, ctx)
}

fn fail(msg: String) -> ValueError {
    ValueError::new(ErrorKind::Incomparable, msg)
}

fn fail_member(msg: String) -> ValueError {
    ValueError::new(ErrorKind::Membership, msg)
}

/// TLC's `UserValue` objects.
#[derive(Clone, Copy, PartialEq, Eq)]
enum User {
    Nat,
    Int,
    Strings,
    Seq,
}

fn user_of(s: &Set) -> Option<User> {
    match s.repr() {
        SetRepr::Nat => Some(User::Nat),
        SetRepr::Int => Some(User::Int),
        SetRepr::Strings => Some(User::Strings),
        SetRepr::Seq(_) => Some(User::Seq),
        _ => None,
    }
}

fn user_name(u: User, v: &Value, ctx: Ctx) -> String {
    match u {
        User::Nat => "Nat".to_owned(),
        User::Int => "Int".to_owned(),
        User::Strings => "STRING".to_owned(),
        User::Seq => p(v, ctx),
    }
}

/// `ModelValue.modelValueCompareTo`: `mv` is the right operand of a non-model `this`.
fn mv_compare_rev(mv: &Atom, mv_val: &Value, this: &Value, ctx: Ctx) -> Result<Ordering> {
    if mv.mv_type().is_some() {
        return Err(fail(format!(
            "Attempted to compare the typed model value {} and the non-model value\n{}",
            p(mv_val, ctx),
            p(this, ctx)
        )));
    }
    Ok(Ordering::Greater)
}

/// `ModelValue.modelValueEquals`.
fn mv_equals_rev(mv: &Atom, mv_val: &Value, this: &Value, ctx: Ctx) -> Result<bool> {
    if mv.mv_type().is_some() {
        return Err(fail(format!(
            "Attempted to check equality of the typed model value {} and the non-model value\n{}",
            p(mv_val, ctx),
            p(this, ctx)
        )));
    }
    Ok(false)
}

/// `ModelValue.modelValueMember`.
fn mv_member(mv: &Atom, mv_val: &Value, set: &Value, ctx: Ctx) -> Result<bool> {
    if mv.mv_type().is_some() {
        return Err(fail_member(format!(
            "Attempted to check if the typed model value {} is an element of\n{}",
            p(mv_val, ctx),
            p(set, ctx)
        )));
    }
    Ok(false)
}

/// `Value.toSetEnum()`: the normalized elements of a finite set, or `None` for
/// non-sets and `UserValue`s.
fn to_set_enum(v: &Value, ctx: Ctx) -> Result<Option<Arc<[Value]>>> {
    match v {
        Value::Set(s) if user_of(s).is_none() => elems_in(s, ctx, true).map(Some),
        _ => Ok(None),
    }
}

fn enum_value(elems: &Arc<[Value]>, ctx: Ctx) -> Value {
    Value::Set(Set::from_sorted(ctx.order, elems.to_vec()))
}

/// A view of a function as TLC's `FcnRcdValue`: interval domain `1..n` or explicit
/// (sorted in the context's order).
enum FcnView<'a> {
    Intv(&'a [Value]),
    Array(crate::function_domain::OrderedFcn<'a>),
}

impl FcnView<'_> {
    fn len(&self) -> usize {
        match self {
            FcnView::Intv(v) => v.len(),
            FcnView::Array(p) => p.len(),
        }
    }
    fn value(&self, i: usize) -> &Value {
        match self {
            FcnView::Intv(v) => &v[i],
            FcnView::Array(p) => p.value(i),
        }
    }
}

/// `Value.toFcnRcd()`.
fn to_fcn(v: &Value, ctx: Ctx) -> Option<FcnView<'_>> {
    match v {
        Value::Fcn(f) => Some(match &f.0.repr {
            FcnRepr::Tuple(e) => FcnView::Intv(e),
            _ => FcnView::Array(crate::function_domain::OrderedFcn::new(f, ctx.order)),
        }),
        _ => None,
    }
}

/// `Value.toTuple()`: tuples, and the (impossible in dive) records with no field.
fn to_tuple(v: &Value) -> Option<&[Value]> {
    match v {
        Value::Fcn(f) => f.as_tuple(),
        _ => None,
    }
}

/// `Value.toRcd()`: records (literal or not), and the empty tuple as the empty
/// record, with fields sorted in the context's order.
fn to_rcd(v: &Value, ctx: Ctx) -> Option<Cow<'_, [(Atom, Value)]>> {
    match v {
        Value::Fcn(f) => match &f.0.repr {
            FcnRepr::Record(fs) if f.order() == ctx.order => Some(Cow::Borrowed(fs)),
            FcnRepr::Record(fs) => {
                let mut v = fs.to_vec();
                v.sort_by(|a, b| a.0.cmp_with(&b.0, ctx.order));
                Some(Cow::Owned(v))
            }
            FcnRepr::Tuple(e) if e.is_empty() => Some(Cow::Borrowed(&[])),
            _ => None,
        },
        _ => None,
    }
}

fn idx_value(i: usize) -> Int {
    Int::Small(i64::try_from(i).unwrap_or(i64::MAX) + 1)
}

/// TLC's `a.compareTo(b)`.
///
/// # Errors
/// The error TLC raises when it refuses to compare the two values.
pub fn compare(a: &Value, b: &Value, ctx: Ctx) -> Result<Ordering> {
    match a {
        Value::Bool(x) => match b {
            Value::Bool(y) => Ok(x.cmp(y)),
            Value::Model(m) => mv_compare_rev(m, b, a, ctx),
            _ => Err(fail(format!(
                "Attempted to compare boolean {} with non-boolean:\n{}",
                p(a, ctx),
                p(b, ctx)
            ))),
        },
        Value::Int(_) | Value::BigInt(_) => match (a.as_int(), b.as_int()) {
            (Some(x), Some(y)) => Ok(x.cmp(&y)),
            _ => match b {
                Value::Model(m) => mv_compare_rev(m, b, a, ctx),
                _ => Err(fail(format!(
                    "Attempted to compare integer {} with non-integer:\n{}",
                    p(a, ctx),
                    p(b, ctx)
                ))),
            },
        },
        Value::Str(x) => match b {
            Value::Str(y) => Ok(x.cmp_with(y, ctx.order)),
            Value::Model(m) => mv_compare_rev(m, b, a, ctx),
            _ => Err(fail(format!(
                "Attempted to compare string {} with non-string:\n{}",
                p(a, ctx),
                p(b, ctx)
            ))),
        },
        Value::Model(x) => compare_mv(x, a, b, ctx),
        Value::Set(s) => {
            let _guard = Guard::enter()?;
            crate::stop::tick();
            pair(Both::Compare, ctx, (a, b), Ordering::Equal, || {
                compare_set(s, a, b, ctx)
            })
        }
        Value::Fcn(f) => {
            let _guard = Guard::enter()?;
            crate::stop::tick();
            pair(Both::Compare, ctx, (a, b), Ordering::Equal, || {
                compare_fcn(f, a, b, ctx)
            })
        }
    }
}

/// TLC's `compare(&Value::set_raw(elems), other)`, computed without building
/// or sorting that set: its elements are selected in normalized order only up
/// to the first difference. `other` is normalized exactly as `compare` would
/// normalize it. `None` when `other` is not an enumerable non-user set, so that
/// the caller must build the set and call [`compare`].
///
/// The caller must guarantee that `elems` are pairwise distinct and mutually
/// comparable ([`Value::elements_comparable`]): then normalizing the raw set
/// cannot fail and only sorts it by the total order, which is what the
/// selection follows.
///
/// # Errors
/// As [`compare`].
///
/// ```
/// use std::cmp::Ordering;
/// use dive_value::{Ctx, Value, tlc};
/// let ctx = Ctx::tlc();
/// let (one, two, three) = (Value::Int(1), Value::Int(2), Value::Int(3));
/// let other = Value::set_raw(vec![one.clone(), three.clone()], ctx);
/// assert_eq!(
///     tlc::compare_distinct_set(&[&two, &one], &other, ctx).unwrap(),
///     Some(Ordering::Less),
/// );
/// ```
pub fn compare_distinct_set(elems: &[&Value], other: &Value, ctx: Ctx) -> Result<Option<Ordering>> {
    let Value::Set(t) = other else {
        return Ok(None);
    };
    if user_of(t).is_some() {
        return Ok(None);
    }
    let _guard = Guard::enter()?;
    let theirs = elems_in(t, ctx, true)?;
    if elems.len() != theirs.len() {
        return Ok(Some(elems.len().cmp(&theirs.len())));
    }
    let mut next = 0usize;
    let decided = crate::order::for_each_sorted(elems, ctx.order, |x| {
        let y = theirs
            .get(next)
            .ok_or_else(|| ValueError::new(ErrorKind::Codec, "distinct set size mismatch"))?;
        next += 1;
        let c = compare(x, y, ctx)?;
        Ok((c != Ordering::Equal).then_some(c))
    })?;
    Ok(Some(decided.unwrap_or(Ordering::Equal)))
}

fn compare_mv(x: &Atom, a: &Value, b: &Value, ctx: Ctx) -> Result<Ordering> {
    match (x.mv_type(), b) {
        (None, Value::Model(y)) => Ok(x.cmp_with(y, ctx.order)),
        (None, _) => Ok(Ordering::Less),
        (Some(t), Value::Model(y)) => {
            if y.mv_type().is_none_or(|u| u == t) {
                Ok(x.cmp_with(y, ctx.order))
            } else {
                Err(fail(format!(
                    "Attempted to compare the differently-typed model values {} and {}",
                    p(a, ctx),
                    p(b, ctx)
                )))
            }
        }
        (Some(_), _) => Err(fail(format!(
            "Attempted to compare the typed model value {} and non-model value\n{}",
            p(a, ctx),
            p(b, ctx)
        ))),
    }
}

fn user_compare(u: User, a: &Value, b: &Value, ctx: Ctx) -> Result<Ordering> {
    let other = match b {
        Value::Set(t) => user_of(t).map(|v| (v, t)),
        _ => None,
    };
    let Some((v, t)) = other else {
        if matches!(b, Value::Model(_)) {
            return Ok(Ordering::Greater);
        }
        return Err(fail(format!(
            "Attempted to compare overridden value {} with non-overridden value:\n{}",
            p(a, ctx),
            p(b, ctx)
        )));
    };
    let module_err = || {
        ValueError::new(
            ErrorKind::ModuleCompare,
            format!(
                "Attempted to compare {} with the value\n{}",
                user_name(u, a, ctx),
                p(b, ctx)
            ),
        )
    };
    match (u, v) {
        (User::Nat, User::Nat) | (User::Int, User::Int) | (User::Strings, User::Strings) => {
            Ok(Ordering::Equal)
        }
        (User::Nat, User::Int) => Ok(Ordering::Less),
        (User::Int, User::Nat) => Ok(Ordering::Greater),
        (User::Seq, User::Seq) => match (a, t.repr()) {
            (Value::Set(s), SetRepr::Seq(r2)) => match s.repr() {
                SetRepr::Seq(r1) => compare(r1, r2, ctx),
                _ => Err(module_err()),
            },
            _ => Err(module_err()),
        },
        _ => Err(module_err()),
    }
}

fn compare_set(s: &Set, a: &Value, b: &Value, ctx: Ctx) -> Result<Ordering> {
    if let Some(u) = user_of(s) {
        return user_compare(u, a, b, ctx);
    }
    match (s.repr(), b) {
        (SetRepr::Interval(l1, h1), Value::Set(t)) => {
            if let SetRepr::Interval(l2, h2) = t.repr() {
                let (n1, n2) = (s.size(ctx)?, t.size(ctx)?);
                if n1 != n2 {
                    return Ok(n1.cmp(&n2));
                }
                if n1 == 0 {
                    return Ok(Ordering::Equal);
                }
                let _ = (h1, h2);
                return Ok(l1.cmp(l2));
            }
        }
        (SetRepr::Subset(x), Value::Set(t)) => {
            if let SetRepr::Subset(y) = t.repr() {
                return compare(x, y, ctx);
            }
        }
        _ => {}
    }
    let mine = elems_in(s, ctx, true)?;
    let Some(theirs) = to_set_enum(b, ctx)? else {
        if let Value::Model(m) = b {
            return mv_compare_rev(m, b, a, ctx);
        }
        return Err(fail(format!(
            "Attempted to compare the set {} with the value:\n{}",
            p(&enum_value(&mine, ctx), ctx),
            p(b, ctx)
        )));
    };
    if mine.len() != theirs.len() {
        return Ok(mine.len().cmp(&theirs.len()));
    }
    for (x, y) in mine.iter().zip(theirs.iter()) {
        let c = compare(x, y, ctx)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

fn compare_fcn(f: &Fcn, a: &Value, b: &Value, ctx: Ctx) -> Result<Ordering> {
    match &f.0.repr {
        FcnRepr::Tuple(e) => {
            if let Some(t) = to_tuple(b) {
                if e.len() != t.len() {
                    return Ok(e.len().cmp(&t.len()));
                }
                for (x, y) in e.iter().zip(t) {
                    let c = compare(x, y, ctx)?;
                    if c != Ordering::Equal {
                        return Ok(c);
                    }
                }
                return Ok(Ordering::Equal);
            }
            compare_fcnrcd(&FcnView::Intv(e), a, b, ctx)
        }
        FcnRepr::Record(_) if f.is_record_literal() => {
            let fs = to_rcd(a, ctx).unwrap_or_default();
            let Some(r) = to_rcd(b, ctx) else {
                if let Value::Model(m) = b {
                    return mv_compare_rev(m, b, a, ctx);
                }
                return Err(fail(format!(
                    "Attempted to compare record:\n{}\nwith non-record\n{}",
                    p(a, ctx),
                    p(b, ctx)
                )));
            };
            if fs.len() != r.len() {
                return Ok(fs.len().cmp(&r.len()));
            }
            for ((n1, _), (n2, _)) in fs.iter().zip(r.iter()) {
                let c = n1.cmp_with(n2, ctx.order);
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            for ((_, v1), (_, v2)) in fs.iter().zip(r.iter()) {
                let c = compare(v1, v2, ctx)?;
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
        // A string-domain function that is not a record literal is a `FcnRcdValue`.
        FcnRepr::Record(_) | FcnRepr::General(_) => {
            let view = FcnView::Array(crate::function_domain::OrderedFcn::new(f, ctx.order));
            compare_fcnrcd(&view, a, b, ctx)
        }
    }
}

pub(crate) fn non_int_domain(d: &Value, ctx: Ctx, an: bool) -> ValueError {
    let article = if an { "an integer" } else { "integer" };
    fail(format!(
        "Attempted to compare {article} with non-integer:\n{}.",
        p(d, ctx)
    ))
}

/// `FcnRcdValue.compareTo`, with `this` viewed as `me`.
fn compare_fcnrcd(me: &FcnView<'_>, a: &Value, b: &Value, ctx: Ctx) -> Result<Ordering> {
    let Some(other) = to_fcn(b, ctx) else {
        if let Value::Model(m) = b {
            return mv_compare_rev(m, b, a, ctx);
        }
        return Err(fail(format!(
            "Attempted to compare the function {} with the value:\n{}",
            p(a, ctx),
            p(b, ctx)
        )));
    };
    if me.len() != other.len() {
        return Ok(me.len().cmp(&other.len()));
    }
    let n = me.len();
    match (me, &other) {
        (FcnView::Intv(_), _) if n == 0 => return Ok(Ordering::Equal),
        (FcnView::Intv(_), FcnView::Intv(_)) => {}
        (FcnView::Intv(_), FcnView::Array(ps)) => {
            for (i, (d, _)) in ps.iter().enumerate() {
                let Some(k) = d.as_int() else {
                    return Err(non_int_domain(&d, ctx, false));
                };
                let c = idx_value(i).cmp(&k);
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
        }
        (FcnView::Array(ps), FcnView::Intv(_)) => {
            for (i, (d, _)) in ps.iter().enumerate() {
                let Some(k) = d.as_int() else {
                    return Err(non_int_domain(&d, ctx, false));
                };
                let c = k.cmp(&idx_value(i));
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
        }
        (FcnView::Array(p1), FcnView::Array(p2)) => {
            for ((d1, _), (d2, _)) in p1.iter().zip(p2.iter()) {
                let c = compare(&d1, &d2, ctx)?;
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
        }
    }
    for i in 0..n {
        let c = compare(me.value(i), other.value(i), ctx)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

/// TLC's `a.equals(b)`: the `=` of TLA+ as TLC evaluates it.
///
/// # Errors
/// The error TLC raises when it refuses to test the two values for equality, such as
/// `Attempted to check equality of integer 1 with non-integer:\n"a"`.
pub fn equals(a: &Value, b: &Value, ctx: Ctx) -> Result<bool> {
    match a {
        Value::Bool(x) => match b {
            Value::Bool(y) => Ok(x == y),
            Value::Model(m) => mv_equals_rev(m, b, a, ctx),
            _ => Err(fail(format!(
                "Attempted to compare equality of boolean {} with non-boolean:\n{}",
                p(a, ctx),
                p(b, ctx)
            ))),
        },
        Value::Int(_) | Value::BigInt(_) => match (a.as_int(), b.as_int()) {
            (Some(x), Some(y)) => Ok(x == y),
            _ => match b {
                Value::Model(m) => mv_equals_rev(m, b, a, ctx),
                _ => Err(fail(format!(
                    "Attempted to check equality of integer {} with non-integer:\n{}",
                    p(a, ctx),
                    p(b, ctx)
                ))),
            },
        },
        Value::Str(x) => match b {
            Value::Str(y) => Ok(x == y),
            Value::Model(m) => mv_equals_rev(m, b, a, ctx),
            _ => Err(fail(format!(
                "Attempted to check equality of string {} with non-string:\n{}",
                p(a, ctx),
                p(b, ctx)
            ))),
        },
        Value::Model(x) => match (x.mv_type(), b) {
            (None, Value::Model(y)) => Ok(x == y),
            (None, _) => Ok(false),
            (Some(t), Value::Model(y)) => {
                if y.mv_type().is_none_or(|u| u == t) {
                    Ok(x == y)
                } else {
                    Err(fail(format!(
                        "Attempted to check equality of the differently-typed model values {} and {}",
                        p(a, ctx),
                        p(b, ctx)
                    )))
                }
            }
            (Some(_), _) => Err(fail(format!(
                "Attempted to check equality of typed model value {} and non-model value\n{}",
                p(a, ctx),
                p(b, ctx)
            ))),
        },
        Value::Set(s) => {
            let _guard = Guard::enter()?;
            pair(Both::Equals, ctx, (a, b), true, || equals_set(s, a, b, ctx))
        }
        Value::Fcn(f) => {
            let _guard = Guard::enter()?;
            pair(Both::Equals, ctx, (a, b), true, || equals_fcn(f, a, b, ctx))
                .map_err(|error| error.caught_by(f))
        }
    }
}

fn equals_set(s: &Set, a: &Value, b: &Value, ctx: Ctx) -> Result<bool> {
    if user_of(s).is_some() {
        return Ok(compare(a, b, ctx)? == Ordering::Equal);
    }
    if let Value::Set(t) = b {
        match (s.repr(), t.repr()) {
            (SetRepr::Interval(l1, h1), SetRepr::Interval(l2, h2)) => {
                if s.size(ctx)? == 0 {
                    return Ok(t.size(ctx)? == 0);
                }
                return Ok(l1 == l2 && h1 == h2);
            }
            (SetRepr::Subset(x), SetRepr::Subset(y)) => return equals(x, y, ctx),
            (SetRepr::FcnSet(d1, r1), SetRepr::FcnSet(d2, r2)) => {
                let (u1, u2) = (is_empty(d1, ctx)?, is_empty(d2, ctx)?);
                if u1 || u2 {
                    return Ok(u1 == u2);
                }
                let (e1, e2) = (is_empty(r1, ctx)?, is_empty(r2, ctx)?);
                if e1 || e2 {
                    return Ok(e1 == e2);
                }
                return Ok(equals(d1, d2, ctx)? && equals(r1, r2, ctx)?);
            }
            (SetRepr::RcdSet(f1), SetRepr::RcdSet(f2)) => {
                if is_empty(a, ctx)? {
                    return is_empty(b, ctx);
                }
                if is_empty(b, ctx)? {
                    return Ok(false);
                }
                if f1.len() != f2.len() {
                    return Ok(false);
                }
                for ((n1, s1), (n2, s2)) in f1.iter().zip(f2.iter()) {
                    if n1 != n2 || !equals(s1, s2, ctx)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            (SetRepr::Product(f1), SetRepr::Product(f2)) => {
                if is_empty(a, ctx)? {
                    return is_empty(b, ctx);
                }
                if is_empty(b, ctx)? {
                    return Ok(false);
                }
                if f1.len() != f2.len() {
                    return Ok(false);
                }
                for (s1, s2) in f1.iter().zip(f2.iter()) {
                    if !equals(s1, s2, ctx)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            _ => {}
        }
    }
    let mine = elems_in(s, ctx, true)?;
    let Some(theirs) = to_set_enum(b, ctx)? else {
        if let Value::Model(m) = b {
            return mv_equals_rev(m, b, a, ctx);
        }
        return Err(fail(format!(
            "Attempted to check equality of the set {} with the value:\n{}",
            p(&enum_value(&mine, ctx), ctx),
            p(b, ctx)
        )));
    };
    if mine.len() != theirs.len() {
        return Ok(false);
    }
    for (x, y) in mine.iter().zip(theirs.iter()) {
        if !equals(x, y, ctx)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn equals_fcn(f: &Fcn, a: &Value, b: &Value, ctx: Ctx) -> Result<bool> {
    match &f.0.repr {
        FcnRepr::Tuple(e) => {
            if let Some(t) = to_tuple(b) {
                if e.len() != t.len() {
                    return Ok(false);
                }
                for (x, y) in e.iter().zip(t) {
                    if !equals(x, y, ctx)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            equals_fcnrcd(&FcnView::Intv(e), a, b, ctx)
        }
        FcnRepr::Record(_) if f.is_record_literal() => {
            let fs = to_rcd(a, ctx).unwrap_or_default();
            let Some(r) = to_rcd(b, ctx) else {
                if let Value::Model(m) = b {
                    return mv_equals_rev(m, b, a, ctx);
                }
                return Err(fail(format!(
                    "Attempted to check equality of record:\n{}\nwith non-record\n{}",
                    p(a, ctx),
                    p(b, ctx)
                )));
            };
            if fs.len() != r.len() {
                return Ok(false);
            }
            if fs.iter().zip(r.iter()).any(|((n1, _), (n2, _))| n1 != n2) {
                return Ok(false);
            }
            for ((_, v1), (_, v2)) in fs.iter().zip(r.iter()) {
                if !equals(v1, v2, ctx)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        // A string-domain function that is not a record literal is a `FcnRcdValue`.
        FcnRepr::Record(_) | FcnRepr::General(_) => {
            let view = FcnView::Array(crate::function_domain::OrderedFcn::new(f, ctx.order));
            equals_fcnrcd(&view, a, b, ctx)
        }
    }
}

fn equals_fcnrcd(me: &FcnView<'_>, a: &Value, b: &Value, ctx: Ctx) -> Result<bool> {
    let Some(other) = to_fcn(b, ctx) else {
        if let Value::Model(m) = b {
            return mv_equals_rev(m, b, a, ctx);
        }
        return Err(fail(format!(
            "Attempted to check equality of the function {} with the value:\n{}",
            p(a, ctx),
            p(b, ctx)
        )));
    };
    if me.len() != other.len() {
        return Ok(false);
    }
    match (me, &other) {
        (FcnView::Intv(_), FcnView::Intv(_)) => {}
        (FcnView::Intv(_), FcnView::Array(ps)) | (FcnView::Array(ps), FcnView::Intv(_)) => {
            for (i, (d, _)) in ps.iter().enumerate() {
                let Some(k) = d.as_int() else {
                    return Err(non_int_domain(&d, ctx, true));
                };
                if k != idx_value(i) {
                    return Ok(false);
                }
            }
        }
        (FcnView::Array(p1), FcnView::Array(p2)) => {
            for ((d1, _), (d2, _)) in p1.iter().zip(p2.iter()) {
                if !equals(&d1, &d2, ctx)? {
                    return Ok(false);
                }
            }
        }
    }
    for i in 0..me.len() {
        if !equals(me.value(i), other.value(i), ctx)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// TLC's `Value.isEmpty()`.
///
/// # Errors
/// For a non-set (`Shouldn't call isEmpty() on value ...`), and enumeration errors.
pub fn is_empty(v: &Value, ctx: Ctx) -> Result<bool> {
    let Value::Set(s) = v else {
        return Err(fail(format!(
            "Shouldn't call isEmpty() on value {}",
            p(v, ctx)
        )));
    };
    Ok(match s.repr() {
        SetRepr::Interval(lo, hi) => hi < lo,
        // `SetEnumValue.isEmpty` counts the elements without normalizing.
        SetRepr::Raw(e) => e.is_empty(),
        SetRepr::Enum | SetRepr::Deferred(_) => s.elements(ctx)?.is_empty(),
        SetRepr::FcnSet(..) | SetRepr::RcdSet(_) | SetRepr::Product(_) => {
            let question = Question::Empty(ctx.int_mode == crate::ctx::IntMode::Tlc);
            let empty = once(question, s, || {
                let empty = match s.repr() {
                    SetRepr::FcnSet(d, r) => !is_empty(d, ctx)? && is_empty(r, ctx)?,
                    SetRepr::RcdSet(fs) => some_field_empty(fs.iter().map(|(_, f)| f), ctx)?,
                    SetRepr::Product(fs) => some_empty(fs.iter(), ctx)?,
                    _ => false,
                };
                Ok::<_, ValueError>(Some(empty.into()))
            })?;
            empty == Some(1)
        }
        SetRepr::Subset(_) | SetRepr::Nat | SetRepr::Int | SetRepr::Strings | SetRepr::Seq(_) => {
            false
        }
    })
}

/// Whether an axis is empty, in source order. TLC's enumerators read no axis
/// after an empty one, which may then be any value.
pub(crate) fn some_empty<'a>(mut axes: impl Iterator<Item = &'a Value>, ctx: Ctx) -> Result<bool> {
    axes.try_fold(
        false,
        |empty, axis| {
            if empty { Ok(true) } else { is_empty(axis, ctx) }
        },
    )
}

/// [`some_empty`] for the fields of a record set. Canonical field order is not
/// the order TLC reads them in, and TLA+ gives them none: there an empty field
/// decides beside one that is not a set. A set that fails keeps its error.
pub(crate) fn some_field_empty<'a>(
    fields: impl Iterator<Item = &'a Value>,
    ctx: Ctx,
) -> Result<bool> {
    if ctx.order == crate::ValueOrder::Tlc {
        return some_empty(fields, ctx);
    }
    let mut failed = None;
    for field in fields {
        match is_empty(field, ctx) {
            Ok(true) => return Ok(true),
            Ok(false) => {}
            Err(error) if matches!(field, Value::Set(_)) => return Err(error),
            Err(error) => failed = failed.or(Some(error)),
        }
    }
    failed.map_or(Ok(false), Err)
}

/// TLC's `set.member(elem)`: `elem \in set` as TLC evaluates it, without enumerating
/// lazy sets.
///
/// # Errors
/// The error TLC raises, such as
/// `Attempted to check if the value:\n"a"\nis in the integer interval 1..3`.
pub fn member(elem: &Value, set: &Value, ctx: Ctx) -> Result<bool> {
    member_controlled(elem, set, ctx, &mut crate::stop::counted).map_err(crate::value::uncontrolled)
}

/// How many elements a linear scan compares between two checkpoints.
const SCAN_PART: usize = 64;

/// [`member`] with a cooperative checkpoint for each [`SCAN_PART`] elements
/// that a linear scan compares.
pub(crate) fn member_controlled(
    elem: &Value,
    set: &Value,
    ctx: Ctx,
    proceed: &mut dyn FnMut() -> bool,
) -> std::result::Result<bool, crate::ConstructionError> {
    crate::construction::checkpoint(proceed)?;
    if let Value::Set(s) = set
        && let SetRepr::Raw(raw) = s.repr()
        && !s.is_tlc_normalized()
    {
        let _guard = Guard::enter()?;
        for part in raw.chunks(SCAN_PART) {
            crate::construction::checkpoint(proceed)?;
            for x in part {
                if equals(x, elem, ctx)? {
                    return Ok(true);
                }
            }
        }
        return Ok(false);
    }
    Ok(pair(Both::Member, ctx, (elem, set), true, || {
        member_settled(elem, set, ctx)
    })?)
}

/// [`member`] in a set that is not a raw enumeration.
#[allow(
    clippy::too_many_lines,
    reason = "one arm per TLC member() method, kept together for comparison"
)]
fn member_settled(elem: &Value, set: &Value, ctx: Ctx) -> Result<bool> {
    let _guard = Guard::enter()?;
    let s = match set {
        Value::Set(s) => s,
        Value::Fcn(f) => {
            return Err(fail_member(match &f.0.repr {
                FcnRepr::Tuple(_) => {
                    "Attempted to check set membership in a tuple value.".to_owned()
                }
                FcnRepr::Record(_) if f.is_record_literal() => format!(
                    "Attempted to check if element:\n{}\nis in the record:\n{}",
                    p(elem, ctx),
                    p(set, ctx)
                ),
                FcnRepr::Record(_) | FcnRepr::General(_) => format!(
                    "Attempted to check if the value:\n{}\nis an element of the function {}",
                    p(elem, ctx),
                    p(set, ctx)
                ),
            }));
        }
        _ => {
            let what = match set {
                Value::Bool(_) => "boolean",
                Value::Int(_) | Value::BigInt(_) => "integer",
                Value::Str(_) => "string",
                _ => "model value",
            };
            return Err(fail_member(format!(
                "Attempted to check if the value:\n{}\nis an element of the {what} {}",
                p(elem, ctx),
                p(set, ctx)
            )));
        }
    };
    match s.repr() {
        // The elements are sorted in the set's own order: search in that order.
        SetRepr::Enum => match s.0.elems.get() {
            Some(e) => binary_search(elem, e, own(s, ctx)),
            None => binary_search(elem, &s.elements(ctx)?, own(s, ctx)),
        },
        SetRepr::Raw(_) => binary_search(elem, &s.elements(ctx)?, own(s, ctx)),
        SetRepr::Interval(lo, hi) => {
            if let Some(x) = elem.as_int() {
                return Ok(&x >= lo && &x <= hi);
            }
            let typed_or_not_mv = match elem {
                Value::Model(m) => m.mv_type().is_some(),
                _ => true,
            };
            if lo <= hi && typed_or_not_mv {
                return Err(fail_member(format!(
                    "Attempted to check if the value:\n{}\nis in the integer interval {}",
                    p(elem, ctx),
                    p(set, ctx)
                )));
            }
            Ok(false)
        }
        SetRepr::Subset(base) => match elem {
            Value::Set(e) if user_of(e).is_none() => {
                for x in e.elements(ctx)?.iter() {
                    if !member(x, base, ctx)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Err(fail_member(format!(
                "Attempted to check if the non-enumerable value\n{}\nis element of\n{}",
                p(elem, ctx),
                p(set, ctx)
            ))),
        },
        SetRepr::FcnSet(domain, range) => member_fcn_set(elem, set, domain, range, ctx),
        SetRepr::RcdSet(fs) => {
            let Some(r) = to_rcd(elem, own(s, ctx)) else {
                if let Value::Model(m) = elem {
                    return mv_member(m, elem, set, ctx);
                }
                return Err(fail_member(format!(
                    "Attempted to check if non-record\n{}\nis in the set of records:\n{}",
                    brief(|| to_tlc_string_lenient(elem, ctx)),
                    p(set, ctx)
                )));
            };
            if fs.len() != r.len() {
                return Ok(false);
            }
            for ((n1, s1), (n2, v)) in fs.iter().zip(r.iter()) {
                if n1 != n2 || !member(v, s1, ctx)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        SetRepr::Product(fs) => {
            let Some(t) = to_tuple(elem) else {
                let non_tuple = || {
                    fail_member(format!(
                        "Attempted to check if non-tuple\n{}\nis in the set of tuples:\n{}",
                        p(elem, ctx),
                        p(set, ctx)
                    ))
                };
                return match elem {
                    Value::Model(m) => mv_member(m, elem, set, ctx),
                    Value::Fcn(f) => {
                        if f.iter().all(|(d, _)| d.as_int().is_some()) {
                            Ok(false)
                        } else {
                            Err(non_tuple())
                        }
                    }
                    _ => Err(non_tuple()),
                };
            };
            if t.len() != fs.len() {
                return Ok(false);
            }
            for (x, f) in t.iter().zip(fs.iter()) {
                if !member(x, f, ctx)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        SetRepr::Nat | SetRepr::Int | SetRepr::Strings => {
            let (ok, name) = match s.repr() {
                SetRepr::Nat => (elem.as_int().map(|i| !i.is_negative()), "Nat"),
                SetRepr::Int => (elem.as_int().map(|_| true), "Int"),
                _ => (matches!(elem, Value::Str(_)).then_some(true), "STRING"),
            };
            if let Some(ok) = ok {
                return Ok(ok);
            }
            if let Value::Model(m) = elem {
                return mv_member(m, elem, set, ctx);
            }
            Err(ValueError::new(
                ErrorKind::ModuleMembership,
                format!(
                    "Attempted to check if the value:\n{}\nis an element of {name}.",
                    p(elem, ctx)
                ),
            ))
        }
        SetRepr::Seq(range) => {
            let Some(t) = to_tuple(elem) else {
                if let Value::Model(m) = elem {
                    return mv_member(m, elem, set, ctx);
                }
                return Err(ValueError::new(
                    ErrorKind::ModuleMembership,
                    format!(
                        "Attempted to check if the value:\n{}\nis an element of {}.",
                        p(elem, ctx),
                        p(set, ctx)
                    ),
                ));
            };
            for x in t {
                if !member(x, range, ctx)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        SetRepr::Deferred(src) => match crate::stop::of_source(&**src, |src| src.member(elem, ctx))
        {
            Some(r) => r,
            None => binary_search(elem, &s.elements(ctx)?, own(s, ctx)),
        },
    }
}

fn member_fcn_set(
    elem: &Value,
    set: &Value,
    domain: &Value,
    range: &Value,
    ctx: Ctx,
) -> Result<bool> {
    let Some(f) = to_fcn(elem, ctx) else {
        if let Value::Model(m) = elem {
            return mv_member(m, elem, set, ctx);
        }
        return Err(fail_member(format!(
            "Attempted to check if \n{}\nwhich is not a TLC function value, is in the set of functions:\n{}",
            brief(|| to_tlc_string_lenient(elem, ctx)),
            p(set, ctx)
        )));
    };
    let dom_ok = match &f {
        FcnView::Intv(e) => {
            // `IntervalValue(1, n).equals(domain)`.
            let intv = Value::interval(crate::Int::ONE, crate::Int::from(e.len()), ctx);
            equals(&intv, domain, ctx)?
        }
        FcnView::Array(ps) => {
            // `this.domain.equals(new SetEnumValue(fcn.domain, true))`.
            if let Some(same) = domain_equals_keys(domain, ps, ctx) {
                same?
            } else {
                let dom = Value::Set(Set::from_sorted(
                    ctx.order,
                    ps.iter().map(|(d, _)| d.into_owned()).collect(),
                ));
                equals(domain, &dom, ctx)?
            }
        }
    };
    if !dom_ok {
        return Ok(false);
    }
    for i in 0..f.len() {
        if !member(f.value(i), range, ctx)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `domain.equals(new SetEnumValue(keys, true))` for an interval or an
/// enumerated `domain` the function's keys could match, without building
/// either element list: TLC compares the same pairs, in the same order, so
/// the answer and any error are the same. `None` for other domains, and when
/// the sizes differ (TLC then still sizes and enumerates `domain` first).
fn domain_equals_keys(
    domain: &Value,
    keys: &crate::function_domain::OrderedFcn<'_>,
    ctx: Ctx,
) -> Option<Result<bool>> {
    let Value::Set(d) = domain else {
        return None;
    };
    if !matches!(
        d.repr(),
        SetRepr::Interval(..) | SetRepr::Enum | SetRepr::Product(_)
    ) {
        return None;
    }
    // The nesting level `equals(domain, ...)` would enter.
    let _guard = match Guard::enter() {
        Ok(g) => g,
        Err(e) => return Some(Err(e)),
    };
    match d.repr() {
        SetRepr::Interval(lo, hi) => {
            let (lo, hi) = (lo.to_i64()?, hi.to_i64()?);
            let n = i64::try_from(keys.len()).ok()?;
            if hi.checked_sub(lo)?.checked_add(1)? != n {
                return None;
            }
            if let Some(same) = keys.exact_domain_equals(d) {
                return Some(Ok(same));
            }
            Some(pairwise_fcn((lo..=hi).map(Value::Int), keys, ctx))
        }
        SetRepr::Enum if d.order() == ctx.order => {
            let elems = d.stored_elements()?;
            if elems.len() != keys.len() {
                return None;
            }
            Some(pairwise_fcn(elems.iter().cloned(), keys, ctx))
        }
        SetRepr::Product(factors) if d.order() == ctx.order => {
            // The product's elements are the tuples of its factors' elements,
            // last position fastest; with every factor settled, nothing is
            // normalized on the way.
            let mut comps: Vec<FactorElems<'_>> = Vec::with_capacity(factors.len());
            let mut size: usize = 1;
            for f in factors {
                let c = FactorElems::of(f, ctx)?;
                size = size.checked_mul(c.len())?;
                comps.push(c);
            }
            if size != keys.len() || size as u128 > u128::from(crate::enumerate::MAX_ENUMERATION) {
                return None;
            }
            if let Some(same) = keys.exact_domain_equals(d) {
                return Some(Ok(same));
            }
            Some(product_pairwise(&comps, keys, ctx))
        }
        _ => None,
    }
}

/// The elements of a product's factor in order: an interval's bounds, or an
/// enumerated set's stored elements.
enum FactorElems<'a> {
    Interval(i64, usize),
    Elems(&'a [Value]),
}

impl<'a> FactorElems<'a> {
    fn of(f: &'a Value, ctx: Ctx) -> Option<Self> {
        let Value::Set(f) = f else {
            return None;
        };
        match f.repr() {
            SetRepr::Interval(lo, hi) => {
                let (lo, hi) = (lo.to_i64()?, hi.to_i64()?);
                let n = if hi < lo {
                    0
                } else {
                    usize::try_from(hi.checked_sub(lo)?.checked_add(1)?).ok()?
                };
                Some(Self::Interval(lo, n))
            }
            SetRepr::Enum if f.order() == ctx.order => Some(Self::Elems(f.stored_elements()?)),
            _ => None,
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Interval(_, n) => *n,
            Self::Elems(e) => e.len(),
        }
    }

    fn get(&self, i: usize) -> Value {
        match self {
            // `i < n`, and the interval's elements are `i64`s.
            Self::Interval(lo, _) => {
                Value::Int(lo.saturating_add(i64::try_from(i).unwrap_or(i64::MAX)))
            }
            Self::Elems(e) => e[i].clone(),
        }
    }
}

fn pairwise_fcn(
    mine: impl Iterator<Item = Value>,
    keys: &crate::function_domain::OrderedFcn<'_>,
    ctx: Ctx,
) -> Result<bool> {
    for (x, (key, _)) in mine.zip(keys.iter()) {
        if !equals(&x, &key, ctx)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Checked equality between a product's tuples, in order, and `keys`, comparing a
/// tuple key component by component without building the product's tuple.
fn product_pairwise(
    comps: &[FactorElems<'_>],
    keys: &crate::function_domain::OrderedFcn<'_>,
    ctx: Ctx,
) -> Result<bool> {
    let mut idx = vec![0usize; comps.len()];
    for (key, _) in keys.iter() {
        let same = if let Some(t) = to_tuple(&key) {
            // `TupleValue.equals`.
            let _guard = Guard::enter()?;
            if t.len() == comps.len() {
                let mut same = true;
                for (x, y) in comps.iter().zip(&idx).map(|(c, &i)| c.get(i)).zip(t) {
                    if !equals(&x, y, ctx)? {
                        same = false;
                        break;
                    }
                }
                same
            } else {
                false
            }
        } else {
            equals(
                &Value::tuple(comps.iter().zip(&idx).map(|(c, &i)| c.get(i)).collect()),
                &key,
                ctx,
            )?
        };
        if !same {
            return Ok(false);
        }
        // Advance, last position fastest.
        for pos in (0..comps.len()).rev() {
            idx[pos] += 1;
            if idx[pos] < comps[pos].len() {
                break;
            }
            idx[pos] = 0;
        }
    }
    Ok(true)
}

/// The context with the set's own order.
fn own(s: &Set, ctx: Ctx) -> Ctx {
    Ctx {
        order: s.order(),
        ..ctx
    }
}

/// `ValueVec.search(elem, true)`: binary search with `elem.compareTo(sorted[mid])`.
fn binary_search(elem: &Value, sorted: &[Value], ctx: Ctx) -> Result<bool> {
    let (mut low, mut high) = (0usize, sorted.len());
    while low < high {
        let mid = low + ((high - low) >> 1);
        match compare(elem, &sorted[mid], ctx)? {
            Ordering::Equal => return Ok(true),
            Ordering::Less => high = mid,
            Ordering::Greater => low = mid + 1,
        }
    }
    Ok(false)
}
