//! Set algebra on finite sets, as TLC evaluates it.
//!
//! These port TLC's eager forms (`SetEnumValue.cup`, `cap`, `diff`; tlaplus
//! `94d0c50`), including which results stay unnormalized: a union is built
//! unnormalized, and an intersection or difference keeps its left operand's state. That
//! matters for TLC's errors, because membership in an unnormalized set is a linear scan
//! with `equals` (fixture `ErrMemNormalized`). Membership uses the checked
//! [`crate::tlc::member`]. Lazy unions of infinite sets are `dive-eval`'s concern
//! ([`DeferredSet`](crate::DeferredSet)).

use std::sync::Arc;

use crate::construction::ConstructionError;
use crate::ctx::Ctx;
use crate::error::{ErrorKind, Result, ValueError};
use crate::tlc::member_controlled;
use crate::value::{Set, SetRepr, Value};

type Poll<'a> = &'a mut dyn FnMut() -> bool;

/// The elements of a set in TLC's current order, and whether that order is normalized.
fn current(
    v: &Value,
    ctx: Ctx,
    proceed: Poll<'_>,
) -> Result<(Vec<Value>, bool), ConstructionError> {
    match v {
        Value::Set(s) => match s.repr() {
            SetRepr::Raw(raw) => {
                if s.is_tlc_normalized() {
                    Ok((listed(s, ctx, proceed)?.to_vec(), true))
                } else {
                    Ok((raw.to_vec(), false))
                }
            }
            _ => Ok((listed(s, ctx, proceed)?.to_vec(), true)),
        },
        _ => Err(ValueError::new(
            ErrorKind::Argument,
            format!(
                "Attempted to apply a set operator to the non-set value\n{}",
                crate::print::brief(|| crate::print::print_value(v, ctx)).unwrap_or_default()
            ),
        )
        .into()),
    }
}

/// The normalized elements, sorted with checkpoints.
fn listed(s: &Set, ctx: Ctx, proceed: Poll<'_>) -> Result<Arc<[Value]>, ConstructionError> {
    s.elements_controlled(ctx, proceed)?;
    Ok(crate::stream::elems_in(s, ctx, true)?)
}

fn build(elems: Vec<Value>, normalized: bool, ctx: Ctx) -> Value {
    if normalized {
        Value::Set(Set::from_sorted(ctx.order, elems))
    } else {
        Value::set_raw(elems, ctx)
    }
}

/// `a \cup b` (`SetEnumValue.cup`): `a`'s elements, then `b`'s elements not in `a`,
/// unnormalized.
///
/// # Errors
/// Enumeration and membership errors.
pub fn union(a: &Value, b: &Value, ctx: Ctx) -> Result<Value> {
    union_controlled(a, b, ctx, &mut crate::stop::counted).map_err(crate::value::uncontrolled)
}

/// [`union`] with cooperative checkpoints, several in a long linear
/// scan. `proceed` returns false to interrupt.
///
/// # Errors
/// As [`union`], or the interruption.
pub fn union_controlled(
    a: &Value,
    b: &Value,
    ctx: Ctx,
    proceed: &mut dyn FnMut() -> bool,
) -> Result<Value, ConstructionError> {
    let (mut out, _) = current(a, ctx, proceed)?;
    if out.is_empty() {
        return Ok(b.clone());
    }
    // TLC enumerates `b` with `elements()`, which normalizes it.
    let Value::Set(bs) = b else {
        return current(b, ctx, proceed).map(|(_, _)| b.clone());
    };
    for e in listed(bs, ctx, proceed)?.iter() {
        if !member_controlled(e, a, ctx, proceed)? {
            out.push(e.clone());
        }
    }
    Ok(Value::set_raw(out, ctx))
}

/// `a \cap b` (`SetEnumValue.cap`).
///
/// # Errors
/// Enumeration and membership errors.
pub fn intersect(a: &Value, b: &Value, ctx: Ctx) -> Result<Value> {
    intersect_controlled(a, b, ctx, &mut crate::stop::counted).map_err(crate::value::uncontrolled)
}

/// [`intersect`] with cooperative checkpoints, several in a long linear
/// scan. `proceed` returns false to interrupt.
///
/// # Errors
/// As [`intersect`], or the interruption.
pub fn intersect_controlled(
    a: &Value,
    b: &Value,
    ctx: Ctx,
    proceed: &mut dyn FnMut() -> bool,
) -> Result<Value, ConstructionError> {
    let (elems, norm) = current(a, ctx, proceed)?;
    let mut out = Vec::new();
    for e in elems {
        if member_controlled(&e, b, ctx, proceed)? {
            out.push(e);
        }
    }
    Ok(build(out, norm, ctx))
}

/// `a \ b` (`SetEnumValue.diff`).
///
/// # Errors
/// Enumeration and membership errors.
pub fn difference(a: &Value, b: &Value, ctx: Ctx) -> Result<Value> {
    difference_controlled(a, b, ctx, &mut crate::stop::counted).map_err(crate::value::uncontrolled)
}

/// [`difference`] with cooperative checkpoints, several in a long linear
/// scan. `proceed` returns false to interrupt.
///
/// # Errors
/// As [`difference`], or the interruption.
pub fn difference_controlled(
    a: &Value,
    b: &Value,
    ctx: Ctx,
    proceed: &mut dyn FnMut() -> bool,
) -> Result<Value, ConstructionError> {
    let (elems, norm) = current(a, ctx, proceed)?;
    let mut out = Vec::new();
    for e in elems {
        if !member_controlled(&e, b, ctx, proceed)? {
            out.push(e);
        }
    }
    Ok(build(out, norm, ctx))
}

/// The first element of `s` in normalized order that satisfies `pred`: TLC's
/// `CHOOSE x \in s : pred(x)` (`Tool`, `OPCODE_bc`, which enumerates with
/// `Ordering.NORMALIZED`). `None` when no element satisfies it.
///
/// # Errors
/// Enumeration errors and errors from `pred`.
pub fn choose(
    s: &Value,
    ctx: Ctx,
    mut pred: impl FnMut(&Value) -> Result<bool>,
) -> Result<Option<Value>> {
    let Value::Set(set) = s else {
        return Err(ValueError::new(
            ErrorKind::NotEnumerable,
            "Attempted to compute the value of an expression of form CHOOSE x \\in S: P, but S was not enumerable.",
        ));
    };
    for e in crate::stream::elems_in(set, ctx, true)?.iter() {
        if pred(e)? {
            return Ok(Some(e.clone()));
        }
    }
    Ok(None)
}
