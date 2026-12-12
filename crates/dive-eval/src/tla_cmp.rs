//! `--comparisons=tla` (the default): `=` and `\in` answered as TLA+ defines them for functions
//! (including tuples and records) and sets, symmetrically and independently of
//! element order.
//!
//! The rules:
//! - Two scalars of the same kind (booleans, integers, strings, model values)
//!   compare by value.
//! - Where TLA+ leaves the answer unspecified, TLC's error is kept: a direct
//!   comparison of scalars of different kinds (`1 = "a"`), or of a set, a
//!   function or a scalar with a value of another of those three kinds
//!   (`{1} = 1`). TLC's own answer is used when TLC gives one (an untyped model
//!   value is unequal to everything else).
//! - Inside sets and functions, values of different kinds are unequal, so
//!   `[a |-> 1, b |-> 1] = <<1>>` and `<<1>> \in [a : {1}]` are `FALSE`.
//! - Where the number of elements of a finite set (`Cardinality`) or the
//!   equality of two finite sets depends on an unspecified scalar equality
//!   (`{TRUE, 1}`, `{<<1, TRUE>>, <<1, 3>>}`), TLC's error is kept.
//! - Canonical identity demands a materialized value tree. Symbolic operator
//!   membership stays lazy; unproved symbolic equality refuses explicitly.

use dive_value::{ErrorKind, SetKind, Value, tlc};

use crate::core::Core;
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
    Ok(value.materialized_for_equality(core.ctx)?)
}

/// `a = b`.
pub(crate) fn equals(core: &Core, a: &Value, b: &Value) -> Result<bool> {
    let (ca, cb) = (class(a), class(b));
    if ca == cb && ca != Class::Scalar(3) {
        let a = equality_operand(core, a)?;
        let b = equality_operand(core, b)?;
        // Same kind: TLA+'s extensional equality, which `Value`'s total
        // equality implements (values of different kinds inside are unequal),
        // except where an unspecified scalar equality decides two sets.
        if a == b {
            return Ok(true);
        }
        require_set_equality(core, &a, &b)?;
        return Ok(false);
    }
    // Unspecified in TLA+, or model values: TLC's answer or TLC's error.
    Ok(tlc::equals(a, b, core.ctx)?)
}

/// Whether two values are equal under every meaning TLA+ may give the
/// equalities it leaves unspecified between scalars of different kinds.
enum Identity {
    Equal,
    Distinct,
    /// The answer depends on the equality of these two scalars.
    Unspecified(Value, Value),
}

/// Comparisons one identity check may make before it refuses.
const IDENTITY_WORK: usize = 1 << 16;

/// Values of the same kind at the same place compare as usual. Scalars of
/// different kinds are unspecified. Every other mixture (a scalar with a
/// compound, functions with different domains, a record with a tuple) is
/// distinct, as D-028 constructs it.
fn identity(core: &Core, a: &Value, b: &Value, work: &mut usize) -> Result<Identity> {
    *work = work.checked_sub(1).ok_or_else(|| {
        crate::EvalError::unsupported(
            "a set identity that depends on equalities between scalars of different kinds, beyond the comparison budget",
        )
    })?;
    if a == b {
        return Ok(Identity::Equal);
    }
    match (class(a), class(b)) {
        (Class::Scalar(3), _) | (_, Class::Scalar(3)) => Ok(Identity::Distinct),
        (Class::Scalar(x), Class::Scalar(y)) if x != y => {
            Ok(Identity::Unspecified(a.clone(), b.clone()))
        }
        (Class::Set, Class::Set) => {
            let (Value::Set(s), Value::Set(t)) = (a, b) else {
                return Ok(Identity::Distinct);
            };
            if !matches!(s.kind(), SetKind::Enum | SetKind::Raw)
                || !matches!(t.kind(), SetKind::Enum | SetKind::Raw)
            {
                return Ok(Identity::Distinct);
            }
            set_identity(core, &s.elements(core.ctx)?, &t.elements(core.ctx)?, work)
        }
        (Class::Fcn, Class::Fcn) => {
            let (Value::Fcn(f), Value::Fcn(g)) = (a, b) else {
                return Ok(Identity::Distinct);
            };
            if f.len() != g.len() || f.iter().zip(g.iter()).any(|((x, _), (y, _))| x != y) {
                return Ok(Identity::Distinct);
            }
            let mut open = None;
            for (x, y) in f.values().zip(g.values()) {
                match identity(core, x, y, work)? {
                    Identity::Distinct => return Ok(Identity::Distinct),
                    u @ Identity::Unspecified(..) => {
                        open.get_or_insert(u);
                    }
                    Identity::Equal => {}
                }
            }
            Ok(open.unwrap_or(Identity::Distinct))
        }
        _ => Ok(Identity::Distinct),
    }
}

/// Two finite sets differ in every meaning when one holds an element that
/// is distinct from every element of the other.
fn set_identity(core: &Core, a: &[Value], b: &[Value], work: &mut usize) -> Result<Identity> {
    let mut open = None;
    for (xs, ys) in [(a, b), (b, a)] {
        for x in xs {
            let mut unknown = None;
            let mut found = false;
            for y in ys {
                match identity(core, x, y, work)? {
                    Identity::Equal => {
                        found = true;
                        break;
                    }
                    u @ Identity::Unspecified(..) => {
                        unknown.get_or_insert(u);
                    }
                    Identity::Distinct => {}
                }
            }
            if found {
                continue;
            }
            match unknown {
                None => return Ok(Identity::Distinct),
                Some(u) => {
                    open.get_or_insert(u);
                }
            }
        }
    }
    Ok(open.unwrap_or(Identity::Distinct))
}

/// TLC's own error for comparing the two scalars of an unspecified pair.
fn unspecified(core: &Core, x: &Value, y: &Value) -> Result<()> {
    tlc::equals(x, y, core.ctx)?;
    Ok(())
}

/// TLC's error where the number of distinct elements of an enumerated set
/// depends on an equality TLA+ leaves unspecified: `{TRUE, 1}` has one
/// element if `TRUE = 1`. D-009 keeps TLC's error there; sets whose
/// elements differ in every meaning, such as `{<<1, TRUE>>, <<2, 3>>}` or
/// the mixed structured sets of D-028, are unchanged.
pub(crate) fn require_identity(core: &Core, set: &dive_value::Set) -> Result<()> {
    if !matches!(set.kind(), SetKind::Enum | SetKind::Raw) {
        return Ok(());
    }
    let elems = set.elements(core.ctx)?;
    if elems.len() < 2 || Value::elements_comparable(&elems) {
        return Ok(());
    }
    let mut work = IDENTITY_WORK;
    for (i, x) in elems.iter().enumerate() {
        for y in &elems[i + 1..] {
            if let Identity::Unspecified(p, q) = identity(core, x, y, &mut work)? {
                return unspecified(core, &p, &q);
            }
        }
    }
    Ok(())
}

/// TLC's error where the equality of two different enumerated sets depends
/// on an equality TLA+ leaves unspecified (`{TRUE, 1} = {1}`).
fn require_set_equality(core: &Core, a: &Value, b: &Value) -> Result<()> {
    let (Value::Set(s), Value::Set(t)) = (a, b) else {
        return Ok(());
    };
    if !matches!(s.kind(), SetKind::Enum | SetKind::Raw)
        || !matches!(t.kind(), SetKind::Enum | SetKind::Raw)
    {
        return Ok(());
    }
    let (xs, ys) = (s.elements(core.ctx)?, t.elements(core.ctx)?);
    let all: Vec<Value> = xs.iter().chain(ys.iter()).cloned().collect();
    if Value::elements_comparable(&all) {
        return Ok(());
    }
    let mut work = IDENTITY_WORK;
    if let Identity::Unspecified(p, q) = set_identity(core, &xs, &ys, &mut work)? {
        return unspecified(core, &p, &q);
    }
    Ok(())
}

/// `elem \in set`.
pub(crate) fn member(core: &Core, elem: &Value, set: &Value) -> Result<bool> {
    let Value::Set(s) = set else {
        return Ok(tlc::member(elem, set, core.ctx)?);
    };
    match s.kind() {
        SetKind::FcnSet | SetKind::RcdSet | SetKind::Product | SetKind::Seq => {
            if class(elem) != Class::Fcn {
                return Ok(tlc::member(elem, set, core.ctx)?);
            }
            Ok(structural_member(core, elem, set)?)
        }
        SetKind::Subset => {
            if class(elem) != Class::Set {
                return Ok(tlc::member(elem, set, core.ctx)?);
            }
            let comps = s.components();
            let Some((_, base)) = comps.first() else {
                return Ok(false);
            };
            let Value::Set(es) = elem else {
                return Ok(false);
            };
            for x in es.elements(core.ctx)?.iter() {
                if !member(core, x, base)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        SetKind::Enum | SetKind::Raw => {
            let elem = equality_operand(core, elem)?;
            set.require_materialized(core.ctx)?;
            // Inspection admits explicit raw children, but those children still
            // need canonical identity before Value equality can compare them.
            // Providers were rejected by the read-only inspection above.
            let materialized = set.materialized_for_equality(core.ctx)?;
            let Value::Set(materialized_set) = &materialized else {
                return Err(crate::EvalError::bug("materialized set changed value kind"));
            };
            let elems = materialized_set.elements(core.ctx)?;
            let ce = class(&elem);
            let mut unspecified = false;
            for x in elems.iter() {
                let cx = class(x);
                if ce == cx && ce != Class::Scalar(3) {
                    if &elem == x {
                        return Ok(true);
                    }
                } else if matches!(ce, Class::Scalar(_))
                    || matches!(cx, Class::Scalar(_))
                    || ce == Class::Scalar(3)
                    || cx == Class::Scalar(3)
                {
                    // A comparison TLA+ leaves unspecified (or a model value):
                    // TLC's answer decides it, or the membership is unspecified.
                    match tlc::equals(&elem, x, core.ctx) {
                        Ok(true) => return Ok(true),
                        Ok(false) => {}
                        Err(error) if matches!(error.kind(), ErrorKind::Interrupted { .. }) => {
                            return Err(error.into());
                        }
                        Err(_) => unspecified = true,
                    }
                }
            }
            if unspecified {
                return Ok(tlc::member(&elem, &materialized, core.ctx)?);
            }
            Ok(false)
        }
        SetKind::Deferred => {
            if let Some(answer) = scalar_record_union(core, elem, s) {
                return Ok(answer);
            }
            Ok(tlc::member(elem, set, core.ctx)?)
        }
        _ => Ok(tlc::member(elem, set, core.ctx)?),
    }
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
            if let Some((lo, hi)) = ty.as_interval() {
                fits &= field
                    .and_then(Value::as_int)
                    .is_some_and(|n| lo <= &n && &n <= hi);
            } else {
                let allowed = ty.stored_elements()?;
                if !allowed.iter().all(scalar) {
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
fn structural_member(core: &Core, elem: &Value, set: &Value) -> Result<bool> {
    let (Value::Fcn(f), Value::Set(s)) = (elem, set) else {
        return Ok(false);
    };
    match s.kind() {
        SetKind::RcdSet => {
            let (Some(fields), Some(comps)) = (f.as_record(), s.as_rcd_set()) else {
                return Ok(false);
            };
            if fields.len() != comps.len() {
                return Ok(false);
            }
            for (name, sub) in comps {
                let Some((_, v)) = fields.iter().find(|(a, _)| a == name) else {
                    return Ok(false);
                };
                if !member(core, v, sub)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        SetKind::Product => {
            let (Some(t), Some(comps)) = (f.as_tuple(), s.as_product()) else {
                return Ok(false);
            };
            if t.len() != comps.len() {
                return Ok(false);
            }
            for (x, sub) in t.iter().zip(comps) {
                if !member(core, x, sub)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        SetKind::Seq => {
            let Some(t) = f.as_tuple() else {
                return Ok(false);
            };
            let comps = s.components();
            let Some((_, range)) = comps.first() else {
                return Ok(false);
            };
            for x in t {
                if !member(core, x, range)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        SetKind::FcnSet => {
            let Some((dom, range)) = s.as_fcn_set() else {
                return Ok(false);
            };
            // `DOMAIN f = dom` without building the domain set where the
            // answer is certain; otherwise as TLA+ defines it, through the set.
            let same = if let Some(same) = dom.as_set().and_then(|d| f.domain_equals(d)) {
                same
            } else {
                let fdom = Value::set(f.iter().map(|(d, _)| d).collect(), core.ctx)?;
                equals(core, &fdom, dom)?
            };
            if !same {
                return Ok(false);
            }
            for v in f.values() {
                if !member(core, v, range)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}
