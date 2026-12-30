//! Which sets have an order only by comparing values of different kinds
//! (ADR 0172).
//!
//! The canonical order puts `1` before `"a"`, but TLA+ says nothing about
//! `1 = "a"`, so no result may depend on that order. TLC must compare the two
//! as well to sort the set, and stops there. An operator that reads a set's
//! elements in order therefore gives no result for such a set.
//!
//! TLC orders names by their first use in the module, not by their
//! characters. So TLC may sort a set in which the canonical order meets two
//! kinds, and get another result. Such a set is refused by name; where every
//! order of the names meets two kinds, the check stops with TLC's error.
//!
//! Most sets hold one kind at every place where the canonical order compares
//! two elements, which one pass over neighbors shows. Any other set is
//! described to [`dive_value::sortable`], which Core asks too. The answer is
//! kept with the set.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};

use dive_ir::OrderRead;
use dive_value::sortable::{Known, Part, Parts, SortOrder};
use dive_value::{Cause, Ctx, Fcn, Int, Set, SetKind, Value, ValueOrder};

use crate::error::{EvalError, Result};

/// The error of an operator that reads the order of a set without one, as
/// TLC's comparison gives one.
pub(crate) fn no_order() -> EvalError {
    EvalError::general(
        "the order of a set needs a comparison of values of different kinds, which TLA+ does not give",
    )
    .caused_by(Cause::NoOrder)
}

/// Passes only where the canonical order is known to need no such comparison.
/// Another order that needs none gives its own result, not the one read here.
pub(crate) fn require(order: SortOrder) -> Result<()> {
    match order {
        SortOrder::Exists => Ok(()),
        SortOrder::Missing => Err(no_order()),
        SortOrder::Other => Err(EvalError::unsupported(
            "the order of a set in which dive's order of field names and strings compares values of different kinds",
        )),
        SortOrder::Unknown => Err(EvalError::unsupported(
            "the order of a set of values of different kinds that is too large to decide",
        )),
    }
}

/// The longest set kept lazy whose elements are described.
const LISTED: u64 = 1 << 16;

/// Whether the canonical order of the elements of `set`, which may be kept lazy,
/// compares only values of one kind. `Exists` is always right. For a lazy
/// set, `Missing` says so of the sets it is made from, and a subset of its
/// elements may still have an order.
pub(crate) fn of_set(set: &Set, ctx: Ctx) -> Result<SortOrder> {
    match kept(set) {
        Some(Known::Canonical) => return Ok(SortOrder::Exists),
        Some(Known::Searched(order)) => return Ok(order),
        None => {}
    }
    if plain_set(set, ctx)? {
        return Ok(SortOrder::Exists);
    }
    let mut writer = Writer::new(ctx);
    let mut lists = Vec::new();
    let order = if writer.members(set, &mut lists)? {
        writer.order(lists)
    } else {
        SortOrder::Unknown
    };
    keep(set, Known::Searched(order));
    Ok(order)
}

/// What is known of `set`. Under an assumed reading the elements of a set
/// that is not stored may depend on the reading.
fn kept(set: &Set) -> Option<Known> {
    if set.kind() != SetKind::Enum && crate::eq3::reading_active() {
        return None;
    }
    set.known_order()
}

fn keep(set: &Set, known: Known) {
    if set.kind() == SetKind::Enum || !crate::eq3::reading_active() {
        set.keep_known_order(known);
    }
}

/// [`of_set`] for the sorted elements `elems` of a set, or a function's
/// arguments.
pub(crate) fn of_elements(elems: &[Value], ctx: Ctx) -> Result<SortOrder> {
    if plain_elements(elems, ctx)? {
        return Ok(SortOrder::Exists);
    }
    let mut writer = Writer::new(ctx);
    let list = writer.all(elems.iter())?;
    Ok(list.map_or(SortOrder::Unknown, |list| writer.order(vec![list])))
}

/// The order of what a library operator reads of its argument `arg`
/// ([`dive_ir::StdOp::order_read`]). An argument it does not take is left to
/// its own error.
pub(crate) fn of_argument(read: OrderRead, arg: &Value, ctx: Ctx) -> Result<SortOrder> {
    match (read, arg) {
        (OrderRead::Elements(_), Value::Set(set)) => of_set(set, ctx),
        (OrderRead::Domain(_), Value::Fcn(f)) if f.as_tuple().is_none() => {
            of_elements(&domain(f, ctx), ctx)
        }
        (OrderRead::Preimages(_), Value::Fcn(f)) if f.as_tuple().is_none() => preimages(f, ctx),
        (OrderRead::Text(_), _) => of_text(arg, ctx),
        _ => Ok(SortOrder::Exists),
    }
}

/// The arguments of `f` in order.
fn domain(f: &Fcn, ctx: Ctx) -> Vec<Value> {
    sorted(f, ctx).into_iter().map(|(key, _)| key).collect()
}

/// The pairs of `f` in the order of their arguments.
fn sorted(f: &Fcn, ctx: Ctx) -> Vec<(Value, &Value)> {
    let mut pairs: Vec<(Value, &Value)> = f.iter().collect();
    if f.order() != ctx.order {
        pairs.sort_by(|a, b| a.0.cmp_with(&b.0, ctx.order));
    }
    pairs
}

/// The order of the arguments that `f` maps to one value, for every value.
fn preimages(f: &Fcn, ctx: Ctx) -> Result<SortOrder> {
    let mut pairs = sorted(f, ctx);
    let keys: Vec<Value> = pairs.iter().map(|(key, _)| key.clone()).collect();
    if plain_elements(&keys, ctx)? {
        return Ok(SortOrder::Exists);
    }
    pairs.sort_by(|a, b| a.1.cmp_with(b.1, ctx.order));
    let mut writer = Writer::new(ctx);
    let mut lists = Vec::new();
    for same in pairs.chunk_by(|a, b| a.1 == b.1) {
        if same.len() < 2 {
            continue;
        }
        match writer.all(same.iter().map(|(key, _)| key))? {
            Some(list) => lists.push(list),
            None => return Ok(SortOrder::Unknown),
        }
    }
    Ok(writer.order(lists))
}

/// The order of every set and function domain inside `v`, which a text of it
/// writes one element after another: one order of the names for all.
fn of_text(v: &Value, ctx: Ctx) -> Result<SortOrder> {
    let mut seen = HashSet::new();
    let mut inside: Vec<Value> = Vec::new();
    let mut rest = vec![v.clone()];
    let mut plain = true;
    while let Some(v) = rest.pop() {
        match &v {
            Value::Set(set) => {
                if !seen.insert((0, set.addr())) {
                    continue;
                }
                plain = plain && plain_set(set, ctx)?;
                if let Some(written) = crate::tla_cmp::unbuilt_raw(set) {
                    rest.extend_from_slice(written);
                } else {
                    match set.kind() {
                        SetKind::Enum | SetKind::Raw | SetKind::Deferred => {
                            rest.extend_from_slice(&set.elements(ctx)?);
                        }
                        _ => rest.extend(set.components().into_iter().map(|(_, part)| part)),
                    }
                }
            }
            Value::Fcn(f) => {
                if !seen.insert((1, f.addr())) {
                    continue;
                }
                if f.as_tuple().is_none() {
                    let keys = domain(f, ctx);
                    plain = plain && plain_elements(&keys, ctx)?;
                    rest.extend(keys);
                }
                rest.extend(f.values().cloned());
            }
            _ => continue,
        }
        inside.push(v);
    }
    if plain {
        return Ok(SortOrder::Exists);
    }
    let mut writer = Writer::new(ctx);
    let mut lists = Vec::new();
    for v in &inside {
        let written = match v {
            Value::Set(set) => writer.members(set, &mut lists)?,
            Value::Fcn(f) if f.as_tuple().is_none() => match writer.all(domain(f, ctx).iter())? {
                Some(keys) => {
                    lists.push(keys);
                    true
                }
                None => false,
            },
            _ => true,
        };
        if !written {
            return Ok(SortOrder::Unknown);
        }
    }
    Ok(writer.order(lists))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Model,
    Bool,
    Int,
    Str,
    Set,
    Fcn,
}

fn kind(v: &Value) -> Kind {
    match v {
        Value::Model(_) => Kind::Model,
        Value::Bool(_) => Kind::Bool,
        Value::Int(_) | Value::BigInt(_) => Kind::Int,
        Value::Str(_) => Kind::Str,
        Value::Set(_) => Kind::Set,
        Value::Fcn(_) => Kind::Fcn,
    }
}

/// The kind of the sorted `elems` when it is one of those that the order
/// keeps together and that have no parts.
fn one_scalar(elems: &[Value]) -> Option<Kind> {
    let low = kind(elems.first()?);
    (matches!(low, Kind::Bool | Kind::Int | Kind::Str) && low == kind(elems.last()?)).then_some(low)
}

/// Whether the canonical order sorts `set`, which may be kept lazy, without
/// comparing two kinds. `false` is no proof of the opposite.
fn plain_set(set: &Set, ctx: Ctx) -> Result<bool> {
    if let Some(known) = kept(set) {
        return Ok(known == Known::Canonical);
    }
    if crate::tla_cmp::unbuilt_raw(set).is_some() {
        return Ok(false);
    }
    let plain = match set.kind() {
        SetKind::Interval | SetKind::Nat | SetKind::Int | SetKind::Strings => return Ok(true),
        SetKind::Subset | SetKind::FcnSet | SetKind::RcdSet | SetKind::Product | SetKind::Seq => {
            let mut plain = true;
            for (_, part) in set.components() {
                plain = plain && matches!(&part, Value::Set(part) if plain_set(part, ctx)?);
            }
            plain
        }
        SetKind::Enum | SetKind::Raw | SetKind::Deferred => {
            plain_elements(&set.elements(ctx)?, ctx)?
        }
    };
    if plain {
        keep(set, Known::Canonical);
    }
    Ok(plain)
}

/// Whether no two neighbors of the sorted `elems` are told apart by values
/// of two kinds. Then no two elements are: along the elements that agree
/// before some place, the values at that place are sorted too, so two kinds
/// there would meet at some neighbors.
fn plain_elements(elems: &[Value], ctx: Ctx) -> Result<bool> {
    if elems.len() < 2 || one_scalar(elems).is_some() {
        return Ok(true);
    }
    for pair in elems.windows(2) {
        if !plain_pair(&pair[0], &pair[1], ctx)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether the canonical order tells the different values `a` and `b` apart
/// by two values of one kind.
fn plain_pair(a: &Value, b: &Value, ctx: Ctx) -> Result<bool> {
    match (a, b) {
        (Value::Bool(_), Value::Bool(_))
        | (Value::Str(_), Value::Str(_))
        | (Value::Int(_) | Value::BigInt(_), Value::Int(_) | Value::BigInt(_)) => Ok(true),
        (Value::Model(a), Value::Model(b)) => Ok(a.mv_type() == b.mv_type()),
        (Value::Set(s), Value::Set(t)) => {
            let stored = |s: &Set| s.kind() == SetKind::Enum && s.order() == ctx.order;
            if !stored(s) || !stored(t) || !plain_set(s, ctx)? || !plain_set(t, ctx)? {
                return Ok(false);
            }
            let (xs, ys) = (s.elements(ctx)?, t.elements(ctx)?);
            if xs.len() != ys.len() {
                return Ok(true);
            }
            plain_rows(xs.iter().zip(ys.iter()), ctx)
        }
        (Value::Fcn(f), Value::Fcn(g)) => {
            if f.len() != g.len() {
                return Ok(true);
            }
            if let (Some(xs), Some(ys)) = (f.as_tuple(), g.as_tuple()) {
                return plain_rows(xs.iter().zip(ys), ctx);
            }
            if let (Some(xs), Some(ys)) = (f.as_record(), g.as_record())
                && f.order() == ctx.order
                && g.order() == ctx.order
            {
                // Different fields are names, which one order sorts.
                if xs.iter().zip(ys).any(|(x, y)| x.0 != y.0) {
                    return Ok(true);
                }
                return plain_rows(xs.iter().zip(ys).map(|(x, y)| (&x.1, &y.1)), ctx);
            }
            let (kf, kg) = (domain(f, ctx), domain(g, ctx));
            if !plain_elements(&kf, ctx)? || !plain_elements(&kg, ctx)? {
                return Ok(false);
            }
            if kf != kg {
                return plain_rows(kf.iter().zip(&kg), ctx);
            }
            let (vf, vg) = (sorted(f, ctx), sorted(g, ctx));
            plain_rows(vf.iter().zip(&vg).map(|(x, y)| (x.1, y.1)), ctx)
        }
        _ => Ok(false),
    }
}

/// [`plain_pair`] for the first two values that differ.
fn plain_rows<'a>(
    mut pairs: impl Iterator<Item = (&'a Value, &'a Value)>,
    ctx: Ctx,
) -> Result<bool> {
    match pairs.find(|(x, y)| x != y) {
        Some((x, y)) => plain_pair(x, y, ctx),
        None => Ok(true),
    }
}

/// Describes values as [`Parts`].
struct Writer {
    ctx: Ctx,
    parts: Parts,
    /// The parts of the sets (0) and functions (1) seen, by address. The
    /// value is held, so that no other one takes its place.
    seen: HashMap<(u8, usize), (Part, Value)>,
    /// Lists that have an order where a set that is not listed has one.
    beside: Vec<Vec<Part>>,
}

impl Writer {
    fn new(ctx: Ctx) -> Self {
        Self {
            ctx,
            parts: Parts::default(),
            seen: HashMap::new(),
            beside: Vec::new(),
        }
    }

    /// Which order of the names sorts all of `lists`.
    fn order(&mut self, mut lists: Vec<Vec<Part>>) -> SortOrder {
        // They are more than the set's order needs.
        let exact = self.beside.is_empty();
        lists.append(&mut self.beside);
        match self.parts.sort_order(&lists) {
            // The names of this run stand in the order of their first use.
            SortOrder::Exists if self.ctx.order == ValueOrder::Tlc => SortOrder::Other,
            SortOrder::Exists => SortOrder::Exists,
            order if exact => order,
            SortOrder::Other | SortOrder::Missing | SortOrder::Unknown => SortOrder::Unknown,
        }
    }

    /// The parts of `values`, or `None` when one cannot be described.
    fn all<'a>(&mut self, values: impl Iterator<Item = &'a Value>) -> Result<Option<Vec<Part>>> {
        let mut parts = Vec::new();
        for value in values {
            match self.part(value)? {
                Some(part) => parts.push(part),
                None => return Ok(None),
            }
        }
        Ok(Some(parts))
    }

    fn part(&mut self, v: &Value) -> Result<Option<Part>> {
        let at = match v {
            Value::Bool(value) => return Ok(Some(self.parts.boolean(*value))),
            Value::Int(_) | Value::BigInt(_) => {
                return Ok(v.as_int().map(|int| self.parts.int(int)));
            }
            Value::Str(text) => return Ok(Some(self.parts.string(text.as_str()))),
            Value::Model(name) => return Ok(Some(self.parts.model(name.as_str()))),
            Value::Set(set) => (0, set.addr()),
            Value::Fcn(f) => (1, f.addr()),
        };
        if let Some((part, _)) = self.seen.get(&at) {
            return Ok(Some(*part));
        }
        let part = match v {
            Value::Fcn(f) => {
                let values = self.all(f.values())?;
                if f.as_tuple().is_some() {
                    values.map(|values| self.parts.sequence(1, values))
                } else {
                    let keys: Vec<Value> = f.iter().map(|(key, _)| key).collect();
                    match (self.all(keys.iter())?, values) {
                        (Some(keys), Some(values)) => {
                            Some(self.parts.function(keys.into_iter().zip(values).collect()))
                        }
                        _ => None,
                    }
                }
            }
            Value::Set(set) => self.set(set)?,
            _ => None,
        };
        if let Some(part) = part {
            self.seen.insert(at, (part, v.clone()));
        }
        Ok(part)
    }

    /// A set inside another one.
    fn set(&mut self, set: &Set) -> Result<Option<Part>> {
        if let Some(elems) = self.listed(set)? {
            return Ok(Some(self.parts.set(elems)));
        }
        let mut lists = Vec::new();
        if !self.members(set, &mut lists)? {
            return Ok(None);
        }
        self.beside.append(&mut lists);
        // Equal sets hash alike, at whatever address.
        let mut hasher = std::hash::DefaultHasher::new();
        Value::Set(set.clone()).hash(&mut hasher);
        Ok(Some(self.parts.unlisted(hasher.finish())))
    }

    /// The elements of a set that has few or stores them, as written in one
    /// whose size depends on an equality TLA+ leaves open; `None` for any
    /// other.
    fn listed(&mut self, set: &Set) -> Result<Option<Vec<Part>>> {
        if let Some(written) = crate::tla_cmp::unbuilt_raw(set) {
            return self.all(written.iter());
        }
        if let Some((lo, hi)) = set.as_interval() {
            let (Some(lo), Some(hi)) = (lo.to_i64(), hi.to_i64()) else {
                return Ok(None);
            };
            if hi.saturating_sub(lo) >= LISTED.cast_signed() {
                return Ok(None);
            }
            return Ok(Some(
                (lo..=hi).map(|i| self.parts.int(Int::Small(i))).collect(),
            ));
        }
        let elems: Cow<'_, [Value]> = match set.stored_elements() {
            Some(elems) => elems.into(),
            None if matches!(
                set.kind(),
                SetKind::Nat | SetKind::Int | SetKind::Strings | SetKind::Seq
            ) =>
            {
                return Ok(None);
            }
            None if set.kind() == SetKind::Deferred
                || set.enumeration_bound(self.ctx).is_some_and(|n| n <= LISTED) =>
            {
                set.elements(self.ctx)?.to_vec().into()
            }
            None => return Ok(None),
        };
        self.all(elems.iter())
    }

    /// Adds the lists that must have an order for the elements of `set` to
    /// have one. `false` when they are not known.
    fn members(&mut self, set: &Set, lists: &mut Vec<Vec<Part>>) -> Result<bool> {
        match set.kind() {
            _ if crate::tla_cmp::unbuilt_raw(set).is_some() => {}
            SetKind::Interval | SetKind::Nat | SetKind::Int | SetKind::Strings => return Ok(true),
            SetKind::Subset
            | SetKind::FcnSet
            | SetKind::RcdSet
            | SetKind::Product
            | SetKind::Seq => {
                for (_, part) in set.components() {
                    let Value::Set(part) = &part else {
                        return Ok(false);
                    };
                    if !self.members(part, lists)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            SetKind::Enum | SetKind::Raw | SetKind::Deferred => {}
        }
        let list = self.listed(set)?;
        let listed = list.is_some();
        lists.extend(list);
        Ok(listed)
    }
}
