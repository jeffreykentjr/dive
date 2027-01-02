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
//! described to [`dive_value::sortable`], which the evaluator asks too. The
//! answers are kept for each stored value ([`Known`]), because a `CHOOSE` may
//! read one set in every state.

use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::BuildHasherDefault;

use dive_ir::OrderRead;
use dive_value::sortable::{Part, Parts, SortOrder};
use dive_value::{Cause, Int};

use crate::compare::{Class, class};
use crate::handle::Tag;
use crate::heap::{Heap, fcn_key};
use crate::node::{Kind, View};
use crate::strings::StringOrder;
use crate::symmetry::KeyHasher;
use crate::walk::Question;
use crate::{Error, Handle};

/// The error of an operator that reads the order of a set without one: TLC's
/// comparison fails with an error of this class.
pub(crate) fn no_order() -> Error {
    Error::eval_class(
        crate::TlcClass::GENERAL,
        "the order of a set needs a comparison of values of different kinds, which TLA+ does not give",
    )
    .caused_by(Cause::NoOrder)
}

/// The refusal of a choice from such a set that is too large to list.
pub(crate) fn no_order_large() -> Error {
    Error::unsupported(
        "CHOOSE over a set of more than 2^24 elements whose order needs a comparison of values of different kinds",
    )
}

/// Passes only where the canonical order is known to need no such comparison.
/// Another order that needs none gives its own result, not the one read here.
pub(crate) fn require(order: SortOrder) -> Result<(), Error> {
    match order {
        SortOrder::Exists => Ok(()),
        SortOrder::Missing => Err(no_order()),
        SortOrder::Other => Err(Error::unsupported(
            "the order of a set in which dive's order of field names and strings compares values of different kinds",
        )),
        SortOrder::Unknown => Err(Error::unsupported(
            "the order of a set of values of different kinds that is too large to decide",
        )),
    }
}

/// What is known about the order of the values of one heap.
///
/// The key is a handle with its value's hash: a transient handle's epoch
/// comes back after 2^29 resets. Compaction and recovery build a new heap, so
/// nothing here outlives the store that gave the handles out.
#[derive(Debug, Default)]
pub(crate) struct Known(RefCell<Facts>);

#[derive(Debug, Default)]
struct Facts {
    /// Sets the canonical order sorts without comparing two kinds.
    plain: HashMap<Handle, u64, BuildHasherDefault<KeyHasher>>,
    /// The answers of [`of_set`] for the others.
    asked: HashMap<Handle, (u64, SortOrder), BuildHasherDefault<KeyHasher>>,
}

/// The most entries of each table of [`Facts`]; a full one starts anew.
const KEPT: usize = 1 << 16;

/// The most elements of a set of rows ([`rows`]) that are compared at each
/// question. That costs less than to keep the answer.
const ROWS: usize = 16;

/// The most values described for one search.
const DESCRIBED: usize = 1 << 20;

/// The longest interval whose elements are described.
const LISTED: i64 = 1 << 16;

/// Whether the canonical order of the elements of the set `h`, which may be
/// kept lazy, compares only values of one kind. `Exists` is always right. For a
/// lazy set, `Missing` says so of the sets it is made from, and a subset of
/// its elements may still have an order.
pub(crate) fn of_set(heap: &Heap, h: Handle) -> Result<SortOrder, Error> {
    if !h.is_compound() {
        return Ok(SortOrder::Exists);
    }
    let v = heap.view(h);
    if v.kind == Kind::Set && (v.len() < 2 || one_scalar(heap, v.data).is_some()) {
        return Ok(SortOrder::Exists);
    }
    if v.kind == Kind::Set && rows(heap, v.data) {
        return Ok(SortOrder::Exists);
    }
    let hash = v.hash;
    if let Some(&(kept, order)) = heap.known.0.borrow().asked.get(&h)
        && kept == hash
    {
        return Ok(order);
    }
    if plain_set(heap, h)? {
        return Ok(SortOrder::Exists);
    }
    let mut writer = Writer::new(heap);
    let mut lists = Vec::new();
    let order = if writer.members(h, &mut lists)? {
        writer.order(lists)
    } else {
        SortOrder::Unknown
    };
    let mut facts = heap.known.0.borrow_mut();
    if facts.asked.len() >= KEPT {
        facts.asked.clear();
    }
    facts.asked.insert(h, (hash, order));
    Ok(order)
}

/// [`of_set`] for the sorted elements `elems` of a set, or a function's keys.
pub(crate) fn of_elements(heap: &Heap, elems: &[Handle]) -> Result<SortOrder, Error> {
    if plain_elements(heap, elems)? {
        return Ok(SortOrder::Exists);
    }
    let mut writer = Writer::new(heap);
    let list = writer.all(elems.iter().copied())?;
    Ok(match list {
        Some(list) => writer.order(vec![list]),
        None => SortOrder::Unknown,
    })
}

/// The order of what a library operator reads of its argument `arg`
/// ([`dive_ir::StdOp::order_read`]). An argument it does not take is left to
/// its own error.
pub(crate) fn of_argument(
    heap: &Heap,
    read: OrderRead,
    arg: Option<Handle>,
) -> Result<SortOrder, Error> {
    let Some(h) = arg.filter(|h| h.is_compound()) else {
        return Ok(SortOrder::Exists);
    };
    let v = heap.view(h);
    match read {
        OrderRead::Elements(_) if v.kind.is_set() => of_set(heap, h),
        OrderRead::Domain(_) if v.kind == Kind::Fcn => of_elements(heap, v.keys()),
        OrderRead::Preimages(_) if v.kind == Kind::Fcn => preimages(heap, &v),
        OrderRead::Text(_) => of_text(heap, h),
        _ => Ok(SortOrder::Exists),
    }
}

/// The order of the arguments that the function `v` maps to one value, for
/// every value.
fn preimages(heap: &Heap, v: &View<'_>) -> Result<SortOrder, Error> {
    let (keys, values) = (v.keys(), v.values());
    if plain_elements(heap, keys)? {
        return Ok(SortOrder::Exists);
    }
    let mut at: Vec<usize> = (0..keys.len()).collect();
    at.sort_by(|&i, &j| heap.cmp(values[i], values[j]));
    let mut writer = Writer::new(heap);
    let mut lists = Vec::new();
    for same in at.chunk_by(|&i, &j| heap.eq(values[i], values[j])) {
        if same.len() < 2 {
            continue;
        }
        match writer.all(same.iter().map(|&i| keys[i]))? {
            Some(list) => lists.push(list),
            None => return Ok(SortOrder::Unknown),
        }
    }
    Ok(writer.order(lists))
}

/// The order of every set and function domain inside `h`, which a text of it
/// writes one element after another: one order of the names for all.
fn of_text(heap: &Heap, h: Handle) -> Result<SortOrder, Error> {
    let mut seen = std::collections::HashSet::new();
    let mut inside = Vec::new();
    let mut rest = vec![h];
    let mut plain = true;
    while let Some(h) = rest.pop() {
        if !h.is_compound() || !seen.insert(h) {
            continue;
        }
        heap.work_poll()?;
        let v = heap.view(h);
        match v.kind {
            Kind::BigInt | Kind::Interval | Kind::BigRange | Kind::Nat | Kind::Int => continue,
            Kind::Fcn => plain = plain && plain_elements(heap, v.keys())?,
            Kind::IntFcn => {}
            _ => plain = plain && plain_set(heap, h)?,
        }
        inside.push(h);
        rest.extend_from_slice(v.data);
    }
    if plain {
        return Ok(SortOrder::Exists);
    }
    let mut writer = Writer::new(heap);
    let mut lists = Vec::new();
    for h in inside {
        let v = heap.view(h);
        let written = match v.kind {
            Kind::IntFcn => true,
            Kind::Fcn => match writer.all(v.keys().iter().copied())? {
                Some(keys) => {
                    lists.push(keys);
                    true
                }
                None => false,
            },
            _ => writer.members(h, &mut lists)?,
        };
        if !written {
            return Ok(SortOrder::Unknown);
        }
    }
    Ok(writer.order(lists))
}

/// The class of the sorted `elems` when it is one of the scalar classes, each
/// of which the order keeps together.
fn one_scalar(heap: &Heap, elems: &[Handle]) -> Option<Class> {
    let low = class(heap, *elems.first()?);
    (low.is_scalar() && low == class(heap, *elems.last()?)).then_some(low)
}

/// Whether every element of `h` is an integer.
fn integers(heap: &Heap, h: Handle, depth: u8) -> bool {
    if depth > 16 || !h.is_compound() {
        return false;
    }
    let v = heap.view(h);
    match v.kind {
        Kind::Interval | Kind::BigRange | Kind::Nat | Kind::Int => true,
        Kind::Set => v.is_empty() || one_scalar(heap, v.data) == Some(Class::Int),
        Kind::SetEnum => v.data.iter().all(|&e| class(heap, e) == Class::Int),
        Kind::Minus | Kind::SetPred => integers(heap, v.data[0], depth + 1),
        Kind::Union => v.data.iter().all(|&side| integers(heap, side, depth + 1)),
        _ => false,
    }
}

/// Whether the canonical order sorts the set `h`, which may be kept lazy,
/// without comparing two kinds. `false` is no proof of the opposite.
fn plain_set(heap: &Heap, h: Handle) -> Result<bool, Error> {
    if !h.is_compound() {
        return Ok(false);
    }
    let v = heap.view(h);
    match v.kind {
        Kind::Set => {
            if v.len() < 2 || one_scalar(heap, v.data).is_some() {
                return Ok(true);
            }
            if rows(heap, v.data) {
                return Ok(true);
            }
            let hash = v.hash;
            if heap.known.0.borrow().plain.get(&h) == Some(&hash) {
                return Ok(true);
            }
            let plain = plain_elements(heap, v.data)?;
            if plain {
                let mut facts = heap.known.0.borrow_mut();
                if facts.plain.len() >= KEPT {
                    facts.plain.clear();
                }
                facts.plain.insert(h, hash);
            }
            Ok(plain)
        }
        // Its elements are told apart where those of a part are.
        Kind::Subset
        | Kind::FcnSet
        | Kind::Product
        | Kind::SeqSet
        | Kind::RecSet
        | Kind::Minus
        | Kind::SetPred => {
            if let Some(plain) = heap.walks.enter(Question::Plain, h) {
                return Ok(plain);
            }
            let plain = match v.kind {
                Kind::RecSet => all_plain(heap, &v.data[v.data.len() / 2..]),
                Kind::Minus | Kind::SetPred => plain_set(heap, v.data[0]),
                _ => all_plain(heap, v.data),
            };
            heap.walks.leave(Question::Plain, h, plain.as_ref().ok());
            plain
        }
        _ => Ok(integers(heap, h, 0)),
    }
}

/// Whether the sorted `elems` are few tuples in which the first values that
/// differ between two neighbors are two numbers, two names or two truth
/// values. `false` says nothing.
fn rows(heap: &Heap, elems: &[Handle]) -> bool {
    elems.len() <= ROWS
        && elems.windows(2).all(|pair| {
            if !pair[0].is_compound() || !pair[1].is_compound() {
                return false;
            }
            let (a, b) = (heap.view(pair[0]), heap.view(pair[1]));
            if (a.kind, b.kind) != (Kind::IntFcn, Kind::IntFcn) {
                return false;
            }
            if a.data.len() != b.data.len() || a.lo != b.lo {
                return true;
            }
            let differ = a.data.iter().zip(b.data).find(|(x, y)| x != y);
            differ.is_some_and(|(x, y)| {
                x.tag() == y.tag() && matches!(x.tag(), Tag::Int | Tag::Str | Tag::Bool)
            })
        })
}

fn all_plain(heap: &Heap, sets: &[Handle]) -> Result<bool, Error> {
    for &set in sets {
        if !plain_set(heap, set)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether no two neighbors of the sorted `elems` are told apart by values
/// of two kinds. Then no two elements are: along the elements that agree
/// before some place, the values at that place are sorted too, so two kinds
/// there would meet at some neighbors.
fn plain_elements(heap: &Heap, elems: &[Handle]) -> Result<bool, Error> {
    if elems.len() < 2 || one_scalar(heap, elems).is_some() {
        return Ok(true);
    }
    for pair in elems.windows(2) {
        heap.work_poll()?;
        if !plain_pair(heap, pair[0], pair[1])? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether the canonical order tells the different values `a` and `b` apart
/// by two values of one kind.
fn plain_pair(heap: &Heap, a: Handle, b: Handle) -> Result<bool, Error> {
    let kind = class(heap, a);
    if kind != class(heap, b) {
        return Ok(false);
    }
    match kind {
        Class::Bool | Class::Int | Class::Str => Ok(true),
        Class::Model => {
            let of = |h: Handle| h.as_model_id().and_then(|id| heap.model_type(id));
            Ok(of(a) == of(b))
        }
        Class::Set => {
            if !a.is_compound() || !b.is_compound() {
                return Ok(false);
            }
            let (va, vb) = (heap.view(a), heap.view(b));
            Ok((va.kind, vb.kind) == (Kind::Set, Kind::Set)
                && plain_set(heap, a)?
                && plain_set(heap, b)?
                && (va.len() != vb.len() || plain_rows(heap, va.data, vb.data)?))
        }
        Class::Fcn => {
            let (va, vb) = (heap.view(a), heap.view(b));
            if va.len() != vb.len() {
                return Ok(true);
            }
            match (va.kind, vb.kind) {
                (Kind::IntFcn, Kind::IntFcn) if va.lo != vb.lo => Ok(true),
                (Kind::IntFcn, Kind::IntFcn) => plain_rows(heap, va.data, vb.data),
                (Kind::Fcn, Kind::Fcn) => {
                    let (ka, kb) = (va.keys(), vb.keys());
                    if !plain_elements(heap, ka)? {
                        return Ok(false);
                    }
                    if ka == kb || ka.iter().zip(kb).all(|(&x, &y)| heap.eq(x, y)) {
                        return plain_rows(heap, va.values(), vb.values());
                    }
                    Ok(plain_elements(heap, kb)? && plain_rows(heap, ka, kb)?)
                }
                // The domain of one is an interval.
                (Kind::Fcn, _) => Ok(one_scalar(heap, va.keys()) == Some(Class::Int)),
                _ => Ok(one_scalar(heap, vb.keys()) == Some(Class::Int)),
            }
        }
    }
}

/// [`plain_pair`] for the first two values that differ in rows of one length.
fn plain_rows(heap: &Heap, xs: &[Handle], ys: &[Handle]) -> Result<bool, Error> {
    match xs.iter().zip(ys).find(|&(&x, &y)| !heap.eq(x, y)) {
        Some((&x, &y)) => plain_pair(heap, x, y),
        None => Ok(true),
    }
}

/// Describes a heap's values as [`Parts`].
struct Writer<'h> {
    heap: &'h Heap,
    parts: Parts,
    seen: HashMap<Handle, Part>,
    /// Lists that have an order where a set that is not listed has one.
    beside: Vec<Vec<Part>>,
    left: usize,
}

impl<'h> Writer<'h> {
    fn new(heap: &'h Heap) -> Self {
        Self {
            heap,
            parts: Parts::default(),
            seen: HashMap::new(),
            beside: Vec::new(),
            left: DESCRIBED,
        }
    }

    /// Which order of the names sorts all of `lists`.
    fn order(&mut self, mut lists: Vec<Vec<Part>>) -> SortOrder {
        // They are more than the set's order needs.
        let exact = self.beside.is_empty();
        lists.append(&mut self.beside);
        match self.parts.sort_order(&lists) {
            // The names of this run stand in the order of their first use.
            SortOrder::Exists if self.heap.store().strings().order() == StringOrder::Token => {
                SortOrder::Other
            }
            SortOrder::Exists => SortOrder::Exists,
            order if exact => order,
            SortOrder::Other | SortOrder::Missing | SortOrder::Unknown => SortOrder::Unknown,
        }
    }

    /// The parts of `values`, or `None` when they are too many.
    fn all(&mut self, values: impl Iterator<Item = Handle>) -> Result<Option<Vec<Part>>, Error> {
        let mut parts = Vec::with_capacity(values.size_hint().0.min(DESCRIBED));
        for value in values {
            match self.part(value)? {
                Some(part) => parts.push(part),
                None => return Ok(None),
            }
        }
        Ok(Some(parts))
    }

    fn part(&mut self, h: Handle) -> Result<Option<Part>, Error> {
        let Some(left) = self.left.checked_sub(1) else {
            return Ok(None);
        };
        self.left = left;
        self.heap.work_poll()?;
        if let Some(value) = h.as_int() {
            return Ok(Some(self.parts.int(Int::Small(value))));
        }
        if let Some(value) = h.as_bool() {
            return Ok(Some(self.parts.boolean(value)));
        }
        let strings = self.heap.store().strings();
        if let Some(id) = h.as_str_id() {
            return Ok(strings.text(id).map(|text| self.parts.string(&text)));
        }
        if let Some(id) = h.as_model_id() {
            return Ok(strings.text(id).map(|text| self.parts.model(&text)));
        }
        if !h.is_compound() {
            return Ok(None);
        }
        if let Some(&part) = self.seen.get(&h) {
            return Ok(Some(part));
        }
        let v = self.heap.view(h);
        let part = match v.kind {
            Kind::BigInt => match self.heap.big(h) {
                Some(big) => self.parts.int(Int::from_big(big)),
                None => return Ok(None),
            },
            Kind::IntFcn => match self.all(v.data.iter().copied())? {
                Some(values) => self.parts.sequence(v.lo, values),
                None => return Ok(None),
            },
            Kind::Fcn => {
                let n = v.len();
                let keys = self.all((0..n).map(|i| fcn_key(&v, i)))?;
                let values = self.all(v.values().iter().copied())?;
                let (Some(keys), Some(values)) = (keys, values) else {
                    return Ok(None);
                };
                self.parts.function(keys.into_iter().zip(values).collect())
            }
            // The value is a function that only the evaluator computes.
            Kind::Lambda => return Ok(None),
            _ => {
                if let Some(elems) = self.listed(h)? {
                    self.parts.set(elems)
                } else {
                    let mut lists = Vec::new();
                    if !self.members(h, &mut lists)? {
                        return Ok(None);
                    }
                    self.beside.append(&mut lists);
                    self.parts.unlisted(v.hash)
                }
            }
        };
        self.seen.insert(h, part);
        Ok(Some(part))
    }

    /// The elements of a set that holds them, as written in one whose size
    /// depends on an equality TLA+ leaves open; `None` for any other.
    fn listed(&mut self, h: Handle) -> Result<Option<Vec<Part>>, Error> {
        let v = self.heap.view(h);
        match v.kind {
            Kind::Set | Kind::SetEnum => self.all(v.data.iter().copied()),
            Kind::Interval => {
                let Some(hi) = v.data.first().and_then(|hi| hi.as_int()) else {
                    return Ok(None);
                };
                if hi.saturating_sub(v.lo) >= LISTED {
                    return Ok(None);
                }
                Ok(Some(
                    (v.lo..=hi).map(|i| self.parts.int(Int::Small(i))).collect(),
                ))
            }
            Kind::Union => {
                let (Some(mut left), Some(right)) =
                    (self.listed(v.data[0])?, self.listed(v.data[1])?)
                else {
                    return Ok(None);
                };
                left.extend(right);
                Ok(Some(left))
            }
            _ => Ok(None),
        }
    }

    /// Adds the lists that must have an order for the elements of the set `h`
    /// to have one. `false` when they are not known.
    fn members(&mut self, h: Handle, lists: &mut Vec<Vec<Part>>) -> Result<bool, Error> {
        if !h.is_compound() {
            return Ok(false);
        }
        if integers(self.heap, h, 0) {
            return Ok(true);
        }
        let v = self.heap.view(h);
        let sets = match v.kind {
            Kind::Subset | Kind::FcnSet | Kind::Product | Kind::SeqSet => v.data,
            Kind::RecSet => &v.data[v.data.len() / 2..],
            Kind::Minus | Kind::SetPred => &v.data[..1],
            Kind::Set | Kind::SetEnum | Kind::Union => {
                let Some(list) = self.listed(h)? else {
                    return Ok(false);
                };
                lists.push(list);
                return Ok(true);
            }
            _ => return Ok(false),
        };
        for &set in sets {
            if !self.members(set, lists)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::store::Store;

    struct Random(u64);

    impl Random {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            usize::try_from((self.0 >> 33) % n as u64).unwrap_or(0)
        }

        fn value(&mut self, heap: &mut Heap, depth: usize) -> Result<Handle, Error> {
            let below = depth.saturating_sub(1);
            match if depth == 0 { 0 } else { self.below(6) } {
                0 => Ok(match self.below(12) {
                    0..=6 => Handle::int(i64::try_from(self.below(3)).unwrap_or(0))
                        .unwrap_or(Handle::TRUE),
                    7 => heap.string("p")?,
                    8 => heap.string("q")?,
                    9 => heap.string("")?,
                    10 => Handle::TRUE,
                    _ => Handle::model(heap.store().strings().intern("C")?),
                }),
                1 => {
                    let n = self.below(3);
                    let values = (0..n)
                        .map(|_| self.value(heap, below))
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok(heap.tuple(&values))
                }
                2 => {
                    let n = self.below(3);
                    let mut elems = (0..n)
                        .map(|_| self.value(heap, below))
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok(heap.set_from(&mut elems))
                }
                3 => {
                    let (a, b) = (self.value(heap, below)?, self.value(heap, below)?);
                    let mut pairs = vec![(a, self.value(heap, 0)?)];
                    if !heap.eq(a, b) {
                        pairs.push((b, self.value(heap, 0)?));
                    }
                    Ok(heap.fcn_from_pairs(&mut pairs))
                }
                _ => {
                    let mut pairs = Vec::new();
                    for name in ["p", "q"] {
                        pairs.push((heap.string(name)?, self.value(heap, below)?));
                    }
                    Ok(heap.fcn_from_pairs(&mut pairs))
                }
            }
        }
    }

    /// What is known of a set is not taken for another set that has its
    /// handle in a later heap, as after compaction or recovery.
    #[test]
    fn a_handle_of_another_heap_is_another_set() -> Result<(), Error> {
        let mut handles = Vec::new();
        for (first, expected) in [
            (Handle::int(1), SortOrder::Exists),
            (Some(Handle::TRUE), SortOrder::Missing),
        ] {
            let mut heap = Heap::new(Arc::new(Store::default()), false, false);
            let (first, one) = (first.unwrap_or(Handle::TRUE), Handle::int(1));
            let (one, two) = (one.unwrap_or(Handle::TRUE), Handle::int(2));
            let two = two.unwrap_or(Handle::TRUE);
            let mut elems = vec![heap.tuple(&[first, two]), heap.tuple(&[one, one])];
            let set = heap.set_from(&mut elems);
            assert_eq!(of_set(&heap, set)?, expected);
            assert_eq!(of_set(&heap, set)?, expected);
            handles.push(set);
        }
        assert_eq!(handles[0], handles[1]);
        Ok(())
    }

    /// The pass over neighbors never gives an order that the search denies.
    #[test]
    fn neighbors_agree_with_the_search() -> Result<(), Error> {
        let mut heap = Heap::new(Arc::new(Store::default()), false, false);
        let mut random = Random(3);
        let (mut plain, mut searched, mut other, mut missing) = (0, 0, 0, 0);
        for round in 0..30_000 {
            let mut elems = Vec::new();
            for _ in 0..2 + random.below(3) {
                elems.push(random.value(&mut heap, 1 + round % 3)?);
            }
            let set = heap.set_from(&mut elems);
            let mut writer = Writer::new(&heap);
            let mut lists = Vec::new();
            assert!(writer.members(set, &mut lists)?);
            let expected = writer.order(lists);
            assert_eq!(of_set(&heap, set)?, expected, "{:?}", heap.view(set).data);
            // Again, from what was kept.
            assert_eq!(of_set(&heap, set)?, expected);
            match expected {
                SortOrder::Exists if plain_set(&heap, set)? => plain += 1,
                SortOrder::Exists => searched += 1,
                SortOrder::Other => other += 1,
                _ => missing += 1,
            }
            if round % 100 == 99 {
                heap.reset();
            }
        }
        assert!(
            plain > 2_000 && searched > 50 && other > 50 && missing > 2_000,
            "{plain} {searched} {other} {missing}"
        );
        Ok(())
    }
}
