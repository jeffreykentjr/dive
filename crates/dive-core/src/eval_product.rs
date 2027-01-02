//! Bounded symbolic finiteness and Product cardinality. Source: tlaplus value
//! isFinite/isEmpty/size methods, Sequences.isFinite and Nat/Int overrides,
//! 94d0c50.

use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};

use super::Machine;
use crate::handle::Tag;
use crate::node::Kind;
use crate::walk::{Kept, Question};
use crate::{Error, Handle};

/// The most bits an exact composite size may have.
const MAX_SIZE_BITS: u64 = 1 << 20;

fn too_large() -> Error {
    Error::unsupported("Cardinality of a set of more than 2^(2^20) elements")
}

/// What is known of the size of a difference of an infinite set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Extent {
    /// It has no element.
    Empty,
    /// It has infinitely many.
    Infinite,
    /// Neither is proved.
    Unknown,
}

/// The size of the domain of a function or a set of functions, as far as it
/// is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DomainSize {
    Empty,
    /// Finite, listed and not empty.
    Listed,
    Infinite,
    Unknown,
}

fn refused() -> Error {
    Error::unsupported("Cardinality/IsFiniteSet of a Product with an unproved factor shape or size")
}

fn bounded(n: u64) -> Result<u64, Error> {
    if i32::try_from(n).is_ok() {
        Ok(n)
    } else {
        Err(refused())
    }
}

impl Machine {
    /// What `run` finds about `h`, asked once in a walk ([`crate::walk`]).
    pub(super) fn once<T: Kept>(
        &mut self,
        question: Question,
        h: Handle,
        run: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        if let Some(found) = self.heap.walks.enter(question, h) {
            return Ok(found);
        }
        let found = run(self);
        self.heap.walks.leave(question, h, found.as_ref().ok());
        found
    }

    /// Whether an empty factor may decide finiteness before later factors
    /// are proved. TLC's `isFinite` stops at the first empty factor it meets,
    /// so a later non-set factor answers TRUE or fails by encounter order.
    /// Product and function-set operands are met in source order in both
    /// profiles, the order TLC uses, and the goldens pin those answers
    /// (`IsFiniteSet({} \X 0)` is TRUE). Record fields are met in TLC's
    /// intern order only under token string order; canonical field order
    /// would make `[a : {}, b : 0]` answer TRUE where TLC may fail, so there
    /// every field is proved first and an unproved one refuses.
    fn source_factor_order(&self, kind: Kind) -> bool {
        kind != Kind::RecSet
            || self.heap.store().semantics().string_order == crate::strings::StringOrder::Token
    }

    pub(super) fn symbolic_finiteness(&mut self, h: Handle) -> Result<bool, Error> {
        if matches!(
            self.heap.kind(h),
            Some(
                Kind::Product
                    | Kind::Subset
                    | Kind::FcnSet
                    | Kind::RecSet
                    | Kind::SeqSet
                    | Kind::Union
                    | Kind::Minus
            )
        ) {
            self.factor_finiteness(h, 0)
        } else {
            self.charge(1)?;
            self.require_set_or_function(h)?;
            Ok(self.heap.is_finite(h))
        }
    }

    /// TLC's `Value.isFinite` raises for a number, Boolean, string or model
    /// value; [`crate::heap::Heap::is_finite`] is asked about sets and answers
    /// yes for them.
    fn require_set_or_function(&mut self, h: Handle) -> Result<(), Error> {
        let what = match h.tag() {
            Tag::Int => "integer",
            Tag::Bool => "boolean",
            Tag::Model => "model value",
            Tag::Str => {
                let semantics = self.heap.store().semantics();
                // TLA+ makes `""` and `<<>>` one value.
                let empty = h
                    .as_str_id()
                    .and_then(|id| self.heap.store().strings().text(id))
                    .is_some_and(|text| text.is_empty());
                if empty && !semantics.tlc_comparisons {
                    return Ok(());
                }
                "string"
            }
            _ if self.heap.kind(h) == Some(Kind::BigInt) => "integer",
            _ => return Ok(()),
        };
        let shown = crate::print::tlc_string(&mut self.heap, h)?;
        Err(super::general(&format!(
            "Attempted to check if the {what} {shown} is a finite set."
        )))
    }

    /// Mathematical Boolean finiteness, distinct from complete finite size admission.
    /// Known infinite factors never turn an unknown operand into a false answer.
    fn factor_finiteness(&mut self, h: Handle, depth: u8) -> Result<bool, Error> {
        self.charge(1)?;
        self.once(Question::FactorFinite, h, |m| {
            m.factor_finiteness_whole(h, depth)
        })
    }

    fn factor_finiteness_whole(&mut self, h: Handle, depth: u8) -> Result<bool, Error> {
        if depth >= 64 || !h.is_compound() || self.heap.is_lazy(h) {
            return Err(refused());
        }
        let view = self.heap.view(h);
        let (kind, len) = (view.kind, view.data.len());
        match kind {
            Kind::Nat | Kind::Int if len == 0 => Ok(false),
            Kind::Subset if len == 1 => {
                let base = view.data[0];
                self.factor_finiteness(base, depth + 1)
            }
            Kind::Union if len == 2 => {
                let left = view.data[0];
                let right = view.data[1];
                let left_finite = self.factor_finiteness(left, depth + 1)?;
                let right_finite = self.factor_finiteness(right, depth + 1)?;
                Ok(left_finite && right_finite)
            }
            Kind::Minus if len == 2 => {
                let left = view.data[0];
                match self.minus_extent(h, depth + 1)? {
                    Extent::Infinite => Ok(false),
                    Extent::Empty => Ok(true),
                    Extent::Unknown if self.factor_finiteness(left, depth + 1)? => Ok(true),
                    Extent::Unknown => Err(refused()),
                }
            }
            Kind::SeqSet if len == 1 => {
                let range = view.data[0];
                if !self.factor_finiteness(range, depth + 1)? {
                    return Ok(false);
                }
                self.finite_empty(range, depth + 1)
            }
            Kind::Product | Kind::RecSet
                if (kind == Kind::Product && len >= 2)
                    || (kind == Kind::RecSet && len.is_multiple_of(2)) =>
            {
                let tlc_order = self.source_factor_order(kind);
                let (mut all_finite, mut any_empty) = (true, false);
                let start = if kind == Kind::RecSet { len / 2 } else { 0 };
                for index in start..len {
                    let child = self.heap.view(h).data[index];
                    if self.factor_finiteness(child, depth + 1)? {
                        if !any_empty && self.finite_empty(child, depth + 1)? {
                            if tlc_order {
                                return Ok(true);
                            }
                            any_empty = true;
                        }
                    } else {
                        all_finite = false;
                    }
                }
                Ok(any_empty || all_finite)
            }
            Kind::FcnSet if len == 2 => {
                let (domain, range) = (view.data[0], view.data[1]);
                let finite_domain = self.factor_finiteness(domain, depth + 1)?;
                if finite_domain && self.finite_empty(domain, depth + 1)? {
                    return Ok(true);
                }
                let finite_range = self.factor_finiteness(range, depth + 1)?;
                if finite_range && self.finite_empty(range, depth + 1)? {
                    return Ok(true);
                }
                if finite_domain && finite_range {
                    return Ok(true);
                }
                Ok(finite_range && self.finite_size(range, depth + 1)? == 1)
            }
            _ if self.finite_factor(h, depth)? => Ok(true),
            _ => Err(refused()),
        }
    }

    /// How large the [`Kind::Minus`] `h` is: `A \ B1 \ ... \ Bn` for an `A`
    /// that is no difference is empty when some `Bi` contains `A`, and
    /// infinite when `A` is and each `Bi` is finite, or lies in `Nat` while
    /// `A` is `Int`.
    pub(super) fn minus_extent(&mut self, h: Handle, depth: u8) -> Result<Extent, Error> {
        self.charge(1)?;
        let (mut base, mut removed) = (h, Vec::new());
        while self.heap.kind(base) == Some(Kind::Minus) {
            self.charge(1)?;
            let [a, b] = *self.heap.view(base).data else {
                return Err(Error::internal("a set difference without its two sets"));
            };
            removed.push(b);
            base = a;
        }
        let kind = self.heap.kind(base);
        let tlc = self.heap.store().semantics().tlc_comparisons;
        let mut all_leave_infinite = true;
        for b in removed {
            let within = self.heap.kind(b);
            if self.heap.is_finite(b) {
                continue;
            }
            // TLC does not size the difference of two infinite sets.
            if tlc {
                return Ok(Extent::Unknown);
            }
            if within == kind && matches!(kind, Some(Kind::Nat | Kind::Int))
                || kind == Some(Kind::Nat) && within == Some(Kind::Int)
            {
                return Ok(Extent::Empty);
            }
            all_leave_infinite &= kind == Some(Kind::Int) && self.within_naturals(b);
        }
        if !all_leave_infinite || self.factor_finiteness(base, depth + 1)? {
            return Ok(Extent::Unknown);
        }
        Ok(Extent::Infinite)
    }

    /// Whether the domain `d` of a function is `dom`, the domain of a set of
    /// functions, for two sets that are not written alike and of which one
    /// mentions a [`Kind::Minus`]; `None` when neither does. How a difference
    /// is written does not tell it from another set (`Nat \ (Nat \ {1})` is
    /// `{1}`), so the answer comes from their sizes or from an element that
    /// only one of them has.
    ///
    /// # Errors
    /// A named refusal when neither decides.
    pub(super) fn difference_domain(
        &mut self,
        d: Handle,
        dom: Handle,
    ) -> Result<Option<bool>, Error> {
        use DomainSize::{Empty, Infinite, Listed};
        let lazy = self.heap.mentions_minus(d);
        if !lazy && !self.heap.mentions_minus(dom) {
            return Ok(None);
        }
        let (left, right) = (self.domain_size(d)?, self.domain_size(dom)?);
        match (left, right) {
            (Empty, Listed | Infinite)
            | (Listed, Empty | Infinite)
            | (Infinite, Empty | Listed) => {
                return Ok(Some(false));
            }
            (Empty, Empty) if !lazy => return Ok(Some(true)),
            _ => {}
        }
        for (size, listed, other) in [(left, d, dom), (right, dom, d)] {
            if size == Listed {
                let elements = self.work_elements(listed)?;
                for (i, &element) in elements.iter().enumerate() {
                    if !self.member(element, other)? {
                        if self.order_moves(&elements) {
                            self.try_rest(&elements[i + 1..], |m, e| m.member(e, other))?;
                        }
                        return Ok(Some(false));
                    }
                }
            }
        }
        Err(Error::unsupported(
            "comparing the domain of a function with a difference of infinite sets",
        ))
    }

    fn domain_size(&mut self, h: Handle) -> Result<DomainSize, Error> {
        if !h.is_compound() {
            return Ok(DomainSize::Empty);
        }
        Ok(match self.heap.kind(h) {
            Some(Kind::Minus) => match self.minus_extent(h, 0)? {
                Extent::Empty => DomainSize::Empty,
                Extent::Infinite => DomainSize::Infinite,
                Extent::Unknown => DomainSize::Unknown,
            },
            Some(Kind::Nat | Kind::Int) => DomainSize::Infinite,
            Some(Kind::Set | Kind::Interval) if !self.heap.mentions_minus(h) => {
                if self.member_set_empty(h, 0)? {
                    DomainSize::Empty
                } else {
                    DomainSize::Listed
                }
            }
            _ => DomainSize::Unknown,
        })
    }

    /// Whether `h` is `Nat` or a difference that starts from it.
    fn within_naturals(&self, mut h: Handle) -> bool {
        while self.heap.kind(h) == Some(Kind::Minus) {
            let Some(&a) = self.heap.view(h).data.first() else {
                return false;
            };
            h = a;
        }
        self.heap.kind(h) == Some(Kind::Nat)
    }

    pub(super) fn finite_product(&mut self, h: Handle) -> Result<(), Error> {
        if self.finite_factor(h, 0)? {
            Ok(())
        } else {
            Err(refused())
        }
    }

    /// Complete read-only admission: every constructor operand must itself be
    /// admitted. No scalar, infinite, deferred or unknown operand is guessed.
    fn finite_factor(&mut self, h: Handle, depth: u8) -> Result<bool, Error> {
        self.charge(1)?;
        // Too deep here may be admitted nearer the top, so a walk keeps only yes.
        let admitted = self.once(Question::Admitted, h, |m| {
            Ok(m.finite_factor_whole(h, depth)?.then_some(true))
        })?;
        Ok(admitted.is_some())
    }

    fn finite_factor_whole(&mut self, h: Handle, depth: u8) -> Result<bool, Error> {
        if depth >= 64 || !h.is_compound() || self.heap.is_lazy(h) {
            return Ok(false);
        }
        let view = self.heap.view(h);
        let (kind, lo, len) = (view.kind, view.lo, view.data.len());
        match kind {
            Kind::Set | Kind::SetEnum => Ok(true),
            Kind::Interval => Ok(view
                .data
                .first()
                .and_then(|v| v.as_int())
                .is_some_and(|hi| {
                    hi < lo
                        || hi
                            .checked_sub(lo)
                            .and_then(|n| n.checked_add(1))
                            .is_some_and(|n| n <= i64::from(i32::MAX))
                })),
            Kind::BigRange => Ok(self
                .heap
                .big_range_len(h)
                .is_some_and(|n| n <= num_bigint::BigInt::from(i32::MAX))),
            Kind::Subset | Kind::FcnSet | Kind::Product | Kind::RecSet => {
                let valid = match kind {
                    Kind::Subset => len == 1,
                    Kind::FcnSet => len == 2,
                    Kind::Product => len >= 2,
                    Kind::RecSet => len.is_multiple_of(2),
                    _ => false,
                };
                if !valid {
                    return Ok(false);
                }
                let start = if kind == Kind::RecSet { len / 2 } else { 0 };
                for index in start..len {
                    let child = self.heap.view(h).data[index];
                    if !self.finite_factor(child, depth + 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// Source emptiness for known shapes, refusing any demanded unknown shape.
    /// Explicit storage is counted without normalization; short circuits match TLC.
    fn finite_empty(&mut self, h: Handle, depth: u8) -> Result<bool, Error> {
        self.charge(1)?;
        self.once(Question::Empty, h, |m| m.finite_empty_whole(h, depth))
    }

    fn finite_empty_whole(&mut self, h: Handle, depth: u8) -> Result<bool, Error> {
        if depth >= 64 {
            return Err(refused());
        }
        let view = self.heap.view(h);
        let (kind, lo, len) = (view.kind, view.lo, view.data.len());
        match kind {
            Kind::Nat | Kind::Int if len == 0 => Ok(false),
            Kind::Minus => match self.minus_extent(h, depth + 1)? {
                Extent::Infinite => Ok(false),
                Extent::Empty => Ok(true),
                Extent::Unknown => Err(refused()),
            },
            Kind::Set | Kind::SetEnum => Ok(len == 0),
            Kind::Interval => Ok(view
                .data
                .first()
                .and_then(|v| v.as_int())
                .ok_or_else(refused)?
                < lo),
            Kind::BigRange | Kind::Subset | Kind::SeqSet => Ok(false),
            Kind::FcnSet => {
                let (domain, range) = (view.data[0], view.data[1]);
                Ok(
                    !self.finite_empty(domain, depth + 1)?
                        && self.finite_empty(range, depth + 1)?,
                )
            }
            Kind::Product | Kind::RecSet => {
                let start = if kind == Kind::RecSet { len / 2 } else { 0 };
                for index in start..len {
                    let child = self.heap.view(h).data[index];
                    if self.finite_empty(child, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => Err(refused()),
        }
    }

    /// The exact size of a function, record, product or powerset set, from
    /// the sizes of its operands, without enumerating it (canonical integer
    /// semantics). Operands are materialized explicit sets, intervals or such
    /// sets again; `None` for any other shape, which the caller sizes as
    /// before.
    pub(super) fn exact_composite_size(
        &mut self,
        h: Handle,
        depth: u8,
    ) -> Result<Option<BigInt>, Error> {
        self.charge(1)?;
        self.once(Question::ExactSize, h, |m| {
            m.exact_composite_size_whole(h, depth)
        })
    }

    fn exact_composite_size_whole(
        &mut self,
        h: Handle,
        depth: u8,
    ) -> Result<Option<BigInt>, Error> {
        if depth >= 64 || !h.is_compound() || self.heap.is_lazy(h) {
            return Ok(None);
        }
        let view = self.heap.view(h);
        let (kind, lo) = (view.kind, view.lo);
        let data: Vec<Handle> = view.data.to_vec();
        let size = match kind {
            Kind::Set => {
                if !crate::compare::materialized(&self.heap, h, 0)? {
                    return Ok(None);
                }
                BigInt::from(data.len())
            }
            Kind::Interval => {
                let Some(hi) = data.first().and_then(|v| v.as_int()) else {
                    return Ok(None);
                };
                if hi < lo {
                    BigInt::zero()
                } else {
                    BigInt::from(hi) - lo + 1
                }
            }
            Kind::Subset if data.len() == 1 => {
                let Some(n) = self.exact_composite_size(data[0], depth + 1)? else {
                    return Ok(None);
                };
                let bits = n
                    .to_u64()
                    .filter(|&b| b <= MAX_SIZE_BITS)
                    .ok_or_else(too_large)?;
                BigInt::one() << bits
            }
            Kind::FcnSet if data.len() == 2 => {
                // Emptiness decides before any operand is sized, so an
                // empty domain or range never meets the size cap.
                let (Some(empty_domain), Some(empty_range)) = (
                    self.exact_empty(data[0], depth + 1)?,
                    self.exact_empty(data[1], depth + 1)?,
                ) else {
                    return Ok(None);
                };
                if empty_domain {
                    return Ok(Some(BigInt::one()));
                }
                if empty_range {
                    return Ok(Some(BigInt::zero()));
                }
                // A one-element range answers 1 without sizing the domain,
                // which may be an enumeration of undetermined size.
                let Some(range) = self.exact_composite_size(data[1], depth + 1)? else {
                    return Ok(None);
                };
                if range.is_one() {
                    BigInt::one()
                } else {
                    let Some(domain) = self.exact_composite_size(data[0], depth + 1)? else {
                        return Ok(None);
                    };
                    let power = domain
                        .to_u64()
                        .filter(|&d| d.saturating_mul(range.bits()) <= MAX_SIZE_BITS)
                        .and_then(|d| u32::try_from(d).ok())
                        .ok_or_else(too_large)?;
                    range.pow(power)
                }
            }
            Kind::Product | Kind::RecSet
                if (kind == Kind::Product && data.len() >= 2)
                    || (kind == Kind::RecSet && data.len().is_multiple_of(2)) =>
            {
                let start = if kind == Kind::RecSet {
                    data.len() / 2
                } else {
                    0
                };
                // Every factor is proved, and an empty one answers 0, before
                // any is sized.
                let mut any_empty = false;
                for &child in &data[start..] {
                    let Some(empty) = self.exact_empty(child, depth + 1)? else {
                        return Ok(None);
                    };
                    any_empty |= empty;
                }
                if any_empty {
                    return Ok(Some(BigInt::zero()));
                }
                let mut size = BigInt::one();
                for &child in &data[start..] {
                    let Some(n) = self.exact_composite_size(child, depth + 1)? else {
                        return Ok(None);
                    };
                    size *= n;
                    if size.bits() > MAX_SIZE_BITS {
                        return Err(too_large());
                    }
                }
                size
            }
            _ => return Ok(None),
        };
        Ok(Some(size))
    }

    /// Whether a set [`Self::exact_composite_size`] admits is empty, decided
    /// without sizing it; `None` for a shape it does not admit.
    fn exact_empty(&mut self, h: Handle, depth: u8) -> Result<Option<bool>, Error> {
        self.charge(1)?;
        self.once(Question::ExactEmpty, h, |m| m.exact_empty_whole(h, depth))
    }

    fn exact_empty_whole(&mut self, h: Handle, depth: u8) -> Result<Option<bool>, Error> {
        if depth >= 64 || !h.is_compound() || self.heap.is_lazy(h) {
            return Ok(None);
        }
        let view = self.heap.view(h);
        let (kind, lo) = (view.kind, view.lo);
        let data: Vec<Handle> = view.data.to_vec();
        Ok(match kind {
            Kind::Set => crate::compare::materialized(&self.heap, h, 0)?.then_some(data.is_empty()),
            // An enumeration is empty exactly when it lists no element,
            // whatever its elements' identity.
            Kind::SetEnum => Some(data.is_empty()),
            Kind::Interval => data.first().and_then(|v| v.as_int()).map(|hi| hi < lo),
            Kind::Subset if data.len() == 1 => self.exact_empty(data[0], depth + 1)?.map(|_| false),
            Kind::FcnSet if data.len() == 2 => {
                let Some(domain) = self.exact_empty(data[0], depth + 1)? else {
                    return Ok(None);
                };
                self.exact_empty(data[1], depth + 1)?
                    .map(|range| !domain && range)
            }
            Kind::Product | Kind::RecSet
                if (kind == Kind::Product && data.len() >= 2)
                    || (kind == Kind::RecSet && data.len().is_multiple_of(2)) =>
            {
                let start = if kind == Kind::RecSet {
                    data.len() / 2
                } else {
                    0
                };
                let mut any = false;
                for &child in &data[start..] {
                    let Some(empty) = self.exact_empty(child, depth + 1)? else {
                        return Ok(None);
                    };
                    any |= empty;
                }
                Some(any)
            }
            _ => None,
        })
    }

    /// `Cardinality` of a function, record, powerset or product set from
    /// its operands' sizes: `Ok(n)`, or `Err(operand)` to size as before
    /// (normalized, except a Product).
    pub(super) fn composite_cardinality(
        &mut self,
        s: Handle,
    ) -> Result<Result<Handle, Handle>, Error> {
        let kind = self.heap.kind(s);
        if !matches!(
            kind,
            Some(Kind::FcnSet | Kind::RecSet | Kind::Subset | Kind::Product)
        ) {
            return Ok(Err(s));
        }
        let (empty, work) = self.heap.product_empty(s)?;
        self.charge(work)?;
        if empty == Some(true) {
            return Ok(Ok(self.heap.int_from_big(&BigInt::zero())));
        }
        if self.heap.int_mode() == crate::int::IntMode::Big {
            if let Some(n) = self.exact_composite_size(s, 0)? {
                return Ok(Ok(self.heap.int_from_big(&n)));
            }
        } else if kind != Some(Kind::Product)
            && let Some(n) = self.tlc_composite_cardinality(s)?
        {
            return Ok(Ok(n));
        }
        if kind == Some(Kind::Product) {
            Ok(Err(s))
        } else {
            self.work_norm(s).map(Err)
        }
    }

    /// `Cardinality` of a function, record or powerset set in the TLC
    /// profile, sized as a Product is (TLC's 32-bit bound); `None` when an
    /// operand is not an admitted shape.
    pub(super) fn tlc_composite_cardinality(&mut self, h: Handle) -> Result<Option<Handle>, Error> {
        if !self.finite_factor(h, 0)? {
            return Ok(None);
        }
        let size = self.finite_size(h, 0)?;
        Handle::int(i64::try_from(size).map_err(|_| refused())?)
            .ok_or_else(refused)
            .map(Some)
    }

    pub(super) fn product_cardinality(&mut self, h: Handle) -> Result<Handle, Error> {
        self.finite_product(h)?;
        let size = self.finite_size(h, 0)?;
        Handle::int(i64::try_from(size).map_err(|_| refused())?).ok_or_else(refused)
    }

    /// Source `size()` demand order, retaining the original Product. Only actual
    /// explicit-set size demands normalize owned axes; no Product is interned.
    fn finite_size(&mut self, h: Handle, depth: u8) -> Result<u64, Error> {
        self.charge(1)?;
        self.once(Question::Size, h, |m| m.finite_size_whole(h, depth))
    }

    fn finite_size_whole(&mut self, h: Handle, depth: u8) -> Result<u64, Error> {
        if depth >= 64 {
            return Err(refused());
        }
        let view = self.heap.view(h);
        let (kind, len) = (view.kind, view.data.len());
        match kind {
            Kind::Set | Kind::SetEnum | Kind::Interval | Kind::BigRange => {
                bounded(self.work_cardinality(h)?)
            }
            Kind::Subset => {
                let base = view.data[0];
                let size = self.finite_size(base, depth + 1)?;
                if size >= 31 {
                    return Err(refused());
                }
                Ok(1u64 << size)
            }
            Kind::FcnSet => {
                let (domain, range) = (view.data[0], view.data[1]);
                if self.finite_empty(domain, depth + 1)? {
                    return Ok(1);
                }
                if self.finite_empty(range, depth + 1)? {
                    return Ok(0);
                }
                if self.finite_size(range, depth + 1)? == 1 {
                    return Ok(1);
                }
                let domain_size = self.finite_size(domain, depth + 1)?;
                let range_size = self.finite_size(range, depth + 1)?;
                let power = u32::try_from(domain_size).map_err(|_| refused())?;
                bounded(range_size.checked_pow(power).ok_or_else(refused)?)
            }
            Kind::Product | Kind::RecSet => {
                if self.finite_empty(h, depth)? {
                    return Ok(0);
                }
                let mut size = 1u64;
                let start = if kind == Kind::RecSet { len / 2 } else { 0 };
                for index in start..len {
                    let child = self.heap.view(h).data[index];
                    let child_size = self.finite_size(child, depth + 1)?;
                    size = bounded(size.checked_mul(child_size).ok_or_else(refused)?)?;
                }
                Ok(size)
            }
            _ => Err(refused()),
        }
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, reason = "closed test values")]
    use super::*;
    use crate::{Opts, Semantics, Store, memo::Memo};
    use std::sync::Arc;

    #[test]
    fn sequence_finiteness_keeps_empty_infinite_unknown_and_stop_cases() {
        for semantics in [Semantics::default(), Semantics::tlc()] {
            let mut m = Machine::new(
                Arc::new(Store::with_semantics(true, semantics)),
                0,
                Opts::default(),
                Memo::new(&[]),
            );
            let zero = Handle::int(0).unwrap();
            let raw = m.heap.set_from(&mut vec![zero, Handle::TRUE]);
            let empty = m.heap.interval(1, 0);
            let product = m.heap.symbolic(Kind::Product, 0, &[empty, raw]);
            let sequences = m.heap.symbolic(Kind::SeqSet, 0, &[product]);
            assert_eq!(m.symbolic_finiteness(sequences), Ok(true));

            assert_eq!(m.heap.view(sequences).data, &[product]);
            assert_eq!(m.heap.view(product).data, &[empty, raw]);
            let subset = m.heap.symbolic(Kind::Subset, 0, &[sequences]);
            assert_eq!(m.symbolic_finiteness(subset), Ok(true));
            let outer_sequences = m.heap.symbolic(Kind::SeqSet, 0, &[sequences]);
            assert_eq!(m.symbolic_finiteness(outer_sequences), Ok(false));
            let finite_union = m.heap.symbolic(Kind::Union, 0, &[sequences, empty]);
            assert_eq!(m.symbolic_finiteness(finite_union), Ok(true));
            let unknown = m.heap.symbolic(Kind::Union, 0, &[sequences, zero]);
            let error = m.symbolic_finiteness(unknown).unwrap_err();
            assert_eq!(error.kind(), crate::ErrorKind::Unsupported);
            assert!(error.message().contains("unproved factor"));
            let nonempty = m.heap.interval(0, 0);
            let malformed = m.heap.symbolic(Kind::Product, 0, &[nonempty, zero]);
            let malformed_sequences = m.heap.symbolic(Kind::SeqSet, 0, &[malformed]);
            assert!(m.symbolic_finiteness(malformed_sequences).is_err());

            assert_eq!(m.work_cardinality(raw), Ok(2));
            m.set_fuel(0);
            assert!(m.symbolic_finiteness(sequences).is_err());
            assert!(!m.heap.poisoned());
        }
    }

    #[test]
    fn finite_product_cardinality_accepts_canonical_mixed_axes() {
        for semantics in [Semantics::default(), Semantics::tlc()] {
            let mut m = Machine::new(
                Arc::new(Store::with_semantics(true, semantics)),
                0,
                Opts::default(),
                Memo::new(&[]),
            );
            let zero = Handle::int(0).unwrap();
            let one = Handle::int(1).unwrap();
            let raw = m.heap.set_from(&mut vec![one, zero, one]);
            let axis = m.heap.interval(0, 0);
            let product = m.heap.symbolic(Kind::Product, 0, &[raw, axis]);
            m.finite_product(product).unwrap();

            assert_eq!(m.product_cardinality(product).unwrap().as_int(), Some(2));

            assert_eq!(m.heap.kind(product), Some(Kind::Product));
            assert!(m.member(zero, product).is_err());
            let mixed = m.heap.set_from(&mut vec![zero, Handle::TRUE]);
            let empty = m.heap.empty_set();
            let functions = m.heap.symbolic(Kind::FcnSet, 0, &[empty, mixed]);
            let skipped = m.heap.symbolic(Kind::Product, 0, &[functions, axis]);
            assert_eq!(m.product_cardinality(skipped).unwrap().as_int(), Some(1));

            let demanded = m.heap.symbolic(Kind::Product, 0, &[mixed, axis]);
            assert_eq!(m.product_cardinality(demanded).unwrap().as_int(), Some(2));
            assert!(!m.heap.poisoned());
        }
    }

    #[test]
    fn incomplete_factor_trees_and_exhausted_work_never_answer() {
        let mut m = Machine::new(
            Arc::new(Store::default()),
            0,
            Opts::default(),
            Memo::new(&[]),
        );
        let zero = Handle::int(0).unwrap();
        let axis = m.heap.interval(0, 1);
        let invalid = m.heap.symbolic(Kind::Product, 0, &[axis, zero]);
        assert!(m.finite_product(invalid).is_err());
        let valid = m.heap.symbolic(Kind::Product, 0, &[axis, axis]);
        m.set_fuel(0);
        assert!(m.finite_product(valid).is_err());
        assert!(m.product_cardinality(valid).is_err());
        assert!(!m.heap.poisoned());
    }

    #[test]
    fn source_order_factors_keep_the_empty_first_answer_in_both_profiles() {
        for semantics in [Semantics::default(), Semantics::tlc()] {
            let mut m = Machine::new(
                Arc::new(Store::with_semantics(true, semantics)),
                0,
                Opts::default(),
                Memo::new(&[]),
            );
            let zero = Handle::int(0).unwrap();
            let empty = m.heap.empty_set();
            let empty_first = m.heap.symbolic(Kind::Product, 0, &[empty, zero]);
            let functions = m.heap.symbolic(Kind::FcnSet, 0, &[empty, zero]);
            assert_eq!(m.symbolic_finiteness(empty_first), Ok(true));
            assert_eq!(m.symbolic_finiteness(functions), Ok(true));
            let scalar_first = m.heap.symbolic(Kind::Product, 0, &[zero, empty]);
            assert!(m.symbolic_finiteness(scalar_first).is_err());
            assert!(!m.heap.poisoned());
        }
    }

    #[test]
    fn boolean_finiteness_keeps_unknown_factor_refusals() {
        for semantics in [Semantics::default(), Semantics::tlc()] {
            let mut m = Machine::new(
                Arc::new(Store::with_semantics(true, semantics)),
                0,
                Opts::default(),
                Memo::new(&[]),
            );
            let zero = Handle::int(0).unwrap();
            let raw = m.heap.set_from(&mut vec![zero, Handle::TRUE]);
            let empty = m.heap.empty_set();
            for kind in [Kind::Nat, Kind::Int] {
                let infinite = m.heap.symbolic(kind, 0, &[]);
                for axes in [[infinite, raw], [raw, infinite]] {
                    let product = m.heap.symbolic(Kind::Product, 0, &axes);
                    assert!(!m.symbolic_finiteness(product).unwrap());
                    assert_eq!(m.heap.kind(product), Some(Kind::Product));

                    assert!(m.product_cardinality(product).is_err());
                }
                let nested = m.heap.symbolic(Kind::Product, 0, &[infinite, empty]);
                let outer = m.heap.symbolic(Kind::Product, 0, &[nested, raw]);
                assert!(m.symbolic_finiteness(outer).unwrap());
                for axes in [[infinite, zero], [zero, infinite]] {
                    let invalid = m.heap.symbolic(Kind::Product, 0, &axes);
                    assert!(m.symbolic_finiteness(invalid).is_err());
                }
                let invalid = m.heap.symbolic(kind, 0, &[zero]);
                let product = m.heap.symbolic(Kind::Product, 0, &[raw, invalid]);
                assert!(m.symbolic_finiteness(product).is_err());
            }
            assert!(!m.heap.poisoned());
        }
    }
}
