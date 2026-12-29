//! Finite optional query work using the existing set cursors. Ordinary
//! unbounded machines retain their existing enumeration/materialization path.

use super::{Machine, Unit};
use crate::Error;
use crate::Handle;
use crate::heap::Cursor;
use crate::node::Kind;
use crate::plan::{Bind, Code};

/// The complete domain or an ordered prefix of a wide integer powerset.
pub(crate) enum ChoiceCursor {
    Complete(Cursor),
    EmptyAndSingletons { base: Cursor, empty_pending: bool },
}

fn quota() -> Error {
    Error::unsupported("the optional domain materialization budget")
}

impl Machine {
    /// The number of elements of an interval of any size, if it fits a
    /// `usize`.
    fn interval_count(&self, h: Handle) -> Option<usize> {
        let v = self.heap.view(h);
        if v.kind == Kind::BigRange {
            return self
                .heap
                .big_range_len(h)
                .and_then(|n| usize::try_from(n).ok());
        }
        let hi = v.data.first()?.as_int()?;
        if hi < v.lo {
            return Some(0);
        }
        hi.checked_sub(v.lo)
            .and_then(|n| n.checked_add(1))
            .and_then(|n| usize::try_from(n).ok())
    }

    /// Preflight every allocation made by Heap cursor construction/norm before
    /// calling that unmetered primitive. Large intervals can stream at the top;
    /// nested product components are materialized by Heap and must fit first.
    pub(crate) fn domain_work(
        &mut self,
        h: Handle,
        materialize: bool,
        depth: u8,
    ) -> Result<usize, Error> {
        self.charge(1)?;
        if depth >= 64 || !h.is_compound() {
            return Err(quota());
        }
        let v = self.heap.view(h);
        let (kind, len) = (v.kind, v.data.len());
        if matches!(kind, Kind::Product | Kind::RecSet | Kind::FcnSet) {
            // `Heap::cursor` reads no axis after an empty one.
            let (empty, work) = self.heap.product_empty(h)?;
            self.charge(work)?;
            if empty == Some(true) {
                return Ok(0);
            }
        }
        match kind {
            Kind::Interval | Kind::BigRange => {
                let count = self.interval_count(h).ok_or_else(quota)?;
                if materialize {
                    self.charge(count.checked_mul(3).ok_or_else(quota)?)?;
                }
                Ok(count)
            }
            Kind::Set | Kind::SetEnum => {
                self.charge(len.checked_mul(3).ok_or_else(quota)?)?;
                Ok(len)
            }
            Kind::Product | Kind::RecSet => {
                self.charge(len)?;
                let fields = if kind == Kind::RecSet { len / 2 } else { len };
                let children = if kind == Kind::RecSet {
                    self.heap.view(h).data[fields..].to_vec()
                } else {
                    self.heap.view(h).data.to_vec()
                };
                let mut count = 1usize;
                for child in children {
                    let size = self.domain_work(child, true, depth + 1)?;
                    count = count.checked_mul(size).ok_or_else(quota)?;
                }
                if materialize {
                    self.charge(
                        count
                            .checked_mul(
                                fields
                                    .saturating_mul(if kind == Kind::RecSet { 2 } else { 1 })
                                    .checked_add(3)
                                    .ok_or_else(quota)?,
                            )
                            .ok_or_else(quota)?,
                    )?;
                }
                Ok(count)
            }
            Kind::Subset => {
                // `Heap::cursor` and `norm` materialize the base, then visit
                // or build each subset (at most 24 base elements).
                let base = self.heap.view(h).data[0];
                let n = self.domain_work(base, true, depth + 1)?;
                if n > 24 {
                    return Err(quota());
                }
                let count = 1usize << n;
                if materialize {
                    self.charge(count.checked_mul(n + 3).ok_or_else(quota)?)?;
                }
                Ok(count)
            }
            Kind::FcnSet => {
                // Both the domain and the range are materialized first; each
                // function holds one key and one value per domain element.
                let (domain, range) = (self.heap.view(h).data[0], self.heap.view(h).data[1]);
                let keys = self.domain_work(domain, true, depth + 1)?;
                let values = self.domain_work(range, true, depth + 1)?;
                let count = u32::try_from(keys)
                    .ok()
                    .and_then(|keys| values.checked_pow(keys))
                    .ok_or_else(quota)?;
                self.charge(keys.checked_mul(values).ok_or_else(quota)?)?;
                if materialize {
                    self.charge(
                        count
                            .checked_mul(
                                keys.checked_mul(2)
                                    .and_then(|n| n.checked_add(3))
                                    .ok_or_else(quota)?,
                            )
                            .ok_or_else(quota)?,
                    )?;
                }
                Ok(count)
            }
            Kind::Union => {
                // Both operands are materialized and merged into one set.
                let (a, b) = (self.heap.view(h).data[0], self.heap.view(h).data[1]);
                let count = self
                    .domain_work(a, true, depth + 1)?
                    .checked_add(self.domain_work(b, true, depth + 1)?)
                    .ok_or_else(quota)?;
                self.charge(count.checked_mul(3).ok_or_else(quota)?)?;
                Ok(count)
            }
            // These constructors need different eager Heap work bounds. They
            // stay on reference fallback before invoking any such primitive.
            _ => Err(Error::unsupported(
                "unproved optional domain materialization shape",
            )),
        }
    }

    /// Central bounded boundary for every interpreter/library normalization.
    pub(crate) fn work_norm(&mut self, h: Handle) -> Result<Handle, Error> {
        // `Heap::norm` returns a scalar or a non-symbolic node unchanged.
        if !h.is_compound() || !self.heap.view(h).kind.is_symbolic() {
            return Ok(h);
        }
        if self.fuel != u64::MAX {
            self.domain_work(h, true, 0)?;
        } else if self.transient_bound != usize::MAX
            && matches!(
                self.heap.kind(h),
                Some(Kind::RecSet | Kind::FcnSet | Kind::Product | Kind::Subset | Kind::Union)
            )
            && self.heap.is_finite(h)
        {
            // Startup can otherwise materialize an entire record product inside
            // a single Heap call before its next transient-memory check.
            let remaining = self
                .transient_bound
                .saturating_sub(self.heap.arena.footprint());
            self.fuel = (remaining / std::mem::size_of::<Handle>()) as u64;
            let fits = self.domain_work(h, true, 0);
            self.fuel = u64::MAX;
            fits?;
        }
        self.heap.norm(h)
    }

    /// Central bounded boundary for every eager interpreter/library enumeration.
    pub(crate) fn work_elements(&mut self, h: Handle) -> Result<Vec<Handle>, Error> {
        if self.fuel != u64::MAX {
            self.domain_work(h, true, 0)?;
        }
        self.heap.elements(h)
    }

    pub(crate) fn work_cardinality(&mut self, h: Handle) -> Result<u64, Error> {
        if self.fuel != u64::MAX
            && h.is_compound()
            && !matches!(
                self.heap.view(h).kind,
                Kind::Interval | Kind::BigRange | Kind::Set
            )
        {
            self.domain_work(h, true, 0)?;
        }
        self.heap.cardinality(h)
    }

    pub(crate) fn work_materialize_cached(&mut self, h: Handle) -> Result<Handle, Error> {
        if self.fuel == u64::MAX {
            return self.heap.materialize_cached(h);
        }
        self.domain_work(h, true, 0)?;
        // Optional analysis must not intern a normalized result in the producer
        // Store. Its isolated arena owns this temporary projection.
        self.heap.materialize(h)
    }

    pub(crate) fn work_cursor(&mut self, h: Handle) -> Result<Cursor, Error> {
        if self.fuel != u64::MAX {
            self.domain_work(h, false, 0)?;
        }
        self.heap.cursor(h)
    }

    /// A bounded CHOOSE stops at its first witness. For a wide powerset we
    /// can visit the empty set and the singleton layer in the existing cursor
    /// order without materializing the powerset. Only an exhausted complete
    /// cursor proves that no witness exists.
    pub(crate) fn choice_cursor(&mut self, domain: Handle) -> Result<ChoiceCursor, Error> {
        if self.fuel == u64::MAX && self.heap.kind(domain) == Some(Kind::Subset) {
            let base = self.heap.view(domain).data[0];
            let eligible = match self.heap.kind(base) {
                Some(Kind::Interval | Kind::BigRange) => true,
                Some(Kind::Set) => {
                    let values = self.heap.view(base).data;
                    values.len() > 24 && values.iter().all(|v| v.as_int().is_some())
                }
                _ => false,
            };
            if eligible {
                let size = self.heap.cardinality(base)?;
                if self.heap.int_mode() == crate::int::IntMode::Tlc && size > i32::MAX as u64 {
                    return Err(Error::unsupported(
                        "CHOOSE over a powerset whose base exceeds TLC's signed 32-bit size",
                    ));
                }
                if size > 24 {
                    return Ok(ChoiceCursor::EmptyAndSingletons {
                        base: self.work_cursor(base)?,
                        empty_pending: true,
                    });
                }
            }
        }
        self.work_cursor(domain).map(ChoiceCursor::Complete)
    }

    pub(crate) fn next_choice(
        &mut self,
        cursor: &mut ChoiceCursor,
    ) -> Result<Option<Handle>, Error> {
        match cursor {
            ChoiceCursor::Complete(domain) => self.work_next(domain),
            ChoiceCursor::EmptyAndSingletons {
                base,
                empty_pending,
            } => {
                if std::mem::take(empty_pending) {
                    return Ok(Some(self.heap.empty_set()));
                }
                let element = self.work_next(base)?.ok_or_else(|| Error::unsupported(
                    "CHOOSE over a wide powerset needs candidates beyond the empty set and singletons",
                ))?;
                Ok(Some(self.heap.set_sorted(&[element])))
            }
        }
    }

    pub(crate) fn work_next(&mut self, cursor: &mut Cursor) -> Result<Option<Handle>, Error> {
        let work = match cursor {
            Cursor::Odometer { comps, shape, .. } => {
                comps.len()
                    + match shape {
                        crate::heap::Shape::Tuple => 1,
                        crate::heap::Shape::Fcn(keys) => keys.len() + 1,
                    }
            }
            Cursor::Subset { elems, .. } => elems.len() + 1,
            Cursor::Range { .. } | Cursor::Array { .. } => 1,
            Cursor::BigRange { cur, .. } => {
                usize::try_from(cur.bits().div_ceil(64)).map_or(usize::MAX, |words| words + 1)
            }
        };
        self.charge(work)?;
        cursor.next(&mut self.heap)
    }

    pub(crate) fn binding_stream(
        &mut self,
        code: &Code,
        binds: &[Bind],
        f: &mut dyn FnMut(&mut Self) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        let mut units = Vec::new();
        let mut values = Vec::new();
        for (bi, bind) in binds.iter().enumerate() {
            self.charge(1)?;
            let domain = self.eval(code, bind.domain)?;
            let width = if bind.tuple { 1 } else { bind.slots.len() };
            self.charge(width.checked_mul(3).ok_or_else(quota)?)?;
            for vi in 0..width {
                let cursor = self.work_cursor(domain)?;
                units.push((
                    Unit {
                        bind: bi,
                        var: (!bind.tuple).then_some(vi),
                    },
                    domain,
                    cursor,
                ));
            }
        }
        // Evaluate/build every original domain before recognizing an empty
        // one, preserving the existing error/demand order.
        for (_, _, cursor) in &mut units {
            let Some(value) = self.work_next(cursor)? else {
                return Ok(true);
            };
            values.push(value);
        }
        loop {
            self.charge(units.len() + 1)?;
            for ((unit, _, _), &value) in units.iter().zip(&values) {
                self.bind_unit(binds, *unit, value)?;
            }
            if !f(self)? {
                return Ok(false);
            }
            // TLC binding order: the first variable advances fastest. Reset a
            // cursor under the quota again; never clone a large product buffer.
            let mut index = 0;
            loop {
                if index == units.len() {
                    return Ok(true);
                }
                if let Some(next) = self.work_next(&mut units[index].2)? {
                    values[index] = next;
                    break;
                }
                if index + 1 == units.len() {
                    return Ok(true);
                }
                units[index].2 = self.work_cursor(units[index].1)?;
                values[index] = self.work_next(&mut units[index].2)?.ok_or_else(quota)?;
                index += 1;
            }
        }
    }
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "bounded primitive regression inputs")]
mod tests {
    use super::*;
    use crate::plan::Node;
    use crate::{Opts, Semantics, Store, int::IntMode, memo::Memo};
    use std::sync::Arc;

    #[test]
    fn large_materialization_and_nested_product_components_decline_before_allocation() {
        let mut machine = Machine::new(
            Arc::new(Store::default()),
            1,
            Opts::default(),
            crate::memo::Memo::default(),
        );
        let large = machine.heap.interval(1, 1_000_000_000);
        let small = machine.heap.interval(1, 2);
        let product = machine.heap.symbolic(Kind::Product, 0, &[small, large]);
        let nested = machine.heap.symbolic(Kind::Product, 0, &[product, small]);
        let code = Code {
            nodes: vec![Node::Const(large)],
            ..Code::default()
        };
        let binds = [Bind {
            slots: vec![0].into(),
            tuple: false,
            domain: 0,
            eligible: None,
        }];
        machine.set_fuel(4096);
        assert!(
            machine.eval_norm(&code, 0).is_err(),
            "candidate value normalization is also preflighted"
        );
        assert_eq!(
            machine.fuel, 0,
            "preflight quota denied the payload before Heap normalization"
        );

        for domain in [large, product, nested] {
            machine.set_fuel(4096);
            let before = machine.heap.arena().peak();
            if domain == large {
                let mut cursor = machine.work_cursor(domain).expect("large interval streams");
                assert_eq!(
                    machine.work_next(&mut cursor).expect("first"),
                    Handle::int(1)
                );
                assert!(
                    machine.units(&code, &binds).is_err(),
                    "eager materialization is preflighted"
                );
            } else {
                assert!(
                    machine.work_cursor(domain).is_err(),
                    "large nested component is never materialized"
                );
            }
            assert_eq!(
                machine.heap.arena().peak(),
                before,
                "preflight creates no heap payload"
            );
        }
    }

    #[test]
    fn small_product_stream_preserves_order_and_empty_domain_error_demand() {
        let mut machine = Machine::new(
            Arc::new(Store::default()),
            1,
            Opts::default(),
            crate::memo::Memo::default(),
        );
        let a = machine.heap.interval(1, 2);
        let b = machine.heap.interval(3, 4);
        let product = machine.heap.symbolic(Kind::Product, 0, &[a, b]);
        let expected = machine.heap.elements(product).expect("ordinary product");
        machine.set_fuel(4096);
        let mut cursor = machine.work_cursor(product).expect("bounded small product");
        let mut got = Vec::new();
        while let Some(element) = machine.work_next(&mut cursor).expect("next") {
            got.push(element);
        }
        assert_eq!(got.len(), expected.len());
        for (actual, expected) in got.into_iter().zip(expected) {
            assert!(machine.heap.eq(actual, expected));
        }
        let empty = machine.heap.interval(2, 1);
        let code = Code {
            nodes: vec![Node::Const(empty), Node::Const(Handle::TRUE)],
            ..Code::default()
        };
        let binds = [
            Bind {
                slots: vec![0].into(),
                tuple: false,
                domain: 0,
                eligible: None,
            },
            Bind {
                slots: vec![1].into(),
                tuple: false,
                domain: 1,
                eligible: None,
            },
        ];
        let frame = machine.enter(2);
        assert!(
            machine
                .for_each_binding(&code, &binds, &mut |_| Ok(true))
                .is_err(),
            "the second original domain is still evaluated/validated"
        );
        machine.leave(frame);
    }
    #[test]
    fn admitted_higher_order_sequence_copies_are_charged_before_allocation() {
        use crate::stdlib::{Ho, OpFn};
        let mut machine = Machine::new(
            Arc::new(Store::default()),
            0,
            Opts::default(),
            crate::memo::Memo::default(),
        );
        let huge = machine.heap.tuple(&vec![Handle::TRUE; 10000]);
        let small = machine.heap.tuple(&[Handle::TRUE, Handle::TRUE]);
        let code = Code {
            nodes: vec![Node::Const(Handle::FALSE)],
            ..Code::default()
        };
        let frame = machine.enter(2);
        for (op, params) in [
            (dive_ir::StdOp::TlcSortSeq, vec![0, 1]),
            (dive_ir::StdOp::SequencesSelectSeq, vec![0]),
        ] {
            machine.set_fuel(4096);
            let before = machine.heap.arena().peak();
            let function = OpFn::new(&code, &params, 0);
            assert!(
                crate::stdlib::call_ho(&mut machine, op, &[Ho::Value(huge), Ho::Op(function)])
                    .is_err()
            );
            assert_eq!(
                machine.fuel, 0,
                "copy is denied before allocating its vector"
            );
            assert_eq!(machine.heap.arena().peak(), before);
            machine.set_fuel(4096);
            assert!(
                crate::stdlib::call_ho(&mut machine, op, &[Ho::Value(small), Ho::Op(function)])
                    .is_ok()
            );
        }
        machine.leave(frame);
    }
    #[test]
    fn utf16_len_precharges_a_constant_time_utf8_bound() {
        let mut machine = Machine::new(
            Arc::new(Store::default()),
            0,
            Opts::default(),
            crate::memo::Memo::default(),
        );
        let long = machine
            .heap
            .string(&"a".repeat(10000))
            .expect("owned long name");
        machine.set_fuel(4096);
        assert!(machine.len(long).is_err());
        assert_eq!(machine.fuel, 0, "denied before UTF16 traversal");
        for (text, len) in [("", 0), ("a", 1), ("é😀", 3)] {
            let value = machine.heap.string(text).expect("owned name");
            machine.set_fuel(4096);
            assert_eq!(
                machine.len(value).expect("UTF16 length").as_int(),
                Some(len)
            );
            assert_eq!(machine.fuel, 4096 - text.len() as u64);
        }
    }
    #[test]
    fn subset_function_set_and_union_preflight_before_allocation() {
        let mut machine = Machine::new(
            Arc::new(Store::default()),
            0,
            Opts::default(),
            crate::memo::Memo::default(),
        );
        let small = machine.heap.interval(1, 3);
        let large = machine.heap.interval(1, 20);
        let other = machine.heap.interval(5, 6);
        for (kind, data, size) in [
            (Kind::Subset, vec![small], 8),
            (Kind::FcnSet, vec![small, other], 8),
            (Kind::Union, vec![small, other], 5),
        ] {
            let set = machine.heap.symbolic(kind, 0, &data);
            machine.set_fuel(4096);
            let result = machine.work_norm(set).expect("bounded small set");
            assert_eq!(machine.heap.view(result).data.len(), size, "{kind:?}");
        }
        for (kind, data) in [
            (Kind::Subset, vec![large]),
            (Kind::FcnSet, vec![large, small]),
        ] {
            let set = machine.heap.symbolic(kind, 0, &data);
            let before = machine.heap.arena().peak();
            machine.set_fuel(4096);
            assert!(machine.work_norm(set).is_err(), "{kind:?}");
            assert_eq!(machine.fuel, 0, "{kind:?}: known cost exhausts the quota");
            assert_eq!(machine.heap.arena().peak(), before, "{kind:?}");
        }
    }

    #[test]
    fn record_set_known_work_exhausts_quota_but_unknown_shapes_do_not() {
        let mut machine = Machine::new(
            Arc::new(Store::default()),
            0,
            Opts::default(),
            crate::memo::Memo::default(),
        );
        let a = machine.heap.string("a").expect("field a");
        let b = machine.heap.string("b").expect("field b");
        let domain = machine.heap.interval(0, 100);
        let large = machine
            .heap
            .symbolic(Kind::RecSet, 0, &[a, b, domain, domain]);
        let before = machine.heap.arena().peak();
        machine.set_fuel(4096);
        let error = machine
            .work_norm(large)
            .expect_err("known materialization cost exceeds fuel");
        assert_eq!(
            machine.fuel, 0,
            "same exhaustion signal used by abandoned-fold telemetry"
        );
        assert!(error.message().contains("constant-folding budget"));
        assert_eq!(
            machine.heap.arena().peak(),
            before,
            "denied before record payload allocation"
        );
        let small_domain = machine.heap.interval(0, 1);
        let small = machine
            .heap
            .symbolic(Kind::RecSet, 0, &[a, b, small_domain, small_domain]);
        machine.set_fuel(4096);
        let result = machine.work_norm(small).expect("bounded small record set");
        assert_eq!(machine.heap.view(result).data.len(), 4);
        let unknown = machine.heap.symbolic(Kind::SeqSet, 0, &[small_domain]);
        machine.set_fuel(4096);
        let error = machine
            .work_norm(unknown)
            .expect_err("unknown shape remains unsupported");
        assert!(
            error
                .message()
                .contains("unproved optional domain materialization shape")
        );
        assert!(
            machine.fuel > 0,
            "no fabricated known-cost exhaustion for an unknown shape"
        );
    }

    #[test]
    fn powerset_choice_uses_integer_mode_independently_of_comparison_order() {
        for int_mode in [IntMode::Big, IntMode::Tlc] {
            for tlc_comparisons in [false, true] {
                let semantics = Semantics {
                    int_mode,
                    tlc_comparisons,
                    ..Semantics::default()
                };
                let store = Arc::new(Store::with_semantics(true, semantics));
                let mut machine = Machine::new(store, 0, Opts::default(), Memo::new(&[]));
                let base = machine.heap.interval(0, i64::from(i32::MAX));
                let domain = machine.heap.symbolic(Kind::Subset, 0, &[base]);
                assert_eq!(
                    machine.choice_cursor(domain).is_ok(),
                    int_mode == IntMode::Big
                );
            }
        }
    }
}
