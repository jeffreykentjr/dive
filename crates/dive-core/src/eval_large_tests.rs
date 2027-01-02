//! Questions about a set too large to build have the answers they have when
//! it can be built. A machine whose set limit is a few elements stands in for
//! the sets of gigabytes the real limit refuses.

#![allow(clippy::unwrap_used, reason = "test construction and assertions")]

use super::*;
use crate::heap::SetLimit;

const SLOTS: u32 = 256;

fn machine(tlc: bool, limit: Option<SetLimit>) -> Machine {
    let semantics = if tlc {
        crate::Semantics::tlc()
    } else {
        crate::Semantics::default()
    };
    let mut m = Machine::new(
        Arc::new(Store::with_semantics(true, semantics)),
        1,
        Opts::default(),
        Memo::new(&[]),
    );
    if let Some(limit) = limit {
        m.heap.set_limit = limit;
    }
    m
}

/// A builder of plans over sets of pairs of small integers.
struct Plans {
    code: Code,
    slots: u32,
    seed: u64,
}

impl Plans {
    fn new(seed: u64) -> Self {
        Self {
            code: Code::default(),
            slots: 0,
            seed,
        }
    }

    fn random(&mut self, n: u64) -> u64 {
        self.seed = self
            .seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.seed >> 33) % n
    }

    fn push(&mut self, node: Node) -> P {
        self.code.nodes.push(node);
        P::try_from(self.code.nodes.len() - 1).unwrap()
    }

    fn int(&mut self, v: i64) -> P {
        self.push(Node::Const(Handle::int(v).unwrap()))
    }

    /// Keeps the forms of `root` and its operands, as the compiler does for
    /// the expressions a plan comes from. A plan written by hand has none.
    fn keep_forms(&mut self, root: P) {
        use crate::certain::Step;
        use dive_ir::certain::{Kind, Rule};
        let (rule, parts) = match self.code.nodes[root as usize].clone() {
            Node::Const(_) => (None, vec![]),
            Node::Range(a, b) => (Some(Rule::Range), vec![a, b]),
            Node::Tuple(items) => (Some(Rule::Holding), items.to_vec()),
            Node::SetEnum(items) => (Some(Rule::Listing), items.to_vec()),
            Node::SetBin(SetOp::Cup, a, b) => {
                (Some(Rule::Sets(dive_ir::certain::SetOp::Cup)), vec![a, b])
            }
            Node::Std(StdFn::Cardinality, args) => (Some(Rule::Size), args.to_vec()),
            Node::Cmp(_, a, b) => (Some(Rule::Order), vec![a, b]),
            Node::Eq(a, b) => (Some(Rule::Equality), vec![a, b]),
            // It counts as one that may fail.
            _ => return,
        };
        for &part in &parts {
            self.keep_forms(part);
        }
        let step = rule.map_or(Step::Is(Kind::Int), |rule| Step::Of(rule, parts.into()));
        let source = crate::certain::Source {
            e: dive_ir::ExprId(root),
            passes_on: dive_ir::certain::PassesOn::No,
        };
        self.code.certain.keep(root, source, false, step);
    }

    fn small(&mut self) -> P {
        let v = self.random(5);
        self.int(i64::try_from(v).unwrap())
    }

    fn range(&mut self, hi: i64) -> P {
        let (lo, hi) = (self.int(1), self.int(hi));
        self.push(Node::Range(lo, hi))
    }

    fn pairs(&mut self, a: i64, b: i64) -> P {
        let axes = [self.range(a), self.range(b)];
        self.push(Node::Product(axes.into()))
    }

    fn pair(&mut self) -> P {
        let items = [self.small(), self.small()];
        self.push(Node::Tuple(items.into()))
    }

    fn bind(&mut self, domain: P) -> (Bind, P) {
        let slot = self.slots;
        self.slots += 1;
        assert!(slot < SLOTS);
        let bind = Bind {
            slots: vec![slot].into(),
            tuple: false,
            domain,
            eligible: None,
        };
        (bind, self.push(Node::Slot(slot)))
    }

    fn part(&mut self, pair: P, i: i64) -> P {
        let i = self.int(i);
        self.push(Node::Apply(pair, i))
    }

    /// A predicate on the pair `x`.
    fn pred(&mut self, x: P) -> P {
        let (a, b) = (self.part(x, 1), self.part(x, 2));
        let k = self.small();
        match self.random(6) {
            0 => self.push(Node::Cmp(Cmp::Lt, a, b)),
            1 => self.push(Node::Eq(a, k)),
            2 => self.push(Node::Neq(b, k)),
            3 => self.push(Node::Const(Handle::TRUE)),
            4 => self.push(Node::Const(Handle::FALSE)),
            _ => self.push(Node::Cmp(Cmp::Ge, b, k)),
        }
    }

    fn filter(&mut self, domain: P) -> P {
        let (bind, x) = self.bind(domain);
        let pred = self.pred(x);
        self.push(Node::Filter {
            bind,
            pred,
            subset: None,
        })
    }

    /// A set that has no value, is no set, or has elements of another shape.
    fn failing(&mut self) -> P {
        let one = self.int(1);
        let error = {
            let tuple = self.push(Node::Tuple(vec![one].into()));
            let two = self.int(2);
            self.push(Node::Apply(tuple, two))
        };
        match self.random(4) {
            0 => one,
            1 => error,
            2 => self.push(Node::SetEnum(vec![one].into())),
            _ => {
                // TLC builds this filter, so the predicate runs wherever the
                // set stands.
                let items = vec![self.pair(), self.pair(), self.pair(), self.pair()];
                let domain = self.push(Node::SetEnum(items.into()));
                let (bind, _) = self.bind(domain);
                self.push(Node::Filter {
                    bind,
                    pred: error,
                    subset: None,
                })
            }
        }
    }

    fn set(&mut self, depth: u32) -> P {
        if depth == 0 {
            if self.random(12) == 0 {
                return self.failing();
            }
            if self.random(4) == 0 {
                let items: Vec<P> = (0..self.random(4)).map(|_| self.pair()).collect();
                return self.push(Node::SetEnum(items.into()));
            }
            let (a, b) = (self.random(5), self.random(5));
            return self.pairs(i64::try_from(a).unwrap(), i64::try_from(b).unwrap());
        }
        match self.random(8) {
            0..=2 => {
                let domain = self.set(depth - 1);
                self.filter(domain)
            }
            3..=5 => {
                let op = [SetOp::Cup, SetOp::Cap, SetOp::Minus]
                    [usize::try_from(self.random(3)).unwrap()];
                let (a, b) = (self.set(depth - 1), self.set(depth - 1));
                self.push(Node::SetBin(op, a, b))
            }
            6 => {
                let domain = self.set(depth - 1);
                let (bind, x) = self.bind(domain);
                let items = [self.part(x, 2), self.part(x, 2)];
                let body = self.push(Node::Tuple(items.into()));
                self.push(Node::Map {
                    binds: vec![bind].into(),
                    body,
                })
            }
            _ => {
                let items = [self.set(depth - 1), self.set(depth - 1)];
                let sets = self.push(Node::SetEnum(items.into()));
                self.push(Node::BigUnion(sets))
            }
        }
    }

    #[allow(clippy::many_single_char_names, reason = "names of a formula")]
    fn question(&mut self) -> P {
        let s = self.set(2);
        match self.random(12) {
            0 => {
                let none = self.push(Node::SetEnum(vec![].into()));
                self.push(Node::Eq(s, none))
            }
            1 => {
                let none = self.push(Node::SetEnum(vec![].into()));
                self.push(Node::Neq(none, s))
            }
            2 => {
                let t = self.set(1);
                self.push(Node::Eq(s, t))
            }
            3 => {
                let x = self.pair();
                self.push(Node::In(x, s))
            }
            4 => {
                let x = self.pair();
                self.push(Node::NotIn(x, s))
            }
            5 => {
                let t = self.set(1);
                self.push(Node::Subseteq(s, t))
            }
            6 => self.push(Node::Std(StdFn::Cardinality, vec![s].into())),
            7 => self.push(Node::Std(StdFn::IsFiniteSet, vec![s].into())),
            8 => self.filter(s),
            n => {
                let kind =
                    [Quant::Exists, Quant::Forall, Quant::Choose][usize::try_from(n - 9).unwrap()];
                let (bind, x) = self.bind(s);
                let mut binds = vec![bind];
                let mut body = self.pred(x);
                if n < 11 && self.random(2) == 0 {
                    let t = self.set(1);
                    let (bind, y) = self.bind(t);
                    binds.push(bind);
                    let more = self.pred(y);
                    let same = self.push(Node::Eq(x, y));
                    body = self.push(Node::And(vec![body, more, same].into()));
                }
                self.push(Node::Quant {
                    kind,
                    binds: binds.into(),
                    body,
                })
            }
        }
    }
}

/// The answer to `p`, as its elements when it is a set.
fn answer(m: &mut Machine, code: &Code, p: P) -> Result<Vec<String>, Error> {
    let frame = m.enter(SLOTS);
    let result = m.eval(code, p).and_then(|v| match m.heap.kind(v) {
        Some(Kind::Set | Kind::SetEnum) => m.work_elements(v),
        _ => Ok(vec![v]),
    });
    let shown = result.map(|vs| vs.iter().map(|&v| crate::eq3::show(&m.heap, v)).collect());
    m.leave(frame);
    assert!(!m.heap.poisoned());
    m.heap.reset();
    shown
}

#[test]
fn questions_about_a_large_set_are_answered_as_about_a_small_one() {
    for tlc in [false, true] {
        let mut answered = [0usize; 2];
        for seed in 0..12_000 {
            let mut plans = Plans::new(seed);
            let p = plans.question();
            let expected = answer(&mut machine(tlc, None), &plans.code, p);
            let mut small = machine(
                tlc,
                Some(SetLimit {
                    streamed: 3,
                    listed: 3,
                    kept: 3,
                    scalars: 3,
                    ..SetLimit::DEFAULT
                }),
            );
            // Twice: a set once refused is not built again.
            for _ in 0..2 {
                let got = answer(&mut small, &plans.code, p);
                if got
                    .as_ref()
                    .is_err_and(|e| e.is_too_large() || e.kind() == crate::ErrorKind::Unsupported)
                {
                    answered[0] += 1;
                    continue;
                }
                answered[1] += 1;
                if got.is_err() && expected.is_err() {
                    continue;
                }
                // TLC tests `1` in a set of pairs it has not listed. These
                // plans do not say so to the machine that lists every set.
                if tlc
                    && let Err(e) = &got
                    && e.message().starts_with("Attempted to check if a value")
                {
                    continue;
                }
                assert_eq!(
                    got, expected,
                    "seed {seed}, tlc {tlc}: {:#?}",
                    plans.code.nodes
                );
            }
        }
        assert!(answered[1] > 8_000, "refused and answered: {answered:?}");
    }
}

/// `{f \in [1..9 -> 1..9] : TRUE}` has 387,420,489 elements.
fn functions(plans: &mut Plans, pred: Option<i64>) -> P {
    let (domain, range) = (plans.range(9), plans.range(9));
    let functions = plans.push(Node::FcnSet(domain, range));
    let (bind, f) = plans.bind(functions);
    let pred = match pred {
        None => plans.push(Node::Const(Handle::TRUE)),
        Some(k) => {
            let (first, k) = (plans.part(f, 1), plans.int(k));
            plans.push(Node::Eq(first, k))
        }
    };
    plans.push(Node::Filter {
        bind,
        pred,
        subset: None,
    })
}

/// As many elements as TLC builds show that the set is not empty, and none
/// is kept.
#[test]
fn a_large_filter_is_compared_with_the_empty_set_without_building_it() {
    for tlc in [false, true] {
        for flip in [false, true] {
            let mut plans = Plans::new(1);
            let set = functions(&mut plans, None);
            let none = plans.push(Node::SetEnum(vec![].into()));
            let (a, b) = if flip { (none, set) } else { (set, none) };
            let p = plans.push(Node::Neq(a, b));
            let mut m = machine(tlc, None);
            assert_eq!(answer(&mut m, &plans.code, p).unwrap(), ["TRUE"]);
            let (nodes, _) = m.heap.arena.peak();
            assert!(nodes < 1000, "{nodes} nodes were built");
        }
    }
}

/// A set that must be built is refused before it is listed when its operands
/// give its size, and at a fixed number of elements when they do not. Only
/// the memory limit refuses without another way to answer.
#[test]
fn a_set_that_must_be_built_is_refused_at_a_fixed_size() {
    let mut plans = Plans::new(1);
    let set = functions(&mut plans, None);
    for (kept, bytes) in [(1 << 12, usize::MAX), (usize::MAX, 1 << 20)] {
        let limit = SetLimit {
            kept,
            bytes,
            ..SetLimit::DEFAULT
        };
        let mut m = machine(false, Some(limit));
        let e = answer(&mut m, &plans.code, set).unwrap_err();
        assert_eq!(e.kind(), crate::ErrorKind::Unsupported);
        assert_eq!(e.is_too_large(), bytes == usize::MAX, "{e}");
        assert_eq!(e.is_no_room(), kept == usize::MAX, "{e}");
        let (nodes, _) = m.heap.arena.peak();
        assert!(nodes < 1 << 14, "{nodes} nodes were built");
    }

    let Some(Node::Filter { bind, .. }) = plans.code.nodes.get(set as usize) else {
        unreachable!("a filter")
    };
    let all = bind.domain;
    let mut m = machine(false, None);
    let frame = m.enter(SLOTS);
    let h = m.eval(&plans.code, all).unwrap();
    let e = m.work_norm(h).unwrap_err();
    assert_eq!(
        e.message(),
        "materializing a set of more than 2^24 elements"
    );
    let (nodes, _) = m.heap.arena.peak();
    assert!(nodes < 1000, "{nodes} nodes were built");
    m.leave(frame);
}

/// `x \in {i \in 1..n : P(i)}`, where `P` fails on `n`: a filter of numbers
/// that may be kept is built and a larger one is visited, so the error is
/// found whatever `x` is.
#[test]
fn a_filter_of_numbers_is_evaluated_whole() {
    let limit = SetLimit {
        listed: 4,
        kept: 4,
        scalars: 64,
        ..SetLimit::DEFAULT
    };
    for tlc in [false, true] {
        for n in [5, 64, 65, 66] {
            let mut m = machine(tlc, Some(limit));
            let mut plans = Plans::new(1);
            let set = numbers_but_last(&mut m, &mut plans, n, true);
            let two = plans.int(2);
            let p = plans.push(Node::In(two, set));
            let got = answer(&mut m, &plans.code, p);
            assert!(got.is_err(), "{n}, tlc {tlc}: {got:?}");
        }
        for finite in [false, true] {
            let mut m = machine(tlc, Some(limit));
            let mut plans = Plans::new(1);
            let set = numbers_but_last(&mut m, &mut plans, 64, true);
            let p = if finite {
                plans.push(Node::Std(StdFn::IsFiniteSet, vec![set].into()))
            } else {
                let none = plans.push(Node::SetEnum(vec![].into()));
                plans.push(Node::Subseteq(set, none))
            };
            let got = answer(&mut m, &plans.code, p);
            assert!(got.is_err(), "finite {finite}, tlc {tlc}: {got:?}");
        }
        // When few are kept, the error is found at any size.
        let mut m = machine(tlc, Some(limit));
        let mut plans = Plans::new(1);
        let set = numbers_but_last(&mut m, &mut plans, 5000, false);
        for x in [1, 2, 9000] {
            let x = plans.int(x);
            let p = plans.push(Node::In(x, set));
            let got = answer(&mut m, &plans.code, p);
            assert!(got.is_err(), "tlc {tlc}: {got:?}");
        }
    }
}

/// TLC builds a filter of listed values too, so its predicate runs also where
/// no element of the filter is asked for.
#[test]
fn a_filter_of_listed_values_is_evaluated_whole() {
    let limit = SetLimit {
        streamed: 3,
        listed: 3,
        kept: 3,
        scalars: 3,
        ..SetLimit::DEFAULT
    };
    for tlc in [false, true] {
        let mut m = machine(tlc, Some(limit));
        let mut plans = Plans::new(1);
        let mut pairs: Vec<Handle> = (1..=5)
            .map(|i| {
                let i = Handle::int(i).unwrap();
                m.heap.tuple(&[i, i])
            })
            .collect();
        let pairs = m.heap.set_from(&mut pairs);
        let pairs = m.heap.intern_const(pairs).unwrap();
        m.heap.reset();
        let domain = plans.push(Node::Const(pairs));
        let (bind, x) = plans.bind(domain);
        let pred = plans.push(Node::Apply(x, x));
        let filter = plans.push(Node::Filter {
            bind,
            pred,
            subset: None,
        });
        let none = plans.push(Node::SetEnum(vec![].into()));
        for node in [
            Node::Subseteq(none, filter),
            Node::SetBin(SetOp::Cap, none, filter),
            Node::SetBin(SetOp::Cap, filter, none),
            Node::SetBin(SetOp::Minus, none, filter),
        ] {
            let what = format!("{node:?}, tlc {tlc}");
            let p = plans.push(node);
            let got = answer(&mut m, &plans.code, p);
            assert!(got.is_err(), "{what}: {got:?}");
        }
    }
}

/// TLC sorts the members of a `UNION` and cannot compare `Nat` with another.
#[test]
fn a_computed_union_with_an_infinite_member_is_refused_in_the_tlc_profile() {
    let mut m = machine(true, None);
    let mut plans = Plans::new(1);
    let nat = m.heap.symbolic(Kind::Nat, 0, &[]);
    let nat = m.heap.intern_const(nat).unwrap();
    m.heap.reset();
    let few = plans.range(4);
    let nat = plans.push(Node::Const(nat));
    let sets = plans.push(Node::SetEnum(vec![few, nat].into()));
    let (bind, _) = plans.bind(sets);
    let pred = plans.push(Node::Const(Handle::TRUE));
    let sets = plans.push(Node::Filter {
        bind,
        pred,
        subset: None,
    });
    let union = plans.push(Node::BigUnion(sets));
    let two = plans.int(2);
    let p = plans.push(Node::In(two, union));
    let kind = answer(&mut m, &plans.code, p).map_err(|e| e.kind());
    assert_eq!(kind, Err(crate::ErrorKind::Unsupported));
}

/// `{i \in 1..n : P(i)}`, where `P` fails on `n` and otherwise holds for
/// every number (`all`) or for 1 alone.
fn numbers_but_last(m: &mut Machine, plans: &mut Plans, n: i64, all: bool) -> P {
    let numbers = m.heap.interval(1, n);
    let numbers = m.heap.intern_const(numbers).unwrap();
    m.heap.reset();
    let domain = plans.push(Node::Const(numbers));
    let (bind, i) = plans.bind(domain);
    let last = plans.int(n);
    let is_last = plans.push(Node::Eq(i, last));
    let fails = plans.part(i, 1);
    let one = plans.int(1);
    let holds = if all {
        plans.push(Node::Const(Handle::TRUE))
    } else {
        plans.push(Node::Eq(i, one))
    };
    let pred = plans.push(Node::If(is_last, fails, holds));
    plans.push(Node::Filter {
        bind,
        pred,
        subset: None,
    })
}

/// `{p \in (1..5) \X (1..5) : P(p)}`, where `P(<<5, 5>>)` is an error (or
/// FALSE for the control) and `P` otherwise holds for every pair (`all`) or
/// for `<<1, 1>>` alone.
fn pairs_but_last(plans: &mut Plans, all: bool, fails: bool) -> P {
    let domain = plans.pairs(5, 5);
    let (bind, x) = plans.bind(domain);
    let mut sides = Vec::new();
    for k in [5, 1] {
        let k = plans.int(k);
        let pair = plans.push(Node::Tuple(vec![k, k].into()));
        sides.push(plans.push(Node::Eq(x, pair)));
    }
    let last = if fails {
        // A pair is no index of a pair.
        plans.push(Node::Apply(x, x))
    } else {
        plans.push(Node::Const(Handle::FALSE))
    };
    let holds = if all {
        plans.push(Node::Const(Handle::TRUE))
    } else {
        sides[1]
    };
    let pred = plans.push(Node::If(sides[0], last, holds));
    plans.push(Node::Filter {
        bind,
        pred,
        subset: None,
    })
}

/// Every question that goes through a set, asked of `set`.
fn questions_about(plans: &mut Plans, set: P) -> Vec<(&'static str, P)> {
    let none = plans.push(Node::SetEnum(vec![].into()));
    let one = plans.int(1);
    let pair = plans.push(Node::Tuple(vec![one, one].into()));
    let single = plans.push(Node::SetEnum(vec![pair].into()));
    let empty_range = {
        let zero = plans.int(0);
        plans.push(Node::Range(one, zero))
    };
    let yes = plans.push(Node::Const(Handle::TRUE));
    let mut out = Vec::new();
    let mut ask = |plans: &mut Plans, name, node| {
        let p = plans.push(node);
        out.push((name, p));
    };
    ask(plans, "= {}", Node::Eq(set, none));
    ask(plans, "# {}", Node::Neq(set, none));
    ask(plans, "{} =", Node::Eq(none, set));
    ask(plans, "= {pair}", Node::Eq(set, single));
    ask(plans, "= itself", Node::Eq(set, set));
    ask(plans, "\\subseteq itself", Node::Subseteq(set, set));
    let cardinality = Node::Std(StdFn::Cardinality, vec![set].into());
    ask(plans, "Cardinality", cardinality);
    for kind in [Quant::Exists, Quant::Forall, Quant::Choose] {
        let (bind, x) = plans.bind(set);
        let body = plans.push(if kind == Quant::Forall {
            Node::Neq(x, pair)
        } else {
            Node::Eq(x, pair)
        });
        let binds = vec![bind].into();
        ask(plans, "a quantifier", Node::Quant { kind, binds, body });
    }
    // TLC lists every domain first, the empty one too.
    let binds = vec![plans.bind(set).0, plans.bind(empty_range).0];
    let kind = Quant::Exists;
    let binds = binds.into();
    let body = yes;
    ask(plans, "beside {}", Node::Quant { kind, binds, body });
    // Sets made of the filter.
    let sets = plans.push(Node::SetEnum(vec![set].into()));
    let union = plans.push(Node::BigUnion(sets));
    let after = plans.push(Node::SetBin(SetOp::Cup, single, set));
    let before = plans.push(Node::SetBin(SetOp::Cup, set, single));
    let less = plans.push(Node::SetBin(SetOp::Minus, set, none));
    let (bind, _) = plans.bind(set);
    let function = plans.push(Node::FcnCons {
        binds: vec![bind].into(),
        body: yes,
    });
    let domain = plans.push(Node::Domain(function));
    let (bind, x) = plans.bind(set);
    let binds = vec![bind].into();
    let image = plans.push(Node::Map { binds, body: x });
    let (bind, _) = plans.bind(set);
    let nested = plans.push(Node::Filter {
        bind,
        pred: yes,
        subset: None,
    });
    ask(plans, "UNION", Node::Neq(union, none));
    ask(plans, "\\cup after", Node::Neq(after, none));
    ask(plans, "\\cup before", Node::Neq(before, none));
    ask(plans, "\\", Node::Neq(less, none));
    ask(plans, "DOMAIN", Node::Neq(domain, none));
    ask(plans, "image", Node::In(pair, image));
    ask(plans, "nested", Node::Neq(nested, none));
    out
}

/// No question is answered from the elements before one on which the
/// predicate fails, until the set has more than TLC builds.
#[test]
fn an_error_later_in_a_large_filter_is_found_by_every_question() {
    let mut refused = std::collections::BTreeSet::new();
    for tlc in [false, true] {
        for all in [false, true] {
            for fails in [false, true] {
                // 24 pairs are kept, and 25 numbers are more than 23.
                for shown in [30, 23] {
                    let mut plans = Plans::new(1);
                    let set = pairs_but_last(&mut plans, all, fails);
                    for (name, p) in questions_about(&mut plans, set) {
                        let what = format!("{name}, all {all}, {shown}, tlc {tlc}");
                        let expected = answer(&mut machine(tlc, None), &plans.code, p);
                        let mut small = machine(
                            tlc,
                            Some(SetLimit {
                                listed: 5,
                                kept: 3,
                                scalars: 3,
                                shown,
                                ..SetLimit::DEFAULT
                            }),
                        );
                        for _ in 0..2 {
                            let got = answer(&mut small, &plans.code, p);
                            if got.as_ref().is_err_and(Error::is_too_large) {
                                refused.insert(name);
                                continue;
                            }
                            if all && shown == 23 && got.is_ok() {
                                continue;
                            }
                            assert_eq!(got, expected, "{what}");
                            assert_eq!(got.is_err(), fails, "{what}: {got:?}");
                        }
                    }
                }
            }
        }
    }
    assert_eq!(
        refused.into_iter().collect::<Vec<_>>(),
        [
            "= itself",
            "DOMAIN",
            "UNION",
            "\\",
            "\\cup after",
            "\\cup before",
            "image"
        ]
    );
}

/// `S \subseteq T` ends at the first element outside, as in TLC, so an error
/// after it is not one of the question. An error before it is.
#[test]
fn a_large_filter_is_compared_up_to_its_first_element_outside() {
    for tlc in [false, true] {
        let mut plans = Plans::new(1);
        let set = pairs_but_last(&mut plans, true, true);
        let (inner, outer) = (plans.pairs(5, 4), plans.pairs(5, 5));
        let none = plans.push(Node::SetEnum(vec![].into()));
        for (other, expected) in [(none, Some("FALSE")), (inner, Some("FALSE")), (outer, None)] {
            let p = plans.push(Node::Subseteq(set, other));
            let limit = SetLimit {
                listed: 5,
                kept: 3,
                scalars: 3,
                shown: 30,
                ..SetLimit::DEFAULT
            };
            let got = answer(&mut machine(tlc, Some(limit)), &plans.code, p);
            let what = format!("tlc {tlc}, {expected:?}: {got:?}");
            assert_eq!(got.ok(), expected.map(|e| vec![e.to_owned()]), "{what}");
        }
    }
}

/// Counts the polls of a run and refuses them after `allow`.
#[derive(Debug)]
struct Work {
    polls: std::sync::atomic::AtomicUsize,
    allow: usize,
}

impl Work {
    fn new(allow: usize) -> Arc<Self> {
        Arc::new(Self {
            polls: std::sync::atomic::AtomicUsize::new(0),
            allow,
        })
    }

    fn polls(&self) -> usize {
        self.polls.load(std::sync::atomic::Ordering::Relaxed)
    }
}

impl WorkControl for Work {
    fn proceed(&self) -> bool {
        self.polls
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            < self.allow
    }
}

/// Two copies of a set nested 60 deep, in which each set holds the one before
/// twice, have 2^60 pairs of parts, of which each is compared once.
#[test]
fn a_comparison_of_nested_sets_reads_each_pair_once() {
    let mut m = machine(false, None);
    let mut nest = |last: i64| {
        let mut set = m.heap.set_from(&mut vec![Handle::int(last).unwrap()]);
        for _ in 0..60 {
            let mut more = m.heap.view(set).data.to_vec();
            more.push(Handle::int(5).unwrap());
            let other = m.heap.set_from(&mut more);
            set = m.heap.set_from(&mut vec![set, other]);
        }
        set
    };
    let mut copies = vec![nest(1), nest(1)];
    let other = nest(2);
    let work = Work::new(1000);
    m.set_work_control(Some(work.clone()));
    assert_ne!(copies[0], copies[1]);
    assert!(crate::compare::equals(&m.heap, copies[0], copies[1]).unwrap());
    assert!(!crate::compare::equals(&m.heap, copies[0], other).unwrap());
    m.sort_distinct(&mut copies).unwrap();
    assert_eq!(copies.len(), 1);
    assert!(work.polls() < 1000);
}

/// Two copies of a tuple of 1,300,000 tuples. Only a stop inside a comparison
/// ends it early.
#[test]
fn a_comparison_of_large_values_stops_at_the_limit() {
    let mut m = machine(false, None);
    let mut wide = || {
        let rows: Vec<Handle> = (0..1300)
            .map(|row| {
                let row: Vec<Handle> = (0..1000)
                    .map(|i| m.heap.tuple(&[Handle::int(row * 1000 + i).unwrap()]))
                    .collect();
                m.heap.tuple(&row)
            })
            .collect();
        m.heap.tuple(&rows)
    };
    let mut copies = vec![wide(), wide()];
    let work = Work::new(3);
    m.set_work_control(Some(work.clone()));
    let stop = crate::compare::equals(&m.heap, copies[0], copies[1]);
    assert!(matches!(stop, Err(e) if e.kind() == crate::ErrorKind::Stop));
    assert!(work.polls() >= 4);
    let work = Work::new(3);
    m.set_work_control(Some(work.clone()));
    let stop = m.sort_distinct(&mut copies);
    assert!(matches!(stop, Err(e) if e.kind() == crate::ErrorKind::Stop));
    assert_eq!(work.polls(), 4);
}

const ELEMENTS: i64 = 20_000;

/// The count of `{i \in 1..ELEMENTS : i > ELEMENTS - 3}`, and whether it is
/// not empty. `fails` reads outside a tuple at the last element.
fn left_filter(plans: &mut Plans, fails: bool) -> (P, P, P) {
    let domain = plans.range(ELEMENTS);
    let (bind, i) = plans.bind(domain);
    let low = plans.int(if fails { ELEMENTS - 1 } else { ELEMENTS - 3 });
    let above = plans.push(Node::Cmp(Cmp::Gt, i, low));
    let pred = if fails {
        let one = plans.int(1);
        let tuple = plans.push(Node::Tuple(vec![one].into()));
        let outside = plans.push(Node::Apply(tuple, i));
        let bad = plans.push(Node::Eq(outside, one));
        plans.push(Node::And(vec![above, bad].into()))
    } else {
        above
    };
    let set = plans.push(Node::Filter {
        bind,
        pred,
        subset: None,
    });
    plans.code.left.insert(set, Arc::default());
    let count = plans.push(Node::Std(StdFn::Cardinality, vec![set].into()));
    let none = plans.push(Node::SetEnum(vec![].into()));
    let nonempty = plans.push(Node::Neq(set, none));
    (set, count, nonempty)
}

#[test]
fn a_filter_left_to_its_uses_is_built_once_for_all_the_workers() {
    let mut plans = Plans::new(1);
    let (set, count, _) = left_filter(&mut plans, false);
    let code = &plans.code;
    let one = Work::new(usize::MAX);
    let mut alone = Plans::new(1);
    let (_, alone_count, _) = left_filter(&mut alone, false);
    let mut m = machine(false, None);
    m.set_work_control(Some(one.clone()));
    assert_eq!(answer(&mut m, &alone.code, alone_count).unwrap(), ["3"]);

    let store = Arc::new(Store::with_semantics(true, crate::Semantics::default()));
    let work = Work::new(usize::MAX);
    std::thread::scope(|scope| {
        for worker in 0..4 {
            let (store, work) = (Arc::clone(&store), work.clone());
            scope.spawn(move || {
                let mut m = Machine::new(store, worker, Opts::default(), Memo::new(&[]));
                m.set_work_control(Some(work));
                for _ in 0..10 {
                    assert_eq!(answer(&mut m, code, count).unwrap(), ["3"]);
                }
            });
        }
    });
    assert!(code.left[&set].built().is_some());
    assert_eq!(code.kept_built(), 1);
    // The workers that wait poll too, a few times.
    assert!(
        work.polls() < 2 * one.polls(),
        "{} polls, {} for one build",
        work.polls(),
        one.polls()
    );
}

/// `# {}` of a set of more elements than TLC builds goes through as many once,
/// however often it is asked, and through none after that.
#[test]
fn a_question_few_elements_answer_leaves_the_filter_unbuilt() {
    let mut plans = Plans::new(1);
    let domain = plans.pairs(200, 100);
    let (bind, x) = plans.bind(domain);
    let (first, zero) = (plans.part(x, 1), plans.int(0));
    let pred = plans.push(Node::Cmp(Cmp::Gt, first, zero));
    let set = plans.push(Node::Filter {
        bind,
        pred,
        subset: None,
    });
    plans.code.left.insert(set, Arc::default());
    let none = plans.push(Node::SetEnum(vec![].into()));
    let nonempty = plans.push(Node::Neq(set, none));
    let work = Work::new(usize::MAX);
    let limit = SetLimit {
        listed: 1000,
        shown: 5000,
        ..SetLimit::DEFAULT
    };
    let mut m = machine(false, Some(limit));
    m.set_work_control(Some(work.clone()));
    for _ in 0..1000 {
        assert_eq!(answer(&mut m, &plans.code, nonempty).unwrap(), ["TRUE"]);
    }
    assert_eq!(plans.code.kept_built(), 0);
    assert!(plans.code.left[&set].is_large());
    // Going through as many each time would take over 10,000.
    assert!(work.polls() < 2_000, "{} polls", work.polls());

    // A smaller set is built, once.
    let (_, _, nonempty) = left_filter(&mut plans, false);
    let mut m = machine(
        false,
        Some(SetLimit {
            listed: 1000,
            scalars: 1000,
            ..limit
        }),
    );
    for _ in 0..1000 {
        assert_eq!(answer(&mut m, &plans.code, nonempty).unwrap(), ["TRUE"]);
    }
    assert_eq!(plans.code.kept_built(), 1);
}

/// A build that fails is not tried again: each use evaluates the filter and
/// has the error it would have without the kept value.
#[test]
fn a_filter_that_fails_is_evaluated_where_it_is_used() {
    let mut plans = Plans::new(1);
    let (set, count, _) = left_filter(&mut plans, true);
    let mut plain = plans.code.clone();
    plain.kept.clear();
    let expected = answer(&mut machine(false, None), &plain, count).unwrap_err();
    let mut m = machine(false, None);
    for _ in 0..2 {
        let e = answer(&mut m, &plans.code, count).unwrap_err();
        assert_eq!(e.kind(), expected.kind());
        assert_eq!(e.message(), expected.message());
        assert!(plans.code.left[&set].built().is_none());
    }
}

/// A stopped build says nothing about the filter: the next use builds it.
#[test]
fn a_stopped_build_is_not_a_failed_one() {
    let mut plans = Plans::new(1);
    let (_, count, _) = left_filter(&mut plans, false);
    let store = Arc::new(Store::with_semantics(true, crate::Semantics::default()));
    let mut stopped = Machine::new(Arc::clone(&store), 0, Opts::default(), Memo::new(&[]));
    stopped.set_work_control(Some(Work::new(20)));
    let frame = stopped.enter(SLOTS);
    let e = stopped.eval(&plans.code, count).unwrap_err();
    assert_eq!(e.kind(), crate::ErrorKind::Stop);
    stopped.leave(frame);
    assert_eq!(plans.code.kept_built(), 0);
    let mut m = Machine::new(store, 1, Opts::default(), Memo::new(&[]));
    assert_eq!(answer(&mut m, &plans.code, count).unwrap(), ["3"]);
    assert_eq!(plans.code.kept_built(), 1);
}

/// `x \in [D -> R]` answers the same whether the domain of `x` is compared
/// from its ends or built as a set, as a machine with a work bound does.
#[test]
fn a_function_is_tested_the_same_without_building_its_domain() {
    for tlc in [false, true] {
        let mut m = machine(tlc, None);
        let int = |i: i64| Handle::int(i).unwrap();
        let text = |m: &mut Machine, t: &str| m.heap.string(t).unwrap();
        let (a, b) = (text(&mut m, "a"), text(&mut m, "b"));
        let pair = m.heap.tuple(&[int(1), int(2)]);
        let domains = [
            m.heap.interval(1, 3),
            m.heap.interval(0, 2),
            m.heap.interval(1, 2),
            m.heap.interval(2, 1),
            m.heap.set_from(&mut vec![int(1), int(2), int(3)]),
            m.heap.set_from(&mut vec![int(1), int(2), int(4)]),
            m.heap.set_from(&mut vec![a, b]),
            m.heap.set_from(&mut vec![a]),
        ];
        let ranges = [
            m.heap.interval(1, 3),
            m.heap.interval(3, 1),
            m.heap.set_from(&mut vec![int(1), int(3)]),
            m.heap.set_from(&mut vec![a, b]),
            m.heap.symbolic(Kind::Nat, 0, &[]),
            m.heap.symbolic(Kind::Subset, 0, &[domains[0]]),
        ];
        let small = m.heap.set_from(&mut vec![int(1), int(2)]);
        let values = [
            [int(1), int(2), int(3)],
            [int(1), int(3), int(4)],
            [int(0), int(1), int(1)],
            [int(1), a, int(1)],
            [a, b, a],
            [pair, pair, pair],
            [small, small, small],
        ];
        let mut functions = vec![a, small, m.heap.tuple(&[])];
        for v in &values {
            for lo in 0..3 {
                functions.push(m.heap.int_fcn(lo, v));
                functions.push(m.heap.int_fcn(lo, &v[..2]));
            }
            functions.push(m.heap.fcn_sorted(&[a, b], &v[..2]));
            functions.push(m.heap.fcn_sorted(&[int(1), int(2), int(4)], v));
        }
        let mut seen = [0usize; 3];
        for &d in &domains {
            for &r in &ranges {
                let set = m.heap.symbolic(Kind::FcnSet, 0, &[d, r]);
                for &x in &functions {
                    m.set_fuel(u64::MAX - 1);
                    let general = m.member(x, set).map_err(|e| e.to_string());
                    m.set_fuel(u64::MAX);
                    let got = m.member(x, set).map_err(|e| e.to_string());
                    assert_eq!(got, general, "tlc {tlc}: {}", crate::eq3::show(&m.heap, x));
                    seen[got.map_or(2, usize::from)] += 1;
                }
            }
        }
        assert!(seen[0] > 100 && seen[1] > 20 && seen[2] > 20, "{seen:?}");
    }
}

/// TLC evaluates both sides of `\subseteq`, and both operands of a union,
/// before it visits an element: an operand that fails, or is not a set, is an
/// error although an element of the other one decides.
#[test]
fn an_operand_of_a_large_union_that_fails_is_an_error() {
    let cases = [false, true]
        .into_iter()
        .flat_map(|tlc| [(tlc, false), (tlc, true)])
        .flat_map(|(tlc, union)| ["element", "filter", "number"].map(|bad| (tlc, union, bad)))
        .flat_map(|(tlc, union, bad)| [(6, 8), (9, 9)].map(|size| (tlc, union, bad, size)));
    for (tlc, big_union, operand, (values, most)) in cases {
        for (side, hi) in [
            ("left", 0),
            ("right", most),
            ("filtered", 0),
            ("intersected", 0),
            ("none", 0),
        ] {
            let mut plans = Plans::new(1);
            let domain = plans.range(values);
            let functions = |plans: &mut Plans, hi: i64| {
                let range = plans.range(hi);
                plans.push(Node::FcnSet(domain, range))
            };
            let (large, other) = (functions(&mut plans, most), functions(&mut plans, hi));
            let one = plans.int(1);
            let fails = match operand {
                "element" => {
                    let element = plans.part(one, 1);
                    plans.push(Node::SetEnum(vec![element].into()))
                }
                "filter" => {
                    let domain = plans.push(Node::SetEnum(vec![one].into()));
                    let (bind, _) = plans.bind(domain);
                    plans.push(Node::Filter {
                        bind,
                        pred: one,
                        subset: None,
                    })
                }
                _ => one,
            };
            let union = if big_union {
                let sets = plans.push(Node::SetEnum(vec![large, fails].into()));
                plans.push(Node::BigUnion(sets))
            } else {
                plans.push(Node::SetBin(SetOp::Cup, large, fails))
            };
            let (a, b) = match side {
                "left" => (union, other),
                "right" => (other, union),
                "filtered" => {
                    let (bind, _) = plans.bind(union);
                    let pred = plans.push(Node::Const(Handle::TRUE));
                    let filter = plans.push(Node::Filter {
                        bind,
                        pred,
                        subset: None,
                    });
                    (filter, other)
                }
                "intersected" => {
                    let part = plans.push(Node::SetBin(SetOp::Cap, large, fails));
                    (plans.push(Node::SetBin(SetOp::Cup, large, part)), other)
                }
                _ => (large, other),
            };
            if (side, operand) == ("right", "number") && (big_union || values > 6) {
                continue;
            }
            let p = plans.push(Node::Subseteq(a, b));
            let got = answer(&mut machine(tlc, None), &plans.code, p);
            let case =
                format!("{values}, {side}, {operand}, UNION {big_union}, tlc {tlc}: {got:?}");
            // TLC tests membership in the second operand of `\cap` and
            // `\cup` only for the elements the first one leaves open.
            let answer = match (side, operand) {
                ("none", _) | ("intersected", "number") => Some("FALSE"),
                ("right", "number") => Some("TRUE"),
                _ => None,
            };
            match got {
                Ok(got) => assert_eq!(Some(got), answer.map(|a| vec![a.to_owned()]), "{case}"),
                Err(_) => assert_ne!(side, "none", "{case}"),
            }
        }
    }
}

/// TLC may fail to compare the elements of a union of different shapes, so
/// the TLC profile refuses to answer from the first of them.
#[test]
fn a_large_union_of_different_shapes_is_refused_in_the_tlc_profile() {
    for tlc in [false, true] {
        for big_union in [false, true] {
            for same in [false, true] {
                let mut plans = Plans::new(1);
                let (domain, one) = (plans.range(9), plans.int(1));
                let large = plans.push(Node::FcnSet(domain, domain));
                let element = if same {
                    plans.push(Node::Tuple(vec![one; 9].into()))
                } else {
                    one
                };
                let other = plans.push(Node::SetEnum(vec![element].into()));
                let union = if big_union {
                    let sets = plans.push(Node::SetEnum(vec![large, other].into()));
                    plans.push(Node::BigUnion(sets))
                } else {
                    plans.push(Node::SetBin(SetOp::Cup, large, other))
                };
                let none = plans.push(Node::SetEnum(vec![].into()));
                let p = plans.push(Node::Subseteq(union, none));
                let got = answer(&mut machine(tlc, None), &plans.code, p);
                let case = format!("tlc {tlc}, UNION {big_union}, same {same}: {got:?}");
                if tlc && !same {
                    let kind = got.map_err(|e| e.kind());
                    assert_eq!(kind, Err(crate::ErrorKind::Unsupported), "{case}");
                } else if let Ok(got) = got {
                    assert_eq!(got, ["FALSE"], "{case}");
                }
            }
        }
    }
}

/// So do `IsFiniteSet`, `\cap` and `\`.
#[test]
fn a_failing_operand_beside_a_large_set_is_an_error_in_other_questions() {
    for tlc in [false, true] {
        for question in [
            "finite",
            "finite minus",
            "finite map",
            "cap",
            "minus",
            "visited",
            "none",
        ] {
            let mut plans = Plans::new(1);
            let (domain, one) = (plans.range(9), plans.int(1));
            let large = plans.push(Node::FcnSet(domain, domain));
            let (tuple, two) = (plans.push(Node::Tuple(vec![one].into())), plans.int(2));
            let element = plans.push(Node::Apply(tuple, two));
            let fails = plans.push(Node::SetEnum(vec![element].into()));
            let union = plans.push(Node::SetBin(SetOp::Cup, large, fails));
            let none = plans.push(Node::SetEnum(vec![].into()));
            let p = match question {
                "finite" => plans.push(Node::Std(StdFn::IsFiniteSet, vec![union].into())),
                "finite minus" => {
                    let whole = plans.push(Node::SetBin(SetOp::Cup, large, none));
                    let left = plans.push(Node::SetBin(SetOp::Minus, whole, fails));
                    plans.push(Node::Std(StdFn::IsFiniteSet, vec![left].into()))
                }
                "finite map" => {
                    // The failing part is visited first.
                    let domain = plans.push(Node::SetBin(SetOp::Cup, fails, large));
                    let (bind, _) = plans.bind(domain);
                    let map = plans.push(Node::Map {
                        binds: vec![bind].into(),
                        body: one,
                    });
                    plans.push(Node::Std(StdFn::IsFiniteSet, vec![map].into()))
                }
                // The elements of `large` are visited, and the first decides.
                "visited" => {
                    let rest = plans.push(Node::SetBin(SetOp::Cup, large, none));
                    let other = plans.push(Node::SetBin(SetOp::Cup, large, fails));
                    let part = plans.push(Node::SetBin(SetOp::Cap, rest, other));
                    plans.push(Node::Eq(part, none))
                }
                "cap" | "minus" => {
                    let op = if question == "cap" {
                        SetOp::Cap
                    } else {
                        SetOp::Minus
                    };
                    let part = plans.push(Node::SetBin(op, none, union));
                    plans.push(Node::Std(StdFn::Cardinality, vec![part].into()))
                }
                _ => {
                    let whole = plans.push(Node::SetBin(SetOp::Cup, large, none));
                    plans.push(Node::Std(StdFn::IsFiniteSet, vec![whole].into()))
                }
            };
            let got = answer(&mut machine(tlc, None), &plans.code, p);
            let case = format!("{question}, tlc {tlc}: {got:?}");
            if let Ok(got) = got {
                assert_eq!((question, got), ("none", vec!["TRUE".to_owned()]), "{case}");
            }
        }
    }
}

/// `[1..6 -> 1..8]` has 262,144 elements. `\subseteq` visits them one at a
/// time, up to the first outside, and builds neither side.
#[test]
fn a_large_set_of_functions_is_compared_without_building_it() {
    for tlc in [false, true] {
        for (hi, filtered, fails, expected) in [
            (8, false, false, Some("TRUE")),
            (9, true, false, Some("TRUE")),
            (7, true, false, Some("FALSE")),
            (8, true, true, None),
            // The first element is outside: the last, which fails, is not
            // visited.
            (0, true, true, Some("FALSE")),
        ] {
            let mut plans = Plans::new(1);
            let functions = |plans: &mut Plans, hi: i64| {
                let (domain, range) = (plans.range(6), plans.range(hi));
                plans.push(Node::FcnSet(domain, range))
            };
            let mut left = functions(&mut plans, 8);
            if fails {
                let (bind, f) = plans.bind(left);
                let (first, last) = (plans.part(f, 1), plans.int(8));
                let is_last = plans.push(Node::Eq(first, last));
                let outside = plans.part(f, 9);
                let holds = plans.push(Node::Const(Handle::TRUE));
                let pred = plans.push(Node::If(is_last, outside, holds));
                left = plans.push(Node::Filter {
                    bind,
                    pred,
                    subset: None,
                });
            }
            let mut right = functions(&mut plans, hi);
            if filtered {
                let (bind, _) = plans.bind(right);
                let pred = plans.push(Node::Const(Handle::TRUE));
                right = plans.push(Node::Filter {
                    bind,
                    pred,
                    subset: None,
                });
            }
            let p = plans.push(Node::Subseteq(left, right));
            let mut m = machine(tlc, None);
            let got = answer(&mut m, &plans.code, p);
            let case = format!("{hi}, {filtered}, {fails}, tlc {tlc}");
            assert_eq!(got.ok(), expected.map(|e| vec![e.to_owned()]), "{case}");
            let (nodes, _) = m.heap.arena.peak();
            assert!(nodes < 1000, "{case}: {nodes} nodes were built");
        }
    }
}

/// Many elements are sorted in parts, with the result of one sort, and a stop
/// between two parts ends it.
#[test]
fn many_elements_are_sorted_with_polls_between() {
    let mut plans = Plans::new(3);
    for (n, values) in [
        (1u64 << 16, 1 << 40),
        ((1 << 16) + 1, 1 << 40),
        (300_000, 1 << 40),
        (300_000, 1000),
        (200_000, 1),
    ] {
        let mut m = machine(false, None);
        let elems: Vec<Handle> = (0..n)
            .map(|i| {
                let v = Handle::int(i64::try_from(plans.random(values)).unwrap()).unwrap();
                if i % 3 == 0 { m.heap.tuple(&[v]) } else { v }
            })
            .collect();
        let (mut whole, mut parts) = (elems.clone(), elems.clone());
        m.heap.sort_distinct(&mut whole);
        let work = Work::new(usize::MAX);
        m.set_work_control(Some(work.clone()));
        m.sort_distinct(&mut parts).unwrap();
        // Equal elements may have different handles: any of them is kept.
        assert_eq!(whole.len(), parts.len(), "{n} elements of {values} values");
        assert!(whole.iter().zip(&parts).all(|(&a, &b)| m.heap.eq(a, b)));
        let polls = work.polls();
        assert_eq!(polls > 5, n > 1 << 16, "{polls} polls for {n}");
        for allow in [0, polls / 2, polls.saturating_sub(1)] {
            if polls > 0 {
                m.set_work_control(Some(Work::new(allow)));
                let e = m.sort_distinct(&mut elems.clone()).unwrap_err();
                assert_eq!(e.kind(), crate::ErrorKind::Stop, "{allow} of {polls}");
            }
        }
    }
}

/// A powerset is listed with polls on the way, and a stop ends the listing.
#[test]
fn a_set_is_listed_with_polls_between() {
    let mut m = machine(false, None);
    let base = m.heap.interval(1, 18);
    let set = m.heap.symbolic(Kind::Subset, 0, &[base]);
    let work = Work::new(usize::MAX);
    m.set_work_control(Some(work.clone()));
    let listed = m.heap.norm(set).unwrap();
    assert_eq!(m.heap.view(listed).data.len(), 1 << 18);
    let polls = work.polls();
    assert!(polls >= 1 << 6, "{polls} polls");
    for allow in [0, polls / 2, polls - 1] {
        m.set_work_control(Some(Work::new(allow)));
        let e = m.heap.norm(set).unwrap_err();
        assert_eq!(e.kind(), crate::ErrorKind::Stop, "{allow} of {polls}");
    }
}

/// Integers are not compared with each other when a set of mixed kinds is
/// counted, and a stop ends the count.
#[test]
fn a_set_of_mixed_kinds_is_counted_in_time() {
    let mut plans = Plans::new(1);
    let many = plans.range(300_000);
    let one = plans.int(1);
    let pair = plans.push(Node::Tuple(vec![one].into()));
    let other = plans.push(Node::SetEnum(vec![pair].into()));
    let union = plans.push(Node::SetBin(SetOp::Cup, many, other));
    let count = plans.push(Node::Std(StdFn::Cardinality, vec![union].into()));
    let p = plans.push(Node::Cmp(crate::plan::Cmp::Gt, count, one));
    plans.keep_forms(p);
    let mut m = machine(false, None);
    let work = Work::new(usize::MAX);
    m.set_work_control(Some(work.clone()));
    assert_eq!(m.eval(&plans.code, p).unwrap(), Handle::TRUE);
    let polls = work.polls();
    // The pair may be one of the integers.
    let least = plans.int(300_000);
    let open = plans.push(Node::Cmp(crate::plan::Cmp::Gt, count, least));
    plans.keep_forms(open);
    let e = m.eval(&plans.code, open).unwrap_err();
    assert!(crate::eq3::is_open(&e), "{e:?}");
    for allow in [polls / 4, polls / 2, polls - 1] {
        let mut m = machine(false, None);
        m.set_work_control(Some(Work::new(allow)));
        let e = m.eval(&plans.code, p).unwrap_err();
        assert_eq!(e.kind(), crate::ErrorKind::Stop, "{allow} of {polls}");
    }
}

/// Two such sets are compared by looking their elements up, and a stop ends
/// the comparison.
#[test]
fn sets_of_mixed_kinds_are_compared_in_time() {
    let mut plans = Plans::new(1);
    let many = plans.range(300_000);
    let with = |plans: &mut Plans, i| {
        let i = plans.int(i);
        let pair = plans.push(Node::Tuple(vec![i].into()));
        let other = plans.push(Node::SetEnum(vec![pair].into()));
        plans.push(Node::SetBin(SetOp::Cup, many, other))
    };
    let (one, two, same) = (
        with(&mut plans, 1),
        with(&mut plans, 2),
        with(&mut plans, 1),
    );
    let equal = plans.push(Node::Eq(one, same));
    let differ = plans.push(Node::Eq(one, two));
    plans.keep_forms(differ);
    let mut m = machine(false, None);
    let work = Work::new(usize::MAX);
    m.set_work_control(Some(work.clone()));
    assert_eq!(m.eval(&plans.code, equal).unwrap(), Handle::TRUE);
    let polls = work.polls();
    let e = m.eval(&plans.code, differ).unwrap_err();
    assert!(crate::eq3::is_open(&e), "{e:?}");
    for allow in [polls / 2, polls - 1] {
        let mut m = machine(false, None);
        m.set_work_control(Some(Work::new(allow)));
        let e = m.eval(&plans.code, equal).unwrap_err();
        assert_eq!(e.kind(), crate::ErrorKind::Stop, "{allow} of {polls}");
    }
}

/// A union, an intersection and a difference of a large set ask the memory
/// limit for each copy they make, and end when any of them is refused.
#[test]
fn a_union_of_a_large_set_asks_for_its_memory() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    // The value of the operation, or its error, when `allow` requests are
    // granted; and how many were made.
    let run = |allow: usize, op, x, y, m: &mut Machine| {
        let asked = Arc::new(AtomicUsize::new(0));
        let count = Arc::clone(&asked);
        let scope = dive_value::limit_memory(Arc::new(move |_| {
            count.fetch_add(1, Ordering::Relaxed) < allow
        }));
        let result = m.set_bin(op, x, y);
        drop(scope);
        (result, asked.load(Ordering::Relaxed))
    };
    let mut m = machine(false, None);
    let int = |i| Handle::int(i).unwrap();
    let many: Vec<Handle> = (0..1 << 20).map(int).collect();
    let many = m.heap.set_sorted(&many);
    let few = m.heap.set_sorted(&[int(-1), int(5)]);
    let half = m.heap.interval(0, 1 << 19);
    let rest = m.heap.interval(1 << 19, 4 << 20);
    let cases = [
        ("cup", SetOp::Cup, many, few, 2),
        ("cap", SetOp::Cap, many, half, 7),
        ("minus few", SetOp::Minus, many, few, 1),
        ("minus rest", SetOp::Minus, many, rest, 8),
    ];
    for (name, op, x, y, least) in cases {
        let (result, asked) = run(usize::MAX, op, x, y, &mut m);
        println!("ASKED {name} {asked}");
        assert!(result.is_ok(), "{name}");
        assert!(asked >= least, "{name}: {asked} requests");
        // A refused doubling is followed by a request for an eighth more.
        let (refused, _) = run(0, op, x, y, &mut m);
        let refused = refused.unwrap_err();
        assert!(refused.is_no_room(), "{name}: {refused:?}");
    }
}

/// A stop, or a set over the memory limit, under one reading of an open
/// equality ends the evaluation: it is not that reading's result.
#[test]
fn a_stop_under_one_reading_ends_the_evaluation() {
    let mut plans = Plans::new(1);
    let one = plans.int(1);
    let pair = plans.push(Node::Tuple(vec![one].into()));
    let same = plans.push(Node::Eq(one, pair));
    let mut m = machine(false, None);
    let open = m.eval(&plans.code, same).unwrap_err();
    assert!(crate::eq3::is_open(&open), "{open:?}");
    for end in [Error::stop(), Error::no_room()] {
        let settled = m.settle_jointly(
            open.clone(),
            |m| {
                if m.eval(&plans.code, same)? == Handle::TRUE {
                    Err(end.clone())
                } else {
                    Ok(Handle::TRUE)
                }
            },
            |_, _| String::new(),
        );
        let e = settled.unwrap_err();
        assert_eq!((e.kind(), e.is_no_room()), (end.kind(), end.is_no_room()));
    }
}

/// Under a `SYMMETRY` reduction the first element of a set too large to list
/// may be another one after a permutation, unless it is a number.
#[test]
fn a_choice_from_a_large_set_is_refused_under_a_reduction() {
    let mut plans = Plans::new(0);
    let numbers = plans.range(9);
    let pairs = plans.pairs(3, 3);
    for (domain, refused) in [(numbers, false), (pairs, true)] {
        let yes = plans.push(Node::Const(Handle::TRUE));
        let (bind, _) = plans.bind(domain);
        let filter = plans.push(Node::Filter {
            bind,
            pred: yes,
            subset: None,
        });
        let (bind, _) = plans.bind(filter);
        let choice = plans.push(Node::Quant {
            kind: Quant::Choose,
            binds: vec![bind].into(),
            body: yes,
        });
        for (reduced, limited) in [(false, true), (true, false), (true, true)] {
            let limit = SetLimit {
                streamed: 3,
                listed: 3,
                kept: 3,
                scalars: 3,
                ..SetLimit::DEFAULT
            };
            let mut m = machine(false, limited.then_some(limit));
            if reduced {
                m.heap
                    .store()
                    .set_permuted(std::collections::HashSet::from([u32::MAX]));
            }
            let answered = answer(&mut m, &plans.code, choice);
            if reduced && limited && refused {
                let e = answered.unwrap_err();
                assert!(e.to_string().contains(PERMUTED_ORDER), "{e}");
            } else {
                answered.unwrap();
            }
            assert_eq!(
                m.heap.store().order_of_permuted_used(),
                reduced && limited && refused
            );
        }
    }
}
