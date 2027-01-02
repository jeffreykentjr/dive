//! Cooperative host control is typed, scoped and independent of evaluator caches.
#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "finite control assertions"
)]

use dive_eval::{ErrorClass, Evaluator, Host, HostControl, Interrupted, Model, Options, St};
use dive_value::Value;
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

#[derive(Debug)]
struct Control {
    calls: AtomicUsize,
    stop: bool,
}
impl Control {
    fn new(stop: bool) -> Arc<Self> {
        Arc::new(Self {
            calls: AtomicUsize::new(0),
            stop,
        })
    }
}
impl HostControl for Control {
    fn check(&self) -> Result<(), Interrupted> {
        self.calls.fetch_add(1, Ordering::Relaxed);
        if self.stop {
            Err(Interrupted::new(0))
        } else {
            Ok(())
        }
    }
}
#[derive(Debug)]
struct Replacement;
impl Host for Replacement {}

fn evaluator(options: Options) -> Evaluator {
    let source = "---- MODULE Control ----\nEXTENDS Naturals, FiniteSets, TLC\nQ == \\A x \\in 1..10000: x >= 0\nNested == \\A x \\in 1..2000: \\A y \\in 1..2: y >= 0\nC == CHOOSE x \\in 1..10000: x > 10000\nF == Cardinality({f \\in [1..12 -> {0,1}] : f[1] = 0})\nE == \\A x \\in 1..10000: IF x=1 THEN (1 \\div 0)=0 ELSE TRUE\nMessage == Assert(FALSE, \"host interrupted evaluation\")\nWrite==TLCSet(0,1)\nNine==TLCSet(0,9)\nRead==TLCGet(0)\nNamedWrite==TLCSet(\"s:key\",1)\nNamedRead==TLCGet(\"s:key\")\nWriteControlled==TLCSet(IF Q THEN 0 ELSE 0,1)\nWriteBad==TLCSet(1 \\div 0,1)\nLazy==[k \\in STRING |-> TLCSet(0,0) /\\ TLCSet(0,1)]\nLazyField==Lazy.a\nMaterial==[k \\in 1..1 |-> TLCSet(0,0) /\\ TLCSet(0,1)]\nMaterialized==Material[1]\nLazyControlled==[k \\in STRING |-> TLCSet(IF Q THEN 0 ELSE 0,1)]\nControlledField==LazyControlled.a\n====\n";
    let analysis = dive_sema::analyze_source("Control.tla", source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
    Evaluator::new(Model::new(ir), options).expect("evaluator")
}
fn run(ev: &Evaluator, name: &str) -> dive_eval::Result<Value> {
    let def = ev.ir().root_def(name).expect("definition");
    ev.eval_in(def, ev.ir().def(def).body, &St::constant())
}
fn interrupted(ev: &Evaluator, name: &str) {
    let error = run(ev, name).expect_err("interruption");
    assert_eq!(error.class(), ErrorClass::Interrupted, "{name}: {error:?}");
}

#[test]
fn quantifier_nested_short_loops_choose_and_deferred_filter_interrupt_typed() {
    for options in [Options::tlc(), Options::dive()] {
        for name in ["Q", "Nested", "C", "F"] {
            let ev = evaluator(options);
            let control = Control::new(true);
            let scope = ev.host_control(Some(control.clone())).expect("owner");
            interrupted(&ev, name);
            assert!(control.calls.load(Ordering::Relaxed) > 0);
            drop(scope);
            // A partial deferred/constant value is never published as success.
            if name == "F" {
                let def = ev.ir().root_def(name).expect("F");
                assert_eq!(
                    ev.eval_def(def, &St::constant()).expect("retry"),
                    Value::Int(2048)
                );
            }
        }
    }
}

#[test]
fn nested_scopes_host_replacement_and_out_of_order_drop_preserve_owner() {
    let ev = evaluator(Options::tlc());
    let stopping = Control::new(true);
    let outer = ev.host_control(Some(stopping)).expect("outer");
    ev.set_host(Arc::new(Replacement));
    interrupted(&ev, "Q");
    {
        let _inner = ev.host_control(None).expect("nested suspension");
        assert_eq!(run(&ev, "Q").expect("suspended"), Value::Bool(true));
        std::thread::scope(|threads| {
            threads
                .spawn(|| interrupted(&ev, "Q"))
                .join()
                .expect("controlled worker");
        });
    }
    interrupted(&ev, "Q");
    let inner = ev.host_control(Some(Control::new(false))).expect("inner");
    drop(outer);
    assert_eq!(run(&ev, "Q").expect("inner still owns"), Value::Bool(true));
    drop(inner);
    assert_eq!(
        run(&ev, "Q").expect("old exhausted control not resurrected"),
        Value::Bool(true)
    );
    let _new = ev.host_control(Some(Control::new(true))).expect("new run");
    interrupted(&ev, "Q");
}

#[test]
fn another_driver_cannot_replace_control_but_workers_can_evaluate_under_it() {
    let ev = evaluator(Options::tlc());
    let _scope = ev.host_control(Some(Control::new(true))).expect("owner");
    std::thread::scope(|scope| {
        scope
            .spawn(|| {
                assert!(ev.host_control(None).is_err());
                interrupted(&ev, "Q");
            })
            .join()
            .expect("worker");
    });
    let independent = evaluator(Options::tlc());
    assert_eq!(
        run(&independent, "Q").expect("independent replay has no control"),
        Value::Bool(true)
    );
}

#[test]
fn genuine_error_before_interrupt_and_matching_user_text_keep_original_class() {
    // A fresh thread begins with a full amortization interval; the first
    // predicate raises its genuine error before any host checkpoint can trip.
    std::thread::spawn(|| {
        let ev = evaluator(Options::tlc());
        let control = Control::new(true);
        let _scope = ev.host_control(Some(control.clone())).expect("owner");
        assert_eq!(
            run(&ev, "E").expect_err("division error").class(),
            ErrorClass::Eval
        );
        assert_eq!(
            run(&ev, "Message").expect_err("assertion error").class(),
            ErrorClass::Eval
        );
        assert_eq!(control.calls.load(Ordering::Relaxed), 0);
    })
    .join()
    .expect("thread");
}

#[test]
fn diagnostic_pause_restores_control_on_unwind() {
    let ev = evaluator(Options::tlc());
    let _outer = ev.host_control(Some(Control::new(true))).expect("owner");
    let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _diagnostic = ev.host_control(None).expect("local pause");
        assert_eq!(run(&ev, "Q").expect("diagnostic"), Value::Bool(true));
        panic!("synthetic diagnostic failure");
    }));
    assert!(caught.is_err());
    interrupted(&ev, "Q");
}

#[test]
fn a_value_interruption_without_a_typed_provider_receipt_fails_closed() {
    std::thread::spawn(|| {
        let error = dive_eval::EvalError::from(dive_value::ValueError::new(
            dive_value::ErrorKind::Interrupted { receipt: 0 },
            "host interrupted evaluation",
        ));
        assert_eq!(error.class(), ErrorClass::Bug);
    })
    .join()
    .expect("thread");
}

fn comparison_evaluator(options: Options) -> Evaluator {
    let source = "---- MODULE CompareControl ----\nEXTENDS Naturals, TLC, Bags, Functions\nD == {f \\in [1..12 -> {0,1}] : f[1]=0}\nE2 == {g \\in [1..12 -> {0,1}] : g[1]=0}\nQ == \\A k \\in 1..10000: k>=0\nSame == D=E2\nWide == {f \\in [1..18 -> {0,1}] : f[1]=0} = {g \\in [1..18 -> {0,1}] : g[1]=0}\nBag == BagIn(D, (3 :> 1) @@ (4 :> 1))\nCopies == CopiesIn(D, (3 :> 1) @@ (4 :> 1))\nAnti == AntiFunction(<<D, {}>>)\nMember == D \\in {0,D}\nBadBag == BagIn({1}, (3 :> 1) @@ (4 :> 1))\nBadAnti == AntiFunction(<<1, \"a\">>)\nEarlyError == BagIn(1 \\div 0, (3 :> 1) @@ (4 :> 1))\n====\n";
    let mut sema = dive_sema::Options::default();
    sema.search.after_standard.push(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/community-modules"),
    );
    let analysis = dive_sema::analyze_source("CompareControl.tla", source, &sema);
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
    Evaluator::new(Model::new(ir), options).expect("evaluator")
}

#[test]
fn deferred_comparisons_keep_interruption_instead_of_an_order_refusal() {
    for options in [Options::tlc(), Options::dive()] {
        for name in ["Bag", "Copies", "Anti"] {
            let ev = comparison_evaluator(options);
            let control = Control::new(true);
            let _scope = ev.host_control(Some(control.clone())).expect("owner");
            interrupted(&ev, name);
            assert!(control.calls.load(Ordering::Relaxed) > 0);
        }
    }
}

#[test]
fn default_mixed_membership_cannot_skip_interrupted_lazy_equality() {
    let ev = comparison_evaluator(Options::dive());
    let control = Control::new(true);
    let scope = ev.host_control(Some(control.clone())).expect("owner");
    interrupted(&ev, "Member");
    assert!(control.calls.load(Ordering::Relaxed) > 0);
    drop(scope);
    assert_eq!(run(&ev, "Member").expect("retry"), Value::TRUE);
    // TLC's literal normalization raises its genuine incomparable-value error
    // before membership; interruption during its message rendering does not
    // replace that earlier deciding error.
    let ev = comparison_evaluator(Options::tlc());
    let _scope = ev.host_control(Some(Control::new(true))).expect("owner");
    assert_eq!(
        run(&ev, "Member")
            .expect_err("TLC comparison error")
            .class(),
        ErrorClass::Eval
    );
}

#[test]
fn ordinary_comparison_refusals_and_earlier_argument_errors_keep_their_class() {
    // In the default profile `{1} \in DOMAIN ((3 :> 1) @@ (4 :> 1))` is
    // `unspecified-value` (ADR 0172), an evaluation error decided without
    // long work, not TLC's order-dependent refusal.
    for (options, bag_error, anti_error) in [
        (
            Options::tlc(),
            ErrorClass::Unsupported,
            ErrorClass::Unsupported,
        ),
        (Options::dive(), ErrorClass::Eval, ErrorClass::Eval),
    ] {
        let ev = comparison_evaluator(options);
        let control = Control::new(true);
        let _scope = ev.host_control(Some(control.clone())).expect("owner");
        for (name, expected) in [("BadBag", bag_error), ("BadAnti", anti_error)] {
            assert_eq!(
                run(&ev, name).expect_err("ordinary refusal").class(),
                expected,
                "{name}"
            );
        }
        assert_eq!(
            run(&ev, "EarlyError")
                .expect_err("earlier argument error")
                .class(),
            ErrorClass::Eval
        );
        assert_eq!(control.calls.load(Ordering::Relaxed), 0);
    }
}

#[test]
fn quiet_equality_and_hash_never_publish_interrupted_fallbacks() {
    let ev = comparison_evaluator(Options::dive());
    let control = Control::new(true);
    let scope = ev.host_control(Some(control.clone())).expect("owner");
    assert_eq!(
        run(&ev, "Same").expect("quiet extensional equality"),
        Value::TRUE
    );
    // A wholly fresh provider reaches eager tuple hashing before any equality
    // has populated its element cache. A transient structural fallback here
    // would permanently poison the nested value's hash.
    let fresh = comparison_evaluator(Options::dive());
    let fresh_scope = fresh
        .host_control(Some(control.clone()))
        .expect("fresh owner");
    let d = run(&fresh, "D").expect("fresh deferred");
    let wrapped = Value::tuple(vec![d.clone()]);
    let hash = d.hash64();
    assert_eq!(
        control.calls.load(Ordering::Relaxed),
        0,
        "quiet units never call then ignore control"
    );
    drop(fresh_scope);
    drop(scope);
    let plain = run(&ev, "E2").expect("other deferred");
    let Value::Set(set) = &plain else {
        panic!("set")
    };
    let enum_value = Value::set(
        set.elements(ev.options().ctx).expect("elements").to_vec(),
        ev.options().ctx,
    )
    .expect("enum");
    assert_eq!(d, enum_value);
    assert_eq!(wrapped, Value::tuple(vec![enum_value.clone()]));
    assert_eq!(hash, enum_value.hash64());
    assert_eq!(
        d.hash64(),
        enum_value.hash64(),
        "cached hash survives owner changes"
    );
    assert_eq!(run(&ev, "Same").expect("retry"), Value::TRUE);
    let _scope = ev.host_control(Some(control)).expect("restored owner");
    interrupted(&ev, "Q");
}

/// Listing a set of many elements for `=` takes long enough to be stopped.
#[test]
fn listing_a_large_set_for_equality_stops() {
    let ev = comparison_evaluator(Options::dive());
    let scope = ev.host_control(Some(Control::new(true))).expect("owner");
    interrupted(&ev, "Wide");
    drop(scope);
    assert_eq!(run(&ev, "Wide").expect("retry"), Value::TRUE);
}

#[derive(Debug)]
struct StopAt(AtomicUsize);
impl HostControl for StopAt {
    fn check(&self) -> Result<(), Interrupted> {
        if self.0.fetch_sub(1, Ordering::Relaxed) == 1 {
            Err(Interrupted::new(0))
        } else {
            Ok(())
        }
    }
}

/// Listing a powerset, building a large set and comparing its elements ask
/// for a stop all along, and a stop at any of these places ends the
/// evaluation: it is not taken for an element identity that is left open.
#[test]
fn listing_building_and_comparing_a_large_set_stops_at_any_point() {
    let source = r#"---- MODULE Steps ----
EXTENDS Naturals, FiniteSets
Ones == {<<i>> : i \in 1..60000}
Twos == {<<0, i>> : i \in 1..60000}
Listed == \E s \in SUBSET (1..18) : s = {}
Joined == (Ones \cup Twos) # {}
Filtered == {s \in SUBSET (1..17) : 18 \notin s} # {{}}
Few == {<<i>> : i \in 1..600}
Paired == Cardinality(Few \cup {<<"a">>}) > 1
Mixed == Cardinality((1..300000) \cup {<<1>>}) > 1
Same == ((1..300000) \cup {<<1>>}) = ((1..300000) \cup {<<1>>})
Differ == ((1..30000) \cup {<<1>>}) = ((1..30000) \cup {<<2>>})
Meet == Cardinality((Nat \ {1}) \cap (1..100000)) = 99999
Less == Cardinality((1..100000) \ {1}) = 99999
Kept == Cardinality({2 * i : i \in 1..100000} \cap (1..100000)) = 50000
Shared == Cardinality([1..2 -> 1..400] \cap [1..2 -> 2..500]) = 159201
Dropped == Cardinality([1..2 -> 1..400] \ {<<1, 1>>}) = 159999
Readings == ((1..1000) \cap {"a"}) = {}
Within == {i + 1 : i \in 1..100000} \subseteq 1..200000
====
"#;
    let analysis = dive_sema::analyze_source("Steps.tla", source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
    let fresh = || Evaluator::new(Model::new(ir.clone()), Options::dive()).expect("evaluator");
    let polls = |name: &str| {
        let (ev, control) = (fresh(), Control::new(false));
        let scope = ev.host_control(Some(control.clone())).expect("owner");
        ev.restart_work_count();
        let value = run(&ev, name);
        drop(scope);
        (value, control.calls.load(Ordering::Relaxed))
    };
    let parts = polls("Ones").1 + polls("Twos").1;
    for (name, more, least) in [
        ("Listed", 0, 15),
        ("Joined", parts, 125),
        ("Filtered", 0, 200),
        ("Paired", 0, 100),
        ("Mixed", 0, 11_000),
        ("Same", 0, 500),
        ("Differ", 0, 11_850),
        ("Meet", 0, 90),
        ("Less", 0, 90),
        ("Kept", 0, 180),
        ("Shared", 0, 160),
        ("Dropped", 0, 160),
        ("Within", 0, 180),
        ("Readings", 0, 4),
    ] {
        let (value, polls) = polls(name);
        // `Paired` and `Readings` have too many readings to be decided, and
        // TLA+ leaves `Differ` open.
        assert!(
            value.map_or(
                matches!(name, "Paired" | "Differ" | "Readings"),
                |value| value == Value::TRUE
            ),
            "{name}"
        );
        assert!(
            polls >= more + least,
            "{name}: {polls} polls, {more} before"
        );
        // The evaluator polls at every 1024th step of its thread, so that a
        // second evaluation of a mixed set may end a poll or two earlier.
        let last = if matches!(
            name,
            "Listed" | "Joined" | "Filtered" | "Paired" | "Readings"
        ) {
            polls
        } else {
            polls - 2
        };
        for at in [1, polls / 3, polls / 2, last - 1, last] {
            let ev = fresh();
            let control = Arc::new(StopAt(AtomicUsize::new(at)));
            let _scope = ev.host_control(Some(control)).expect("owner");
            ev.restart_work_count();
            let error = run(&ev, name).map_or_else(
                |error| error,
                |value| panic!("{name}, {at} of {polls}: {value:?}"),
            );
            assert_eq!(
                error.class(),
                ErrorClass::Interrupted,
                "{name}, {at} of {polls}: {error:?}"
            );
        }
    }
}

/// Sets nested 40 deep that share their parts hold 2^40 values written out, so
/// only a stop inside a comparison ends these. At a depth that ends, a stop at
/// any place leaves nothing behind: the next evaluation gives the same result as
/// one that was never stopped.
#[test]
fn comparisons_of_nested_sets_stop_and_keep_nothing() {
    let source = r"---- MODULE Deep ----
EXTENDS Integers, FiniteSets
RECURSIVE Nest(_)
Nest(n) == IF n = 0 THEN {{1}, {2}} ELSE LET p == Nest(n - 1) IN {p, p \cup {{n + 5}}}
More(n, k) == Nest(n) \cup (1..k)
Pair(n) == Cardinality({Nest(n), More(n, 3)}) = 2
Equal(n) == More(n, 3) # More(n, 4)
Member(n) == More(n, 3) \notin {Nest(n), More(n, 4)}
Choice(n) == Cardinality(CHOOSE e \in {Nest(n), More(n, 3)} : e # {}) > 0
Pair40 == Pair(40)
Equal40 == Equal(40)
Member40 == Member(40)
Choice40 == Choice(40)
LowPair == Pair(13)
LowEqual == Equal(10)
LowMember == Member(10)
LowChoice == Choice(13)
====
";
    let analysis = dive_sema::analyze_source("Deep.tla", source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
    let fresh = || Evaluator::new(Model::new(ir.clone()), Options::dive()).expect("evaluator");
    for name in ["Pair", "Equal", "Member", "Choice"] {
        let ev = fresh();
        let control = Arc::new(StopAt(AtomicUsize::new(20)));
        let _scope = ev.host_control(Some(control)).expect("owner");
        interrupted(&ev, &format!("{name}40"));

        let name = format!("Low{name}");
        let (ev, control) = (fresh(), Control::new(false));
        let scope = ev.host_control(Some(control.clone())).expect("owner");
        let undisturbed = format!("{:?}", run(&ev, &name));
        drop(scope);
        let polls = control.calls.load(Ordering::Relaxed);
        assert!(polls > 4, "{name}: {polls} polls");
        for at in [1, polls / 4, polls / 2, polls * 3 / 4, polls - 2] {
            let ev = fresh();
            let control = Arc::new(StopAt(AtomicUsize::new(at)));
            let scope = ev.host_control(Some(control)).expect("owner");
            interrupted(&ev, &name);
            drop(scope);
            let after = format!("{:?}", run(&ev, &name));
            assert_eq!(after, undisturbed, "{name} after a stop at {at}");
        }
    }
}

#[test]
fn startup_register_precompute_has_no_writer_and_preserves_errors_and_stops() {
    for options in [Options::tlc(), Options::dive()] {
        let ev = evaluator(options);
        let write = ev.ir().root_def("Write").expect("write");
        assert_eq!(run(&ev, "Nine").expect("runtime setup"), Value::TRUE);
        let error = ev
            .precompute(write)
            .expect_err("no startup register writer");
        assert_eq!(error.class(), ErrorClass::Eval);
        assert!(ev.precomputed(write).is_none());
        assert_eq!(
            run(&ev, "Read").expect("startup did not mutate"),
            Value::Int(9)
        );
        let named = ev.ir().root_def("NamedWrite").expect("named");
        assert_eq!(
            ev.precompute(named).expect("named no-op"),
            Some(Value::TRUE)
        );
        assert_eq!(
            run(&ev, "NamedRead")
                .expect_err("no startup publication")
                .class(),
            ErrorClass::Eval
        );
        assert_eq!(
            run(&ev, "NamedWrite").expect("runtime named write"),
            Value::TRUE
        );
        assert_eq!(
            run(&ev, "NamedRead").expect("runtime named value"),
            Value::Int(1)
        );
        let bad = ev.ir().root_def("WriteBad").expect("argument error");
        assert_eq!(
            ev.precompute(bad)
                .expect_err("demanded argument error")
                .ec()
                .code(),
            2179
        );
        let controlled = ev.ir().root_def("WriteControlled").expect("controlled");
        let scope = ev.host_control(Some(Control::new(true))).expect("owner");
        assert_eq!(
            ev.precompute(controlled).expect_err("genuine stop").class(),
            ErrorClass::Interrupted
        );
        assert!(ev.precomputed(controlled).is_none());
        drop(scope);
        // The stage is owned by a local St; failure/stop never leaks it into
        // ASSUME or ordinary evaluation on the same evaluator.
        assert_eq!(run(&ev, "Write").expect("runtime retry"), Value::TRUE);
        assert_eq!(run(&ev, "Read").expect("runtime value"), Value::Int(1));
    }
}

#[test]
fn lazy_field_force_keeps_startup_availability_without_leaking_it_to_runtime() {
    for options in [Options::tlc(), Options::dive()] {
        let ev = evaluator(options);
        for name in ["LazyField", "Materialized"] {
            let def = ev.ir().root_def(name).expect("actual lowered force");
            assert_eq!(run(&ev, "Nine").expect("runtime setup"), Value::TRUE);
            let error = ev.precompute(def).expect_err("startup force cannot write");
            assert_eq!(error.class(), ErrorClass::Eval, "{name}: {error}");
            assert!(ev.precomputed(def).is_none());
            assert_eq!(
                run(&ev, "Read").expect("no partial startup write"),
                Value::Int(9)
            );
            assert_eq!(
                run(&ev, name).expect("ordinary constant/ASSUME retry"),
                Value::TRUE
            );
            assert_eq!(
                run(&ev, "Read").expect("runtime writes retained"),
                Value::Int(1)
            );
        }
        let def = ev
            .ir()
            .root_def("ControlledField")
            .expect("controlled field");
        let scope = ev.host_control(Some(Control::new(true))).expect("owner");
        assert_eq!(
            ev.precompute(def)
                .expect_err("genuine lazy-force stop")
                .class(),
            ErrorClass::Interrupted
        );
        assert!(ev.precomputed(def).is_none());
        drop(scope);
        assert_eq!(
            run(&ev, "ControlledField").expect("retry after stop"),
            Value::TRUE
        );
        assert_eq!(
            run(&ev, "Read").expect("runtime writer restored"),
            Value::Int(1)
        );
    }
}

/// Counts the checks of work and the questions about a stop.
#[derive(Debug, Default)]
struct Asked {
    work: AtomicUsize,
    stop: AtomicUsize,
}
impl HostControl for Asked {
    fn check(&self) -> Result<(), Interrupted> {
        self.work.fetch_add(1, Ordering::Relaxed);
        Ok(())
    }
    fn stopping(&self) -> Result<(), Interrupted> {
        self.stop.fetch_add(1, Ordering::Relaxed);
        Ok(())
    }
}

/// The scans and sorts of TLC's sets ask whether the run is to stop. They are
/// not checks of work, of which the replay of a counterexample may do a
/// limited number: only the loops that build the operands are (#2844).
#[test]
fn a_scan_of_a_large_set_is_not_counted_as_work() {
    let source = r"---- MODULE Scans ----
EXTENDS Naturals, FiniteSets
Two == {i * 2 : i \in 1..6000}
Three == {i * 3 : i \in 1..6000}
Pairs == {{<<i, 6000 - i>>} : i \in 1..6000}
Built == Two # {} /\ Three # {}
Cap == Cardinality(Two \cap Three) = 2000
Less == Cardinality(Two \ Three) = 4000
Cup == Cardinality(Two \cup Three) = 10000
Union == Cardinality(UNION {Two, Three}) = 10000
Listed == \E p \in Pairs : p = {<<6000, 0>>}
====
";
    let analysis = dive_sema::analyze_source("Scans.tla", source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
    let asked = |name: &str| {
        let ev = Evaluator::new(Model::new(ir.clone()), Options::tlc()).expect("evaluator");
        let control = Arc::new(Asked::default());
        let scope = ev.host_control(Some(control.clone())).expect("owner");
        assert_eq!(run(&ev, name).expect("value"), Value::TRUE, "{name}");
        drop(scope);
        let count = |n: &AtomicUsize| n.load(Ordering::Relaxed);
        (count(&control.work), count(&control.stop))
    };
    let (built, _) = asked("Built");
    for (name, stops) in [
        ("Cap", 50),
        ("Less", 50),
        ("Cup", 50),
        ("Union", 50),
        ("Listed", 1),
    ] {
        let (work, stop) = asked(name);
        assert!(stop >= stops, "{name}: asked {stop} times");
        assert!(
            work <= built + 12,
            "{name}: {work} checks, {built} to build"
        );
    }
}
