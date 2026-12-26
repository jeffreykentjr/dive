//! Start-up call results: kept only for pure calls on settled arguments, in
//! the default profile, and matched by identity.
#![allow(clippy::expect_used, reason = "finite test assertions")]

use std::sync::Arc;
use std::sync::atomic::Ordering;

use dive_value::{Int, Value};

use crate::{ConstBinding, Evaluator, Model, Options};

const MODULE: &str = r"---- MODULE Startup ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT N, A, B
Pairs(S) == {<<a, b>> : a \in S, b \in S}
Id(S) == S
Show(x) == PrintT(x)
Repeated == {Cardinality(Pairs(N)) : i \in 1..50}
Seed == 1 + 1
WithPermutations == IF Seed = 2 THEN Permutations(N) ELSE {}
UnionOfPermutations == Permutations(N) \cup Permutations(N \ {})
Forms == <<Id(A), Id(B), Id(A)>>
Filtered == {f \in [1..2 -> 1..2] : TRUE}
TupleWithFilter == <<Filtered, 1>>
RecordWithFilter == [a |-> Filtered]
Printed == Show(N) /\ Show(N)
Double(y) == y * 2
Outer(x) == Double(x) + 1
Chain == <<Outer(3), Outer(3)>>
---- MODULE Lib ----
EXTENDS Naturals
CONSTANT K
Plus(x) == x + K
Twice(x) == Plus(x) + Plus(x)
====
L(k) == INSTANCE Lib WITH K <- k
Instances == <<L(1)!Plus(5), L(2)!Plus(5), L(1)!Plus(5), L(2)!Plus(5)>>
Inherited == <<L(1)!Twice(5), L(2)!Twice(5)>>
====
";

fn evaluator(options: Options) -> Evaluator {
    let analysis = dive_sema::analyze_source("Startup.tla", MODULE, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
    let mut model = Model::new(ir.clone());
    let ctx = options.ctx;
    let n = Value::set(vec![1.into(), 2.into(), 3.into()], ctx).expect("N");
    let a = Value::interval(Int::from(1), Int::from(3), ctx);
    let b = Value::set(vec![1.into(), 2.into(), 3.into()], ctx).expect("B");
    for (i, &decl) in ir.consts().iter().enumerate() {
        let value = match ir.decl(decl).name.as_str() {
            "N" => n.clone(),
            "A" => a.clone(),
            "B" => b.clone(),
            // `Lib`'s `K` is substituted by the instance.
            _ => continue,
        };
        model.constants[i] = Some(ConstBinding::Value(value));
    }
    Evaluator::new(model, options).expect("evaluator")
}

fn hits(ev: &Evaluator) -> u64 {
    ev.core.startup_call_hits.load(Ordering::Relaxed)
}

fn precompute(ev: &Evaluator, name: &str) -> Value {
    let def = ev.ir().root_def(name).expect("definition");
    ev.precompute(def).expect("evaluates").expect("a value")
}

#[test]
fn precomputing_a_tuple_or_record_does_not_force_its_filter() {
    for options in [Options::dive(), Options::tlc()] {
        for name in ["TupleWithFilter", "RecordWithFilter"] {
            let ev = evaluator(options);
            let value = precompute(&ev, name);
            let function = value.as_fcn().expect("tuple or record");
            let (_, field) = function.entry(0).expect("first field");
            let Value::Set(filter) = field else {
                unreachable!("filtered set")
            };
            assert!(filter.as_deferred().is_some());
            assert!(!filter.has_cached_elements());
            assert_eq!(filter.size(options.ctx).expect("finite filter"), 4);
        }
    }
}

#[test]
fn repeated_pure_calls_are_evaluated_once_in_the_default_profile_only() {
    for (options, kept) in [(Options::dive(), true), (Options::tlc(), false)] {
        let ev = evaluator(options);
        let value = precompute(&ev, "Repeated");
        let ctx = options.ctx;
        let expected = Value::set(vec![9.into()], ctx).expect("expected");
        assert_eq!(value, expected);
        if kept {
            assert_eq!(hits(&ev), 49, "every call after the first is kept");
        } else {
            assert_eq!(hits(&ev), 0, "--compat=tlc evaluates every call");
        }
    }
}

#[test]
fn arguments_match_by_identity_not_equality() {
    let options = Options::dive();
    let ev = evaluator(options);
    let value = precompute(&ev, "Forms");
    // `A` (an interval) and `B` (an enumerated set) are equal but print
    // differently; only the second use of `A` is answered from the results.
    let plain = evaluator(options);
    let def = plain.ir().root_def("Forms").expect("Forms");
    let reference = plain
        .eval_in(def, plain.ir().def(def).body, &crate::St::constant())
        .expect("evaluates");
    let print = |v: &Value| dive_value::print::to_tlc_string(v, options.ctx).expect("prints");
    assert_eq!(print(&value), print(&reference));
    assert_eq!(print(&value), "<<1..3, {1, 2, 3}, 1..3>>");
    assert_eq!(hits(&ev), 1);
}

#[test]
fn impure_calls_are_evaluated_at_every_use() {
    let ev = evaluator(Options::dive());
    let value = precompute(&ev, "Printed");
    assert_eq!(value, Value::Bool(true));
    assert_eq!(ev.take_output().len(), 2);
    assert_eq!(hits(&ev), 0);
}

#[test]
fn a_call_through_a_definition_with_parameters_is_kept() {
    for (options, kept) in [(Options::dive(), 1), (Options::tlc(), 0)] {
        let ev = evaluator(options);
        let value = precompute(&ev, "Chain");
        assert_eq!(value, Value::tuple(vec![7.into(), 7.into()]));
        // The second `Outer(3)`; `Double(3)` is called once.
        assert_eq!(hits(&ev), kept);
    }
}

#[test]
fn instance_substitutions_are_inputs_of_a_kept_call() {
    for (options, kept) in [(Options::dive(), 2), (Options::tlc(), 0)] {
        let ev = evaluator(options);
        let value = precompute(&ev, "Instances");
        // `L(1)!Plus(5)` and `L(2)!Plus(5)` have the same argument but
        // different substitutions for `K`: each is kept on its own.
        assert_eq!(
            value,
            Value::tuple(vec![6.into(), 7.into(), 6.into(), 7.into()])
        );
        assert_eq!(hits(&ev), kept);
    }
}

#[test]
fn a_substitution_read_from_the_calling_context_is_an_input() {
    for (options, kept) in [(Options::dive(), 2), (Options::tlc(), 0)] {
        let ev = evaluator(options);
        let value = precompute(&ev, "Inherited");
        // Inside `L(k)!Twice`, `Plus(5)` reads `K` from the dynamic context:
        // the second call in each is kept, and `L(2)` does not reuse `L(1)`'s.
        assert_eq!(value, Value::tuple(vec![12.into(), 14.into()]));
        assert_eq!(hits(&ev), kept);
    }
}

#[test]
fn capped_symmetry_attempt_keeps_neither_root_nor_intermediate_definition() {
    for options in [Options::dive(), Options::tlc()] {
        let ev = evaluator(options);
        let root = ev.ir().root_def("WithPermutations").expect("definition");
        let seed = ev.ir().root_def("Seed").expect("definition");
        let error = ev
            .with_permutation_work_limit(1, || ev.precompute(root))
            .expect_err("three atoms exceed the cap");
        assert_eq!(error.class(), crate::ErrorClass::ResourceLimit);
        assert_eq!(error.message(), Evaluator::PERMUTATION_WORK_LIMIT);
        assert!(ev.precomputed(root).is_none());
        assert!(ev.core.def_cache[seed.index()].get().is_none());
        assert_eq!(
            precompute(&ev, "WithPermutations")
                .as_set()
                .expect("permutations")
                .size(ev.options().ctx)
                .expect("cardinality"),
            6
        );
        assert_eq!(ev.core.def_cache[seed.index()].get(), Some(&Value::Int(2)));
    }
}

#[test]
fn permutation_calls_in_one_scope_share_its_entry_limit() {
    for options in [Options::dive(), Options::tlc()] {
        let ev = evaluator(options);
        let root = ev.ir().root_def("UnionOfPermutations").expect("definition");
        // Each call builds the 18 entries of the six permutations of three
        // atoms: 20 admits one call, and the second refuses before it
        // allocates.
        let error = ev
            .with_permutation_work_limit(20, || ev.precompute(root))
            .expect_err("two calls exceed the shared limit");
        assert_eq!(error.class(), crate::ErrorClass::ResourceLimit);
        assert_eq!(error.message(), Evaluator::PERMUTATION_WORK_LIMIT);
        let value = ev
            .with_permutation_work_limit(36, || ev.precompute(root))
            .expect("both calls fit");
        assert!(value.is_some());
    }
}
