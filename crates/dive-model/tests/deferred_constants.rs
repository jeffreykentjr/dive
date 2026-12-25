//! The core route's binding leaves exactly the pure constant definitions its
//! roles and its pure `ASSUME`s use only as values to the core (issue #846).
#![allow(clippy::expect_used, reason = "bounded deterministic binding fixtures")]

use std::collections::BTreeSet;
use std::sync::Arc;

use dive_model::{BindOptions, bind, bind_deferring_constants, bind_reachable};

const SOURCE: &str = r"---- MODULE Deferred ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT Node
VARIABLE x
Ring == [n \in Node |-> CHOOSE m \in Node : m # n]
Start == CHOOSE n \in Node : TRUE
Bound == Cardinality(Node) + 1
Stop == FALSE
Drawn == RandomElement(Node)
Unused == {n \in Node : n # Start}
Typed == x \in Node
Viewed == Cardinality(Node)
ASSUME Bound > 0
Init == x = Start
Next == \/ x' = Ring[x]
        \/ x' = Drawn
        \/ Stop
Inv == Typed
Alias == [y |-> x, n |-> Viewed]
====
";

const CONFIG: &str = "CONSTANT Node = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Alias\n";

fn inputs(source: &str) -> (Arc<dive_ir::Ir>, dive_config::ModelConfig) {
    let sema = dive_sema::analyze_source("Deferred.tla", source, &dive_sema::Options::default());
    assert!(sema.accepted(), "{sema:?}");
    let ir = Arc::new(dive_ir::lower(&sema).expect("IR"));
    let cfg = dive_config::parse(CONFIG).into_config().expect("config");
    (ir, cfg)
}

fn names(model: &dive_model::Model) -> BTreeSet<String> {
    model
        .deferred_constants
        .iter()
        .map(|d| model.ir.def(*d).name.clone())
        .collect()
}

#[test]
fn only_pure_value_uses_by_core_roles_are_deferred() {
    let (ir, cfg) = inputs(SOURCE);
    let deferred = bind_deferring_constants(ir.clone(), &cfg, &BindOptions::dive())
        .expect("deferring binding");
    // `Ring` and `Start` are pure and used only as values by `Init` and
    // `Next`, and `Bound` by the pure `ASSUME`, which the core evaluates.
    // `Stop` stands in an action position, `Drawn` draws, `Unused` no role
    // reaches (it is left to no one), `Typed` is level 1 and `Viewed` is read
    // by the `ALIAS`.
    assert_eq!(
        names(&deferred),
        BTreeSet::from(["Bound".to_owned(), "Ring".to_owned(), "Start".to_owned()])
    );
    assert_eq!(deferred.deferred_assumptions.len(), 1);
    for d in &deferred.deferred_constants {
        assert!(deferred.evaluator.precomputed(*d).is_none());
    }
    let viewed = ir.root_def("Viewed").expect("Viewed");
    assert!(deferred.evaluator.precomputed(viewed).is_some());
    // The ordinary binding defers nothing and computes them at start-up.
    let plain = bind(ir.clone(), &cfg, &BindOptions::dive()).expect("binding");
    assert!(plain.deferred_constants.is_empty());
    assert_eq!(plain.deferred_assumptions, Vec::<dive_ir::DefId>::new());
    for name in ["Ring", "Start", "Unused"] {
        let d = ir.root_def(name).expect("definition");
        assert!(plain.evaluator.precomputed(d).is_some(), "{name}");
    }
    let unused = ir.root_def("Unused").expect("Unused");
    assert!(deferred.evaluator.precomputed(unused).is_none());
    // Everything else the two bindings produce is the same.
    assert_eq!(deferred.actions.len(), plain.actions.len());
    assert_eq!(deferred.init_actions.len(), plain.init_actions.len());
    assert_eq!(deferred.invariants.len(), plain.invariants.len());
}

#[test]
fn a_definition_a_precomputed_one_reaches_is_not_deferred() {
    let source = SOURCE.replace(
        "Viewed == Cardinality(Node)",
        "Viewed == Cardinality({Start})",
    );
    let (ir, cfg) = inputs(&source);
    let deferred =
        bind_deferring_constants(ir, &cfg, &BindOptions::dive()).expect("deferring binding");
    // `Viewed` is evaluated at start-up for the `ALIAS`, and reads `Start`.
    assert_eq!(
        names(&deferred),
        BTreeSet::from(["Bound".to_owned(), "Ring".to_owned()])
    );
}

#[test]
fn an_impure_assume_keeps_the_binders_evaluation() {
    let source = SOURCE.replace("ASSUME Bound > 0", "ASSUME PrintT(Bound) /\\ Bound > 0");
    let (ir, cfg) = inputs(&source);
    let deferred =
        bind_deferring_constants(ir, &cfg, &BindOptions::dive()).expect("deferring binding");
    // The reference evaluator checks the printing `ASSUME`, so what it reads
    // keeps its start-up value.
    assert_eq!(deferred.deferred_assumptions, Vec::<dive_ir::DefId>::new());
    assert_eq!(
        names(&deferred),
        BTreeSet::from(["Ring".to_owned(), "Start".to_owned()])
    );
    let bound = deferred.ir.root_def("Bound").expect("Bound");
    assert!(deferred.evaluator.precomputed(bound).is_some());
}

#[test]
fn a_pure_assume_through_a_parametrized_instance_is_the_cores() {
    let source = SOURCE.replace(
        "ASSUME Bound > 0",
        "ASSUME Bound > 0
---- MODULE Sub ----
EXTENDS FiniteSets
CONSTANTS N, S
Ok == Cardinality(S) <= Cardinality(N)
====
I(S) == INSTANCE Sub WITH N <- Node
Test == \\A s \\in SUBSET Node : I(s)!Ok
ASSUME Test",
    );
    let (ir, cfg) = inputs(&source);
    let deferred =
        bind_deferring_constants(ir, &cfg, &BindOptions::dive()).expect("deferring binding");
    assert_eq!(deferred.deferred_assumptions.len(), 2);
    assert!(names(&deferred).contains("Test"), "{:?}", names(&deferred));
}

#[test]
fn the_core_takes_only_the_pure_assumes_no_impure_one_precedes() {
    // TLC stops at the first ASSUME that is not TRUE, so the drawing one
    // guards the pure one after it: the reference evaluator checks both.
    let source = SOURCE.replace(
        "ASSUME Bound > 0",
        "ASSUME Bound > 0\nASSUME RandomElement(Node) \\in Node\nASSUME Cardinality(Node) > 0",
    );
    let (ir, cfg) = inputs(&source);
    let deferred =
        bind_deferring_constants(ir, &cfg, &BindOptions::dive()).expect("deferring binding");
    let root = deferred.ir.module(deferred.ir.root());
    assert_eq!(root.assumptions.len(), 3);
    assert_eq!(
        deferred.deferred_assumptions,
        root.assumptions[..1].to_vec()
    );
}

fn inputs_with(source: &str, config: &str) -> (Arc<dive_ir::Ir>, dive_config::ModelConfig) {
    let (ir, _) = inputs(source);
    let cfg = dive_config::parse(config).into_config().expect("config");
    (ir, cfg)
}

const TEMPORAL: &str = "Inv == Typed
Spec == Init /\\ [][Next]_x /\\ WF_x(x' = Ring[x])
Live == <>(x = Start)
Loose == Init /\\ [][Next]_x
Typing == <>[](x \\in Node)";

#[test]
fn what_temporal_properties_reach_keeps_the_binders_evaluation() {
    let source = SOURCE.replace("Inv == Typed", TEMPORAL);
    let (ir, cfg) = inputs_with(
        &source,
        "CONSTANT Node = {a, b}\nSPECIFICATION Spec\nPROPERTY Live\nINVARIANT Inv\n",
    );
    let deferred =
        bind_deferring_constants(ir, &cfg, &BindOptions::dive()).expect("deferring binding");
    assert!(!deferred.implied_temporals.is_empty());
    // The reference evaluator checks the fairness, which reads `Ring`, and
    // `Live`, which reads `Start`: the binder evaluates both at start-up.
    assert_eq!(names(&deferred), BTreeSet::from(["Bound".to_owned()]));
    for name in ["Ring", "Start"] {
        let d = deferred.ir.root_def(name).expect("definition");
        assert!(deferred.evaluator.precomputed(d).is_some(), "{name}");
    }
}

#[test]
fn what_temporal_properties_do_not_reach_stays_the_cores() {
    let source = SOURCE.replace("Inv == Typed", TEMPORAL);
    let (ir, cfg) = inputs_with(
        &source,
        "CONSTANT Node = {a, b}\nSPECIFICATION Loose\nPROPERTY Typing\nINVARIANT Inv\n",
    );
    let deferred =
        bind_deferring_constants(ir, &cfg, &BindOptions::dive()).expect("deferring binding");
    assert!(!deferred.implied_temporals.is_empty());
    assert_eq!(
        names(&deferred),
        BTreeSet::from(["Bound".to_owned(), "Ring".to_owned(), "Start".to_owned()])
    );
}

#[test]
fn reachable_binding_skips_only_unused_pure_startup_values() {
    let source = SOURCE.replace(
        "Unused == {n \\in Node : n # Start}",
        "Unused == Permutations(Node)\nObservable == PrintT(\"observed\")",
    );
    assert!(source.contains("Observable"));
    let (ir, cfg) = inputs(&source);
    let opts = BindOptions::tlc();
    let plain = bind(ir.clone(), &cfg, &opts).expect("ordinary binding");
    let reachable = bind_reachable(ir.clone(), &cfg, &opts).expect("reachable binding");
    assert_eq!(reachable.deferred_assumptions, Vec::<dive_ir::DefId>::new());
    assert!(reachable.deferred_constants.is_empty());
    let unused = ir.root_def("Unused").expect("unused permutation");
    assert!(plain.evaluator.precomputed(unused).is_some());
    assert!(reachable.evaluator.precomputed(unused).is_none());
    for name in ["Bound", "Start", "Ring", "Viewed"] {
        let id = ir.root_def(name).expect("definition");
        assert!(plain.evaluator.precomputed(id).is_some());
        assert_eq!(
            reachable.evaluator.precomputed(id),
            plain.evaluator.precomputed(id),
            "{name}"
        );
    }
    assert_ne!(plain.output, Vec::<dive_model::Message>::new());
    assert_eq!(plain.output, reachable.output);
}

#[test]
fn a_constant_named_only_by_a_let_definition_is_a_role_use() {
    // `Guard` stands in an action position through `m`, so the binder
    // computes it, as it does for a direct use; `Limit` is a value, so the
    // core evaluates it (issue #2263).
    let source = r"---- MODULE Deferred ----
EXTENDS Naturals
VARIABLE x
Guard == TRUE \/ TRUE
Limit == 1 + 1
Init == x = 0
Next == /\ LET m == Guard IN m
        /\ x < LET n == Limit IN n
        /\ x' = x + 1
====
";
    let (ir, _) = inputs(source);
    let cfg = dive_config::parse("INIT Init\nNEXT Next\n")
        .into_config()
        .expect("config");
    let model = bind_deferring_constants(ir.clone(), &cfg, &BindOptions::dive())
        .expect("deferring binding");
    assert_eq!(names(&model), BTreeSet::from(["Limit".to_owned()]));
    let guard = ir.root_def("Guard").expect("Guard");
    assert!(model.evaluator.precomputed(guard).is_some());
}
