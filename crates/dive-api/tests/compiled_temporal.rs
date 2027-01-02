//! Temporal properties in the `compiled` strategy, against the pinned TLC's
//! goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::Duration;

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Json, Outcome, PathReceipt, Row, Status, Strategy,
};
use serde_json::Value;

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

/// Every golden of `corpus`: its model, as `Folder/Config`, and its result.
fn goldens(corpus: &str) -> Vec<(String, Value)> {
    let root = repository(&format!(
        "conformance/golden/tlc-2026.10.06.014338/{corpus}/specifications"
    ));
    let mut found = Vec::new();
    for folder in std::fs::read_dir(root).unwrap() {
        let folder = folder.unwrap();
        for file in std::fs::read_dir(folder.path()).unwrap() {
            let file = file.unwrap();
            let name = file.file_name().into_string().unwrap();
            if let Some(config) = name.strip_suffix(".cfg.json") {
                let golden = std::fs::read_to_string(file.path()).unwrap();
                let golden: Value = serde_json::from_str(&golden).unwrap();
                let folder = folder.file_name().into_string().unwrap();
                found.push((format!("{folder}/{config}"), golden["result"].clone()));
            }
        }
    }
    found.sort_by(|left, right| left.0.cmp(&right.0));
    assert!(!found.is_empty(), "{corpus}");
    found
}

fn request(corpus: &str, model: &str, workers: u8) -> CheckRequest {
    request_with(corpus, model, Strategy::compiled(workers))
}

fn request_with(corpus: &str, model: &str, strategy: Strategy) -> CheckRequest {
    let (folder, config) = model.split_once('/').unwrap();
    let directory = repository(&format!(
        "conformance/corpus/{corpus}/specifications/{folder}"
    ));
    CheckRequest::new(
        directory.join(format!("{folder}.tla")),
        directory.join(format!("{config}.cfg")),
        strategy,
    )
}

/// The one row of `request`, its status and its exit code under TLC's
/// convention.
fn run(request: &CheckRequest) -> (Row, Status, u64) {
    let mut rows: Vec<Row> = Vec::new();
    let mut exit = ExitStatus::default();
    let outcome = symbolic::check(request, &mut |row| {
        exit.observe(row);
        rows.push(row.clone());
    })
    .unwrap();
    let row = rows.pop().expect("a row");
    let Outcome::Done(status) = outcome else {
        panic!("{outcome:?} {row:?}");
    };
    let code = u64::from(exit.code(status, ExitConvention::Tlc));
    (row, status, code)
}

fn text<'a>(row: &'a Row, key: &str) -> Option<&'a str> {
    row.get(key).and_then(Json::as_str)
}

fn number(row: &Row, key: &str) -> Option<u64> {
    u64::try_from(row.get(key)?.as_int()?).ok()
}

/// The properties the row's trace names.
fn named(row: &Row) -> BTreeSet<String> {
    let trace = row.get("trace");
    match trace.and_then(|trace| trace.get("properties")) {
        Some(Json::Array(names)) => names
            .iter()
            .filter_map(Json::as_str)
            .map(str::to_owned)
            .collect(),
        _ => BTreeSet::new(),
    }
}

/// Compares every model of `corpus` with its golden, except those `refused`,
/// which must be refused with the given words.
fn agrees(corpus: &str, refused: &[(&str, &str)]) {
    agrees_with(&Strategy::compiled(1), corpus, refused);
}

fn agrees_with(strategy: &Strategy, corpus: &str, refused: &[(&str, &str)]) {
    let mut seen = 0;
    for (model, expected) in goldens(corpus) {
        let (row, status, code) = run(&request_with(corpus, &model, strategy.clone()));
        if let Some((_, words)) = refused.iter().find(|(name, _)| *name == model) {
            seen += 1;
            assert_eq!(status, Status::Unsupported, "{model}: {row:?}");
            let reason = text(&row, "reason").unwrap_or_default();
            assert!(reason.contains(words), "{model}: {reason}");
            continue;
        }
        assert_eq!(
            Some(code),
            expected["exit_code"].as_u64(),
            "{model}: {row:?}"
        );
        // The golden's word for a violated invariant or initial predicate.
        let verdict = match text(&row, "verdict") {
            Some("invariant-violation" | "property-violation") => Some("safety-violation"),
            verdict => verdict,
        };
        assert_eq!(verdict, expected["verdict"].as_str(), "{model}: {row:?}");
        // Without `SYMMETRY` the counts are those of the twin configuration.
        let unreduced = row.get("not_applied").is_some();
        assert_eq!(unreduced, model == "Refused/RefusedSymmetry", "{model}");
        if !unreduced
            && matches!(
                text(&row, "verdict"),
                Some("success" | "liveness-violation")
            )
        {
            for (field, name) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                assert_eq!(
                    number(&row, field),
                    expected["counts"][name].as_u64(),
                    "{model} {field}: {row:?}"
                );
            }
        }
        if status == Status::Violation {
            assert_eq!(
                row.get("trace_validated"),
                Some(&Json::from(true)),
                "{model}: {row:?}"
            );
        }
    }
    assert_eq!(seen, refused.len(), "every refused model is in {corpus}");
}

/// A fairness condition compares a variable that holds a model value with one
/// that holds a set.
#[test]
fn a_placeholder_before_a_set_agrees_with_tlc() {
    agrees("symbolic-placeholder-set", &[]);
    agrees_with(&Strategy::Symbolic, "symbolic-placeholder-set", &[]);
}

/// D-087: TLC reports the temporal property, which the step from 1 to 2
/// refutes, and stops before it looks for the successors of the last state.
#[test]
fn a_deadlock_comes_before_a_temporal_property() {
    let corpus = "temporal-after-search";
    let expected: Vec<_> = goldens(corpus);
    assert_eq!(expected.len(), 2);
    for (model, golden) in expected {
        assert_eq!(golden["exit_code"], 12, "{model}");
        for (strategy, compat) in [
            (Strategy::compiled(1), false),
            (Strategy::compiled(1), true),
            (Strategy::Symbolic, false),
            (Strategy::Symbolic, true),
        ] {
            let mut request = request_with(corpus, &model, strategy);
            request.compat_tlc = compat;
            let (row, _, code) = run(&request);
            let (verdict, exit, depth) = if model.contains("Deadlock") {
                ("deadlock", 11, 4)
            } else {
                ("liveness-violation", 12, 4)
            };
            assert_eq!(text(&row, "verdict"), Some(verdict), "{model}: {row:?}");
            assert_eq!(code, exit, "{model}: {row:?}");
            assert_eq!(number(&row, "depth"), Some(depth), "{model}: {row:?}");
            assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
        }
    }
}

#[test]
fn each_form_holds_and_fails_as_in_tlc() {
    agrees(
        "compiled-temporal",
        &[("Refused/RefusedView", "temporal or implied obligations")],
    );
}

#[test]
fn the_symbolic_searchs_models_agree_with_tlc() {
    agrees("symbolic-temporal", &[("PartialAtom/PartialAtom", "")]);
    agrees("symbolic-refinement", &[]);
}

/// D-005: a temporal property is checked on the states without `SYMMETRY`,
/// with the verdict and counts TLC gives without it. TLC's reduced run
/// misses one violation and invents another.
#[test]
fn a_temporal_property_is_checked_without_symmetry() {
    let named = Json::Array(vec![Json::from("SYMMETRY")]);
    for (corpus, reduced, plain) in [
        (
            "symbolic-path-symmetry",
            "Token/MissedReduced",
            "Token/Missed",
        ),
        ("symbolic-path-symmetry", "Token/FairReduced", "Token/Fair"),
        (
            "compiled-temporal",
            "Refused/RefusedSymmetry",
            "Refused/WithoutSymmetry",
        ),
    ] {
        let expected = goldens(corpus)
            .into_iter()
            .find_map(|(model, golden)| (model == plain).then_some(golden))
            .unwrap();
        for strategy in [Strategy::compiled(1), Strategy::Symbolic] {
            for compat_tlc in [false, true] {
                let mut request = request_with(corpus, reduced, strategy.clone());
                request.compat_tlc = compat_tlc;
                let (row, _, code) = run(&request);
                assert_eq!(Some(code), expected["exit_code"].as_u64(), "{row:?}");
                assert_eq!(row.get("not_applied"), Some(&named), "{reduced}: {row:?}");
                for (field, name) in [
                    ("distinct", "distinct_states"),
                    ("generated", "states_generated"),
                    ("depth", "depth"),
                ] {
                    assert_eq!(
                        number(&row, field),
                        expected["counts"][name].as_u64(),
                        "{reduced} {field}: {row:?}"
                    );
                }
            }
        }
    }
}

/// Under `SYMMETRY` a property that a permutation does not preserve is
/// refused: TLC misses the violations that the reduction hides.
#[test]
fn step_and_initial_properties_under_symmetry_agree_with_tlc() {
    let refused = [
        ("Slots/SlotsAsymmetric", "asymmetric property"),
        ("Token/TokenAsymmetric", "asymmetric property"),
    ];
    for strategy in [Strategy::compiled(1), Strategy::Symbolic] {
        agrees_with(&strategy, "symbolic-symmetric-properties", &refused);
    }
}

#[test]
fn a_symmetry_set_that_is_too_small_is_a_warning() {
    let corpus = "symbolic-symmetric-properties";
    for (model, sets) in [
        ("Votes/Votes", 0),
        ("Votes/VotesOneValue", 1),
        ("Votes/VotesTooSmall", 1),
    ] {
        let request = request(corpus, model, 1);
        let symbolic::Startup::Warnings(warnings) = request.startup(&request.revisions[0]) else {
            panic!("{model}: no warnings");
        };
        assert_eq!(warnings.len(), sets, "{model}: {warnings:?}");
        assert!(
            warnings.iter().all(|text| text.contains("symmetry set")),
            "{model}: {warnings:?}"
        );
    }
}

#[test]
fn an_instance_that_binds_a_function_of_a_bound_name_agrees_with_tlc() {
    agrees("symbolic-instance-binding", &[]);
    agrees_with(&Strategy::Symbolic, "symbolic-instance-binding", &[]);
}

#[test]
fn a_step_of_a_mapping_agrees_with_tlc() {
    // TLC stops with an error there: a subscript is read on every step.
    let refused = [("Mapped/MappedFails", "Head of the empty sequence")];
    agrees("symbolic-mapped-step", &refused);
    agrees_with(&Strategy::Symbolic, "symbolic-mapped-step", &refused);
}

#[test]
fn fairness_on_an_action_that_leaves_a_variable_unassigned_agrees_with_tlc() {
    agrees("symbolic-partial-fairness", &[]);
    agrees_with(&Strategy::Symbolic, "symbolic-partial-fairness", &[]);
}

/// The search is the same over each word that holds a row.
#[test]
fn a_layout_wider_than_a_word_agrees_with_tlc() {
    agrees("symbolic-wide-layout", &[]);
}

/// A rejected step has a successor whose invariants count, and is no step of
/// a behavior.
#[test]
fn an_action_constraint_with_properties_agrees_with_tlc() {
    for strategy in [Strategy::compiled(1), Strategy::Symbolic] {
        agrees_with(&strategy, "symbolic-action-constraint", &[]);
    }
}

/// `ENABLED` of the instance's action is asked of the instance's own state.
#[test]
fn fairness_of_an_instance_bound_to_expressions_agrees_with_tlc() {
    for strategy in [Strategy::compiled(1), Strategy::Symbolic] {
        agrees_with(&strategy, "symbolic-mapped-fairness", &[]);
        agrees_with(&strategy, "symbolic-instance-locals", &[]);
    }
}

/// An instance binds two variables to one, or one to an expression, so `v'`
/// and `w'` are separate unknowns: the action is enabled in every state, and
/// no step takes it. The answers are TLC's.
#[test]
fn two_unknowns_of_an_instance_stay_apart_beside_an_initial_conjunct() {
    let folder = std::env::temp_dir().join(format!("dive-two-unknowns-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let (module, config) = (folder.join("Model.tla"), folder.join("Model.cfg"));
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Prop\n",
    )
    .unwrap();
    let path = Strategy::symbolic_path(vec![4], None, PathReceipt::default());
    for (bound, relation) in [("x", "#"), ("(x + 1) % 2", "=")] {
        for (initial, property, holds) in [
            ("v < 9", "WF_v(A)", false),
            ("v < 9", "SF_<<v, w>>(A)", false),
            ("v < 9", "[]<>(ENABLED A)", true),
            ("TRUE", "WF_v(A)", false),
            ("TRUE", "[]<>(ENABLED A)", true),
        ] {
            std::fs::write(
                folder.join("Inner.tla"),
                format!(
                    "---- MODULE Inner ----\nEXTENDS Integers\nVARIABLES v, w\n\
                     A == v' \\in 0..2 /\\ w' \\in 0..2 /\\ v' {relation} w'\n\
                     P == {initial} /\\ {property}\n====\n"
                ),
            )
            .unwrap();
            std::fs::write(
                &module,
                format!(
                    "---- MODULE Model ----\nEXTENDS Integers\nVARIABLE x\n\
                     J == INSTANCE Inner WITH v <- x, w <- {bound}\nTypeOK == x \\in 0..1\n\
                     Init == x = 0\nNext == x' = 1 - x\n\
                     Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nProp == J!P\n====\n"
                ),
            )
            .unwrap();
            for strategy in [Strategy::compiled(1), Strategy::Symbolic, path.clone()] {
                if holds && matches!(strategy, Strategy::SymbolicPath { .. }) {
                    continue;
                }
                let what = format!("{bound} {initial} {property} {strategy:?}");
                let request = CheckRequest::new(module.clone(), config.clone(), strategy);
                let (row, _, code) = run(&request);
                assert_eq!(code, if holds { 0 } else { 13 }, "{what}: {row:?}");
                if !holds {
                    assert_eq!(
                        row.get("trace_validated"),
                        Some(&Json::from(true)),
                        "{what}"
                    );
                }
            }
        }
    }
    std::fs::remove_dir_all(folder).unwrap();
}

/// The word of a finite refutation ends the check with exit 12, and its
/// counts are those of the layers TLC has searched.
#[test]
fn a_finite_refutation_ends_the_check_as_in_tlc() {
    for (model, expected) in goldens("temporal-finite-prefix") {
        if expected["verdict"] != "liveness-violation" {
            continue;
        }
        let (row, _, code) = run(&request("temporal-finite-prefix", &model, 1));
        assert_eq!(
            Some(code),
            expected["exit_code"].as_u64(),
            "{model}: {row:?}"
        );
        for (field, name) in [
            ("distinct", "distinct_states"),
            ("generated", "states_generated"),
            ("depth", "depth"),
        ] {
            let mut count = expected["counts"][name].as_u64();
            if model.ends_with("TfpSecondLevel") && field == "generated" {
                // TLC stops inside the last level, which dive finishes (D-055).
                assert_eq!(count, Some(7));
                count = Some(10);
            }
            assert_eq!(number(&row, field), count, "{model} {field}: {row:?}");
        }
        let kind = row.get("ending").and_then(|ending| ending.get("kind"));
        assert_eq!(
            kind.and_then(Json::as_str) == Some("bad-prefix"),
            code == 12,
            "{model}: {row:?}"
        );
    }
}

/// The word stutters in the initial state and violates two of the four
/// properties. TLC's stutters one step later and violates two others.
#[test]
fn a_word_names_every_property_it_violates() {
    let (row, _, _) = run(&request("compiled-temporal", "Names/NamesFails", 1));
    let names: Vec<String> = named(&row).into_iter().collect();
    let kind = row.get("ending").and_then(|ending| ending.get("kind"));
    assert_eq!(kind.and_then(Json::as_str), Some("stuttering"), "{row:?}");
    assert_eq!(names, ["One", "Two"], "{row:?}");
}

/// One step breaks two action properties. The first configured one names the
/// violation, as in TLC.
#[test]
fn a_step_that_breaks_two_properties_is_named_by_the_first() {
    let directory = std::env::temp_dir().join(format!("dive-compiled-two-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let module = |name: &str, next: &str, rest: &str| {
        let text = format!(
            r"---- MODULE {name} ----
EXTENDS Integers
VARIABLES x, f
vars == <<x, f>>
Keys == 1..1
TypeInvariant == x \in 0..1 /\ f \in [Keys -> 0..1]
Init == x = 0 /\ f = [k \in Keys |-> 0]
Set(i) == (x = 1 \/ \E k \in Keys : f[k] = 1) /\ x' = x /\ f' = [f EXCEPT ![i] = 1]
First(i) == x < 1 /\ x' = x /\ f' = [f EXCEPT ![i] = 1]
Rest == ((\A k \in Keys : f[k] = 1) \/ x = 1) /\ x' = x /\ f' = f
Next == {next}
Spec == Init /\ [][Next]_vars
{rest}
====
"
        );
        let path = directory.join(format!("{name}.tla"));
        std::fs::write(&path, text).unwrap();
        path
    };
    module("High", r"(\E i \in Keys : Set(i)) \/ Rest", "");
    let main = module(
        "Main",
        r"(\E i \in Keys : Set(i)) \/ (\E i \in Keys : First(i)) \/ Rest",
        "High == INSTANCE High\nAbove == High!Spec\nQuiet == [][Rest]_vars",
    );
    let config = directory.join("Main.cfg");
    for (order, name) in [
        (
            "Above Quiet",
            "line 12, col 17 to line 12, col 29 of module High",
        ),
        ("Quiet Above", "Quiet"),
    ] {
        std::fs::write(
            &config,
            format!(
                "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTIES {order}\nCHECK_DEADLOCK FALSE\n"
            ),
        )
        .unwrap();
        let (row, _, code) = run(&CheckRequest::new(
            main.clone(),
            config.clone(),
            Strategy::compiled(1),
        ));
        assert_eq!(code, 13, "{row:?}");
        let named = row.get("ending").and_then(|ending| ending.get("name"));
        assert_eq!(named.and_then(Json::as_str), Some(name), "{row:?}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::from(true)),
            "{row:?}"
        );
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// The first cycle the search closes is the deepest state of a long chain.
/// The reported word stutters in the initial state instead.
#[test]
fn a_deep_graph_has_a_short_counterexample() {
    let directory = std::env::temp_dir().join(format!("dive-compiled-deep-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, config) = (directory.join("Deep.tla"), directory.join("Deep.cfg"));
    std::fs::write(
        &module,
        r"---- MODULE Deep ----
EXTENDS Integers
VARIABLES x, y
TypeInvariant == x \in 0..255 /\ y \in 0..255
Init == x = 0 /\ y = 0
Next == \/ x < 255 /\ x' = x + 1 /\ y' = y
        \/ x = 255 /\ y < 255 /\ x' = 0 /\ y' = y + 1
Spec == Init /\ [][Next]_<<x, y>>
Arrives == <>(x = 255 /\ y = 255)
====
",
    )
    .unwrap();
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Arrives\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let (row, _, code) = run(&CheckRequest::new(module, config, Strategy::compiled(1)));
    assert_eq!(code, 13, "{row:?}");
    assert_eq!(number(&row, "distinct"), Some(65_536));
    let states = row.get("trace").and_then(|trace| trace.get("states"));
    assert!(
        matches!(states, Some(Json::Array(states)) if states.len() == 1),
        "{:?}",
        row.get("ending")
    );
    std::fs::remove_dir_all(directory).unwrap();
}

/// `10 \div y` has no value in states of the declared layout that no behavior
/// reaches. The property is read over the reached states alone after a refusal.
#[test]
fn an_error_in_unreached_states_does_not_refuse_a_property() {
    let directory =
        std::env::temp_dir().join(format!("dive-compiled-unreached-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, config) = (
        directory.join("Unreached.tla"),
        directory.join("Unreached.cfg"),
    );
    std::fs::write(
        &module,
        r"---- MODULE Unreached ----
EXTENDS Integers
VARIABLES x, z, y
Top == 100
TypeInvariant == x \in 0..Top /\ z \in 0..Top /\ y \in 0..1
Init == x = 0 /\ z = 0 /\ y = 1
Next == \/ x < Top /\ x' = x + 1 /\ UNCHANGED <<z, y>>
        \/ z < Top /\ z' = z + 1 /\ UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, z, y>>
Divides == <>[](10 \div y = 10)
Fails == <>[](10 \div y = 9)
====
",
    )
    .unwrap();
    for (property, exit) in [("Divides", 0), ("Fails", 13)] {
        std::fs::write(
            &config,
            format!(
                "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY {property}\n\
                 CHECK_DEADLOCK FALSE\n"
            ),
        )
        .unwrap();
        let request = CheckRequest::new(module.clone(), config.clone(), Strategy::compiled(1));
        let (row, _, code) = run(&request);
        assert_eq!(code, exit, "{property} {row:?}");
        assert_eq!(number(&row, "distinct"), Some(101 * 101), "{property}");
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// The limit leaves room for fewer than a million decision nodes. The steps
/// of `Same` need a few hundred over the 12 reached states, and more than 3
/// million over every state with `a = b`, which are not built.
#[test]
fn a_property_is_read_over_the_states_with_smaller_steps() {
    for (model, exit) in [("Same/SameHolds", 0), ("Same/SameFails", 13)] {
        let mut limited = request("compiled-temporal", model, 1);
        limited.budget.max_memory = Some(40 << 20);
        // Only the nodes count, and not the size of the process.
        limited.budget.memory_base = Some(u64::MAX);
        let (row, _, code) = run(&limited);
        assert_eq!(code, exit, "{model} {row:?}");
    }
}

/// A long behavior that ends in a cycle is reported when it fits the memory
/// limit. Otherwise the check stops and names the limit.
#[test]
fn a_long_counterexample_is_reported_or_stops_by_name() {
    let directory = std::env::temp_dir().join(format!("dive-compiled-long-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (module, config) = (directory.join("Long.tla"), directory.join("Long.cfg"));
    std::fs::write(
        &module,
        r"---- MODULE Long ----
EXTENDS Integers
VARIABLES x, on
TypeInvariant == x \in 0..4095 /\ on \in BOOLEAN
Init == x = 0 /\ on = FALSE
Next == \/ x < 4095 /\ x' = x + 1 /\ on' = on
        \/ x = 4095 /\ on' = ~on /\ x' = x
Spec == Init /\ [][Next]_<<x, on>> /\ WF_<<x, on>>(Next)
Settles == <>[](~on)
Off == ~on
====
",
    )
    .unwrap();
    for (check, named, exit) in [
        ("PROPERTY Settles", "property Settles", 13),
        ("INVARIANT Off", "invariant Off", 12),
    ] {
        std::fs::write(
            &config,
            format!("SPECIFICATION Spec\nINVARIANT TypeInvariant\n{check}\nCHECK_DEADLOCK FALSE\n"),
        )
        .unwrap();
        let mut request = CheckRequest::new(module.clone(), config.clone(), Strategy::compiled(1));
        let (row, _, code) = run(&request);
        assert_eq!(code, exit, "{row:?}");
        let states = row.get("trace").and_then(|trace| trace.get("states"));
        assert!(
            matches!(states, Some(Json::Array(states)) if states.len() == 4097),
            "{check}"
        );
        // Half of this holds fewer states than the behavior has.
        request.budget.max_memory = Some(32 << 20);
        let (row, outcome, _) = run(&request);
        assert_eq!(outcome, Status::Stopped, "{row:?}");
        let reason = row.get("reason").and_then(Json::as_str).unwrap_or_default();
        assert!(
            reason.starts_with(&format!(
                "found a violation of {named} with a counterexample of at least 40"
            )) && reason.ends_with(
                " states; no trace is shown and the violation is not confirmed by a replay"
            ),
            "{check}: {reason}"
        );
        assert_eq!(
            row.get("unconfirmed_violation").and_then(Json::as_str),
            Some(named)
        );
        assert!(number(&row, "depth") >= Some(4096), "{row:?}");
        assert!(row.get("trace").is_none() && row.get("trace_validated").is_none());
    }
    std::fs::remove_dir_all(directory).unwrap();
}

/// The graph is the same at every worker count, and so is the word.
#[test]
fn eight_workers_give_the_same_answer() {
    for model in [
        "Wide/WideFails",
        "Wide/WideHolds",
        "TwoStrong/TwoStrongFails",
    ] {
        let (one, _, code) = run(&request("compiled-temporal", model, 1));
        let (eight, _, again) = run(&request("compiled-temporal", model, 8));
        assert_eq!(code, again, "{model}");
        for key in ["verdict", "distinct", "generated", "ending", "trace"] {
            assert_eq!(one.get(key), eight.get(key), "{model} {key}");
        }
    }
}

/// A search or a temporal pass that is stopped never says that a property
/// holds.
#[test]
fn a_stopped_check_does_not_hold() {
    let mut limited = request("compiled-temporal", "Wide/WideHolds", 1);
    limited.budget.time_limit = Some(Duration::ZERO);
    assert_eq!(run(&limited).1, Status::Stopped);

    // Room for the search's 73 rows of 32 bytes in half the budget, and none
    // for the product.
    let directory = std::env::temp_dir().join(format!("dive-compiled-stop-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let module = directory.join("Large.tla");
    let config = directory.join("Large.cfg");
    std::fs::write(
        &module,
        r"---- MODULE Large ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
TypeInvariant == x \in 0..4095 /\ y \in 0..1023
Init == x \in 0..4095 /\ y = 0
Next == y' = (y + 1) % 1024 /\ x' = x
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Often == \A k \in 1..6 : []<>(y = k) \/ <>[](x = k)
====
",
    )
    .unwrap();
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nINVARIANT TypeInvariant\nPROPERTY Often\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let mut small = CheckRequest::new(module, config, Strategy::compiled(1));
    // The bitset takes 512 KiB; the product of 2^22 states needs 16 MiB.
    small.budget.max_memory = Some(16 << 20);
    let (row, status, _) = run(&small);
    assert_eq!(status, Status::Stopped, "{row:?}");
    std::fs::remove_dir_all(directory).unwrap();
}
