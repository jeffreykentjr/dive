//! TLC's finite-prefix temporal ending on Core (#1788) and the empty bounded
//! `\A` start-up tautology (#1789).
//!
//! A property whose violation normalizes to `TRUE`, such as the constant-FALSE
//! `\E i \in {} : []TRUE`, is violated by every behavior: TLC stops at its
//! first expanded state and prints 2116 with a finite trace, exit 12. Core
//! stops capture at the same point and returns a `bad-prefix` word that
//! dive-trace independently proves refutes every extension. Fair
//! specifications, other properties and several claims keep the ordinary path.
//! A safety-only property also stops at its shortest refuted prefix (D-055),
//! in both profiles, once the states at the prefix's depth are expanded.
#![allow(clippy::expect_used, clippy::panic, reason = "test setup")]

#[path = "support/core_final.rs"]
mod core_final;

use core_final::Files;
use dive_api::ExitConvention;
use dive_api::temporal::Outcome;
use dive_runtime::CheckOptions;
use serde_json::Value;

const CONST_FALSE: &str = "P == \\E i \\in {} : []TRUE";

fn source(init: &str, next: &str, spec: &str, properties: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == {init}\nNext == {next}\nSpec == {spec}\n{properties}\n====\n"
    )
}

fn options(tlc: bool, workers: usize) -> CheckOptions {
    let mut options = if tlc {
        CheckOptions::tlc(0, 0)
    } else {
        CheckOptions::dive(0)
    };
    options.workers = workers;
    options
}

fn check(files: &Files, tlc: bool, workers: usize) -> dive_api::CheckReport {
    dive_api::check_file(&files.request(&options(tlc, workers))).expect("Core")
}

fn counts(json: &Value) -> [u64; 4] {
    let s = &json["statistics"];
    ["distinct", "generated", "left_on_queue", "depth"].map(|key| {
        s[key]
            .as_u64()
            .unwrap_or_else(|| panic!("statistics.{key}: {json}"))
    })
}

/// The report's bad-prefix outcome, with its TLC exit, JSON shape and
/// validation checked.
fn bad_prefix(report: &dive_api::CheckReport) -> Value {
    let json = report.to_json_with_exit_convention(ExitConvention::Tlc);
    assert_eq!(json["verdict"], "liveness-violation", "{json}");
    assert_eq!(report.exit_code_for(ExitConvention::Tlc), 12, "{json}");
    assert_eq!(json["exit_code"], 12, "{json}");
    assert_eq!(json["tlc"]["code"], 2116, "{json}");
    assert_eq!(json["tlc"]["exit_status"], 12, "{json}");
    assert_eq!(json["execution"]["capture_completed"], false, "{json}");
    assert_eq!(json["execution"]["exhausted"], false, "{json}");
    assert_eq!(json["property"], "P", "{json}");
    let shown = &json["counterexample"];
    assert_eq!(shown["ending"], "bad-prefix", "{json}");
    assert!(shown["back_to"].is_null(), "{json}");
    assert_eq!(shown["trace"]["ending"]["kind"], "bad-prefix", "{json}");
    let temporal = report.temporal_result().expect("temporal result");
    let Outcome::NativeBadPrefix(prefix) = temporal.outcome() else {
        panic!("expected a bad prefix: {json}")
    };
    assert!(prefix.validation().validation.is_valid());
    assert_eq!(prefix.property(), "P");
    assert_eq!(
        json["counterexample"]["length"].as_u64(),
        u64::try_from(prefix.states().len()).ok()
    );
    json
}

#[test]
fn a_constant_false_property_stops_at_the_first_source_with_tlcs_counts() {
    // The goldens of `temporal-finite-prefix`, at one worker in either profile.
    for (init, next, expected) in [
        ("x = 0", "x' = (x + 1) % 3", [2, 2, 1, 2]),
        ("x \\in 0..2", "x' = (x + 1) % 4", [3, 4, 2, 1]),
        ("x = 0", "x' = x", [1, 2, 0, 1]),
    ] {
        let files = Files::new(
            &source(init, next, "Init /\\ [][Next]_x", CONST_FALSE),
            "SPECIFICATION Spec\nPROPERTY P\n",
        );
        for tlc in [true, false] {
            let json = bad_prefix(&check(&files, tlc, 1));
            assert_eq!(json["counterexample"]["length"], 1, "{json}");
            assert_eq!(counts(&json), expected, "{init} {next} tlc={tlc}: {json}");
            assert_eq!(
                json["counterexample"]["states"][0]["values"]["x"], 0,
                "{json}"
            );
        }
    }
}

#[test]
fn constant_temporal_forms_and_safety_only_claims_take_the_same_stop() {
    // `[]TRUE = <>TRUE = TRUE` and `[]FALSE = <>FALSE = FALSE` reduce each
    // violation to `TRUE`; TLC ends them at the first expanded state too.
    let next = "x' = (x + 1) % 3";
    let spec = "Init /\\ [][Next]_x";
    let mut cases: Vec<Files> = [
        "P == ~<>TRUE",
        "P == [](\\E i \\in {} : <>TRUE)",
        "P == [](\\E i \\in {} : []TRUE)",
    ]
    .into_iter()
    .map(|p| {
        Files::new(
            &source("x = 0", next, spec, p),
            "SPECIFICATION Spec\nPROPERTY P\n",
        )
    })
    .collect();
    // An action property and an invariant property have no temporal part.
    cases.push(Files::new(
        &source(
            "x = 0",
            next,
            spec,
            &format!("{CONST_FALSE}\nA == [][x' > x]_x"),
        ),
        "SPECIFICATION Spec\nPROPERTY A P\n",
    ));
    cases.push(Files::new(
        &source(
            "x = 0",
            next,
            spec,
            &format!("{CONST_FALSE}\nQ == [](x < 5)"),
        ),
        "SPECIFICATION Spec\nPROPERTY P Q\n",
    ));
    for files in &cases {
        for tlc in [true, false] {
            let json = bad_prefix(&check(files, tlc, 1));
            assert_eq!(json["counterexample"]["length"], 1, "{json}");
            assert_eq!(counts(&json), [2, 2, 1, 2], "tlc={tlc}: {json}");
        }
    }
}

#[test]
fn four_workers_give_a_deterministic_validated_bad_prefix() {
    let files = Files::new(
        &source(
            "x \\in 0..2",
            "x' = (x + 1) % 4",
            "Init /\\ [][Next]_x",
            CONST_FALSE,
        ),
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    for tlc in [true, false] {
        let first = bad_prefix(&check(&files, tlc, 4));
        for _ in 0..3 {
            let again = bad_prefix(&check(&files, tlc, 4));
            assert_eq!(counts(&again), counts(&first), "{again}");
            assert_eq!(again["counterexample"], first["counterexample"]);
        }
    }
}

/// The ordinary periodic word, exit 13.
fn ordinary(report: &dive_api::CheckReport) {
    let json = report.to_json_with_exit_convention(ExitConvention::Tlc);
    assert_eq!(json["verdict"], "liveness-violation", "{json}");
    assert_eq!(report.exit_code_for(ExitConvention::Tlc), 13, "{json}");
    assert_eq!(json["counterexample"]["ending"], "lasso", "{json}");
    let temporal = report.temporal_result().expect("temporal result");
    assert!(
        matches!(temporal.outcome(), Outcome::NativeViolation(_)),
        "{json}"
    );
}

#[test]
fn fair_specs_other_properties_and_several_claims_keep_the_ordinary_path() {
    let fair = Files::new(
        &source(
            "x = 0",
            "x' = (x + 1) % 3",
            "Init /\\ [][Next]_x /\\ WF_x(Next)",
            CONST_FALSE,
        ),
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    // A safety-only property under fairness (D-055 needs none).
    let fair_safety = Files::new(
        &source(
            "x = 0",
            "x' = (x + 1) % 3",
            "Init /\\ [][Next]_x /\\ WF_x(Next)",
            SAFETY,
        ),
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    // A liveness property has no finite bad prefix.
    let live = Files::new(
        &source(
            "x = 0",
            "x' = (x + 1) % 3",
            "Init /\\ [][Next]_x",
            "P == []<>(x = 3)",
        ),
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    let several_safety = Files::new(
        &source(
            "x = 0",
            "x' = (x + 1) % 3",
            "Init /\\ [][Next]_x",
            &format!("{SAFETY}\nQ == []<>(x = 1)"),
        ),
        "SPECIFICATION Spec\nPROPERTY P\nPROPERTY Q\n",
    );
    let several = Files::new(
        &source(
            "x = 0",
            "x' = (x + 1) % 3",
            "Init /\\ [][Next]_x",
            &format!("{CONST_FALSE}\nQ == []<>(x = 1)"),
        ),
        "SPECIFICATION Spec\nPROPERTY P\nPROPERTY Q\n",
    );
    for files in [&fair, &fair_safety, &live, &several_safety, &several] {
        for tlc in [true, false] {
            ordinary(&check(files, tlc, 1));
        }
    }
}

const SAFETY: &str = "P == [](x = 1 => [](x = 1))";

/// The #1795 spec, and its bounded variant.
fn safety_specs() -> [(Files, [u64; 4]); 2] {
    [
        // The search ends before a deeper level exists: the final counts.
        ("x' = (x + 1) % 3", [3, 4, 0, 3]),
        // The stop comes once x = 2 is expanded, as in TLC.
        ("x' = IF x < 3 THEN x + 1 ELSE x", [4, 4, 1, 4]),
    ]
    .map(|(next, counts)| {
        (
            Files::new(
                &source("x = 0", next, "Init /\\ [][Next]_x", SAFETY),
                "SPECIFICATION Spec\nPROPERTY P\n",
            ),
            counts,
        )
    })
}

#[test]
fn both_profiles_stop_a_safety_only_property_at_its_shortest_bad_prefix() {
    // D-055: once a refuted prefix is found and its depth is expanded.
    for (files, expected) in safety_specs() {
        for tlc in [false, true] {
            let json = bad_prefix(&check(&files, tlc, 1));
            assert_eq!(counts(&json), expected, "tlc={tlc}: {json}");
            let shown: Vec<_> = json["counterexample"]["states"]
                .as_array()
                .expect("states")
                .iter()
                .map(|state| state["values"]["x"].clone())
                .collect();
            assert_eq!(shown, [0, 1, 2], "{json}");
            let first = bad_prefix(&check(&files, tlc, 4));
            for _ in 0..3 {
                let again = bad_prefix(&check(&files, tlc, 4));
                assert_eq!(counts(&again), counts(&first), "{again}");
                assert_eq!(again["counterexample"], first["counterexample"]);
            }
        }
    }
}

#[test]
fn another_invariant_or_action_property_keeps_the_lasso() {
    // Each configured property is planned for the temporal check, so with a
    // second one the stop does not apply and the run keeps its lasso.
    let with = |extra: &str, names: &str| {
        Files::new(
            &source(
                "x = 0",
                "x' = (x + 1) % 3",
                "Init /\\ [][Next]_x",
                &format!("{SAFETY}\n{extra}"),
            ),
            &format!("SPECIFICATION Spec\nPROPERTY {names}\n"),
        )
    };
    let invariant = with("Q == [](x < 5)", "Q P");
    let action = with("A == [][x' # x]_x", "A P");
    for tlc in [false, true] {
        ordinary(&check(&invariant, tlc, 1));
        ordinary(&check(&action, tlc, 1));
    }
}

#[test]
fn a_safety_error_on_the_prefix_level_comes_before_the_stop() {
    // The stop waits until the states at the prefix's depth are expanded, so
    // a deadlock or invariant violation found there is reported as usual.
    let deadlock = Files::new(
        &source(
            "x = 0",
            "x < 2 /\\ x' = x + 1",
            "Init /\\ [][Next]_x",
            SAFETY,
        ),
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    let invariant = Files::new(
        &source(
            "x = 0",
            "x' = (x + 1) % 30",
            "Init /\\ [][Next]_x",
            &format!("{SAFETY}\nInv == x < 3"),
        ),
        "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY P\n",
    );
    for tlc in [false, true] {
        for workers in [1, 4] {
            let report = check(&deadlock, tlc, workers);
            let json = report.to_json_with_exit_convention(ExitConvention::Tlc);
            assert_eq!(json["verdict"], "deadlock", "tlc={tlc}: {json}");
            assert_eq!(report.exit_code_for(ExitConvention::Tlc), 11, "{json}");
            let report = check(&invariant, tlc, workers);
            let json = report.to_json_with_exit_convention(ExitConvention::Tlc);
            assert_eq!(json["verdict"], "invariant-violation", "tlc={tlc}: {json}");
            assert_eq!(json["property"], "Inv", "{json}");
        }
    }
}

#[test]
fn the_validator_rejects_a_forged_safety_bad_prefix() {
    let [(files, _), _] = safety_specs();
    let json = bad_prefix(&check(&files, false, 1));
    let mut document =
        dive_api::trace::TraceDoc::from_json(&json["counterexample"]["trace"]).expect("document");
    let model = dive_api::trace::SpecModel::load(
        &files.file,
        &files.file.with_extension("cfg"),
        &dive_api::trace::TraceOptions::default(),
    )
    .expect("model");
    assert!(model.validate(&document).validation.is_valid());
    // The prefix 0, 1 alone does not refute P.
    document.states.truncate(2);
    document.labels.truncate(2);
    document.length = Some(2);
    let report = model.validate(&document);
    assert!(
        matches!(report.validation, dive_trace::Validation::Invalid(_)),
        "{:?}",
        report.validation
    );
}

#[test]
fn the_validator_refuses_a_bad_prefix_of_a_property_some_extension_satisfies() {
    let constant = Files::new(
        &source(
            "x = 0",
            "x' = (x + 1) % 3",
            "Init /\\ [][Next]_x",
            CONST_FALSE,
        ),
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    let json = bad_prefix(&check(&constant, true, 1));
    let document =
        dive_api::trace::TraceDoc::from_json(&json["counterexample"]["trace"]).expect("document");
    let load = |files: &Files| {
        dive_api::trace::SpecModel::load(
            &files.file,
            &files.file.with_extension("cfg"),
            &dive_api::trace::TraceOptions {
                compat_tlc: true,
                ..dive_api::trace::TraceOptions::default()
            },
        )
        .expect("model")
    };
    assert!(load(&constant).validate(&document).validation.is_valid());
    // The same prefix and name for a property that the behavior reaching
    // `x = 1` infinitely often satisfies is not a bad prefix.
    let live = Files::new(
        &source(
            "x = 0",
            "x' = (x + 1) % 3",
            "Init /\\ [][Next]_x",
            "P == []<>(x = 1)",
        ),
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    let report = load(&live).validate(&document);
    assert!(
        matches!(report.validation, dive_trace::Validation::Invalid(_)),
        "{:?}",
        report.validation
    );
}

#[test]
fn an_empty_bounded_forall_property_is_tlcs_start_up_tautology() {
    let files = Files::new(
        &source(
            "x = 0",
            "x' = (x + 1) % 3",
            "Init /\\ [][Next]_x",
            "P == \\A i \\in 1..0 : []<>(x = i)",
        ),
        "SPECIFICATION Spec\nPROPERTY P\n",
    );
    for tlc in [true, false] {
        let report = check(&files, tlc, 1);
        let json = report.to_json_with_exit_convention(ExitConvention::Tlc);
        assert_eq!(json["verdict"], "evaluation-error", "{json}");
        assert_eq!(report.exit_code_for(ExitConvention::Tlc), 77, "{json}");
        assert_eq!(json["tlc"]["code"], 2253, "{json}");
        assert_eq!(json["tlc"]["exit_status"], 77, "{json}");
        assert!(
            json["message"]
                .as_str()
                .is_some_and(|m| m.starts_with("TLC_LIVE_FORMULA_TAUTOLOGY (2253):")),
            "{json}"
        );
    }
}
