//! Temporal properties within the path bound of `symbolic-path` (#1973),
//! against the pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::{Path, PathBuf};
use std::time::Duration;

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Json, Outcome, PathReceipt, Row, Strategy,
};

const GOLDENS: &str = "conformance/golden/tlc-2026.10.06.014338";

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

/// `model/config` of `corpus`, checked to `bound`.
fn request(corpus: &str, model: &str, config: &str, bound: u32) -> CheckRequest {
    let directory = repository(&format!(
        "conformance/corpus/{corpus}/specifications/{model}"
    ));
    CheckRequest::new(
        directory.join(format!("{model}.tla")),
        directory.join(format!("{config}.cfg")),
        Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
    )
}

fn golden(corpus: &str, model: &str, config: &str) -> serde_json::Value {
    let path = repository(&format!(
        "{GOLDENS}/{corpus}/specifications/{model}/{config}.cfg.json"
    ));
    let mut golden: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    golden["result"].take()
}

/// The last row and the exit code of the command line.
fn check(request: &CheckRequest) -> (Row, u64) {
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
    (row, u64::from(exit.code(status, ExitConvention::Tlc)))
}

fn text<'a>(row: &'a Row, field: &str) -> &'a str {
    row.get(field).and_then(Json::as_str).unwrap_or_default()
}

/// Whether `row` says that no behavior within `bound` violates a property,
/// and nothing more.
fn bounded(row: &Row, bound: u32) -> bool {
    matches!(
        text(row, "verdict"),
        "bounded-safe" | "executions-too-short"
    ) && row.get("model_proved") == Some(&Json::from(false))
        && row.get("temporal_properties").is_none()
        && row
            .get("temporal_bound")
            .and_then(|claim| claim.get("path_bound"))
            == Some(&Json::from(u64::from(bound)))
        && row
            .get("temporal_bound")
            .and_then(|claim| claim.get("scope"))
            == Some(&Json::from("states-within-bound"))
}

/// Each form that holds has a twin that fails. Every state of these models is
/// within the bound, so the bounded answer is TLC's.
#[test]
fn each_form_agrees_with_tlc_once_the_bound_covers_the_model() {
    let mut cases: Vec<(&str, String, String)> = Vec::new();
    for model in [
        "Eventually",
        "LeadsTo",
        "Recurs",
        "Settles",
        "EachFair",
        "Enabled",
        "Limited",
        "Implies",
        "Refines",
        "Prefix",
    ] {
        for config in ["Holds", "Broken"] {
            cases.push(("symbolic-path-temporal", model.into(), config.into()));
        }
    }
    for config in ["Holds", "Broken", "Subscript"] {
        cases.push(("symbolic-path-temporal", "Ticks".into(), config.into()));
    }
    for config in ["StepHolds", "StepBroken"] {
        cases.push(("symbolic-path-temporal", "Limited".into(), config.into()));
    }
    for model in [
        "WeakGate",
        "StrongGate",
        "FairProcs",
        "UnfairProcs",
        "LassoPrefix",
        "ConstrainedLasso",
        "PartialAction",
        "PartialActionBad",
        "InferredBeyondStrong",
        "InferredBeyondWeak",
        "InferredBeyondRefinement",
    ] {
        cases.push(("symbolic-temporal", model.into(), model.into()));
    }
    for (corpus, model, config) in cases {
        let expected = golden(corpus, &model, &config);
        let (row, code) = check(&request(corpus, &model, &config, 8));
        assert_eq!(
            Some(code),
            expected["exit_code"].as_u64(),
            "{model}/{config}: {row:?}"
        );
        if code == 0 {
            assert!(bounded(&row, 8), "{model}/{config}: {row:?}");
            continue;
        }
        assert_eq!(text(&row, "verdict"), "liveness-violation", "{row:?}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::from(true)),
            "{model}/{config}: {row:?}"
        );
    }
}

/// An infinite model at a bound, against TLC on the states within it. The
/// first cycle needs three steps, and a behavior that must leave the bound to
/// stay fair is not one that stops there.
#[test]
fn a_bound_answers_what_tlc_answers_over_the_same_states() {
    for (config, limited, bound) in [
        ("Open", "Upto2", 2),
        ("Open", "Upto3", 3),
        ("Open", "Upto5", 5),
        ("LooseOpen", "LooseUpto2", 2),
    ] {
        let expected = golden("symbolic-path-temporal", "Within", limited);
        let (row, code) = check(&request("symbolic-path-temporal", "Within", config, bound));
        assert_eq!(
            Some(code),
            expected["exit_code"].as_u64(),
            "{config} {bound}: {row:?}"
        );
        assert_eq!(code == 0, bounded(&row, bound), "{config} {bound}: {row:?}");
    }
}

/// Fairness of steps at the bound and beyond it. An edge dropped there must
/// neither make a behavior fair that is not, nor hide one that is.
#[test]
fn fairness_at_and_beyond_the_bound_is_the_models() {
    for (config, bound, code) in [
        // Enabled only at depth 3, leaving the bound.
        ("JumpWeak", 3, 13),
        ("JumpStrong", 3, 0),
        // Enabled only beyond depth 3, then at depth 4.
        ("DropStrong", 3, 13),
        ("DropStrong", 4, 13),
        ("Both", 3, 0),
        ("Both", 4, 0),
        ("DropWeak", 3, 0),
        ("DropWeak", 4, 13),
        // Stuttering at depth 3, without and with a fair way out.
        ("Stop", 3, 13),
        ("Go", 3, 0),
    ] {
        let expected = golden(
            "symbolic-path-temporal",
            "Edge",
            &format!("{config}{bound}"),
        );
        assert_eq!(
            expected["exit_code"].as_u64(),
            Some(code),
            "{config}{bound}"
        );
        let (row, found) = check(&request("symbolic-path-temporal", "Edge", config, bound));
        assert_eq!(found, code, "{config} {bound}: {row:?}");
        assert_eq!(code == 0, bounded(&row, bound), "{config} {bound}: {row:?}");
    }
}

/// The exhaustive search reads a step in a property the same way.
#[test]
fn the_exhaustive_search_checks_steps_in_properties() {
    for config in ["Holds", "Broken", "Subscript"] {
        let expected = golden("symbolic-path-temporal", "Ticks", config);
        let mut request = request("symbolic-path-temporal", "Ticks", config, 0);
        request.strategy = Strategy::Symbolic;
        let (row, code) = check(&request);
        assert_eq!(
            Some(code),
            expected["exit_code"].as_u64(),
            "{config}: {row:?}"
        );
        assert_eq!(
            Some(text(&row, "verdict")),
            expected["verdict"].as_str(),
            "{config}: {row:?}"
        );
    }
}

/// A property undefined in a reached state is TLC's error and a refusal here,
/// never an answer or an internal error.
#[test]
fn a_property_undefined_in_a_reached_state_is_refused() {
    for (corpus, model, config) in [
        ("symbolic-path-temporal", "Undefined", "Fault"),
        ("symbolic-temporal", "PartialAtom", "PartialAtom"),
    ] {
        assert_ne!(golden(corpus, model, config)["exit_code"].as_u64(), Some(0));
        let (row, code) = check(&request(corpus, model, config, 4));
        assert_eq!(code, 3, "{row:?}");
        assert_eq!(text(&row, "verdict"), "unsupported", "{row:?}");
    }
}

/// k-induction proves the safety obligations. The temporal property was only
/// checked within the bound, so the model is not proved.
#[test]
fn induction_does_not_prove_a_temporal_property() {
    let mut request = request("symbolic-path-temporal", "Eventually", "Holds", 4);
    request.strategy = Strategy::symbolic_path(vec![4], Some(1), PathReceipt::default());
    let (row, code) = check(&request);
    assert_eq!(
        (code, text(&row, "verdict")),
        (0, "inductive-safety"),
        "{row:?}"
    );
    assert_eq!(row.get("model_proved"), Some(&Json::from(false)), "{row:?}");
    assert!(row.get("temporal_bound").is_some(), "{row:?}");
}

/// Sampled and enumerated paths are finite: neither answers a temporal
/// property, and neither may drop it.
#[test]
fn sampling_and_enumeration_refuse_temporal_properties() {
    let base = request("symbolic-path-temporal", "Eventually", "Broken", 4);
    let mut sampled = base.clone();
    sampled.simulation_seed = Some(1);
    let mut enumerated = base;
    enumerated.max_error = Some(2);
    for request in [sampled, enumerated] {
        let (row, code) = check(&request);
        assert_eq!(code, 3, "{row:?}");
        assert!(text(&row, "reason").contains("temporal"), "{row:?}");
    }
}

/// The receipt of a temporal answer rechecks, and one that claims another
/// answer does not.
#[test]
fn a_receipt_records_the_temporal_answer() {
    let directory = std::env::temp_dir().join(format!("dive-path-live-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let file = directory.join("receipt.json");
    let mut request = request("symbolic-path-temporal", "Eventually", "Holds", 4);
    let with =
        |write, verify| Strategy::symbolic_path(vec![4], None, PathReceipt::new(write, verify));
    request.strategy = with(Some(file.clone()), None);
    assert_eq!(check(&request).1, 0);
    request.strategy = with(None, Some(file.clone()));
    let (row, code) = check(&request);
    assert_eq!(code, 0, "{row:?}");
    assert_eq!(row.get("receipt_rechecked"), Some(&Json::from(true)));
    let written = std::fs::read_to_string(&file).unwrap();
    assert!(written.contains("temporal_bound"), "{written}");
    std::fs::write(&file, written.replace("\"Reaches\"", "\"Other\"")).unwrap();
    let (row, code) = check(&request);
    assert_eq!(code, 3, "{row:?}");
    std::fs::remove_dir_all(directory).unwrap();
}

/// A limit stops the check without an answer.
#[test]
fn a_time_limit_stops_the_temporal_search() {
    let mut request = request("symbolic-path-temporal", "Within", "Open", 4000);
    request.budget.time_limit = Some(Duration::from_millis(200));
    let (row, code) = check(&request);
    assert_eq!(code, 5, "{row:?}");
    assert!(row.get("temporal_bound").is_none(), "{row:?}");
}
