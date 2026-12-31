//! An error of a constraint, an action constraint, a property's action or a
//! `VIEW` is reported with a trace that validates, for every kind of state
//! value and beside every other setting: the trace's steps are valid and the
//! named check raises the error in the last state (#2940).
//!
//! Every exit code was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0. TLC gives some of these errors another
//! evaluation-error exit (D-061).
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::{Value, json};

const CONFIG: &str =
    "CONSTANTS a = a\n b = b\n P = {a, b}\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nINVARIANT I\n";

/// Each place with its definition of `D`, its configuration, and the length of
/// the trace to its error, which `n = 2` raises.
const PLACES: [(&str, &str, &str, usize); 4] = [
    ("constraint", "D == @", "CONSTRAINT D\n", 3),
    ("action-constraint", "D == @", "ACTION_CONSTRAINT D\n", 4),
    ("action-property", "D == [][@]_vars", "PROPERTY D\n", 4),
    ("view", "D == <<n, s, @>>", "VIEW D\n", 2),
];

const ERRORS: [&str; 6] = [
    "[k |-> 1].kk = 1",
    r"[i \in {1} |-> 1][n + 5] = 1",
    r#""u" + 1 = 2"#,
    r#"Assert(FALSE, "no")"#,
    r"1 \div 0 = 1",
    "Head(<<>>) = n",
];

fn module(value: &str, definition: &str) -> String {
    format!(
        r"---- MODULE M ----
EXTENDS Integers, Sequences, TLC
CONSTANTS P, a, b
VARIABLES n, s
vars == <<n, s>>
Init == n = 0 /\ s = {value}
Next == n < 5 /\ n' = n + 1 /\ s' = s
Spec == Init /\ [][Next]_vars
I == n < 9
{definition}
====
"
    )
}

fn placed(place: usize, value: &str, error: &str) -> (String, String, usize) {
    let (_, definition, config, length) = PLACES[place];
    let definition = definition.replace('@', &format!("(n = 2 => {error})"));
    (
        module(value, &definition),
        format!("{CONFIG}{config}"),
        length,
    )
}

fn check(source: &str, config: &str, workers: usize) -> (i32, Value) {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-check-claim-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    std::fs::write(&file, source).expect("module");
    let cfg = file.with_extension("cfg");
    std::fs::write(&cfg, config).expect("cfg");
    let request = CheckRequest {
        config: Some(cfg),
        file,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    std::fs::remove_dir_all(&dir).expect("removed");
    (
        report.exit_code_for(ExitConvention::Tlc).into(),
        report.to_json(),
    )
}

/// The run ends with an error exit and a valid trace of `length` states.
fn reported(source: &str, config: &str, length: usize) -> Value {
    let mut trace = Value::Null;
    for workers in [1, 4] {
        let (exit, json) = check(source, config, workers);
        let context = format!("{source}\n{config}\n{workers}: {json}");
        assert!([14, 75, 76, 255].contains(&exit), "exit {exit}: {context}");
        let word = &json["counterexample"];
        assert_eq!(word["length"], length, "{context}");
        assert_eq!(word["validation"], "valid", "{context}");
        trace = word["trace"].clone();
    }
    assert_eq!(validate(source, config, &trace), Validation::Valid);
    trace
}

fn validate(source: &str, config: &str, trace: &Value) -> Validation {
    let options = TraceOptions {
        run: Some((0, 0)),
        ..TraceOptions::default()
    };
    let model = SpecModel::from_source("M.tla", source, config, &options).expect("model");
    let doc = TraceDoc::from_json(trace).expect("document");
    model.try_validate(&doc).expect("validation").validation
}

#[test]
fn an_error_of_a_check_is_reported_with_a_valid_trace() {
    for place in 0..PLACES.len() {
        for (i, error) in ERRORS.into_iter().enumerate() {
            let value = ["0", "{a}", r"[p \in P |-> {p}]"][i % 3];
            let (source, config, length) = placed(place, value, error);
            reported(&source, &config, length);
        }
    }
}

#[test]
fn an_error_of_a_check_is_reported_beside_other_settings() {
    for (place, (name, ..)) in PLACES.into_iter().enumerate() {
        for (extra, more) in [
            ("Q == <>(n = 5)", "PROPERTY Q\n"),
            ("Q == (n = 1) ~> (n = 5)", "PROPERTY Q\n"),
            ("Q == Permutations(P)", "SYMMETRY Q\n"),
            ("Q == n < 7", "CONSTRAINT Q\n"),
            ("Q == <<n, s>>", "VIEW Q\n"),
        ] {
            if name == "view" && more.starts_with("VIEW") {
                continue;
            }
            let (source, config, length) = placed(place, "{a}", "[k |-> 1].kk = 1");
            let source = source.replace("\n====", &format!("\n{extra}\n===="));
            reported(&source, &format!("{config}{more}"), length);
        }
    }
}

const ERROR: &str = "[k |-> 1].kk = 1";

/// A model with [`ERROR`] at `place` and the document that claims it there,
/// whatever ending the check published.
fn claim(place: usize) -> (String, String, Value) {
    let (source, config, length) = placed(place, "{a}", ERROR);
    let mut trace = reported(&source, &config, length);
    let start = source.find("[k |-> 1].kk").expect("the error's source");
    trace["version"] = json!(11);
    trace["ending"] = json!({
        "kind": "error",
        "ec": "GENERAL",
        "endpoint": {
            "stage": "evaluation-error",
            "place": PLACES[place].0,
            "source": {
                "module": "M",
                "start": start,
                "end": start + "[k |-> 1].kk".len(),
                "instance": null,
            },
        },
    });
    assert_eq!(validate(&source, &config, &trace), Validation::Valid);
    (source, config, trace)
}

#[test]
fn the_claim_is_refuted_where_the_check_does_not_raise_the_error() {
    for (place, (name, ..)) in PLACES.into_iter().enumerate() {
        let (source, config, trace) = claim(place);
        let refuted = |source: &str, trace: &Value| {
            let answer = validate(source, &config, trace);
            assert!(
                matches!(answer, Validation::Invalid(_)),
                "{name}: {answer:?}\n{source}\n{trace}"
            );
        };
        for (pointer, value) in [
            ("/states/0/values/n", json!(4)),
            ("/ending/ec", json!("TLC_MODULE_DIVISION_BY_ZERO")),
            ("/ending/endpoint/source/start", json!(0)),
            ("/ending/endpoint/source/module", json!("Other")),
        ] {
            let mut forged = trace.clone();
            *forged.pointer_mut(pointer).expect("field") = value;
            refuted(&source, &forged);
        }
        for other in PLACES.iter().map(|place| place.0).chain(["next"]) {
            if other != name {
                let mut forged = trace.clone();
                forged["ending"]["endpoint"]["place"] = json!(other);
                refuted(&source, &forged);
            }
        }
        // The same path where the check has a value in the last state.
        refuted(&source.replace(".kk", ".k"), &trace);
        refuted(&source.replace("n = 2 =>", "n = 7 =>"), &trace);
    }
}

/// A check that the search does not reach is not a place of the error.
#[test]
fn a_check_behind_a_false_constraint_does_not_support_the_claim() {
    for place in [0, 1, 3] {
        let (source, config, trace) = claim(place);
        let source = source.replace("\n====", "\nStop == n # 2\n====");
        let config = config.replace(CONFIG, &format!("{CONFIG}CONSTRAINT Stop\n"));
        assert!(
            matches!(validate(&source, &config, &trace), Validation::Invalid(_)),
            "{config}\n{trace}"
        );
    }
}
