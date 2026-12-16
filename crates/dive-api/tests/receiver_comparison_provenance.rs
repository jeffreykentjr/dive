//! Actual receiver construction/replay lifetime, against official pinned primaries.
#![allow(clippy::expect_used, reason = "pinned regression assertions")]
#[path = "support/refused.rs"]
mod refused;
use dive_api::{CheckRequest, ExitConvention, check_file};
use serde_json::Value;
use std::path::PathBuf;
fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}
#[test]
fn actual_initial_receivers_match_pinned_source_wrappers() {
    for name in [
        "InitialLiteral",
        "Issue620",
        "InitialStateLeft",
        "InitialStateRight",
        "InitialTupleNested",
        "InitGeneration",
        "RecordLiteral",
        "LetTuple",
        "InstanceTuple",
    ] {
        let file = root().join(format!(
            "conformance/corpus/comparison-receiver-primary/specifications/{name}/{name}.tla"
        ));
        for workers in [1, 4] {
            for compat in [false, true] {
                let report = check_file(&CheckRequest {
                    file: file.clone(),
                    config: Some(file.with_extension("cfg")),
                    compat_tlc: compat,
                    workers: Some(workers),
                    seed: Some(19),
                    fp: Some(0),
                    ..CheckRequest::default()
                })
                .expect("run");
                let doc = report.to_json();
                unchanged_counts(name, &doc);
                // The default profile reports the comparison TLA+ leaves
                // open (`<<0>> = [a |-> 0]` holds iff `1 = "a"`, ADR 0172).
                if compat {
                    assert_eq!(doc["verdict"], "unsupported", "{name}/{workers}: {doc}");
                } else {
                    assert_unspecified(&doc, name);
                }
            }
        }
    }
}

#[test]
fn cached_and_stored_receivers_do_not_acquire_a_diagnostic_source() {
    for name in [
        "InitialConstantBoth",
        "InitialConstantLeft",
        "NextConstant",
        "NextStateLeft",
    ] {
        let file = root().join(format!(
            "crates/dive-api/tests/fixtures/comparison-receiver-unclassified/{name}.tla"
        ));
        for workers in [1, 4] {
            {
                for compat in [false, true] {
                    let report = check_file(&CheckRequest {
                        file: file.clone(),
                        config: Some(file.with_extension("cfg")),
                        compat_tlc: compat,
                        workers: Some(workers),
                        seed: Some(19),
                        fp: Some(0),
                        ..CheckRequest::default()
                    })
                    .expect("run");
                    let doc = report.to_json();
                    unchanged_counts(name, &doc);
                    if compat {
                        assert_eq!(doc["verdict"], "unsupported", "{name}: {doc}");
                    } else {
                        assert_unspecified(&doc, name);
                    }
                }
            }
        }
    }
}

#[test]
fn unrelated_tool_errors_and_later_errors_keep_their_existing_primary_contract() {
    for name in [
        "InitialTool",
        "InitialOverride",
        "InitialDivZero",
        "NextDivZero",
        "SubsequentInvariant",
        "NextLiteral",
    ] {
        let classified = matches!(name, "NextDivZero" | "SubsequentInvariant" | "NextLiteral");
        let file = if classified {
            root().join(format!(
                "conformance/corpus/comparison-receiver-primary/specifications/{name}/{name}.tla"
            ))
        } else {
            root().join(format!(
                "crates/dive-api/tests/fixtures/comparison-receiver-unclassified/{name}.tla"
            ))
        };
        for workers in [1, 4] {
            for compat in [false, true] {
                let report = check_file(&CheckRequest {
                    file: file.clone(),
                    config: Some(file.with_extension("cfg")),
                    compat_tlc: compat,
                    workers: Some(workers),
                    seed: Some(19),
                    fp: Some(0),
                    ..CheckRequest::default()
                })
                .expect("run");
                let doc = report.to_json();
                unchanged_counts(name, &doc);
                if matches!(
                    name,
                    "InitialOverride" | "SubsequentInvariant" | "NextLiteral"
                ) && !compat
                {
                    // `Cardinality({<<0>>, <<TRUE>>})` and `<<1>> = [a |-> 1]`
                    // depend on equalities TLA+ leaves open (ADR 0172).
                    assert_unspecified(&doc, name);
                    let (code, exit) = if name == "SubsequentInvariant" {
                        (2111, 76)
                    } else {
                        (2103, 75)
                    };
                    assert_eq!(doc["tlc"]["code"], code, "{name}: {doc}");
                    assert_eq!(report.exit_code_for(ExitConvention::Tlc), exit, "{name}");
                    continue;
                }
                if name == "InitialOverride"
                    || (compat && (name == "SubsequentInvariant" || name == "NextLiteral"))
                {
                    assert_eq!(doc["verdict"], "unsupported", "{name}: {doc}");
                    continue;
                }
                let code = match name {
                    "NextDivZero" => 2179,
                    "SubsequentInvariant" => 2111,
                    _ => 2103,
                };
                assert_eq!(doc["tlc"]["code"], code, "{name}: {doc}");
                assert_eq!(
                    doc["tlc"]["verified"],
                    // These pinned 2102/context 2103 streams have no
                    // deciding primary. Their former verified=true was the
                    // #685 bug, not an accepted initial-error contract.
                    !matches!(name, "NextLiteral" | "InitialTool" | "InitialOverride"),
                    "{name}: {doc}"
                );
                if matches!(name, "InitialTool" | "InitialOverride") {
                    assert!(doc["counterexample"].is_null());
                    assert!(doc["diagnostic_witness"].is_null());
                    assert!(doc["error_witness"].is_null());
                    assert_eq!(doc["tlc"]["reported"], 2102);
                    let expected = if name == "InitialTool" {
                        dive_eval::Ec::General
                    } else {
                        dive_eval::Ec::JavaMethodOverride
                    };
                    assert!(matches!(
                        &report.result().expect("actual stopped result").verdict,
                        dive_runtime::Verdict::EvaluationError { cause, .. }
                            if cause.ec() == expected
                    ));
                }
                assert_eq!(
                    report.exit_code_for(ExitConvention::Tlc),
                    match code {
                        2179 => 255,
                        2111 => 76,
                        _ => 75,
                    }
                );
            }
        }
    }
}

#[test]
fn later_initial_rows_and_unproved_state_history_do_not_gain_a_certificate() {
    let dir = std::env::temp_dir().join(format!("dive-receiver-bound-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("directory");
    for (body, extra) in [
        (
            "VARIABLE x\nInit==x = <<0>> \\/ x = <<1>>\nNext==UNCHANGED x\nInv==x = <<0>> \\/ x#[a|->0]",
            "",
        ),
        (
            "VARIABLES x,bag\nInit==x = <<0>> /\\ bag={0}\nNext==UNCHANGED <<x,bag>>\nInv==x#[a|->0]",
            "",
        ),
        (
            "VARIABLE x\nInit==x = <<0>>\nNext==UNCHANGED x\nInv==x#[a|->0]\nV==0",
            "VIEW V\n",
        ),
        (
            "VARIABLE x\nInit==x = <<0>>\nNext==UNCHANGED x\nInv==x#[a|->0]\nC==x[1]>=0",
            "CONSTRAINT C\n",
        ),
        (
            "VARIABLE x\nInit==x = <<0>>\nNext==UNCHANGED x\nInv==x#[a|->0]\nEarlier==x[1]>=0",
            "INVARIANT Earlier\n",
        ),
    ] {
        let file = dir.join("Bound.tla");
        std::fs::write(
            &file,
            format!("---- MODULE Bound ----\nEXTENDS Naturals\n{body}\n====\n"),
        )
        .expect("source");
        std::fs::write(
            file.with_extension("cfg"),
            format!("INIT Init\nNEXT Next\n{extra}INVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        )
        .expect("config");
        for workers in [1, 4] {
            {
                let report = check_file(&CheckRequest {
                    file: file.clone(),
                    config: Some(file.with_extension("cfg")),
                    compat_tlc: true,
                    workers: Some(workers),
                    seed: Some(19),
                    fp: Some(0),
                    ..CheckRequest::default()
                })
                .expect("run");
                let doc = report.to_json();
                if doc["verdict"] == "unsupported" {
                    // Only the retired reference engine reached TLC's checked
                    // comparison here (#791, #910); Core refuses by name and
                    // never certifies it.
                    refused::assert_refused(&doc, report.exit_code(), refused::MIXED_SHAPES);
                    continue;
                }
                assert_eq!(doc["verdict"], "evaluation-error", "{body}: {doc}");
                assert_eq!(doc["tlc"]["verified"], false, "{body}: {doc}");
                assert_ne!(doc["tlc"]["code"], 2147, "{body}: {doc}");
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// The default profile's `unspecified-value` error for a comparison TLA+
/// leaves open (ADR 0172), never TLC's fingerprint error.
fn assert_unspecified(doc: &Value, name: &str) {
    assert_eq!(doc["verdict"], "evaluation-error", "{name}: {doc}");
    assert!(
        doc["message"]
            .as_str()
            .is_some_and(|m| m.contains("unspecified-value: ")),
        "{name}: {doc}"
    );
    assert_ne!(doc["tlc"]["code"], 2147, "{name}: {doc}");
}

// Preserved original16-case API counts, including queue-at-error semantics.
// Both profiles stop where TLC stops: the default profile at the comparison
// TLA+ leaves open (ADR 0172), --compat=tlc at TLC's error.
fn unchanged_counts(name: &str, doc: &Value) {
    if doc["verdict"] == "unsupported" {
        return;
    }
    let (generated, distinct, depth, queue) = match name {
        "InitGeneration" => (0, 0, 0, 0),
        "SubsequentInvariant" => (2, 2, 2, 0),
        "NextConstant" | "NextDivZero" | "NextLiteral" | "NextStateLeft" => (1, 1, 1, 0),
        _ => (1, 1, 1, 1),
    };
    for (field, expected) in [
        ("generated", generated),
        ("distinct", distinct),
        ("depth", depth),
        ("left_on_queue", queue),
    ] {
        assert_eq!(doc["statistics"][field], expected, "{name}/{field}: {doc}");
    }
}
