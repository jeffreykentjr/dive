//! Symmetry startup error classification through the public checker API.
#![allow(clippy::unwrap_used, reason = "test assertions and fixture setup")]

use std::path::Path;

use dive_api::{CheckRequest, check_file};

#[test]
fn symmetry_errors_precede_assumptions_and_preserve_general_exit_class() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../dive-model/tests/fixtures/symmetry-group/specs");
    let scratch = std::env::temp_dir().join(format!(
        "dive-symmetry-startup-api-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir(&scratch).unwrap();
    for name in ["SyDivZero", "SyMixedElements"] {
        let file = scratch.join(format!("{name}.tla"));
        let config = file.with_extension("cfg");
        let source =
            std::fs::read_to_string(fixtures.join(name).join(format!("{name}.tla"))).unwrap();
        std::fs::copy(fixtures.join(name).join(format!("{name}.cfg")), &config).unwrap();
        for assume_false in [false, true] {
            std::fs::write(
                &file,
                if assume_false {
                    source.replace("====", "ASSUME FALSE\n====")
                } else {
                    source.clone()
                },
            )
            .unwrap();
            for compat_tlc in [false, true] {
                let report = check_file(&CheckRequest {
                    file: file.clone(),
                    config: Some(config.clone()),
                    compat_tlc,
                    seed: Some(0),
                    fp: Some(0),
                    workers: Some(1),
                    ..CheckRequest::default()
                })
                .unwrap();
                assert_eq!(report.verdict(), "model-error", "{name}");
                assert_eq!(report.exit_code(), if compat_tlc { 255 } else { 1 });
                let doc = report.to_json();
                assert_eq!(doc["tlc"]["code"], 1000);
                assert_eq!(doc["tlc"]["name"], "GENERAL");
                assert_eq!(doc["tlc"]["reported"], 1000);
                assert_eq!(doc["tlc"]["exit_status"], 255);
                assert_eq!(doc["tlc"]["verified"], true);
                assert!(doc["statistics"].is_null());
                assert!(doc["counterexample"].is_null());
                assert!(doc["collision"].is_null());
                assert_eq!(doc["output"], serde_json::json!([]));
                let message = doc["message"].as_str().unwrap();
                assert!(message.starts_with("SYMMETRY "), "{name}: {message}");
                assert!(!message.contains("exception"), "{name}: {message}");
                if name == "SyDivZero" {
                    assert!(
                        message.ends_with(": The second argument of \\div is 0."),
                        "{message}"
                    );
                }
            }
        }
    }
    std::fs::remove_dir_all(&scratch).unwrap();
}

/// TLC rejects an undefined `SYMMETRY` with exit 151 also beside a liveness
/// property, whose run applies no reduction (issue #2960).
#[test]
fn an_undefined_symmetry_is_rejected_beside_a_liveness_property() {
    let dir = std::env::temp_dir().join(format!("dive-symmetry-name-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("M.tla");
    std::fs::write(
        &file,
        "---- MODULE M ----\nEXTENDS Integers, TLC\nCONSTANTS a, b\nVARIABLE n\n\
         Perms == Permutations({a, b})\nInit == n = 0\nNext == n < 3 /\\ n' = n + 1\n\
         Spec == Init /\\ [][Next]_n /\\ WF_n(Next)\nP == <>(n = 3)\n====\n",
    )
    .unwrap();
    for (name, properties, exit) in [
        ("Nope", "PROPERTY P\n", 151),
        ("Nope", "", 151),
        ("Perms", "PROPERTY P\n", 0),
        ("Perms", "", 0),
    ] {
        std::fs::write(
            dir.join("M.cfg"),
            format!(
                "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nCONSTANTS a = a b = b\n\
                 SYMMETRY {name}\n{properties}"
            ),
        )
        .unwrap();
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let report = check_file(&CheckRequest {
                    file: file.clone(),
                    compat_tlc,
                    workers: Some(workers),
                    ..CheckRequest::default()
                })
                .unwrap();
                let document = report.to_json();
                let at = format!("{name} {properties} {compat_tlc}: {document}");
                assert_eq!(
                    report.exit_code_for(dive_api::ExitConvention::Tlc),
                    exit,
                    "{at}"
                );
                if exit == 0 {
                    continue;
                }
                assert_eq!(document["verdict"], "model-error", "{at}");
                assert_eq!(document["tlc"]["code"], 2229, "{at}");
                assert_eq!(
                    document["message"],
                    "The symmetry function Nope specified in the configuration file\n\
                     is not defined in the specification."
                );
                assert!(document["statistics"].is_null(), "{at}");
            }
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}
