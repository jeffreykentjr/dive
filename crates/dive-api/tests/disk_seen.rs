//! Explicit API admission, failure evidence and independent disk-search witnesses.
#![allow(clippy::expect_used, reason = "test assertions")]
use crate::core_final;
use crate::refused;
use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, SeenOptions, Store, checkpoint};
use std::path::Path;

/// Only the retired reference engine ran `--chaos` (#791, #910): Core refuses
/// it by name, and the same request without it runs on Core.
fn assert_chaos_refused_then_clear(request: &mut CheckRequest) {
    let chaotic = dive_api::check_file(request).expect("check");
    refused::assert_refused(&chaotic.to_json(), chaotic.exit_code(), refused::CHAOS);
    request.chaos = None;
}

#[test]
fn invariant_error_replay_reports_actual_continuation_and_verified_known_class() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/checker/disk-seen/ReplayNew/ReplayNew.tla");
    for compat_tlc in [false, true] {
        for store in [Store::Fingerprint, Store::Exact] {
            for width in [1, 4, 8] {
                let mut request = CheckRequest {
                    file: file.clone(),
                    config: Some(file.with_extension("cfg")),
                    compat_tlc,
                    store,
                    workers: Some(width),
                    seed: Some(7),
                    fp: Some(0),
                    chaos: Some(7),
                    seen_disk: Some(SeenOptions::default()),
                    ..CheckRequest::default()
                };
                assert_chaos_refused_then_clear(&mut request);
                let json = dive_api::check_file(&request)
                    .expect("error report")
                    .to_json();
                assert_eq!(json["statistics"]["generated"], 2);
                assert_eq!(json["statistics"]["distinct"], 4);
                assert_eq!(json["statistics"]["left_on_queue"], 2);
                assert_eq!(json["tlc"]["code"], 2111);
                assert_eq!(json["tlc"]["verified"], true);
                assert_eq!(json["options"]["workers"]["requested"], width);
                assert_eq!(json["options"]["workers"]["used"], 1);
                // Core reports the error from its own search, with no separate
                // replay (the retired reference engine's replay record is gone),
                // and the disk-backed run reports what the in-memory run does.
                assert!(json["seen_storage"]["replay"].is_null(), "{json}");
                request.seen_disk = None;
                let memory = dive_api::check_file(&request)
                    .expect("in-memory report")
                    .to_json();
                for field in ["verdict", "message", "statistics", "tlc", "counterexample"] {
                    assert_eq!(json[field], memory[field], "{field}");
                }
                assert_eq!(json["seen_storage"]["admitted_keys"], 4);
                assert_eq!(
                    json["seen_storage"]["first_failure"],
                    serde_json::Value::Null
                );
                assert_eq!(
                    json["seen_storage"]["after_cleanup"]["cleanup_completed"],
                    true
                );
            }
        }
    }
}

#[test]
fn malformed_and_unimplemented_requests_refuse_before_input_or_archive_access() {
    for compat_tlc in [false, true] {
        let mut request = CheckRequest {
            file: "missing-seen-model.tla".into(),
            compat_tlc,
            seen_disk: Some(SeenOptions::default()),
            ..CheckRequest::default()
        };
        request.seen_disk.as_mut().expect("policy").limits.entries = 0;
        assert!(
            matches!(dive_api::check_file(&request),Err(dive_api::ApiError::Rejected{message}) if message.contains("DIVE-S0700"))
        );
        request.seen_disk.as_mut().expect("policy").limits.entries = 16;
        let archive = checkpoint::Request {
            path: "missing-seen-archive.cp".into(),
            action: checkpoint::Action::Recover,
            counters: checkpoint::Counters::Tlc,
            config_source_sha256: None,
        };
        assert!(
            matches!(dive_api::check_file_checkpoint(&request,&archive),Err(dive_api::ApiError::Rejected{message}) if message.contains("DIVE-S0400"))
        );
    }
}

fn witness_case(name: &str, root: &Path) {
    let file = root.join(name).join(format!("{name}.tla"));
    let config = file.with_extension("cfg");
    for compat_tlc in [false, true] {
        let validator = SpecModel::load(
            &file,
            &config,
            &TraceOptions {
                compat_tlc,
                run: Some((0, 7)),
                ..TraceOptions::default()
            },
        )
        .expect("independent model");
        for store in [Store::Fingerprint, Store::Exact] {
            for width in [1, 4, 8] {
                let mut request = CheckRequest {
                    file: file.clone(),
                    config: Some(config.clone()),
                    seen_disk: Some(SeenOptions::default()),
                    compat_tlc,
                    store,
                    workers: Some(width),
                    seed: Some(7),
                    fp: Some(0),
                    chaos: Some(7),
                    frontier_memory_bytes: Some(0),
                    predecessor_memory_bytes: Some(0),
                    ..CheckRequest::default()
                };
                assert_chaos_refused_then_clear(&mut request);
                let report = dive_api::check_file(&request).expect("check");
                let json = report.to_json();
                assert_eq!(json["options"]["workers"]["requested"], width);
                assert_eq!(json["options"]["workers"]["used"], 1);
                assert_eq!(
                    json["seen_storage"]["after_cleanup"]["cleanup_completed"],
                    true
                );
                assert_eq!(
                    json["seen_storage"]["after_cleanup"]["expected_disk_bytes"],
                    0
                );
                assert_eq!(
                    json["seen_storage"]["first_failure"],
                    serde_json::Value::Null
                );
                let doc = TraceDoc::from_json(&json).expect("trace transport");
                let controls = validator.controls(&doc);
                assert_eq!(
                    controls.positive.validation,
                    Validation::Valid,
                    "{name} profile{compat_tlc} store{store:?} width{width}: {:?}",
                    controls.positive
                );
                assert!(controls.failures().is_empty(), "{:?}", controls.failures());
            }
        }
    }
}
#[test]
fn view_counterexample_has_independent_original_and_mutant_controls() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../dive-liveness/tests/fixtures/tlc-probes/specs");
    witness_case("SymOrder", &root);
}
#[test]
fn symmetry_counterexample_has_independent_original_and_mutant_controls() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../dive-liveness/tests/fixtures/tlc-probes/specs");
    witness_case("SymViolation", &root);
}
#[test]
fn invariant_counterexample_has_independent_original_and_mutant_controls() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/checker/disk-seen");
    witness_case("EarlyInvariant", &root);
}
#[test]
fn creation_failure_reports_no_initial_search_or_success() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/checker/disk-seen/DuplicateNext/DuplicateNext.tla");
    let report = dive_api::check_file(&CheckRequest {
        file: file.clone(),
        seen_disk: Some(SeenOptions {
            directory: Some(file),
            ..SeenOptions::default()
        }),
        workers: Some(8),
        seed: Some(7),
        fp: Some(0),
        ..CheckRequest::default()
    })
    .expect("typed result");
    let json = report.to_json();
    assert_eq!(json["verdict"], "resource-limit");
    assert_eq!(json["options"]["workers"]["used"], 0);
    assert_eq!(json["seen_storage"]["first_failure"]["phase"], "creation");
    assert_eq!(json["seen_storage"]["first_failure"]["operation"], "create");
    assert_eq!(
        json["seen_storage"]["before_cleanup"],
        serde_json::Value::Null
    );
    assert_eq!(
        json["seen_storage"]["after_cleanup"],
        serde_json::Value::Null
    );
}

/// Core's report for `source` and `cfg` with resident and with disk seen
/// storage, under `opts`.
fn resident_and_disk(
    source: &str,
    cfg: &str,
    opts: &dive_runtime::CheckOptions,
) -> (serde_json::Value, serde_json::Value) {
    let files = core_final::Files::new(source, cfg);
    let resident = files.request(opts);
    let disk = CheckRequest {
        seen_disk: Some(SeenOptions::default()),
        ..resident.clone()
    };
    let run = |request: &CheckRequest| dive_api::check_file(request).expect("report").to_json();
    (run(&resident), run(&disk))
}

#[test]
fn disk_seen_storage_with_temporal_properties_refuses_before_startup_prints_or_assumptions() {
    let source = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nUnused == PrintT(\"must not bind\")\nASSUME PrintT(\"must not assume\")\nInit == x=0\nNext == x'=x\nP == []<>(x=0)\n====\n";
    for options in [
        dive_runtime::CheckOptions::tlc(0, 7),
        dive_runtime::CheckOptions::dive(7),
    ] {
        let (resident, disk) =
            resident_and_disk(source, "INIT Init\nNEXT Next\nPROPERTY P\n", &options);
        // Resident storage binds (start-up output included) and checks P.
        assert_eq!(resident["verdict"], "success", "{resident}");
        assert_eq!(
            resident["output"],
            serde_json::json!(["\"must not bind\"", "\"must not assume\""])
        );
        assert_eq!(resident["statistics"]["generated"], 2);
        assert_eq!(resident["statistics"]["distinct"], 1);
        // Disk storage with a temporal property is refused before start-up.
        assert_eq!(disk["verdict"], "unsupported", "{disk}");
        assert_eq!(
            disk["message"],
            "disk seen-state retention with temporal checking"
        );
        assert_eq!(disk["output"], serde_json::json!([]));
        assert!(disk["statistics"].is_null(), "{disk}");
    }
}

#[test]
fn effectful_specification_role_matches_resident_storage() {
    let source = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nUnused == PrintT(\"must not bind\")\nASSUME PrintT(\"must not assume\")\nInit == x=0\nNext == x'=x\nSpec == Init /\\ [][Next]_x\n====\n";
    for options in [
        dive_runtime::CheckOptions::tlc(0, 7),
        dive_runtime::CheckOptions::dive(7),
    ] {
        let (resident, disk) = resident_and_disk(source, "SPECIFICATION Spec\n", &options);
        assert_eq!(disk["verdict"], "success", "{disk}");
        assert_eq!(disk["verdict"], resident["verdict"]);
        assert_eq!(disk["statistics"], resident["statistics"]);
        assert_eq!(disk["output"], resident["output"]);
        assert_eq!(disk["statistics"]["generated"], 2);
    }
}

#[test]
fn a_printed_run_on_disk_ends_as_one_in_memory() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/checker/disk-seen");
    for name in [
        "ReplayPrint",
        "ReplayPrintInit",
        "ReplayPrintEmpty",
        "ReplayPrintInvariant",
        "ReplayPrintWrapper",
        "ReplayPrintAlias",
        "ReplayPrintReplayOnly",
    ] {
        let file = root.join(name).join(format!("{name}.tla"));
        for compat_tlc in [false, true] {
            for store in [Store::Fingerprint, Store::Exact] {
                for width in [1, 4, 8] {
                    let mut request = CheckRequest {
                        file: file.clone(),
                        config: Some(file.with_extension("cfg")),
                        compat_tlc,
                        store,
                        seen_disk: Some(SeenOptions::default()),
                        workers: Some(width),
                        seed: Some(7),
                        fp: Some(0),
                        chaos: Some(7),
                        ..CheckRequest::default()
                    };
                    assert_chaos_refused_then_clear(&mut request);
                    let json = dive_api::check_file(&request)
                        .expect("diagnostic report")
                        .to_json();
                    let memory = dive_api::check_file(&CheckRequest {
                        seen_disk: None,
                        ..request.clone()
                    })
                    .expect("report in memory")
                    .to_json();
                    assert_eq!(json["verdict"], "evaluation-error", "{name}: {json}");
                    for key in [
                        "verdict",
                        "message",
                        "tlc",
                        "statistics",
                        "counterexample",
                        "output",
                    ] {
                        assert_eq!(json[key], memory[key], "{name}, {key}: {json}");
                    }
                    assert_eq!(json["options"]["workers"]["requested"], width);
                    assert_eq!(json["options"]["workers"]["used"], 1);
                    assert!(json["seen_storage"]["replay"].is_null(), "{json}");
                    assert_eq!(
                        json["seen_storage"]["first_failure"],
                        serde_json::Value::Null
                    );
                    assert_eq!(
                        json["seen_storage"]["after_cleanup"]["cleanup_completed"],
                        true
                    );
                }
            }
        }
    }
}

#[test]
fn partitioned_fingerprints_preserve_ordered_witnesses_and_counts() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../dive-liveness/tests/fixtures/tlc-probes/specs");
    for name in ["SymOrder", "SymViolation"] {
        let file = root.join(name).join(format!("{name}.tla"));
        for compat_tlc in [false, true] {
            let mut req = CheckRequest {
                file: file.clone(),
                config: Some(file.with_extension("cfg")),
                compat_tlc,
                seed: Some(7),
                fp: Some(0),
                workers: Some(1),
                ..CheckRequest::default()
            };
            let reference = dive_api::check_file(&req).expect("resident").to_json();
            assert!(!reference["counterexample"].is_null());
            let validator = SpecModel::load(
                &file,
                &file.with_extension("cfg"),
                &TraceOptions {
                    compat_tlc,
                    run: Some((0, 7)),
                    ..TraceOptions::default()
                },
            )
            .expect("oracle");
            for width in [1, 4, 8] {
                req.workers = Some(width);
                req.seen_disk = Some(SeenOptions {
                    partitioned: true,
                    ..SeenOptions::default()
                });
                let actual = dive_api::check_file(&req).expect("sorted").to_json();
                for field in [
                    "verdict",
                    "property",
                    "exit_code",
                    "error_site",
                    "statistics",
                ] {
                    assert_eq!(
                        actual[field], reference[field],
                        "{name} {width} {field}: {actual}"
                    );
                }
                let trace = TraceDoc::from_json(&actual).expect("witness");
                assert_eq!(
                    validator.controls(&trace).positive.validation,
                    Validation::Valid
                );
                assert_eq!(
                    actual["seen_storage"]["after_cleanup"]["cleanup_completed"],
                    true
                );
            }
        }
    }
}

#[test]
fn partitioned_sources_preserve_first_ordered_warning() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../dive-eval/tests/fixtures/next/specs/NxUnchangedChanged/NxUnchangedChanged.tla");
    let mut req = CheckRequest {
        config: Some(file.with_extension("cfg")),
        file,
        workers: Some(1),
        seed: Some(7),
        fp: Some(0),
        ..CheckRequest::default()
    };
    let expected = dive_api::check_file(&req).expect("scalar").to_json();
    assert!(expected["output"].as_array().is_some_and(|a| !a.is_empty()));
    req.seen_disk = Some(SeenOptions {
        partitioned: true,
        ..SeenOptions::default()
    });
    for width in [1, 4] {
        req.workers = Some(width);
        let actual = dive_api::check_file(&req).expect("sorted").to_json();
        assert_eq!(actual["output"], expected["output"]);
        assert_eq!(actual["statistics"], expected["statistics"]);
    }
}

#[test]
fn partitioned_expansion_reaches_the_parallel_level_loop() {
    // A level of eight states: a narrower one is expanded on the calling
    // thread and does not reach the parallel loop (#1916).
    let dir = std::env::temp_dir().join(format!("dive-partitioned-wide-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("Wide.tla");
    std::fs::write(
        &file,
        "---- MODULE Wide ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..7\nNext == x' = (x + 1) % 8\n====\n",
    )
    .expect("module");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("cfg");
    for (width, sequential) in [(1, false), (4, true), (4, false)] {
        let request = CheckRequest {
            config: Some(file.with_extension("cfg")),
            file: file.clone(),
            workers: Some(width),
            sequential,
            seen_disk: Some(SeenOptions {
                partitioned: true,
                ..SeenOptions::default()
            }),
            ..CheckRequest::default()
        };
        let actual = dive_api::check_file(&request).expect("sorted").to_json();
        assert_eq!(actual["verdict"], "success");
        for phase in ["expand_ms", "commit_ms"] {
            let elapsed = actual["core"]["metrics"][phase]
                .as_f64()
                .expect("worker phase wall");
            assert_eq!(elapsed > 0.0, width > 1 && !sequential, "{phase}: {actual}");
        }
        assert_eq!(
            actual["options"]["workers"]["used"],
            if sequential { 1 } else { width }
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
