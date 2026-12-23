//! The default engine is the compiled Core (ADR 0153): `check_file` reports
//! exactly what explicit Core reports, and what Core does not implement is a
//! named refusal (exit 3), never a fallback to another engine.
#![allow(clippy::expect_used, clippy::panic, reason = "test fixtures")]
#[path = "support/agreed.rs"]
mod agreed;
const AGREED: &str = include_str!("fixtures/agreed/core_default.json");

use std::path::{Path, PathBuf};

use dive_api::{CheckRequest, check_file};
use serde_json::Value;

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn specs(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.map(|e| e.expect("entry").path()).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            specs(&p, out);
        } else if p.extension().is_some_and(|x| x == "tla") && p.with_extension("cfg").exists() {
            out.push(p);
        }
    }
}

fn request(spec: &Path) -> CheckRequest {
    CheckRequest {
        config: Some(spec.with_extension("cfg")),
        file: spec.to_path_buf(),
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    }
}

fn run(req: &CheckRequest) -> Value {
    let report = check_file(req).expect("check runs");
    let mut j = report.to_json();
    j["exit"] = Value::from(report.exit_code());
    j["human"] = Value::from(report.render_human());
    j
}

fn observed(v: &Value) -> Value {
    let mut stopped = v["stopped"].clone();
    if let Some(o) = stopped.as_object_mut() {
        o.remove("elapsed_ms");
    }
    serde_json::json!({
        "verdict": v["verdict"],
        "property": v["property"],
        "message": v["message"],
        "statistics": v["statistics"],
        "exit": v["exit"],
        "stopped": stopped,
        "output": v["output"],
        "trace": v["counterexample"],
    })
}

fn run_default(req: &CheckRequest) -> Value {
    let report = check_file(req).expect("check runs");
    let mut j = report.to_json();
    j["exit"] = Value::from(report.exit_code());
    j["human"] = Value::from(report.render_human());
    j
}

#[test]
fn the_default_engine_is_core_and_refuses_by_name_without_fallback() {
    let mut all = Vec::new();
    for dir in [
        "crates/dive-eval/tests/fixtures/next/specs",
        "crates/dive-api/tests/fixtures/checker/tlc-probes/specs",
        "crates/dive-api/tests/fixtures/checker/errors/specs",
        "crates/dive-api/tests/fixtures/core-m0",
        "crates/dive-api/tests/fixtures/core-m1",
    ] {
        specs(&repo().join(dir), &mut all);
    }
    let (mut on_core, mut refused) = (0, 0);
    for spec in &all {
        let name = spec.file_stem().and_then(|n| n.to_str()).unwrap_or("?");
        let req = request(spec);
        let default = run_default(&req);
        let core = run(&req);
        assert_eq!(observed(&default), observed(&core), "{name}");
        // A check that ends before the search names no engine.
        assert_eq!(default["engine"], core["engine"], "{name}");
        assert_ne!(default["engine"], "reference", "{name}");
        assert!(default.get("engine_fallback").is_none(), "{name}");
        assert!(default.get("engine_requested").is_none(), "{name}");
        if default["verdict"] == "unsupported" {
            assert_eq!(default["exit"], 3, "{name}");
            assert!(
                default["message"].as_str().is_some_and(|m| !m.is_empty()),
                "{name}: unnamed refusal"
            );
            refused += 1;
        } else if default["engine"] == "core" {
            on_core += 1;
        }
        let human = default["human"].as_str().unwrap_or_default();
        assert!(!human.contains("requested engine"), "{name}: {human}");
        assert!(!human.contains("engine auto"), "{name}: {human}");
    }
    assert!(on_core >= 120, "only {on_core} runs on the core");
    // Refusals stay covered as the core grows.
    assert!(refused >= 1, "no named refusal");
}

/// Exact storage executes on the core and preserves reference observables.
#[test]
fn exact_storage_runs_on_the_core() {
    let spec = repo().join("crates/dive-api/tests/fixtures/core-m0/Mix.tla");
    let mut req = request(&spec);
    req.store = dive_api::Store::Exact;
    let core = run(&req);
    let default = run_default(&req);
    let reference = run(&req);
    agreed::check_eq(
        AGREED,
        "exact_storage_runs_on_the_core/0",
        &(observed(&core)),
        &(observed(&reference)),
    );
    agreed::check_eq(
        AGREED,
        "exact_storage_runs_on_the_core/1",
        &(observed(&default)),
        &(observed(&reference)),
    );
    assert_eq!(default["engine"], "core");
    assert_eq!(default["options"]["store"], "exact");
}

/// `Gen` and `Guess` have placeholder bodies in `Apalache.tla` (D-064): the
/// default profile refuses them by name instead of evaluating the body.
#[test]
fn apalache_placeholders_are_refused_by_default_and_kept_under_compat() {
    let dir = std::env::temp_dir().join(format!("dive-apalache-gen-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    std::fs::write(
        dir.join("Apalache.tla"),
        "---- MODULE Apalache ----\nGen(n) == {}\nGuess(S) == CHOOSE x \\in S : TRUE\n====\n",
    )
    .expect("module");
    let spec = dir.join("UsesGen.tla");
    for (header, init, cfg_extra, refused) in [
        (
            "EXTENDS Integers, Apalache",
            "s = Gen(2)",
            "",
            Some("Apalache!Gen"),
        ),
        (
            "EXTENDS Integers, Apalache",
            "s \\in Gen(2)",
            "",
            Some("Apalache!Gen"),
        ),
        (
            "EXTENDS Integers\nA == INSTANCE Apalache",
            "s = A!Gen(2)",
            "",
            Some("Apalache!Gen"),
        ),
        (
            "EXTENDS Integers, Apalache",
            "s = Guess({{}})",
            "",
            Some("Apalache!Guess"),
        ),
        // A cfg that replaces the operator gives it a meaning of its own.
        (
            "EXTENDS Integers, Apalache\nMine(n) == {}",
            "s = Gen(2)",
            "CONSTANT Gen <- Mine\n",
            None,
        ),
    ] {
        std::fs::write(
            &spec,
            format!(
                "---- MODULE UsesGen ----\n{header}\nVARIABLE s\nInit == {init}\nNext == UNCHANGED s\nInv == TRUE\n====\n"
            ),
        )
        .expect("spec");
        std::fs::write(
            spec.with_extension("cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{cfg_extra}"),
        )
        .expect("config");
        let default = run(&request(&spec));
        match refused {
            Some(name) => {
                assert_eq!(default["verdict"], "unsupported", "{init}: {default}");
                assert!(
                    default["message"]
                        .as_str()
                        .is_some_and(|m| m.contains(name)),
                    "{init}: {default}"
                );
            }
            None => assert_eq!(default["verdict"], "success", "{init}: {default}"),
        }
        let mut req = request(&spec);
        req.compat_tlc = true;
        let compat = run(&req);
        assert_eq!(compat["verdict"], "success", "{init}: {compat}");
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}

/// D-065: the counterexample includes the violating successor however wide
/// the next-state choice is; TLC prints the initial state alone.
#[test]
fn a_wide_successor_violation_prints_both_states() {
    let spec = repo().join(
        "conformance/corpus/interval-streaming/specifications/WideIntervalNext/WideIntervalNext.tla",
    );
    for compat_tlc in [false, true] {
        let mut req = request(&spec);
        req.compat_tlc = compat_tlc;
        let report = run(&req);
        assert_eq!(report["verdict"], "invariant-violation", "{report}");
        let human = report["human"].as_str().unwrap_or_default();
        assert!(
            human.contains("x = -1") && human.contains("x = 0"),
            "{human}"
        );
    }
}
