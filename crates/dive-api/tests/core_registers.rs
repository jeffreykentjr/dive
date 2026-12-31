//! `TLCSet` and `TLCGet` on the new core (`docs/developer/core/03-value-model.md`
//! §6.2). The core reads and writes the reference evaluator's registers,
//! which the `ASSUME`s wrote, in TLC's order with one worker, and reads
//! `TLCGet("level")` from the engine: 0 in `Init`, the checked state's
//! level in state checks, the expanded state's in the next-state relation
//! and action checks.
//!
//! The `Rg*` fixtures (`tests/fixtures/core-lib`) give the agreed result
//! (`support/agreed.rs`) in both profiles at 1 and 4 workers, and the pinned
//! TLC's counts and printed lines. The `Tm*` fixtures in `tests/fixtures/checker` give
//! the agreed result or a named refusal.
#![allow(clippy::expect_used, clippy::panic, reason = "test fixtures")]
use crate::{agreed, tlc_runs};
const AGREED: &str = include_str!("fixtures/agreed/core_registers.json");

use std::path::{Path, PathBuf};

use dive_api::{CheckRequest, check_file};
use serde_json::Value;

const ORACLE: &str = "tlc-2026.10.06.014338";

/// The `Tm*` fixtures the core refuses, with a word its refusal contains.
const REFUSED: &[(&str, &str)] = &[
    ("TmExit", "TLCSet(\"exit\")"),
    ("TmExitInit", "TLCSet(\"exit\")"),
    ("TmRandom", "ASSUMEs drew"),
    (
        "TmRegisters",
        "TLCSet or TLCGet in a run that does not end in success",
    ),
    (
        "TmRegistersAll",
        "TLCSet or TLCGet in a run that does not end in success",
    ),
];

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn specs(dir: &str, prefix: &str) -> Vec<(String, PathBuf)> {
    let root = repo().join(dir).join("specs");
    let mut out: Vec<_> = std::fs::read_dir(root)
        .expect("fixture directory")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.is_dir())
        .filter_map(|p| {
            let name = p.file_name()?.to_str()?.to_owned();
            name.starts_with(prefix)
                .then(|| (name.clone(), p.join(format!("{name}.tla"))))
        })
        .collect();
    out.sort();
    out
}

fn run(spec: &Path, compat_tlc: bool, workers: usize) -> Value {
    let report = check_file(&CheckRequest {
        config: Some(spec.with_extension("cfg")),
        file: spec.to_path_buf(),
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    })
    .expect("check runs");
    let mut j = report.to_json();
    j["exit"] = Value::from(report.exit_code());
    j
}

fn observed(v: &Value) -> Value {
    serde_json::json!({
        "verdict": v["verdict"],
        "property": v["property"],
        "message": v["message"],
        "generated": v["statistics"]["generated"],
        "distinct": v["statistics"]["distinct"],
        "depth": v["statistics"]["depth"],
        "queue": v["statistics"]["left_on_queue"],
        "exit": v["exit"],
        "output": v["output"],
        "trace": v["counterexample"]["states"],
    })
}

/// TLC's printed lines: the transcript's lines outside its tool-mode
/// messages, after SANY's output.
fn tlc_printed(transcript: &Path) -> Vec<String> {
    let text = tlc_runs::read_to_string(transcript).expect("transcript");
    let mut out = Vec::new();
    let mut in_message = false;
    let mut started = false;
    for line in text.lines() {
        if line.starts_with("@!@!@STARTMSG") {
            in_message = true;
        } else if line.starts_with("@!@!@ENDMSG") {
            in_message = false;
        } else if line.starts_with("Linting of module") {
            started = true;
        } else if started && !in_message {
            out.push(line.to_owned());
        }
    }
    out
}

fn tlc_counts(transcript: &Path) -> Option<(u64, u64)> {
    let text = std::fs::read_to_string(transcript).ok()?;
    text.lines()
        .filter_map(|l| {
            let (g, rest) = l.split_once(" states generated, ")?;
            let (d, _) = rest.split_once(" distinct states found, ")?;
            let n = |s: &str| s.replace(',', "").parse::<u64>().ok();
            Some((n(g)?, n(d)?))
        })
        .next_back()
}

#[test]
fn registers_match_the_reference_engine_and_tlc() {
    let root = repo().join("crates/dive-api/tests/fixtures/core-lib");
    let fixtures = specs("crates/dive-api/tests/fixtures/core-lib", "Rg");
    assert!(fixtures.len() >= 4, "{fixtures:?}");
    for (name, spec) in fixtures {
        let transcript = root.join(ORACLE).join(format!("{name}.stdout"));
        for compat in [false, true] {
            let at = format!("{name} compat={compat}");
            let core = run(&spec, compat, 1);
            assert_eq!(core["engine"], "core", "{at}");
            let reference = run(&spec, compat, 1);
            agreed::check_eq(
                AGREED,
                "registers_match_the_reference_engine_and_tlc/0",
                &(observed(&core)),
                &(observed(&reference)),
            );
            let four = run(&spec, compat, 4);
            assert_eq!(observed(&four), observed(&core), "{at} at 4 workers");
            assert_eq!(four["options"]["workers"]["used"], 1, "{at}: {four:#}");
            let (g, d) = tlc_counts(&transcript).expect("TLC counts");
            assert_eq!(
                (
                    core["statistics"]["generated"].as_u64(),
                    core["statistics"]["distinct"].as_u64()
                ),
                (Some(g), Some(d)),
                "{at} against TLC"
            );
            if core["verdict"] == "success" {
                let printed: Vec<String> = core["output"]
                    .as_array()
                    .expect("output")
                    .iter()
                    .flat_map(|l| {
                        l.as_str()
                            .unwrap_or("")
                            .lines()
                            .map(str::to_owned)
                            .collect::<Vec<_>>()
                    })
                    .collect();
                assert_eq!(printed, tlc_printed(&transcript), "{at}");
            }
        }
    }
}

#[test]
fn tlc_module_fixtures_match_or_are_refused() {
    for (name, spec) in specs("crates/dive-api/tests/fixtures/checker/tlc-module", "Tm") {
        if name == PRINTED_ONCE {
            continue;
        }
        for compat in [false, true] {
            let at = format!("{name} compat={compat}");
            let core = run(&spec, compat, 1);
            if let Some((_, word)) = REFUSED.iter().find(|(n, _)| *n == name) {
                assert_eq!(core["verdict"], "unsupported", "{at}: {core:#}");
                assert!(
                    core["message"].as_str().is_some_and(|m| m.contains(word)),
                    "{at}: {core:#}"
                );
                continue;
            }
            let reference = run(&spec, compat, 1);
            agreed::check_eq(
                AGREED,
                "tlc_module_fixtures_match_or_are_refused/0",
                &(observed(&core)),
                &(observed(&reference)),
            );
        }
    }
}

/// A deadlock that TLC and Core report. TLC prints the lines of the trace
/// again while it rebuilds it, and Core does not (D-090).
const PRINTED_ONCE: &str = "TmLevel";

#[test]
fn a_deadlock_prints_each_line_once_with_the_level_of_the_search() {
    let dir = "crates/dive-api/tests/fixtures/checker/tlc-module";
    let spec = repo().join(format!("{dir}/specs/{PRINTED_ONCE}/{PRINTED_ONCE}.tla"));
    let transcript = repo().join(format!("{dir}/{ORACLE}/{PRINTED_ONCE}.stdout"));
    let printed = tlc_printed(&transcript);
    for compat in [false, true] {
        for workers in [1, 4] {
            let core = run(&spec, compat, workers);
            assert_eq!(core["verdict"], "deadlock", "{core:#}");
            assert_eq!(core["counterexample"]["length"], 4, "{core:#}");
            let lines = core["output"].as_array().expect("output");
            assert!(lines.len() > 12 && lines.len() < printed.len(), "{core:#}");
            assert_eq!(*lines, printed[..lines.len()], "{core:#}");
        }
    }
}

/// A violation in a run that reads integer registers the `ASSUME`s wrote
/// only in `Init`: TLC reads the same values again while it rebuilds the
/// trace, and the independent validator reads them too, so Core reports its
/// result (the `P5TLCGetSet` probe: `Inv` fails at depth 4 after 4 distinct
/// states, pinned TLC). A read in `Next` keeps the refusal: the validator
/// cannot read registers there.
#[test]
fn a_violation_reading_start_up_registers_is_reported_and_validated() {
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
    let dir = std::env::temp_dir().join(format!("dive-core-registers-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    let spec = dir.join("ReadOnly.tla");
    let source = "---- MODULE ReadOnly ----\nEXTENDS Naturals, TLC\nASSUME TLCSet(1, 42)\n\
         VARIABLE x\nInit == x = 0 /\\ TLCGet(1) = 42\nNext == x' = (x + 1) % 10\n\
         Inv == TLCGet(\"level\") < 4\n====\n";
    let config = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    std::fs::write(&spec, source).expect("module");
    std::fs::write(spec.with_extension("cfg"), config).expect("config");
    let model = SpecModel::from_source("ReadOnly.tla", source, config, &TraceOptions::default())
        .expect("independent model");
    for compat in [false, true] {
        let report = run(&spec, compat, 1);
        assert_eq!(
            report["verdict"], "invariant-violation",
            "{compat}: {report:#}"
        );
        assert_eq!(report["property"], "Inv", "{report:#}");
        assert_eq!(report["statistics"]["distinct"], 4, "{report:#}");
        assert_eq!(report["statistics"]["depth"], 4, "{report:#}");
        let trace = TraceDoc::from_json(&report["counterexample"]["trace"]).expect("trace");
        assert_eq!(trace.states.len(), 4, "{report:#}");
        assert_eq!(model.validate(&trace).validation, Validation::Valid);
    }
    let later = dir.join("ReadInNext.tla");
    std::fs::write(
        &later,
        source
            .replace("ReadOnly", "ReadInNext")
            .replace("% 10\n", "% 10 /\\ TLCGet(1) = 42\n"),
    )
    .expect("module");
    std::fs::write(later.with_extension("cfg"), config).expect("config");
    for compat in [false, true] {
        let report = run(&later, compat, 1);
        assert_eq!(report["verdict"], "unsupported", "{compat}: {report:#}");
        assert!(
            report["message"].as_str().is_some_and(
                |m| m.contains("TLCSet or TLCGet in a run that does not end in success")
            ),
            "{report:#}"
        );
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

/// Register runs whose counterexample the independent validator does not
/// accept keep the named refusal: an `Init` with several candidates that
/// read a register (an invariant, deadlock or action-property ending, under
/// `SYMMETRY` and through an `INSTANCE`), and an evaluation error in `Next`.
/// TLC agrees with Core's verdict on each; the refusal is because the
/// counterexample cannot be validated. A single-candidate `Init` (`Single`)
/// is reported.
#[test]
fn register_counterexamples_the_validator_refuses_keep_the_refusal() {
    const HEAD: &str = "EXTENDS Naturals, TLC\n";
    const REFUSAL: &str = "TLCSet or TLCGet in a run that does not end in success";
    let cases: &[(&str, &str, &str)] = &[
        (
            "RMulti",
            "ASSUME TLCSet(1, 3)\nVARIABLE x, y\nInit == x \\in 0..TLCGet(1) /\\ y = TLCGet(1)\n\
             Next == x' = (x + 1) % 5 /\\ y' = y\nInv == x < 4\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "InitDeep",
            "ASSUME TLCSet(1, 42)\nVARIABLE x\nInit == x \\in {TLCGet(1), 0, 7}\n\
             Next == x < 60 /\\ (x' = x + 1 \\/ x' = x + 2)\nInv == x # 45\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "RMultiDead",
            "ASSUME TLCSet(1, 1)\nVARIABLE x\nInit == x \\in {0, TLCGet(1)}\nNext == x = 0 /\\ x' = 0\n",
            "INIT Init\nNEXT Next\n",
        ),
        (
            "InitActProp",
            "ASSUME TLCSet(1, 42)\nVARIABLE x\nInit == x \\in {TLCGet(1), 0}\n\
             Next == x < 50 /\\ x' = x + 1\nProp == [][x' # 45]_x\n",
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        ),
        (
            "Sym",
            "CONSTANT A\nASSUME TLCSet(1, 2)\nVARIABLE x, y\nInit == x \\in A /\\ y = TLCGet(1)\n\
             Next == y < 5 /\\ y' = y + 1 /\\ UNCHANGED x\nInv == y < 4\nSym == Permutations(A)\n",
            "CONSTANT A = {a1, a2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\n",
        ),
        (
            "Inst",
            "ASSUME TLCSet(1, 42)\nVARIABLE x\nR == INSTANCE RegOps\nInit == x \\in {R!Get, 0}\n\
             Next == x < 50 /\\ x' = x + 1\nInv == x # 45\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "RNextErr",
            "ASSUME TLCSet(1, 42)\nVARIABLE x\nInit == x = 0 /\\ TLCGet(1) = 42\n\
             Next == x' = IF x = 2 THEN 1 \\div 0 ELSE x + 1\n",
            "INIT Init\nNEXT Next\n",
        ),
        (
            "Single",
            "ASSUME TLCSet(1, 42)\nVARIABLE x\nInit == x = TLCGet(1)\n\
             Next == x < 60 /\\ (x' = x + 1 \\/ x' = x + 2)\nInv == x # 45\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
    ];
    let dir = std::env::temp_dir().join(format!("dive-core-register-words-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("private directory");
    std::fs::write(
        dir.join("RegOps.tla"),
        "---- MODULE RegOps ----\nEXTENDS TLC\nGet == TLCGet(1)\n====\n",
    )
    .expect("module");
    for &(name, body, config) in cases {
        let spec = dir.join(format!("{name}.tla"));
        std::fs::write(
            &spec,
            format!("---- MODULE {name} ----\n{HEAD}{body}====\n"),
        )
        .expect("module");
        std::fs::write(spec.with_extension("cfg"), config).expect("config");
        for compat in [false, true] {
            for workers in [1, 4] {
                let report = run(&spec, compat, workers);
                if name == "Single" {
                    assert_eq!(report["verdict"], "invariant-violation", "{report:#}");
                    assert_eq!(report["statistics"]["depth"], 3, "{report:#}");
                    continue;
                }
                assert_eq!(
                    report["verdict"], "unsupported",
                    "{name} {compat} {workers}: {report:#}"
                );
                assert_eq!(report["exit"], 3, "{name}: {report:#}");
                assert!(
                    report["message"]
                        .as_str()
                        .is_some_and(|m| m.contains(REFUSAL)),
                    "{name}: {report:#}"
                );
                assert!(report["counterexample"].is_null(), "{name}: {report:#}");
            }
        }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}
