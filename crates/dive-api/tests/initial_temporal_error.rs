//! A temporal property `<>S` whose `S` fails on an initial state: TLC reports
//! `GENERAL` (exit 255) with the Init counts ahead of every later ending
//! (#1716, corpus `temporal-init-error-order`).
use crate::refused;

use std::path::{Path, PathBuf};

use dive_api::{CheckRequest, ExitConvention};
use serde_json::Value;

type TestResult = Result<(), Box<dyn std::error::Error>>;

const CORPUS: &str = "temporal-init-error-order";

const SEVERAL: &str = "temporal property errors on several initial states";
const UNORDERED: &str = "a temporal property's error on an initial state that Core cannot place";
const SHAPE: &str = "a temporal property's state predicate that fails on an initial state outside";

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn report(name: &str, tlc: bool, workers: usize) -> Result<Value, Box<dyn std::error::Error>> {
    let result = dive_api::check_file(&CheckRequest {
        file: root().join(format!(
            "conformance/corpus/{CORPUS}/specifications/{name}/{name}.tla"
        )),
        compat_tlc: tlc,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    })?;
    Ok(result.to_json_with_exit_convention(ExitConvention::Tlc))
}

fn golden(name: &str) -> Result<Value, Box<dyn std::error::Error>> {
    Ok(serde_json::from_slice(&std::fs::read(root().join(format!(
        "conformance/golden/tlc-2026.10.06.014338/{CORPUS}/specifications/{name}/{name}.cfg.json"
    )))?)?)
}

#[test]
fn the_initial_error_precedes_deadlock_liveness_and_later_violations() -> TestResult {
    reported(&["NoViol", "ErrFirst", "DeadOther", "LiveViol"])
}

/// An initial state a `CONSTRAINT` excludes is not counted, as in TLC, and the error on a kept one is reported with TLC's counts.
#[test]
fn constraint_excluded_initial_states_are_skipped() -> TestResult {
    reported(&["ConsDead", "ConsInv", "ConsOnly"])
}

/// Errors on several initial states or in several properties, an error the
/// walk cannot place in TLC's enumeration of Init, a non-Boolean `S`, and a
/// failing state predicate in a shape other than `<>S` are refused by name,
/// never reported with the check's own ending.
#[test]
fn errors_core_does_not_order_are_refused_under_compat() -> TestResult {
    for (name, feature) in [
        ("TwoPropsSame", SEVERAL),
        ("BigDead", UNORDERED),
        ("NonBool", SHAPE),
        ("OpArgs", SHAPE),
        ("Inst", SHAPE),
        ("LeadsTo", SHAPE),
        ("WfImplies", SHAPE),
    ] {
        // TLC reports the error.
        assert_eq!(golden(name)?["result"]["exit_code"], 255, "{name}");
        for tlc in [false, true] {
            for workers in [1, 4] {
                let actual = report(name, tlc, workers)?;
                let exit = u8::try_from(actual["exit_code"].as_u64().unwrap_or(255))?;
                match name {
                    _ if tlc => refused::assert_refused(&actual, exit, feature),
                    // The default profile reports the ending of the search.
                    "BigDead" | "OpArgs" | "Inst" | "LeadsTo" | "WfImplies" => {
                        let ending = if name == "WfImplies" {
                            "invariant-violation"
                        } else {
                            "deadlock"
                        };
                        assert_eq!(actual["verdict"], ending, "{actual}");
                        assert_eq!(actual["counterexample"]["validation"], "valid", "{actual}");
                    }
                    // A label that is not a Boolean.
                    "NonBool" => refused::assert_refused(&actual, exit, "liveness atom"),
                    // It finds the error while it labels the states.
                    _ => refused::assert_error_with_trace(&actual, "temporal-state", ""),
                }
            }
        }
    }
    Ok(())
}

/// Errors on several initial states (exit 75 in TLC, which the harness keeps
/// no golden for) are refused by name.
#[test]
fn errors_on_several_initial_states_are_refused_under_compat() -> TestResult {
    let dir = std::env::temp_dir().join(format!("dive-1729-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    for (name, properties, defs) in [
        (
            "MultiErr",
            "PROPERTY Live",
            "Init == x \\in {0, 1, 2}\nLive == <>(x < 2 => 1 \\div (x - x) = 0)",
        ),
        (
            "TwoProps",
            "PROPERTIES P0 P1",
            "Init == x \\in {0, 1}\nP0 == <>(x = 0 => 1 \\div x = 0)\nP1 == <>(x = 1 => 1 \\div (x - 1) = 0)",
        ),
    ] {
        let file = dir.join(format!("{name}.tla"));
        std::fs::write(
            &file,
            format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n{defs}\nNext == x' = x\nSpec == Init /\\ [][Next]_x\n====\n"
            ),
        )?;
        std::fs::write(
            file.with_extension("cfg"),
            format!("SPECIFICATION Spec\n{properties}\n"),
        )?;
        for tlc in [false, true] {
            for workers in [1, 4] {
                let actual = dive_api::check_file(&CheckRequest {
                    file: file.clone(),
                    compat_tlc: tlc,
                    workers: Some(workers),
                    seed: Some(0),
                    fp: Some(0),
                    ..CheckRequest::default()
                })?
                .to_json_with_exit_convention(ExitConvention::Tlc);
                let exit = u8::try_from(actual["exit_code"].as_u64().unwrap_or(255))?;
                if tlc {
                    refused::assert_refused(&actual, exit, SEVERAL);
                } else {
                    refused::assert_error_with_trace(
                        &actual,
                        "temporal-state",
                        "TLC_MODULE_DIVISION_BY_ZERO",
                    );
                    assert_eq!(actual["counterexample"]["length"], 1, "{actual}");
                }
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

/// TLC checks the invariants on an initial state that a `CONSTRAINT` excludes,
/// and stops there: `x = 2`, where `Live` is undefined, is not enumerated.
#[test]
fn an_excluded_initial_state_that_violates_an_invariant_ends_init() -> TestResult {
    let dir = std::env::temp_dir().join(format!("dive-excluded-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Excluded.tla");
    std::fs::write(
        &file,
        "---- MODULE Excluded ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 1, 2}\n\
         Next == x' = x\nCon == x # 1\nInv == x # 1\n\
         Live == <>(x = 2 => 1 \\div (x - 2) = 0)\nSpec == Init /\\ [][Next]_x\n====\n",
    )?;
    std::fs::write(
        file.with_extension("cfg"),
        "SPECIFICATION Spec\nCONSTRAINT Con\nINVARIANT Inv\nPROPERTY Live\n",
    )?;
    for tlc in [false, true] {
        let actual = dive_api::check_file(&CheckRequest {
            file: file.clone(),
            compat_tlc: tlc,
            workers: Some(1),
            ..CheckRequest::default()
        })?
        .to_json_with_exit_convention(ExitConvention::Tlc);
        assert_eq!(actual["exit_code"], 12, "{actual}");
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

fn reported(names: &[&str]) -> TestResult {
    for &name in names {
        let expected = golden(name)?;
        let expected = &expected["result"];
        assert_eq!(expected["verdict_code"], 1000, "{name}");
        for tlc in [false, true] {
            for workers in [1, 4] {
                let actual = report(name, tlc, workers)?;
                let at = format!("{name}/tlc={tlc}/w{workers}");
                assert_eq!(actual["verdict"], "evaluation-error", "{at}: {actual}");
                assert_eq!(actual["error_site"], "temporal-initial-state", "{at}");
                assert_eq!(actual["tlc"]["code"], 1000, "{at}");
                assert_eq!(actual["tlc"]["name"], "GENERAL", "{at}");
                assert_eq!(actual["tlc"]["exit_status"], expected["exit_code"], "{at}");
                assert_eq!(actual["tlc"]["verified"], true, "{at}");
                assert!(actual["counterexample"].is_null(), "{at}");
                assert!(actual["diagnostic_witness"].is_null(), "{at}");
                assert_eq!(actual["error_witness"]["version"], 9, "{at}");
                for (field, oracle) in [
                    ("distinct", "distinct_states"),
                    ("generated", "states_generated"),
                    ("left_on_queue", "states_left_on_queue"),
                    ("depth", "depth"),
                ] {
                    assert_eq!(
                        actual["statistics"][field], expected["counts"][oracle],
                        "{at}/{field}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn an_earlier_invariant_violation_still_wins() -> TestResult {
    let expected = golden("InvOther")?;
    assert_eq!(expected["result"]["verdict_code"], 2107);
    for tlc in [false, true] {
        let actual = report("InvOther", tlc, 1)?;
        assert_eq!(actual["verdict"], "invariant-violation", "{actual}");
        assert_eq!(actual["property"], "Inv");
    }
    Ok(())
}

/// The report on `module` with `config`, under both profiles at 1 and 4 workers.
fn reports(module: &str, config: &str) -> Result<Vec<Value>, Box<dyn std::error::Error>> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-initial-violation-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("M.tla");
    std::fs::write(&file, format!("---- MODULE M ----\n{module}\n====\n"))?;
    std::fs::write(file.with_extension("cfg"), config)?;
    let mut found = Vec::new();
    for compat_tlc in [false, true] {
        for workers in [1, 4] {
            let report = dive_api::check_file(&CheckRequest {
                file: file.clone(),
                compat_tlc,
                workers: Some(workers),
                seed: Some(0),
                fp: Some(0),
                ..CheckRequest::default()
            })?;
            let mut json = report.to_json_with_exit_convention(ExitConvention::Tlc);
            json["human"] = report.render_human().into();
            found.push(json);
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(found)
}

/// TLC's error with the initial state `x = state`, which violates `name`.
fn carries(actual: &Value, kind: &str, name: &str, state: i64, at: &str) {
    assert_eq!(actual["exit_code"], 255, "{at}: {actual}");
    assert_eq!(actual["verdict"], "evaluation-error", "{at}");
    assert_eq!(actual["error_site"], "temporal-initial-state", "{at}");
    assert_eq!(actual["tlc"]["name"], "GENERAL", "{at}");
    assert_eq!(actual["tlc"]["verified"], true, "{at}");
    assert_eq!(actual["error_witness"]["version"], 9, "{at}");
    let word = &actual["counterexample"];
    assert_eq!(word["validation"], "valid", "{at}: {actual}");
    assert_eq!(word["length"], 1, "{at}");
    assert_eq!(word["states"][0]["values"]["x"], state, "{at}");
    assert_eq!(word["trace"]["ending"]["kind"], kind, "{at}");
    assert_eq!(word["trace"]["ending"]["name"], name, "{at}");
}

/// TLC reports the error and prints the initial state that violates `Inv`.
#[test]
fn an_error_behind_an_initial_violation_carries_the_violating_state() -> TestResult {
    for (name, state) in [("InvSame", 0), ("InvLater", 1)] {
        let expected = &golden(name)?["result"];
        assert_eq!(expected["verdict_code"], 1000);
        assert_eq!(
            expected["trace"]["steps"][0]["state"],
            format!("x = {state}")
        );
        for tlc in [false, true] {
            for workers in [1, 4] {
                let actual = report(name, tlc, workers)?;
                let at = format!("{name}/tlc={tlc}/w{workers}");
                carries(&actual, "invariant", "Inv", state, &at);
                for (field, oracle) in [
                    ("distinct", "distinct_states"),
                    ("generated", "states_generated"),
                    ("left_on_queue", "states_left_on_queue"),
                    ("depth", "depth"),
                ] {
                    assert_eq!(
                        actual["statistics"][field], expected["counts"][oracle],
                        "{at}/{field}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// TLC ends with exit 255 for every kind of error. One its evaluator raises
/// itself, such as a function applied outside its domain, it reports with the
/// state it is on. In both cases it prints a violating state too.
#[test]
fn every_error_of_an_eventuality_on_an_initial_state_is_reported() -> TestResult {
    for (name, class, state, violates) in [
        ("HeadEmpty", "TLC_MODULE_APPLY_EMPTY_SEQ", None, false),
        ("HeadInv", "TLC_MODULE_APPLY_EMPTY_SEQ", None, true),
        ("FcnDomain", "GENERAL", Some(0), false),
        ("FcnInv", "GENERAL", Some(0), true),
        ("RecField", "GENERAL", Some(0), false),
    ] {
        let expected = &golden(name)?["result"];
        assert_eq!(expected["exit_code"], 255, "{name}");
        for tlc in [false, true] {
            for workers in [1, 4] {
                let actual = report(name, tlc, workers)?;
                let at = format!("{name}/tlc={tlc}/w{workers}: {actual}");
                assert_eq!(actual["exit_code"], 255, "{at}");
                assert_eq!(actual["tlc"]["name"], expected["error_class"], "{at}");
                assert_eq!(actual["tlc"]["verified"], true, "{at}");
                let witness = &actual["error_witness"];
                assert_eq!(witness["version"], 9, "{at}");
                assert_eq!(witness["ending"]["ec"], class, "{at}");
                assert_eq!(witness["states"][0]["values"]["x"], 0, "{at}");
                for (field, oracle) in [
                    ("distinct", "distinct_states"),
                    ("generated", "states_generated"),
                    ("depth", "depth"),
                ] {
                    assert_eq!(
                        actual["statistics"][field], expected["counts"][oracle],
                        "{field} {at}"
                    );
                }
                let message = actual["message"].as_str().unwrap_or_default();
                let shown = state.map(|x| format!("While working on the initial state:\nx = {x}"));
                assert_eq!(
                    message.contains("While working on the initial state"),
                    shown.is_some(),
                    "{at}"
                );
                assert!(shown.is_none_or(|text| message.contains(&text)), "{at}");
                let word = &actual["counterexample"];
                assert_eq!(word["validation"] == "valid", violates, "{at}");
                let printed = expected["trace"]["steps"][0]["state"].as_str();
                assert_eq!(printed, violates.then_some("x = 1"), "{at}");
                if violates {
                    assert_eq!(word["states"][0]["values"]["x"], 1, "{at}");
                }
            }
        }
    }
    Ok(())
}

/// TLA+ does not say whether `0 = "a"`, so in the default profile the error is
/// dive's own (D-062), and its class is not claimed to be TLC's.
#[test]
fn an_unspecified_value_on_an_initial_state_is_not_tlcs_class() -> TestResult {
    let module = "EXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 1}\nNext == x' = x\n\
         Spec == Init /\\ [][Next]_x\nLive == <>(x = 0 => x = \"a\")";
    for (index, actual) in reports(module, "SPECIFICATION Spec\nPROPERTY Live\n")?
        .iter()
        .enumerate()
    {
        let tlc = index >= 2;
        assert_eq!(actual["exit_code"], 255, "{actual}");
        assert_eq!(actual["tlc"]["name"], "TLC_INITIAL_STATE", "{actual}");
        assert_eq!(actual["tlc"]["verified"], tlc, "{actual}");
        assert_eq!(actual["error_witness"]["ending"]["ec"], "GENERAL");
        let message = actual["message"].as_str().unwrap_or_default();
        assert_eq!(message.contains("unspecified-value: "), !tlc, "{actual}");
    }
    Ok(())
}

/// The state is TLC's: the first that violates a predicate, and the first
/// predicate it violates. The exits and states are the pinned TLC's.
#[test]
fn the_first_violated_predicate_is_named() -> TestResult {
    const UNDEFINED: &str = "<>(x = 0 => 1 \\div x = 0)";
    for (property, config, kind, name) in [
        (
            UNDEFINED.to_owned(),
            "INVARIANT Low Inv",
            "invariant",
            "Low",
        ),
        (
            UNDEFINED.to_owned(),
            "INVARIANT Inv Low",
            "invariant",
            "Inv",
        ),
        // TLC checks the invariants on a state the constraint excludes.
        (
            UNDEFINED.to_owned(),
            "CONSTRAINT Inv\nINVARIANT Inv",
            "invariant",
            "Inv",
        ),
        // `Inv` is a part of the property that only the initial states must satisfy.
        (format!("{UNDEFINED} /\\ Inv"), "", "property", "Inv"),
    ] {
        let module = format!(
            "EXTENDS Naturals\nVARIABLE x\nInit == x \\in {{0, 1, 2}}\nNext == x' = x\n\
             Spec == Init /\\ [][Next]_x\nInv == x # 1\nLow == x < 1\nLive == {property}"
        );
        let config = format!("SPECIFICATION Spec\n{config}\nPROPERTY Live\n");
        for actual in reports(&module, &config)? {
            let at = format!("{property} {config}");
            carries(&actual, kind, name, 1, &at);
            let human = actual["human"].as_str().unwrap_or_default();
            let word = if kind == "invariant" {
                "Invariant"
            } else {
                "Property"
            };
            assert!(
                human.contains(&format!(
                    "The second argument of \\div is 0.\n@!@!@ENDMSG 2179 @!@!@\nError: {word} {name} is violated by the initial state:\nx = 1\n"
                )),
                "{at}: {human}"
            );
        }
    }
    Ok(())
}

/// TLC orders the strings of a module by where they first appear, so which
/// state comes first is not known. Errors on two states end TLC with exit 75.
#[test]
fn an_unknown_order_beside_an_initial_violation_is_refused_under_compat() -> TestResult {
    let config = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Live\n";
    for (module, feature) in [
        (
            "EXTENDS Naturals\nVARIABLE x\nInit == \\E v \\in {\"a\", \"b\"} : x = IF v = \"a\" THEN 0 ELSE 1\n\
             Next == x' = x\nSpec == Init /\\ [][Next]_x\nInv == x # 1\nLive == <>(1 \\div x = 1)",
            dive_runtime::capture::INITIAL_TEMPORAL_BEHIND_VIOLATION,
        ),
        (
            "EXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 1, 2}\n\
             Next == x' = x\nSpec == Init /\\ [][Next]_x\nInv == x # 2\nLive == <>(1 \\div (x - x) = 1)",
            SEVERAL,
        ),
    ] {
        for actual in reports(module, config)? {
            let exit = u8::try_from(actual["exit_code"].as_u64().unwrap_or(255))?;
            if actual["options"]["profile"] == "tlc" {
                refused::assert_refused(&actual, exit, feature);
            } else {
                assert_eq!(actual["verdict"], "invariant-violation", "{actual}");
                assert_eq!(actual["counterexample"]["validation"], "valid", "{actual}");
            }
        }
    }
    Ok(())
}
