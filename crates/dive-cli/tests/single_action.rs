//! A preparation is checked for enabledness and a successor for the assertion.

use std::process::Command;

use serde_json::{Value, json};

const SPEC: &str = r"---- MODULE One ----
EXTENDS Naturals
VARIABLE x
Prepare == x = 0
Two == x \in 0..1
Move == x = 0 /\ x' = x + 1
Skip == UNCHANGED x
Either == x' = 1 \/ x' = 2
OnlyOne == x = 1
Positive == x > 0
DefinedAfter == 1 \div x = 1
BadAfter == 1 \div x = 0
ErrorAfter == 1 \div (1 - x) = 0
Missing == FALSE /\ x = 0
Always == TRUE
Never == 1 + 1 = 3
Number == 5
Undefined == 1 \div 0 = 1
BadStep == x' = 1 \div x
====";

#[test]
fn exactly_one_step_with_independent_replay() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-command-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("One.tla"), SPEC)?;
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&dir)
            .env_remove("DIVE_COMPAT")
            .args(args)
            .output()
    };
    for (before, action, assertion, code, verdict) in [
        ("Prepare", "Move", "Positive", 0, "success"),
        ("Prepare", "Move", "DefinedAfter", 0, "success"),
        ("Prepare", "Either", "Positive", 0, "success"),
        ("Prepare", "Either", "OnlyOne", 12, "assertion-violation"),
        ("Prepare", "Skip", "Positive", 12, "assertion-violation"),
        ("Prepare", "Move", "BadAfter", 12, "assertion-violation"),
        ("Two", "Move", "Positive", 11, "deadlock"),
        ("Prepare", "Move", "ErrorAfter", 3, "unsupported"),
        ("Missing", "Move", "Positive", 3, "unsupported"),
        ("Prepare", "Move", "Always", 0, "success"),
        ("Prepare", "Skip", "Always", 0, "success"),
        ("Two", "Move", "Always", 11, "deadlock"),
        ("Missing", "Move", "Always", 3, "unsupported"),
        ("Prepare", "BadStep", "Always", 3, "unsupported"),
        ("Prepare", "Move", "Never", 12, "assertion-violation"),
        ("Prepare", "Skip", "Never", 12, "assertion-violation"),
        ("Two", "Move", "Never", 11, "deadlock"),
        ("Missing", "Move", "Never", 3, "unsupported"),
        ("Prepare", "BadStep", "Never", 3, "unsupported"),
        ("Prepare", "Move", "TRUE", 0, "success"),
        ("Two", "Move", "TRUE", 11, "deadlock"),
        ("Missing", "Move", "TRUE", 3, "unsupported"),
        ("Prepare", "BadStep", "TRUE", 3, "unsupported"),
        ("Prepare", "Move", "FALSE", 12, "assertion-violation"),
        ("Prepare", "Skip", "FALSE", 12, "assertion-violation"),
        ("Two", "Move", "FALSE", 11, "deadlock"),
        ("Missing", "Move", "FALSE", 3, "unsupported"),
        ("Prepare", "BadStep", "FALSE", 3, "unsupported"),
        ("Prepare", "Move", "Number", 3, "unsupported"),
        ("Prepare", "Move", "Undefined", 3, "unsupported"),
    ] {
        let out = run(&[
            "test", "One.tla", before, action, assertion, "--output", "json",
        ])?;
        assert_eq!(
            out.status.code(),
            Some(code),
            "{before} {action} {assertion}: {out:?}"
        );
        let value: Value = serde_json::from_slice(&out.stdout)?;
        assert_eq!(value["verdict"], verdict, "{value}");
        if matches!(code, 11 | 12) {
            assert_eq!(value["trace_validated"], true);
            let trace = &value["counterexample"]["trace"];
            assert_eq!(
                trace["states"].as_array().ok_or("states")?.len(),
                if code == 11 { 1 } else { 2 }
            );
            if action == "Either" {
                assert_eq!(trace["states"][1]["values"], json!({"x":2}));
            }
        } else {
            assert!(value.get("counterexample").is_none());
        }
    }
    std::fs::write(dir.join("One.cfg"), "INIT Prepare\nNEXT Either\n")?;
    let witness = run(&[
        "test",
        "One.tla",
        "Prepare",
        "Either",
        "OnlyOne",
        "--trace",
        "failed.json",
        "--compat=tlc",
    ])?;
    assert_eq!(witness.status.code(), Some(12), "{witness:?}");
    let replay = run(&[
        "validate-trace",
        "One.tla",
        "--trace",
        "failed.json",
        "--eval",
        "OnlyOne",
        "--output",
        "json",
        "--compat=tlc",
    ])?;
    assert!(replay.status.success(), "{replay:?}");
    let value: Value = serde_json::from_slice(&replay.stdout)?;
    assert_eq!(value["evaluations"][1]["OnlyOne"], false);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn single_action_keeps_assignments_and_rejects_unrelated_roles()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-test-options-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(
        dir.join("Options.tla"),
        r#"---- MODULE Options ----
EXTENDS Naturals, TLC
CONSTANT N
VARIABLE x
Start == x = 0
Take == x' = N
Goal == x = 2
Above == x > 0
Delegated == TRUE
Indirect == Delegated /\ Above
PrintValue == PrintT(x)
Live == TLCGet("level") > x
All == \A i \in 0..x : i <= x
UsingLet == LET V == x + 1 IN V > x
FalseAll == \A i \in 0..x : i < x
FalseLet == LET V == x + 1 IN V < x
===="#,
    )?;
    let run = |assertion: &str, cfg: &str| {
        std::fs::write(dir.join("Values.cfg"), cfg)?;
        Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&dir)
            .env_remove("DIVE_COMPAT")
            .args([
                "test",
                "Options.tla",
                "Start",
                "Take",
                assertion,
                "--config",
                "Values.cfg",
                "--output",
                "json",
            ])
            .output()
    };
    let two = "CONSTANT N = 2\n";
    let one = "CONSTANT N = 1\n";
    let bad = run("Goal", one)?;
    assert_eq!(bad.status.code(), Some(12), "{bad:?}");
    let value: Value = serde_json::from_slice(&bad.stdout)?;
    assert_eq!(value["trace_validated"], true);
    for name in ["All", "UsingLet"] {
        let out = run(name, two)?;
        assert!(out.status.success(), "{name}: {out:?}");
    }
    for name in ["FalseAll", "FalseLet"] {
        let out = run(name, two)?;
        assert_eq!(out.status.code(), Some(12), "{name}: {out:?}");
        let row: Value = serde_json::from_slice(&out.stdout)?;
        assert_eq!(row["trace_validated"], true);
    }
    let good = run("Goal", two)?;
    assert!(good.status.success(), "{good:?}");
    let redirected = run("Goal", "CONSTANT N = 1\nCONSTANT Goal <- Above\n")?;
    assert!(redirected.status.success(), "{redirected:?}");
    for assertion in ["Live", "PrintValue", "Indirect"] {
        let rejected = run(
            assertion,
            "CONSTANT N = 1\nCONSTANT Delegated <- PrintValue\n",
        )?;
        assert_eq!(rejected.status.code(), Some(3), "{assertion}: {rejected:?}");
    }
    for (name, config) in [
        ("Goal", "CONSTANT N = 1\nINIT Start\n"),
        ("Goal", "CONSTANT N = 1\nCHECK_DEADLOCK FALSE\n"),
        ("Goal\nINVARIANT Above", one),
        ("Unknown", one),
    ] {
        let out = run(name, config)?;
        assert_eq!(out.status.code(), Some(1), "{out:?}");
    }
    let path = dir.join("Options.tla");
    let source = std::fs::read_to_string(&path)?;
    std::fs::write(
        path,
        source.replace(
            "====",
            "Starter == PrintT(42)\nCached == Starter /\\ Above\n====",
        ),
    )?;
    let startup = run("Cached", two)?;
    assert_eq!(startup.status.code(), Some(3), "{startup:?}");
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn a_configured_constant_assertion_tests_the_step() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-test-constants-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(
        dir.join("Constants.tla"),
        "---- MODULE Constants ----\nEXTENDS Naturals\nVARIABLE x\nStart == x = 0\n\
         Take == x' = 1\nGoal == x = 1\nAccepted == TRUE\nRefused == FALSE\n====\n",
    )?;
    for (binding, code) in [
        ("Goal = TRUE", 0),
        ("Goal = FALSE", 12),
        ("Goal <- Accepted", 0),
        ("Goal <- Refused", 12),
    ] {
        std::fs::write(dir.join("Values.cfg"), format!("CONSTANT {binding}\n"))?;
        for profile in ["--compat=dive", "--compat=tlc"] {
            let out = Command::new(env!("CARGO_BIN_EXE_dive"))
                .current_dir(&dir)
                .env_remove("DIVE_COMPAT")
                .args(["test", "Constants.tla", "Start", "Take", "Goal"])
                .args(["--config", "Values.cfg", "--output", "json", profile])
                .output()?;
            assert_eq!(out.status.code(), Some(code), "{binding}: {out:?}");
            let value: Value = serde_json::from_slice(&out.stdout)?;
            if code == 12 {
                assert_eq!(value["trace_validated"], true, "{value}");
                assert_eq!(
                    value["counterexample"]["trace"]["states"][1]["values"],
                    json!({"x":1})
                );
            }
        }
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
