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
