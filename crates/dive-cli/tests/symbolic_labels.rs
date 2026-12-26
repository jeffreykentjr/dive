//! Split labels reconstructed from concrete symbolic steps must replay.

use serde_json::Value;
use std::path::Path;
use std::process::{Command, Output};

type Checked = Result<(), Box<dyn std::error::Error>>;

fn dive(dir: &Path, args: &[&str]) -> std::io::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(dir)
        .env_remove("DIVE_COMPAT")
        .args(args)
        .output()
}

const MODULE: &str = r"---- MODULE Labels ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Move(i) == x = i - 1 /\ x' = i
Reset == x = 2 /\ x' = 0
Next == Reset \/ (\E i \in 1..2 : Move(i))
TypeOK == x \in 0..2
Bound == x < 2
====
";

#[test]
fn split_names_and_bound_parameters_follow_the_actual_edge() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-symbolic-labels-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Labels.tla"), MODULE)?;
    std::fs::write(
        dir.join("Labels.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Bound\n",
    )?;
    for strategy in [
        &["symbolic"][..],
        &["compiled"],
        &["symbolic-path", "--path-bound", "3"],
        &["symbolic", "--property-proof", "Bound"],
        &["symbolic", "--compat=tlc"],
    ] {
        let args = [
            &["check", "Labels.tla", "--strategy"][..],
            strategy,
            &["--trace", "trace.json"],
        ]
        .concat();
        let out = dive(&dir, &args)?;
        assert_eq!(out.status.code(), Some(12), "{args:?} {out:?}");
        let path = dir.join("trace.json");
        let mut trace: Value = serde_json::from_slice(&std::fs::read(&path)?)?;
        let states = trace["states"].as_array().ok_or("missing states")?;
        assert_eq!(states.len(), 3);
        assert!(states[0]["action"].is_null());
        for (i, state) in states.iter().enumerate().skip(1) {
            let action = &state["action"];
            assert_eq!(action["name"], "Move", "{args:?}: {trace}");
            assert!(
                action["location"]
                    .as_str()
                    .is_some_and(|s| s.contains(&format!("Move({i})"))),
                "{action}"
            );
            if strategy == ["symbolic"] || action["parameters"].is_object() {
                assert_eq!(action["parameters"]["i"], i, "{action}");
            }
        }
        let replay = [
            "validate-trace",
            "Labels.tla",
            "--trace",
            "trace.json",
            "--output",
            "json",
        ];
        let pass = dive(&dir, &replay)?;
        assert!(pass.status.success(), "{pass:?}");
        trace["states"][1]["action"]["name"] = Value::from("Reset");
        std::fs::write(path, trace.to_string())?;
        let fail = dive(&dir, &replay)?;
        assert!(!fail.status.success(), "{fail:?}");
        assert!(String::from_utf8(fail.stdout)?.contains("Reset"));
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
