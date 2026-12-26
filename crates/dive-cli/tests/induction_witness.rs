//! A proof failure must identify a concretely checked premise. It need
//! not be a reachable error in the configured state graph.

use serde_json::Value;
use std::path::Path;
use std::process::{Command, Output};

type Checked = Result<(), Box<dyn std::error::Error>>;

const MODEL: &str = r"---- MODULE Trial ----
EXTENDS Naturals
VARIABLE x
Layout == x \in 0..2
Init == x=0
Stay == UNCHANGED x
Move == x<2 /\ x'=x+1
Next == Stay \/ Move
Step == x'=0 \/ x'=1
Multi == x' \in {0,1}
One == x=1
Zero == x=0
Small == x<2
Safe == x<=2
====
";

fn invoke(dir: &Path, args: &[&str]) -> std::io::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(dir)
        .env_remove("DIVE_COMPAT")
        .args([
            "check",
            "Trial.tla",
            "--strategy",
            "symbolic",
            "--prove-inductive",
            "--type-invariant",
            "Layout",
        ])
        .args(args)
        .output()
}

fn prove(dir: &Path, candidate: &str, property: &str, profile: &str) -> std::io::Result<Output> {
    invoke(
        dir,
        &[
            "--candidate",
            candidate,
            "--property",
            property,
            "--compat",
            profile,
        ],
    )
}

#[test]
fn named_obligations_check_concrete_states_and_edges() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-induction-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Trial.tla"), MODEL)?;
    for (next, candidate, property, kind, failed, action, values) in [
        ("Stay", "Zero", "Safe", "", "", "", &[][..]),
        ("Stay", "One", "Safe", "initiation", "One", "", &[0]),
        ("Stay", "One", "One", "initial-safety", "One", "", &[0]),
        ("Stay", "Safe", "Small", "implication", "Small", "", &[2]),
        (
            "Next",
            "Zero",
            "Safe",
            "consecution",
            "Zero",
            "Move",
            &[0, 1],
        ),
        (
            "Next",
            "Zero",
            "Zero",
            "consecution",
            "Zero",
            "Move",
            &[0, 1],
        ),
        (
            "Next",
            "Small",
            "Safe",
            "consecution",
            "Small",
            "Move",
            &[1, 2],
        ),
        (
            "Step",
            "Zero",
            "Safe",
            "consecution",
            "Zero",
            "Next[2]",
            &[0, 1],
        ),
        (
            "Multi",
            "Zero",
            "Safe",
            "consecution",
            "Zero",
            "Next",
            &[0, 1],
        ),
    ] {
        std::fs::write(
            dir.join("Trial.cfg"),
            format!("INIT Init\nNEXT {next}\nINVARIANT Layout Safe\n"),
        )?;
        for profile in ["dive", "tlc"] {
            let result = prove(&dir, candidate, property, profile)?;
            assert_eq!(
                result.status.code(),
                Some(if kind.is_empty() { 0 } else { 3 }),
                "{result:?}"
            );
            let row: Value = serde_json::from_slice(&result.stdout)?;
            assert_eq!(row["profile"], profile);
            assert_eq!(row["property"], property);
            assert_eq!(row["candidate"], candidate);
            assert_eq!(row["property_proved"], kind.is_empty());
            assert!(row.get("trace").is_none());
            if kind.is_empty() {
                assert_eq!(row["verdict"], "inductive-safety");
                assert!(row["proof"].is_object());
                assert!(row.get("states").is_none());
            } else {
                assert_eq!(row["verdict"], "induction-inconclusive", "{row}");
                assert_eq!(row["obligation"], kind);
                assert_eq!(row["failed_predicate"], failed);
                assert_eq!(row["witness_validated"], true);
                assert_eq!(row["action"].as_str().unwrap_or_default(), action);
                let states = row["states"].as_array().ok_or("states")?;
                assert_eq!(states.len(), values.len());
                for (state, x) in states.iter().zip(values) {
                    assert_eq!(state["values"]["x"], *x);
                }
            }
        }
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn missing_and_conflicting_obligations_do_not_prove_anything() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-induction-refused-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Trial.tla"), MODEL)?;
    std::fs::write(
        dir.join("Trial.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Layout Safe\n",
    )?;
    for args in [
        &["--candidate", "Zero"][..],
        &["--property", "Safe"],
        &["--candidate", "Miss", "--property", "Safe"],
        &["--candidate", "Zero", "--property", "Missing"],
        &["--candidate", "Zero", "--property", "Safe\nNEXT Stay"],
        &[
            "--candidate",
            "Zero",
            "--property",
            "Safe",
            "--trace",
            "bad.json",
        ],
        &[
            "--candidate",
            "Zero",
            "--property",
            "Safe",
            "--candidate",
            "Safe",
        ],
    ] {
        let out = invoke(&dir, args)?;
        assert!(!out.status.success(), "{out:?}");
        assert!(!String::from_utf8_lossy(&out.stdout).contains("witness_validated"));
        assert!(!dir.join("bad.json").exists());
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
