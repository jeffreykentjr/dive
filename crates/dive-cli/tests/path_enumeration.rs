//! Multiple validated counterexamples preserve the history of each view.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

type Checked<T = ()> = Result<T, Box<dyn std::error::Error>>;

const MODULE: &str = r"---- MODULE Words ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..2 /\ y \in 0..1
Init == x=0 /\ y=0
Many == x=2 /\ y \in 0..1
Next == \/ x=0 /\ x'=1 /\ y' \in 0..1
        \/ x=1 /\ x'=2 /\ y'=0
Wait == Next \/ UNCHANGED <<x,y>>
Inv == x<2
Low == y=0
Pair == <<x,y=0>>
AsSet == {i \in 0..1 : i=y}
Partial == 1 \div y
Prime == x'=1
====
";

fn dive(dir: &Path, args: &[&str]) -> std::io::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .env_remove("DIVE_COMPAT")
        .current_dir(dir)
        .args(args)
        .output()
}

fn fixture(tag: &str, cfg: &str) -> Checked<PathBuf> {
    let dir = std::env::temp_dir().join(format!("dive-words-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Words.tla"), MODULE)?;
    std::fs::write(dir.join("Words.cfg"), cfg)?;
    Ok(dir)
}

fn check(dir: &Path, bound: &str, options: &[&str], code: i32) -> Checked<Value> {
    let base = [
        "check",
        "Words.tla",
        "--strategy",
        "symbolic-path",
        "--path-bound",
        bound,
    ];
    let out = dive(dir, &[&base[..], options].concat())?;
    assert_eq!(out.status.code(), Some(code), "{out:?}");
    let report: Value = serde_json::from_slice(&out.stdout)?;
    if code == 12 {
        let paths = report["counterexamples"].as_array().ok_or("paths")?;
        assert_eq!(report["trace_validated"], true);
        assert_eq!(report["trace"], paths[0]);
        assert_eq!(report["counterexample_count"], paths.len());
        for path in paths {
            std::fs::write(dir.join("one.json"), serde_json::to_vec(path)?)?;
            let replay = dive(
                dir,
                &[
                    "validate-trace",
                    "Words.tla",
                    "--trace",
                    "one.json",
                    "--output",
                    "json",
                ],
            )?;
            assert!(replay.status.success(), "{replay:?}");
        }
    }
    Ok(report)
}

#[test]
fn histories_that_merge_are_distinct_unless_the_view_hides_the_difference() -> Checked {
    let dir = fixture(
        "merge",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    for view in ["", "x", "y", "Pair", "AsSet"] {
        let mut args = vec!["--max-error=5"];
        if !view.is_empty() {
            args.extend(["--view", view]);
        }
        let report = check(&dir, "2", &args, 12)?;
        let paths = &report["counterexamples"];
        assert_eq!(report["max_error"], 5);
        assert_eq!(report["model_proved"], false);
        assert_eq!(
            report["counterexample_count"],
            if view == "x" { 1 } else { 2 },
            "{report}"
        );
        if view != "x" {
            assert_ne!(
                paths[0]["states"][1]["values"]["y"],
                paths[1]["states"][1]["values"]["y"]
            );
            assert_eq!(
                paths[0]["states"][2]["values"],
                paths[1]["states"][2]["values"]
            );
        }
    }
    let safe = check(&dir, "1", &["--max-error", "4"], 0)?;
    assert_eq!(safe["counterexample_count"], 0);
    assert_eq!(safe["verdict"], "bounded-safe");
    assert_eq!(safe["counterexamples"], serde_json::json!([]));
    let capped = check(&dir, "2", &["--max-error", "1"], 12)?;
    assert_eq!(capped["counterexample_count"], 1);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn limit_applies_across_depths_and_a_failed_prefix_is_never_extended() -> Checked {
    let dir = fixture("depth", "INIT Init\nNEXT Wait\nINVARIANT TypeOK Inv\n")?;
    let report = check(&dir, "5", &["--max-error", "5"], 12)?;
    let paths = report["counterexamples"].as_array().ok_or("paths")?;
    let lengths = paths
        .iter()
        .map(|word| word["states"].as_array().map(Vec::len))
        .collect::<Option<Vec<_>>>()
        .ok_or("states")?;
    assert_eq!(lengths, [3, 3, 4, 4, 4]);
    for path in paths {
        let states = path["states"].as_array().ok_or("states")?;
        for state in states.iter().take(states.len() - 1) {
            assert_ne!(state["values"]["x"], 2);
        }
    }
    std::fs::write(
        dir.join("Words.cfg"),
        "INIT Many\nNEXT Wait\nINVARIANT TypeOK Inv\n",
    )?;
    let report = check(&dir, "5", &["--max-error", "4"], 12)?;
    assert_eq!(report["counterexample_count"], 2);
    assert_eq!(report["path_depth"], 0);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn constraints_filter_continuations_before_deadlock() -> Checked {
    let dir = fixture(
        "stop",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT Low\n",
    )?;
    let report = check(&dir, "3", &["--max-error", "5"], 11)?;
    assert_eq!(report["verdict"], "deadlock");
    assert_eq!(report["counterexample_count"], 1);
    assert_eq!(report["trace_validated"], true);
    assert_eq!(report["trace"]["states"][1]["values"]["y"], 0);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn invalid_or_undefined_observations_never_return_a_partial_list() -> Checked {
    let dir = fixture("invalid", "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n")?;
    for name in ["Missing", "Prime", "Partial"] {
        let report = check(&dir, "2", &["--max-error", "2", "--view", name], 3)?;
        assert_eq!(report["verdict"], "unsupported");
        assert!(report.get("counterexamples").is_none());
    }
    for args in [
        &["--max-error", "0"][..],
        &["--max-error", "-1"],
        &["--max-error", "2", "--simulate"],
        &["--view", "x"],
        &["--max-error=1", "--max-error=2"],
        &["--max-error=1", "--view=x", "--view=y"],
        &["--max-error=1", "--trace", "out.json"],
        &["--max-error=1", "--write-path-receipt", "out.json"],
    ] {
        let base = [
            "check",
            "Words.tla",
            "--strategy",
            "symbolic-path",
            "--path-bound",
            "2",
        ];
        let out = dive(&dir, &[&base[..], args].concat())?;
        assert_eq!(out.status.code(), Some(2), "{out:?}");
    }
    assert!(!dir.join("out.json").exists());
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
