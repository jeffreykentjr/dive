//! Bounded examples are independently validated without changing the verdict.

use std::path::Path;
use std::process::{Command, Output};

use serde_json::Value;

type Checked = Result<(), Box<dyn std::error::Error>>;

const MODULE: &str = r"---- MODULE Path ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = (x + 1) % 4
Bad == x < 2
Stop == x < 2 /\ x' = x + 1
Stay == UNCHANGED x
Draw == x' \in 0..1
Start == x \in 0..1
Unmoved == [][x' = x]_x
Low == x = 0
Empty == x > 0
Exclude == x' # 2
====
";

fn dive(dir: &Path, args: &[&str]) -> std::io::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .env_remove("DIVE_COMPAT")
        .current_dir(dir)
        .args(args)
        .output()
}

fn row(out: &Output, code: i32) -> Result<Value, Box<dyn std::error::Error>> {
    assert_eq!(out.status.code(), Some(code), "{out:?}");
    Ok(serde_json::from_slice(&out.stdout)?)
}

#[test]
fn the_longest_admitted_example_replays() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-cli-path-example-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Path.tla"), MODULE)?;
    let trace = dir.join("path.json");
    for (next, extra, verdict, values) in [
        ("Next", "", "bounded-safe", &[0, 1, 2, 3, 0, 1][..]),
        ("Stop", "", "executions-too-short", &[0, 1, 2]),
        ("Stay", "", "bounded-safe", &[0, 0, 0, 0, 0, 0]),
        (
            "Next",
            "ACTION_CONSTRAINT Exclude",
            "executions-too-short",
            &[0, 1],
        ),
        ("Next", "CONSTRAINT Empty", "success", &[]),
        ("Next", "INVARIANT Bad", "invariant-violation", &[0, 1, 2]),
    ] {
        std::fs::write(
            dir.join("Path.cfg"),
            format!("INIT Init\nNEXT {next}\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n{extra}\n"),
        )?;
        let args = [
            "check",
            "Path.tla",
            "--strategy",
            "symbolic-path",
            "--path-bound",
            "5",
        ];
        let out = dive(
            &dir,
            &[&args[..], &["--example-trace", "path.json"]].concat(),
        )?;
        let code = if verdict == "invariant-violation" {
            12
        } else {
            0
        };
        let report = row(&out, code)?;
        assert_eq!(report["verdict"], verdict, "{next} {extra}: {report}");
        assert_eq!(report["example_available"], !values.is_empty());
        let plain = row(&dive(&dir, &args)?, code)?;
        for key in ["verdict", "model_proved", "completed_bounds", "query"] {
            assert_eq!(report[key], plain[key], "{key}");
        }
        if values.is_empty() {
            assert!(!trace.exists());
            continue;
        }
        assert_eq!(report["trace_validated"], true, "{report}");
        let key = if code == 0 {
            "example_trace_file"
        } else {
            "trace_file"
        };
        assert_eq!(report[key], "path.json");
        assert_eq!(report.get("trace_file").is_some(), code != 0);
        let saved: Value = serde_json::from_slice(&std::fs::read(&trace)?)?;
        let states = saved["states"].as_array().ok_or("states")?;
        assert_eq!(states.len(), values.len());
        for (state, expected) in states.iter().zip(values) {
            assert_eq!(state["values"]["x"], *expected);
        }
        let kind = if code == 0 { "behavior" } else { "invariant" };
        assert_eq!(saved["ending"]["kind"], kind);
        let replay = dive(
            &dir,
            &[
                "validate-trace",
                "Path.tla",
                "--trace",
                "path.json",
                "--output",
                "json",
            ],
        )?;
        assert_eq!(row(&replay, 0)?["result"], "valid");
        std::fs::remove_file(&trace)?;
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn a_path_example_is_separate_from_inputs_and_evidence() -> Checked {
    let dir =
        std::env::temp_dir().join(format!("dive-path-receipt-example-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Path.tla"), MODULE)?;
    std::fs::write(
        dir.join("Path.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
    )?;
    let args = [
        "check",
        "Path.tla",
        "--strategy",
        "symbolic-path",
        "--path-bound",
        "2",
        "--example-trace",
    ];
    for extra in [
        &["Path.tla"][..],
        &["Path.cfg"],
        &["a.json", "--trace", "t.json"],
        &["a.json", "--example-trace", "b.json"],
        &["a.json", "--write-path-receipt", "./a.json"],
    ] {
        let out = dive(&dir, &[&args[..], extra].concat())?;
        assert_eq!(out.status.code(), Some(2), "{out:?}");
    }
    assert_eq!(std::fs::read_to_string(dir.join("Path.tla"))?, MODULE);
    for (example, receipt) in [
        ("a.json", "absent/proof.json"),
        ("a.json", "."),
        ("absent/a.json", "proof.json"),
    ] {
        std::fs::write(dir.join("a.json"), "old trace")?;
        std::fs::write(dir.join("proof.json"), "old proof")?;
        let out = dive(
            &dir,
            &[&args[..], &[example, "--write-path-receipt", receipt]].concat(),
        )?;
        assert!(!out.status.success(), "{out:?}");
        assert_eq!(std::fs::read_to_string(dir.join("a.json"))?, "old trace");
        assert_eq!(
            std::fs::read_to_string(dir.join("proof.json"))?,
            "old proof"
        );
    }
    for option in ["--write-path-receipt", "--verify-path-receipt"] {
        let out = dive(
            &dir,
            &[&args[..], &["a.json", option, "proof.json"]].concat(),
        )?;
        let report = row(&out, 0)?;
        assert_eq!(report["trace_validated"], true);
        if option == "--verify-path-receipt" {
            assert_eq!(report["receipt_rechecked"], true);
        }
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

const WALK: &[&str] = &[
    "check",
    "Path.tla",
    "--strategy",
    "symbolic-path",
    "--path-bound",
    "6",
    "--simulate",
];

#[test]
fn simulation_samples_initial_and_successor_states_and_replays() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-sample-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Path.tla"), MODULE)?;
    std::fs::write(
        dir.join("Path.cfg"),
        "INIT Start\nNEXT Draw\nINVARIANT TypeOK\n",
    )?;
    let mut starts = std::collections::BTreeSet::new();
    let mut changes = false;
    for seed in [None, Some("-1"), Some("0"), Some("1"), Some("2"), Some("3")] {
        let mut args = WALK.to_vec();
        if let Some(seed) = seed {
            args.extend(["--seed", seed]);
        }
        let report = row(&dive(&dir, &args)?, 0)?;
        let chosen = report["seed"].as_i64().ok_or("seed")?.to_string();
        if let Some(text) = seed {
            assert_eq!(chosen, text);
        }
        assert_eq!(report["verdict"], "simulated");
        assert_eq!(report["path_depth"], 6);
        assert_eq!(report["model_proved"], false);
        assert!(report.get("completed_bounds").is_none());
        assert_eq!(report["trace_validated"], true);
        let word = &report["example_trace"];
        let states = word["states"].as_array().ok_or("states")?;
        assert_eq!(states.len(), 7);
        starts.insert(states[0]["values"]["x"].as_i64().ok_or("x")?);
        changes |= states.windows(2).any(|w| w[0]["values"] != w[1]["values"]);
        let mut replay = WALK.to_vec();
        replay.extend(["--seed", &chosen, "--example-trace", "walk.json"]);
        let saved = row(&dive(&dir, &replay)?, 0)?;
        assert_eq!(saved["example_trace_file"], "walk.json");
        let sample: Value = serde_json::from_slice(&std::fs::read(dir.join("walk.json"))?)?;
        assert_eq!(&sample, word);
    }
    assert_eq!(starts.into_iter().collect::<Vec<_>>(), [0, 1]);
    assert!(changes);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn simulation_checks_only_the_chosen_edge() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-sample-edge-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Path.tla"), MODULE)?;
    let cfg = dir.join("Path.cfg");
    let mut outcomes = std::collections::BTreeSet::new();
    for seed in ["0", "1", "2", "3", "4", "5"] {
        let args = [
            "check",
            "Path.tla",
            "--strategy",
            "symbolic-path",
            "--simulate",
            "--seed",
            seed,
            "--path-bound",
            "1",
        ];
        let plain = "INIT Init\nNEXT Draw\nINVARIANT TypeOK\n";
        std::fs::write(&cfg, plain)?;
        let sample = row(&dive(&dir, &args)?, 0)?;
        let value = sample["example_trace"]["states"][1]["values"]["x"]
            .as_i64()
            .ok_or("x")?;
        outcomes.insert(value);
        for (extra, code) in [("INVARIANT Low", 12), ("PROPERTY Unmoved", 13)] {
            std::fs::write(&cfg, format!("{plain}{extra}\n"))?;
            let report = row(&dive(&dir, &args)?, if value == 1 { code } else { 0 })?;
            assert_eq!(report["trace_validated"], true);
            assert_eq!(report["model_proved"], false);
            assert_eq!(report["seed"], seed.parse::<i64>()?);
            if value == 1 {
                assert_eq!(report["trace"]["states"], sample["example_trace"]["states"]);
                std::fs::write(dir.join("bad.json"), serde_json::to_vec(&report["trace"])?)?;
                let valid = dive(
                    &dir,
                    &[
                        "validate-trace",
                        "Path.tla",
                        "--trace",
                        "bad.json",
                        "--output",
                        "json",
                    ],
                )?;
                assert_eq!(row(&valid, 0)?["result"], "valid");
            } else {
                assert_eq!(report["example_trace"], sample["example_trace"]);
            }
        }
    }
    assert_eq!(outcomes.into_iter().collect::<Vec<_>>(), [0, 1]);
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn simulation_preserves_deadlock_and_never_creates_a_receipt() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-sample-stop-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Path.tla"), MODULE)?;
    std::fs::write(
        dir.join("Path.cfg"),
        "INIT Init\nNEXT Stop\nINVARIANT TypeOK\n",
    )?;
    let report = row(&dive(&dir, WALK)?, 11)?;
    assert_eq!(report["verdict"], "deadlock");
    assert_eq!(report["path_depth"], 2);
    assert_eq!(report["trace_validated"], true);
    for extra in [
        ["--k-induction", "2"],
        ["--path-bound", "7"],
        ["--write-path-receipt", "proof.json"],
        ["--verify-path-receipt", "proof.json"],
        ["--seed", "9223372036854775808"],
    ] {
        let out = dive(&dir, &[WALK, &extra].concat())?;
        assert!(!out.status.success(), "{out:?}");
    }
    assert!(!dir.join("proof.json").exists());
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn simulation_honors_constraints_and_keeps_trace_for_violations() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-sample-constraint-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Path.tla"), MODULE)?;
    let cfg = dir.join("Path.cfg");
    let plain = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    std::fs::write(&cfg, format!("{plain}ACTION_CONSTRAINT Exclude\n"))?;
    let mut args = WALK.to_vec();
    args.extend(["--seed=-17", "--trace", "bad.json"]);
    let report = row(&dive(&dir, &args)?, 0)?;
    assert_eq!(report["path_depth"], 1);
    assert_eq!(report["example_trace"]["states"][1]["values"]["x"], 1);
    assert!(!dir.join("bad.json").exists());
    std::fs::write(&cfg, format!("{plain}CONSTRAINT Empty\n"))?;
    let refused = row(&dive(&dir, &args)?, 3)?;
    assert_eq!(refused["seed"], -17);
    assert_eq!(refused["verdict"], "unsupported");
    assert!(!dir.join("bad.json").exists());
    std::fs::write(&cfg, format!("{plain}INVARIANT Bad\n"))?;
    let bad = row(&dive(&dir, &args)?, 12)?;
    assert_eq!(bad["trace_file"], "bad.json");
    let mut forged: Value = serde_json::from_slice(&std::fs::read(dir.join("bad.json"))?)?;
    forged["states"][1]["values"]["x"] = Value::from(3);
    std::fs::write(dir.join("forged.json"), serde_json::to_vec(&forged)?)?;
    let out = dive(
        &dir,
        &[
            "validate-trace",
            "Path.tla",
            "--trace",
            "forged.json",
            "--output",
            "json",
        ],
    )?;
    assert!(!out.status.success(), "{out:?}");
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
