//! In-process finite checking and ordinary Core routing.

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Directory {
    fn new(name: &str) -> std::io::Result<Self> {
        let folder =
            std::env::temp_dir().join(format!("dive-cli-symbolic-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder)?;
        Ok(Self(folder))
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The KVS model of the dive-api symbolic tests, with `mutant` applied.
fn kvs(name: &str, mutant: Option<(&str, &str)>) -> std::io::Result<Directory> {
    let folder = Directory::new(name)?;
    let fixtures =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../dive-api/tests/fixtures/symbolic-kvs");
    let mut store = std::fs::read_to_string(fixtures.join("KeyValueStore.tla"))?;
    if let Some((from, to)) = mutant {
        store = store.replacen(from, to, 1);
    }
    std::fs::write(folder.0.join("KeyValueStore.tla"), store)?;
    std::fs::copy(fixtures.join("MCKVS.tla"), folder.0.join("MCKVS.tla"))?;
    std::fs::copy(fixtures.join("MCKVSTiny.cfg"), folder.0.join("MCKVS.cfg"))?;
    Ok(folder)
}

/// The installed command with an empty executable search path.
fn dive_command(folder: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_dive"));
    command
        .current_dir(folder)
        .env_clear()
        .env("PATH", "/nonexistent");
    command
}

fn dive(folder: &Path, args: &[&str]) -> std::io::Result<(i32, String, String)> {
    let output = dive_command(folder).arg("check").args(args).output()?;
    Ok((
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    ))
}

/// The CLI reports a constant FALSE action constraint through the same
/// startup diagnostic as Core. An excluded successor can still violate
/// `TypeOK`, but a constraint TLC never reads cannot raise an error.
#[test]
fn symbolic_action_constraints_are_read_on_eligible_steps() -> Checked {
    const CASES: &str = "symbolic-action-partials/specifications/ActionRead";
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let model = root.join("corpus").join(CASES);
    for name in [
        "Disabled",
        "Later",
        "State",
        "Outside",
        "SkippedOutside",
        "Constant",
    ] {
        let path = root.join(format!(
            "golden/tlc-2026.10.06.014338/{CASES}/{name}.cfg.json"
        ));
        let golden: Value = serde_json::from_slice(&std::fs::read(path)?)?;
        let expected = &golden["result"];
        let config = format!("{name}.cfg");
        for compat in [false, true] {
            let mut args = vec![
                "ActionRead.tla",
                "--config",
                &config,
                "--strategy",
                "symbolic",
                "--type-invariant",
                "TypeOK",
                "--output",
                "json",
                "--exit-codes",
                "tlc",
            ];
            if compat {
                args.push("--compat=tlc");
            }
            let (code, stdout, stderr) = dive(&model, &args)?;
            assert_eq!(expected["exit_code"], code, "{name}: {stdout} {stderr}");
            let row: Value = serde_json::from_str(&stdout)?;
            match expected["verdict"].as_str() {
                Some("success") => {
                    assert_eq!(row["verdict"], "success", "{row}");
                    for (field, count) in [
                        ("generated", "states_generated"),
                        ("distinct", "distinct_states"),
                        ("depth", "depth"),
                    ] {
                        assert_eq!(row[field], expected["counts"][count], "{name}: {row}");
                    }
                }
                Some("safety-violation") => {
                    assert_eq!(row["verdict"], "invariant-violation", "{row}");
                    assert_eq!(row["ending"]["name"], expected["violated_property"]);
                    assert_eq!(row["depth"], expected["trace"]["length"]);
                    assert_eq!(row["trace_validated"], true);
                }
                Some("config-error") => {
                    assert_eq!(row["verdict"], "model-error", "{row}");
                    assert_eq!(row["tlc"]["code"], expected["verdict_code"]);
                    assert_eq!(
                        row["message"],
                        "The action constraint of Never is equal to FALSE"
                    );
                }
                other => return Err(format!("{name}: unexpected TLC answer {other:?}").into()),
            }
        }
    }
    Ok(())
}

/// The report without what differs between two runs of one check: the
/// seed Core draws, and its timings and memory samples.
fn without_seed(text: &str) -> String {
    if let Ok(mut report) = serde_json::from_str::<serde_json::Value>(text) {
        report["options"]["seed"] = serde_json::Value::Null;
        if let Some(object) = report.as_object_mut() {
            for volatile in ["core", "resources", "elapsed_ms"] {
                object.remove(volatile);
            }
        }
        return report.to_string();
    }
    text.split(", ")
        .map(|part| {
            if part.starts_with("seed ") {
                "seed _"
            } else {
                part
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

const KEEPS_WRITES: (&str, &str) = (
    "/\\ written' = [written EXCEPT ![t] = {}]\n    /\\ missed'",
    "/\\ UNCHANGED written\n    /\\ missed'",
);

/// Core-specific options preserve the user's requested store, format and exit status.
#[test]
fn auto_with_core_options_runs_the_users_core_check() -> Checked {
    for (name, mutant) in [("auto-safe", None), ("auto-bad", Some(KEEPS_WRITES))] {
        let folder = kvs(name, mutant)?;
        for extra in [
            &["--output", "human"][..],
            &["--output", "json", "--store", "fp"][..],
        ] {
            let args = [&["MCKVS.tla", "--workers", "1"][..], extra].concat();
            let plain = dive(&folder.0, &args)?;
            let auto = dive(&folder.0, &[&["--strategy", "auto"][..], &args].concat())?;
            assert_eq!(auto.0, plain.0, "{extra:?}: {}", auto.2);
            assert_eq!(without_seed(&auto.1), without_seed(&plain.1), "{extra:?}");
            assert!(
                auto.2.starts_with("dive: auto selected Core\n"),
                "{}",
                auto.2
            );
            assert!(!auto.1.contains("store exact") && !auto.1.contains("\"store\":\"exact\""));
        }
    }
    Ok(())
}

#[test]
fn symbolic_answers_in_process() -> Checked {
    let folder = kvs("rust", None)?;

    let (status, stdout, stderr) = dive(&folder.0, &["--strategy", "symbolic", "MCKVS.tla"])?;
    assert_eq!(status, 0, "{stderr}");
    assert!(
        stdout.starts_with(
            "{\"verdict\": \"success\", \"distinct\": 96, \"generated\": 481, \"depth\": 12, "
        ),
        "{stdout}"
    );

    // Report the first broken usage rule.
    let (status, stdout, stderr) = dive(
        &folder.0,
        &[
            "--strategy",
            "compiled",
            "--max-orbits",
            "5",
            "--recheck",
            "MCKVS.tla",
            "MCKVS.cfg",
            "MCKVS.tla",
        ],
    )?;
    assert_eq!((status, stdout.as_str()), (2, ""));
    assert_eq!(
        stderr,
        "error: --max-orbits requires occupancy and a positive integer\n"
    );

    // Outputs and checked inputs are separate paths.
    let (status, _, stderr) = dive(
        &folder.0,
        &[
            "--strategy",
            "symbolic",
            "--trace",
            "MCKVS.cfg",
            "MCKVS.tla",
        ],
    )?;
    assert_eq!(status, 2);
    assert_eq!(
        stderr,
        "error: trace, predicate output and checked inputs need separate paths\n"
    );

    // A seed is an ordinary Core option.
    let (status, stdout, stderr) = dive(
        &folder.0,
        &["--strategy", "auto", "--seed", "0", "MCKVS.tla"],
    )?;
    assert_eq!(status, 0, "{stderr}");
    assert!(stderr.starts_with("dive: auto selected Core\n"), "{stderr}");
    assert!(stdout.contains("No error has been found"), "{stdout}");

    Ok(())
}

/// A module SANY rejects gets Core's report from every strategy: its
/// diagnostics and exit 150, never a refusal without them (#1608). The same
/// holds for a configured name the module does not define. A named strategy
/// prints JSON unless text is asked for, `auto` prints text.
#[test]
fn every_strategy_reports_a_rejected_module_as_core_does() -> Checked {
    let rejected = kvs("rejected", Some(("Add(t, k, v) ==", "Add(t, k, v) == ==")))?;
    let undefined = kvs("undefined", None)?;
    let config = undefined.0.join("MCKVS.cfg");
    let text = std::fs::read_to_string(&config)?;
    std::fs::write(&config, format!("{text}\nINVARIANT Missing\n"))?;
    for (folder, wanted) in [(&rejected, "error[DIVE-"), (&undefined, "Missing")] {
        let (code, plain, _) = dive(&folder.0, &["MCKVS.tla", "--output", "json"])?;
        assert!(
            code != 0 && plain.contains("Missing") || code == 150,
            "{plain}"
        );
        for strategy in [
            &["--strategy", "symbolic"][..],
            &["--strategy", "compiled"],
            &["--strategy", "occupancy"],
            &["--strategy", "finite-induction"],
            &["--strategy", "symbolic-path", "--path-bound", "2"],
            &["--strategy", "auto"],
        ] {
            let run =
                |output: &[&str]| dive(&folder.0, &[&["MCKVS.tla"][..], strategy, output].concat());
            let (json, text) = (run(&["--output", "json"])?, run(&["--output", "human"])?);
            assert_eq!(json.0, code, "{strategy:?}: {}", json.1);
            assert_eq!(without_seed(&json.1), without_seed(&plain), "{strategy:?}");
            let human = format!("{}{}", text.1, text.2);
            assert_eq!(text.0, code, "{strategy:?}: {human}");
            assert!(human.contains(wanted), "{strategy:?}: {human}");
            assert!(serde_json::from_str::<Value>(&text.1).is_err(), "{human}");
            let default = run(&[])?;
            let same = if strategy == ["--strategy", "auto"] {
                &text
            } else {
                &json
            };
            assert_eq!(default.0, code, "{strategy:?}: {}", default.1);
            assert_eq!(
                without_seed(&default.1),
                without_seed(&same.1),
                "{strategy:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn d030_order_is_expected_divergence() -> Checked {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let fixture = root.join("corpus/probes/specifications/Order");
    let golden: Value = serde_json::from_slice(&std::fs::read(
        root.join("golden/tlc-2026.10.06.014338/probes/specifications/Order/Order.cfg.json"),
    )?)?;
    assert_eq!(golden["oracle"], "tlc-2026.10.06.014338");
    assert_eq!(golden["workers"], 1);
    assert_eq!(golden["model"]["id"], "specifications/Order/Order.cfg");
    let oracle = &golden["result"];
    assert_eq!(oracle["verdict"], "safety-violation");
    assert_eq!(oracle["error_class"], "TLC_INVARIANT_VIOLATED_BEHAVIOR");
    assert_eq!(oracle["exit_code"], 12);
    assert_eq!(oracle["violated_property"], "Safe");
    let counts = &oracle["counts"];
    assert_eq!(counts["distinct_states"], 4);
    assert_eq!(counts["states_generated"], 4);
    assert_eq!(counts["depth"], 3);
    assert_eq!(oracle["trace"]["length"], 3);
    let tlc_trace = &oracle["trace"]["json"];
    assert_eq!(
        tlc_trace["counterexample"]["state"],
        json!([[1, {"x": "a"}], [2, {"x": "b"}], [3, {"x": "d"}]])
    );

    let folder = Directory::new("d030-order")?;
    for name in ["Order.tla", "Order.cfg"] {
        std::fs::copy(fixture.join(name), folder.0.join(name))?;
    }
    let (status, stdout, stderr) = dive(
        &folder.0,
        &[
            "Order.tla",
            "--workers",
            "1",
            "--seed",
            "0",
            "--fp",
            "0",
            "--output",
            "json",
        ],
    )?;
    assert_eq!(status, 12, "{stdout}\n{stderr}");
    let core: Value = serde_json::from_str(&stdout)?;
    assert_eq!(core["verdict"], "invariant-violation");
    assert_eq!(core["tlc"]["code"], oracle["verdict_code"]);
    assert_eq!(core["property"], oracle["violated_property"]);
    let statistics = &core["statistics"];
    assert_eq!(statistics["distinct"], counts["distinct_states"]);
    assert_eq!(statistics["generated"], counts["states_generated"]);
    assert_eq!(statistics["depth"], counts["depth"]);
    let core_trace = &core["counterexample"]["trace"];
    let core_states = core_trace["states"]
        .as_array()
        .ok_or("missing Core trace")?;
    let core_values: Vec<_> = core_states
        .iter()
        .map(|state| state["values"]["x"].as_str())
        .collect();
    assert_eq!(core_values, [Some("a"), Some("b"), Some("d")]);

    let (status, stdout, stderr) = dive(
        &folder.0,
        &[
            "Order.tla",
            "--strategy",
            "symbolic",
            "--workers",
            "1",
            "--output",
            "json",
        ],
    )?;
    // A deadlock exits 11, as Core does (ADR 0173).
    assert_eq!(status, 11, "{stdout}\n{stderr}");
    let symbolic: Value = serde_json::from_str(&stdout)?;
    assert_eq!(symbolic["verdict"], "deadlock");
    assert_eq!(symbolic["depth"], 2);
    assert_eq!(symbolic["ending"], json!({"kind": "deadlock"}));
    assert!(symbolic.get("distinct").is_none() && symbolic.get("generated").is_none());
    let symbolic_trace = &symbolic["trace"];
    assert_eq!(symbolic_trace["ending"], symbolic["ending"]);
    assert_eq!(
        symbolic_trace["states"],
        json!([
            {"values": {"x": "a"}},
            {"values": {"x": "c"}, "action": {
                "name": "Next",
                "location": "<Next line 6, col 12 to line 6, col 30 of module Order>"
            }}
        ])
    );

    for (name, trace, claim) in [
        ("tlc.json", tlc_trace, "invariant:Safe"),
        ("core.json", core_trace, "invariant:Safe"),
        ("symbolic.json", symbolic_trace, "deadlock"),
    ] {
        replay_order_word(&folder.0, name, trace, claim)?;
    }
    Ok(())
}

fn replay_order_word(folder: &Path, name: &str, trace: &Value, claim: &str) -> Checked {
    std::fs::write(folder.join(name), serde_json::to_vec(trace)?)?;
    let replay = dive_command(folder)
        .args([
            "validate-trace",
            "Order.tla",
            "--trace",
            name,
            "--claim",
            claim,
            "--compat=tlc",
            "--seed",
            "0",
            "--fp",
            "0",
            "--output",
            "json",
        ])
        .output()?;
    assert!(
        replay.status.success(),
        "{name}: {}\n{}",
        String::from_utf8_lossy(&replay.stdout),
        String::from_utf8_lossy(&replay.stderr)
    );
    let report: Value = serde_json::from_slice(&replay.stdout)?;
    assert_eq!(report["result"], "valid", "{name}: {report}");
    Ok(())
}

/// Modules in other directories are found through `--library-path` and
/// `--module-path`, by every strategy and by the trace validator.
#[test]
fn strategies_search_the_named_module_directories() -> Checked {
    let folder = Directory::new("search-paths")?;
    let library = folder.0.join("library");
    let after = folder.0.join("after");
    std::fs::create_dir_all(&library)?;
    std::fs::create_dir_all(&after)?;
    std::fs::write(
        library.join("Bound.tla"),
        "---- MODULE Bound ----\nBound == 2\n====\n",
    )?;
    std::fs::write(
        after.join("Step.tla"),
        "---- MODULE Step ----\nEXTENDS Naturals\nStep(n) == n + 1\n====\n",
    )?;
    std::fs::write(
        folder.0.join("M.tla"),
        "---- MODULE M ----\nEXTENDS Naturals, Bound, Step\nVARIABLE x\n\
         TypeOK == x \\in 0..3\nSmall == x < Bound\nInit == x = 0\n\
         Next == x < 3 /\\ x' = Step(x)\n====\n",
    )?;
    std::fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Small\nCHECK_DEADLOCK FALSE\n",
    )?;
    let directories = ["--library-path", "library", "--module-path", "after"];
    for strategy in [
        &["--strategy", "symbolic"][..],
        &["--strategy", "compiled"],
        &["--strategy", "symbolic-path", "--path-bound", "3"],
        &["--strategy", "auto"],
    ] {
        let mut args = vec!["M.tla", "--output", "json"];
        args.extend(strategy);
        args.extend(directories);
        let (status, out, err) = dive(&folder.0, &args)?;
        // The invariant fails at `x = 2`, on a validated trace.
        assert_eq!(status, 12, "{strategy:?}: {out}{err}");
    }
    Ok(())
}

/// `-deadlock` turns deadlock checking off in every strategy, over a
/// configuration that asks for it.
#[test]
fn strategies_take_the_deadlock_flag() -> Checked {
    let folder = Directory::new("deadlock-flag")?;
    std::fs::write(
        folder.0.join("M.tla"),
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nTypeOK == x \\in 0..3\n\
         Init == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n",
    )?;
    std::fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK TRUE\n",
    )?;
    for strategy in [
        &["--strategy", "symbolic"][..],
        &["--strategy", "compiled"],
        &["--strategy", "symbolic-path", "--path-bound", "2"],
        &["--strategy", "auto"],
    ] {
        let mut args = vec!["M.tla", "--output", "json"];
        args.extend(strategy);
        args.push("-deadlock");
        let (status, out, err) = dive(&folder.0, &args)?;
        assert_eq!(status, 0, "{strategy:?}: {out}{err}");
    }
    // Without it the deadlock at `x = 2` is reported.
    let (status, out, err) = dive(&folder.0, &["M.tla", "--strategy", "symbolic"])?;
    assert_eq!(status, 11, "{out}{err}");
    Ok(())
}

#[test]
fn bounded_filters_describe_the_selected_prefixes_and_omitted_checks() -> Checked {
    let folder = Directory::new("filters")?;
    std::fs::write(
        folder.0.join("Pick.tla"),
        r"---- MODULE Pick ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Low == x < 1
====
",
    )?;
    std::fs::write(
        folder.0.join("Pick.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Low\nCHECK_DEADLOCK FALSE\n",
    )?;
    let run = |extra: &[&str]| {
        let mut args = vec!["Pick.tla", "--strategy", "smt", "--path-bound", "2"];
        args.extend(extra);
        dive(&folder.0, &args)
    };
    let (code, out, err) = run(&[
        "--transition-filter",
        "0->0|1->0",
        "--invariant-filter",
        "0->state0",
    ])?;
    assert_eq!(code, 0, "{out}{err}");
    let row: Value = serde_json::from_str(&out)?;
    assert_eq!(row["verdict"], "bounded-safe");
    assert_eq!(row["model_proved"], false);
    assert_eq!(row["filtered"], true);
    assert_eq!(row["initial_branches"], 1);
    assert_eq!(row["next_branches"], 1);
    assert_eq!(row["invariant_names"], json!(["Low"]));
    assert_eq!(row["skipped_transitions"], 1);
    assert_eq!(row["skipped_invariants"], 1);
    assert_eq!(row["last_selected_step"], 1);
    assert_eq!(row["transition_filter"], "0->0|1->0");
    assert_eq!(row["invariant_filter"], "0->state0");

    let (code, out, err) = run(&["--invariant-filter", "0->state0", "--output", "human"])?;
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("Invariant filter: 0->state0"), "{out}");
    assert!(out.contains("Skipped invariant checks: 2"), "{out}");

    let (code, out, _) = run(&["--transition-filter", "0->00|00->0"])?;
    assert_eq!(code, 3);
    let row: Value = serde_json::from_str(&out)?;
    assert_eq!(row["filtered"], true);
    assert_eq!(
        row["reason"],
        "smt: transition filter excludes all initial branches"
    );
    for (key, bad) in [
        ("--transition-filter", "["),
        ("--invariant-filter", "a)|(?:b"),
    ] {
        let (code, _, err) = run(&[key, bad])?;
        assert_eq!(code, 2);
        assert!(err.contains(key), "{err}");
    }
    Ok(())
}
