//! CLI controls for the in-process automatic strategy.

use std::fs;
use std::io;
use std::path::PathBuf;
use std::process::{Command, Output};

struct Model(PathBuf);

impl Model {
    fn new(test: &str, module: &str, cfg: &str) -> io::Result<Self> {
        let folder = std::env::temp_dir().join(format!("dive-auto-{test}-{}", std::process::id()));
        fs::create_dir_all(&folder)?;
        let model = Self(folder);
        fs::write(model.0.join("Auto.tla"), module)?;
        fs::write(model.0.join("Auto.cfg"), cfg)?;
        Ok(model)
    }

    fn command(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_dive"));
        command
            .current_dir(&self.0)
            .env_clear()
            .env("PATH", "/nonexistent")
            .arg("check")
            .arg("Auto.tla");
        command
    }

    fn check(&self, args: &[&str]) -> io::Result<Output> {
        self.command().args(args).output()
    }
}

impl Drop for Model {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const FLAG: &str = r"---- MODULE Auto ----
VARIABLE flag
Bounds == flag \in BOOLEAN
Init == flag = FALSE
Next == flag' = ~flag \/ UNCHANGED flag
RecurringOff == []<>(flag = FALSE)
====";

#[test]
fn core_keeps_human_output_and_the_fingerprint_store() -> io::Result<()> {
    let model = Model::new("ordinary", FLAG, "INIT Init NEXT Next INVARIANT Bounds")?;
    for options in [&["--output", "human"][..], &["--store", "fp"][..]] {
        let args = [&["--seed", "0", "--workers", "1"][..], options].concat();
        let plain = model.check(&args)?;
        let auto = model.check(&[args.as_slice(), &["--strategy", "auto"]].concat())?;
        assert!(plain.status.success(), "{plain:?}");
        assert_eq!(auto.status, plain.status);
        assert_eq!(auto.stdout, plain.stdout);
        assert!(auto.stderr.starts_with(b"dive: auto selected Core\n"));
    }
    Ok(())
}

#[test]
fn auto_stamps_the_temporal_core_counterexample() -> Result<(), Box<dyn std::error::Error>> {
    let model = Model::new(
        "temporal",
        FLAG,
        "INIT Init NEXT Next INVARIANT Bounds PROPERTY RecurringOff",
    )?;
    let row = same_as_core(&model.0, "Auto.tla", 13)?;
    assert_eq!(row["verdict"], "liveness-violation");
    assert_eq!(row["counterexample"]["validation"], "valid");
    assert!(row["counterexample"]["trace"].is_object());
    Ok(())
}

/// A JSON report without the fields that legitimately differ between two
/// runs of one check: timings, process memory, the random seed and auto's
/// validation stamp.
fn comparable(stdout: &[u8]) -> Result<serde_json::Value, serde_json::Error> {
    fn strip(value: &mut serde_json::Value) {
        match value {
            serde_json::Value::Object(map) => {
                map.retain(|key, _| {
                    !key.ends_with("_ms")
                        && !matches!(key.as_str(), "seed" | "resources" | "validation")
                });
                map.values_mut().for_each(strip);
            }
            serde_json::Value::Array(items) => items.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut report = serde_json::from_slice(stdout)?;
    strip(&mut report);
    Ok(report)
}

/// Collects the paths at which `left` and `right` differ.
fn differ(left: &serde_json::Value, right: &serde_json::Value, path: &str, out: &mut Vec<String>) {
    match (left, right) {
        (serde_json::Value::Object(l), serde_json::Value::Object(r)) => {
            for key in l.keys().chain(r.keys().filter(|key| !l.contains_key(*key))) {
                let null = serde_json::Value::Null;
                let (a, b) = (l.get(key).unwrap_or(&null), r.get(key).unwrap_or(&null));
                differ(a, b, &format!("{path}/{key}"), out);
            }
        }
        (serde_json::Value::Array(l), serde_json::Value::Array(r)) if l.len() == r.len() => {
            for (index, (a, b)) in l.iter().zip(r).enumerate() {
                differ(a, b, &format!("{path}/{index}"), out);
            }
        }
        _ if left != right => out.push(format!("{path}: {left} vs {right}")),
        _ => {}
    }
}

/// Runs `dive check FILE --output json` with and without `--strategy auto`
/// in `folder` and requires the finite attempt to fall back to Core with
/// Core's report and exit code (#1595). Returns the auto report.
fn same_as_core(
    folder: &std::path::Path,
    file: &str,
    code: i32,
) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    same_as_core_with(folder, file, code, &[])
}

/// [`same_as_core`] with `finite` given to auto only: options Core does
/// not read.
fn same_as_core_with(
    folder: &std::path::Path,
    file: &str,
    code: i32,
    finite: &[&str],
) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let check = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(folder)
            .env_clear()
            .env("PATH", "/nonexistent")
            .args(["check", file, "--output", "json", "--workers", "1"])
            .args(args)
            .output()
    };
    let plain = check(&[])?;
    let auto = check(&[&["--strategy", "auto"][..], finite].concat())?;
    let stderr = String::from_utf8_lossy(&auto.stderr);
    assert!(stderr.starts_with("dive: auto selected Core ("), "{stderr}");
    assert_eq!(plain.status.code(), Some(code), "{plain:?}");
    assert_eq!(auto.status.code(), Some(code), "{auto:?}");
    let mut differences = Vec::new();
    differ(
        &comparable(&auto.stdout)?,
        &comparable(&plain.stdout)?,
        "",
        &mut differences,
    );
    assert!(
        differences.is_empty(),
        "auto and Core differ at {differences:?}"
    );
    Ok(serde_json::from_slice(&auto.stdout)?)
}

/// A model of [`VERDICTS`]: `(test, next, cfg, exit, verdict, ending)`.
type Case = (
    &'static str,
    &'static str,
    &'static str,
    i32,
    &'static str,
    Option<&'static str>,
);

/// Each verdict class of a Core fallback. `x` has no type invariant, so no
/// finite strategy admits the model.
const VERDICTS: [Case; 7] = [
    (
        "success",
        "Next == x' = (x + 1) % 3",
        "",
        0,
        "success",
        None,
    ),
    (
        "invariant",
        "Next == x' = (x + 1) % 3\nSmall == x < 2",
        "INVARIANT Small",
        12,
        "invariant-violation",
        Some("invariant"),
    ),
    (
        "deadlock",
        "Next == x < 2 /\\ x' = x + 1",
        "",
        11,
        "deadlock",
        Some("deadlock"),
    ),
    (
        "next-error",
        "Next == x' = x + 1 /\\ 1 \\div (1 - x) >= 0",
        "",
        255,
        "evaluation-error",
        Some("error"),
    ),
    (
        "invariant-error",
        "Next == x' = x + 1\nSafe == 1 \\div (2 - x) >= 0",
        "INVARIANT Safe",
        76,
        "evaluation-error",
        Some("invariant-error"),
    ),
    (
        "assert",
        "Next == Assert(x < 2, \"x too big\") /\\ x' = x + 1",
        "",
        14,
        "assertion-failure",
        Some("error"),
    ),
    (
        "partial-next",
        "Next == x' = x + 1",
        "",
        75,
        "incomplete-state",
        Some("partial-state"),
    ),
];

/// Auto's JSON after a Core fallback is plain Core's JSON for every verdict
/// class, with a counterexample that `dive-trace` accepts.
#[test]
fn auto_core_fallback_reports_what_core_reports() -> Result<(), Box<dyn std::error::Error>> {
    for (test, next, cfg, code, verdict, ending) in VERDICTS {
        let (y, init) = if test == "partial-next" {
            ("VARIABLE y\n", " /\\ y = 0")
        } else {
            ("", "")
        };
        let module = format!(
            "---- MODULE Auto ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{y}Init == x = 0{init}\n{next}\n===="
        );
        let model = Model::new(test, &module, &format!("INIT Init NEXT Next {cfg}"))?;
        let row = same_as_core(&model.0, "Auto.tla", code)?;
        assert_eq!(row["verdict"], verdict, "{test}: {row}");
        let trace = &row["counterexample"]["trace"];
        assert_eq!(trace["ending"]["kind"].as_str(), ending, "{test}: {row}");
        assert_eq!(
            row["counterexample"]["validation"].as_str(),
            ending.map(|_| "valid"),
            "{test}: {row}"
        );
    }
    Ok(())
}

/// A deadlock Core decides although a comparison in `Next` is unspecified
/// (D-062) is reported, and its trace validated, in JSON as in text (#2533).
#[test]
fn auto_validates_a_deadlock_past_an_open_comparison() -> Result<(), Box<dyn std::error::Error>> {
    for (test, next, length) in [
        ("open-first", "x = \"a\" /\\ x > 0 /\\ x' = x", 1),
        (
            "open-disjunct",
            "(x = \"a\" /\\ x > 1) \\/ (x < 1 /\\ x' = x + 1)",
            2,
        ),
        (
            "open-if",
            "(IF x = \"a\" THEN x > 0 ELSE x > 1) /\\ x' = x",
            1,
        ),
        (
            "open-argument",
            "Do(x' = x \\/ (x > 0 /\\ x' = 1)) /\\ (\\E w \\in {0, \"a\"} : w = x /\\ x > 0)",
            1,
        ),
        (
            "open-bindings",
            "\\E y \\in 1..100 : y = \"a\" /\\ x > 0 /\\ x' = y",
            1,
        ),
    ] {
        let module = format!(
            "---- MODULE Auto ----\nEXTENDS Integers\nVARIABLE x\nDo(P) == P\nInit == x = 0\nNext == {next}\n===="
        );
        let model = Model::new(test, &module, "INIT Init NEXT Next")?;
        let row = same_as_core(&model.0, "Auto.tla", 11)?;
        assert_eq!(row["verdict"], "deadlock", "{test}: {row}");
        let trace = &row["counterexample"];
        assert_eq!(trace["validation"], "valid", "{test}: {row}");
        let states = trace["trace"]["states"].as_array().map(Vec::len);
        assert_eq!(states, Some(length), "{test}: {row}");
        let text = model.check(&["--strategy", "auto", "--workers", "1"])?;
        assert_eq!(text.status.code(), Some(11), "{test}: {text:?}");
    }
    Ok(())
}

/// Tests that follow each other in a conjunction are one test (D-062),
/// however the source groups them (#2558).
#[test]
fn a_conjunction_answers_alike_in_every_grouping() -> Result<(), Box<dyn std::error::Error>> {
    let step = "x' = x";
    for (test, items, code) in [
        ("false-last", ["x = \"a\"", "x > 0", step], 11),
        ("false-first", ["x > 0", "x = \"a\"", step], 11),
        ("contradiction", ["x = \"a\"", "x # \"a\"", step], 11),
        ("both-true", ["x = 0", "x < 1", step], 0),
        ("open", ["x = \"a\"", "x < 1", step], 75),
        ("after-step", [step, "x = \"a\"", "x > 0"], 11),
        ("apart", ["x = \"a\"", step, "x > 0"], 75),
    ] {
        let [a, b, c] = items;
        for (layout, body) in [
            ("list", format!("\n  /\\ {a}\n  /\\ {b}\n  /\\ {c}")),
            ("left", format!("(({a}) /\\ ({b})) /\\ ({c})")),
            ("right", format!("({a}) /\\ (({b}) /\\ ({c}))")),
        ] {
            let module = format!(
                "---- MODULE Auto ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == {body}\n===="
            );
            let model = Model::new(&format!("{test}-{layout}"), &module, "INIT Init NEXT Next")?;
            same_as_core(&model.0, "Auto.tla", code)
                .map_err(|error| format!("{test} {layout}: {error}"))?;
            if test != "both-true" {
                let tlc = model.check(&["--compat=tlc", "--workers", "1"])?;
                let stops = if test == "false-first" { 11 } else { 75 };
                assert_eq!(tlc.status.code(), Some(stops), "{test} {layout}: {tlc:?}");
            }
        }
    }
    // An initial state that no reading admits.
    for init in [
        "\n  /\\ x = 0\n  /\\ x = \"a\"\n  /\\ x > 0",
        "x = 0 /\\ (x = \"a\" /\\ x > 0)",
    ] {
        let module = format!(
            "---- MODULE Auto ----\nEXTENDS Integers\nVARIABLE x\nInit == ({init}) \\/ x = 1\nNext == x' = x\n===="
        );
        let model = Model::new("initial", &module, "INIT Init NEXT Next")?;
        let row = same_as_core(&model.0, "Auto.tla", 0)?;
        assert_eq!(row["statistics"]["distinct"], 1, "{init}: {row}");
    }
    Ok(())
}

/// `--type-invariant` selects auto's finite layout and stays out of the Core
/// fallback, in both spellings.
#[test]
fn auto_takes_the_type_invariant_through_a_fallback() -> Result<(), Box<dyn std::error::Error>> {
    let next = "Next == x' = (x + 1) % 3";
    for (test, layout, fallback) in [("unbounded", "Nat", true), ("bounded", "0..2", false)] {
        let module = format!(
            "---- MODULE Auto ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n{next}\nTypeOK == x \\in {layout}\n===="
        );
        let model = Model::new(test, &module, "INIT Init NEXT Next INVARIANT TypeOK")?;
        for finite in [
            &["--type-invariant", "TypeOK"][..],
            &["--type-invariant=TypeOK"],
        ] {
            if fallback {
                let row = same_as_core_with(&model.0, "Auto.tla", 0, finite)?;
                assert_eq!(row["verdict"], "success", "{row}");
                continue;
            }
            let args = [&["--strategy", "auto", "--output", "json"][..], finite].concat();
            let run = model.check(&args)?;
            assert!(run.status.success(), "{run:?}");
            assert!(!String::from_utf8_lossy(&run.stderr).contains("auto selected Core"));
        }
    }
    Ok(())
}

/// Every option only another finite strategy reads is refused by name
/// before auto runs anything, since Core cannot read it either.
#[test]
fn auto_names_each_option_of_another_strategy() -> io::Result<()> {
    let model = Model::new(
        "other-options",
        "---- MODULE Auto ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n====",
        "INIT Init NEXT Next",
    )?;
    let options: [&[&str]; 12] = [
        &["--property-proof", "Inv"],
        &["--write-predicate", "p.json"],
        &["--verify-predicate=p.json"],
        &["--trace", "t.json"],
        &["--max-orbits", "2"],
        &["--path-bound", "2"],
        &["--k-induction", "1"],
        &["--write-path-receipt", "r.json"],
        &["--verify-path-receipt", "r.json"],
        &["--recheck", "Auto.tla", "Auto.cfg"],
        &["--prove-inductive"],
        &["--refine-domains"],
    ];
    for option in options {
        for output in ["json", "human"] {
            let args = [&["--strategy", "auto", "--output", output][..], option].concat();
            let run = model.check(&args)?;
            let stderr = String::from_utf8_lossy(&run.stderr);
            assert_eq!(run.status.code(), Some(2), "{option:?}: {stderr}");
            let flag = option[0].split('=').next().unwrap_or_default();
            assert!(
                stderr.contains(&format!("--strategy auto does not take {flag}:")),
                "{option:?}: {stderr}"
            );
            assert!(run.stdout.is_empty(), "{option:?}");
        }
    }
    Ok(())
}

/// The review repro of #1595: a Core evaluation error in `Next` of the KVS
/// fixture after finite admission.
#[test]
fn auto_keeps_a_core_evaluation_error_in_json() -> Result<(), Box<dyn std::error::Error>> {
    let fixture =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../dive-api/tests/fixtures/symbolic-kvs");
    let store = fs::read_to_string(fixture.join("KeyValueStore.tla"))?;
    let broken = store.replacen(
        "/\\ snapshotStore[t][k] = NoVal\n",
        "/\\ store[v] = NoVal\n",
        1,
    );
    assert_ne!(broken, store, "the fixture changed");
    let model = Model::new("eval-error", "", "")?;
    fs::copy(fixture.join("MCKVS.tla"), model.0.join("MCKVS.tla"))?;
    fs::copy(fixture.join("MCKVSTiny.cfg"), model.0.join("MCKVS.cfg"))?;
    fs::write(model.0.join("KeyValueStore.tla"), broken)?;
    let row = same_as_core(&model.0, "MCKVS.tla", 75)?;
    assert_eq!(row["verdict"], "evaluation-error", "{row}");
    assert_eq!(row["counterexample"]["validation"], "undecided", "{row}");
    Ok(())
}

/// A signal during auto's Core fallback stops Core with its report, as
/// for any Core check (#1620).
#[cfg(unix)]
#[test]
fn auto_core_fallback_reports_an_interrupt_as_stopped() -> Result<(), Box<dyn std::error::Error>> {
    use std::io::{BufRead as _, BufReader, Read as _};
    use std::process::Stdio;

    let model = Model::new(
        "interrupt",
        "---- MODULE Auto ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n====",
        "INIT Init\nNEXT Next",
    )?;
    let mut child = model
        .command()
        .args([
            "--strategy",
            "auto",
            "--output",
            "json",
            "--workers",
            "1",
            "--max-memory",
            "none",
            "--time-limit",
            "60s",
        ])
        .stderr(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let (Some(stderr), Some(mut stdout)) = (child.stderr.take(), child.stdout.take()) else {
        let _ = child.kill();
        return Err("missing pipes".into());
    };
    // The symbolic attempt installed the handlers before auto chose Core.
    let mut line = String::new();
    let read = BufReader::new(stderr).read_line(&mut line);
    let signaled = Command::new("kill")
        .args(["-TERM", &child.id().to_string()])
        .status();
    let mut report = String::new();
    stdout.read_to_string(&mut report)?;
    let status = child.wait()?;
    read?;
    assert!(line.starts_with("dive: auto selected Core ("), "{line}");
    assert!(signaled?.success(), "{status}");
    assert_eq!(status.code(), Some(5), "{status}: {report}");
    let report: serde_json::Value = serde_json::from_str(&report)?;
    assert_eq!(report["verdict"], "stopped", "{report}");
    assert_eq!(report["stopped"]["resource"], "canceled", "{report}");
    Ok(())
}

/// Auto takes the whole-values search over `TypeOK`'s record layout, which
/// then meets a step that leaves it: auto runs Core, which reports the
/// violation.
#[test]
fn auto_falls_back_to_core_after_a_late_refusal() -> Result<(), Box<dyn std::error::Error>> {
    let model = Model::new(
        "late-refusal",
        "---- MODULE Auto ----\nVARIABLE r\nTypeOK == r \\in [s : {\"a\", \"b\", \"c\"}]\nInit == TypeOK /\\ r = [s |-> \"a\"]\nNext == \\/ r.s = \"a\" /\\ r' = [s |-> \"b\"]\n        \\/ r.s = \"b\" /\\ r' = [s |-> \"d\"]\n====",
        "INIT Init NEXT Next INVARIANT TypeOK CHECK_DEADLOCK FALSE",
    )?;
    let row = same_as_core(&model.0, "Auto.tla", 12)?;
    assert_eq!(row["verdict"], "invariant-violation", "{row}");
    assert!(row["counterexample"]["trace"].is_object(), "{row}");
    Ok(())
}

/// Spellings of the default profile and of the default budget keep auto's
/// finite strategies; only the TLC profile sends it to Core.
#[test]
fn auto_stays_finite_under_the_default_profile_and_budget() -> io::Result<()> {
    let model = Model::new(
        "default-spellings",
        FLAG,
        "INIT Init NEXT Next INVARIANT Bounds",
    )?;
    let cases: [(Option<&str>, &[&str], bool); 8] = [
        (None, &[], false),
        (Some(""), &[], false),
        (Some("dive"), &[], false),
        (None, &["--compat=dive"], false),
        (Some("tlc"), &["--compat", "dive"], false),
        (None, &["--max-memory", "auto"], false),
        (Some("tlc"), &[], true),
        (None, &["--compat=tlc"], true),
    ];
    for (environment, options, core) in cases {
        let mut command = model.command();
        if let Some(value) = environment {
            command.env("DIVE_COMPAT", value);
        }
        let run = command
            .args(["--strategy", "auto", "--output", "json"])
            .args(options)
            .output()?;
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success(), "{environment:?} {options:?}: {run:?}");
        assert_eq!(
            stderr.contains("auto selected Core"),
            core,
            "{environment:?} {options:?}: {stderr}"
        );
    }
    Ok(())
}

/// `--max-memory auto` names the default on every finite strategy.
#[test]
fn every_strategy_takes_the_automatic_memory_budget() -> io::Result<()> {
    let model = Model::new("memory-auto", FLAG, "INIT Init NEXT Next INVARIANT Bounds")?;
    let run = model.check(&["--strategy", "symbolic", "--max-memory", "auto"])?;
    assert!(run.status.success(), "{run:?}");
    Ok(())
}

/// A proof request that proves nothing exits 3; a bounded check whose
/// executions all end early has checked them all and exits 0 (ADR 0173).
#[test]
fn path_induction_exit_codes() -> io::Result<()> {
    let model = Model::new(
        "path-induction",
        "---- MODULE Auto ----\nEXTENDS Naturals\nVARIABLE x\nTypeOK == x \\in 0..3\nInit == x = 0\nNext == x' = IF x = 0 THEN 1 ELSE IF x = 2 THEN 3 ELSE x\nInv == x # 3\n====",
        "INIT Init NEXT Next INVARIANT TypeOK INVARIANT Inv",
    )?;
    let path = [
        "--strategy",
        "symbolic-path",
        "--path-bound",
        "2",
        "--type-invariant",
        "TypeOK",
    ];
    for convention in ["tlc", "native"] {
        let run = model.check(
            &[
                &path[..],
                &["--k-induction", "1", "--exit-codes", convention],
            ]
            .concat(),
        )?;
        let stdout = String::from_utf8_lossy(&run.stdout);
        assert!(stdout.contains("\"induction-inconclusive\""), "{run:?}");
        assert_eq!(run.status.code(), Some(3), "{run:?}");
    }
    let short = Model::new(
        "path-short",
        "---- MODULE Auto ----\nEXTENDS Naturals\nVARIABLE x\nTypeOK == x \\in 0..1\nInit == x = 0\nNext == x = 0 /\\ x' = 1\n====",
        "INIT Init NEXT Next INVARIANT TypeOK CHECK_DEADLOCK FALSE",
    )?;
    let run = short.check(&["--strategy", "symbolic-path", "--path-bound", "3"])?;
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(stdout.contains("\"executions-too-short\""), "{run:?}");
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    Ok(())
}
