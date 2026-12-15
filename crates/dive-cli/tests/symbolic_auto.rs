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
/// class. Only endings `dive-trace` validates in full carry
/// `counterexample.validation`.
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
        let replayed = matches!(ending, Some("invariant" | "deadlock"));
        assert_eq!(
            row["counterexample"]["validation"].as_str(),
            replayed.then_some("valid"),
            "{test}: {row}"
        );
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
    assert!(row["counterexample"].get("validation").is_none(), "{row}");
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
    assert_eq!(report["stopped"]["resource"], "cancelled", "{report}");
    Ok(())
}
