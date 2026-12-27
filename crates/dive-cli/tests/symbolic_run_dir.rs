//! `--run-dir`: the counterexample files of the symbolic strategies (#2096).
//! Each file is checked by what reads it: `validate-trace` reads the trace
//! document, and dive reads the TLA+ module and replays its states.

use std::path::Path;
use std::process::{Command, Output};

type Checked = Result<(), Box<dyn std::error::Error>>;

const MODULE: &str = r"---- MODULE Files ----
EXTENDS Naturals
CONSTANT Procs
VARIABLES n, seen, log, owner
vars == <<n, seen, log, owner>>
TypeOK == /\ n \in 0..2
          /\ seen \in [Procs -> BOOLEAN]
          /\ log \in (0..2) \X BOOLEAN
          /\ owner \in [who : Procs, at : 0..2]
Init == /\ n = 0
        /\ seen = [p \in Procs |-> FALSE]
        /\ log = <<0, FALSE>>
        /\ owner \in [who : Procs, at : {0}]
Next == \E p \in Procs :
          /\ n < 2 /\ ~seen[p]
          /\ n' = n + 1
          /\ seen' = [seen EXCEPT ![p] = TRUE]
          /\ log' = <<n + 1, TRUE>>
          /\ owner' = [who |-> p, at |-> n + 1]
Small == n < 2
====
";

const CONFIG: &str = "CONSTANT Procs = {p1, p2}\nINIT Init\nNEXT Next\n\
                      INVARIANT TypeOK\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n";

fn dive(folder: &Path, args: &[&str]) -> std::io::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .args(args)
        .current_dir(folder)
        .env_remove("DIVE_COMPAT")
        .output()
}

fn text(done: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&done.stdout),
        String::from_utf8_lossy(&done.stderr)
    )
}

#[test]
fn each_strategy_writes_files_that_read_back() -> Checked {
    let folder = std::env::temp_dir().join(format!("dive-run-dir-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder)?;
    std::fs::write(folder.join("Files.tla"), MODULE)?;
    std::fs::write(folder.join("Files.cfg"), CONFIG)?;
    let reserved = folder.join("reserved");
    std::fs::create_dir(&reserved)?;
    for path in [
        "reserved",
        "reserved/violation.tla",
        "reserved/violation1.itf.json",
        "reserved/MCviolation2.out",
        "reserved/../reserved/violation.json",
    ] {
        let args = [
            "check",
            "Files.tla",
            "--strategy",
            "symbolic",
            "--run-dir",
            "reserved",
            "--trace",
            path,
        ];
        let done = dive(&folder, &args)?;
        assert_eq!(done.status.code(), Some(2), "{path}: {}", text(&done));
        assert!(text(&done).contains("separate paths"), "{}", text(&done));
        assert!(std::fs::read_dir(&reserved)?.next().is_none());
    }
    let routes: [(&str, &[&str]); 3] = [
        ("symbolic", &["--type-invariant", "TypeOK"]),
        ("compiled", &["--type-invariant", "TypeOK"]),
        ("symbolic-path", &["--path-bound", "3"]),
    ];
    for (strategy, options) in routes {
        let mut args = vec!["check", "Files.tla", "--strategy", strategy];
        args.extend(options);
        args.extend(["--run-dir", strategy]);
        let done = dive(&folder, &args)?;
        assert_eq!(done.status.code(), Some(12), "{strategy}: {}", text(&done));
        assert!(text(&done).contains("counterexample_files"), "{strategy}");
        let run = folder.join(strategy);
        for name in ["violation", "violation1"] {
            let json = format!("{strategy}/{name}.json");
            let done = dive(&folder, &["validate-trace", "Files.tla", "--trace", &json])?;
            assert_eq!(done.status.code(), Some(0), "{strategy}: {}", text(&done));
        }
        let itf: serde_json::Value =
            serde_json::from_slice(&std::fs::read(run.join("violation.itf.json"))?)?;
        assert_eq!(itf["#meta"]["format"], "ITF", "{strategy}");
        assert_eq!(
            itf["states"].as_array().map(Vec::len),
            Some(3),
            "{strategy}"
        );
        assert_eq!(itf["states"][2]["n"]["#bigint"], "2", "{strategy}");
        let output = std::fs::read_to_string(run.join("MCviolation.out"))?;
        assert!(output.contains("Invariant Small is violated."), "{output}");
        assert_eq!(output.matches("STARTMSG 2217:4").count(), 3, "{output}");
        replays(&folder, &run)?;
        // The directory holds the files of one run only.
        let done = dive(&folder, &args)?;
        assert_eq!(done.status.code(), Some(2), "{strategy}: {}", text(&done));
    }
    let done = dive(
        &folder,
        &[
            "check",
            "Files.tla",
            "--strategy",
            "auto",
            "--run-dir",
            "auto",
        ],
    )?;
    assert_eq!(done.status.code(), Some(2), "{}", text(&done));
    std::fs::remove_dir_all(&folder)?;
    Ok(())
}

/// `--max-error` finds several, and each gets its own numbered files.
#[test]
fn every_requested_counterexample_is_written() -> Checked {
    let folder = std::env::temp_dir().join(format!("dive-run-dir-all-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder)?;
    std::fs::write(folder.join("Files.tla"), MODULE)?;
    std::fs::write(folder.join("Files.cfg"), CONFIG)?;
    let args = [
        "check",
        "Files.tla",
        "--strategy",
        "symbolic-path",
        "--path-bound",
        "3",
        "--max-error",
        "3",
        "--run-dir",
        "run",
    ];
    let done = dive(&folder, &args)?;
    assert_eq!(done.status.code(), Some(12), "{}", text(&done));
    let row: serde_json::Value = serde_json::from_slice(&done.stdout)?;
    let found = row["counterexamples"].as_array().ok_or("counterexamples")?;
    assert_eq!(found.len(), 3, "{row}");
    assert!(row.get("run_dir_error").is_none(), "{row}");
    // Four files for each one, and four that hold the latest.
    let files = row["counterexample_files"].as_array().ok_or("files")?;
    assert_eq!(files.len(), 16, "{row}");
    assert_eq!(std::fs::read_dir(folder.join("run"))?.count(), 16);
    for (number, trace) in ["1", "2", "3", ""]
        .into_iter()
        .zip(found.iter().chain(found.last()))
    {
        let path = format!("run/violation{number}.json");
        let written: serde_json::Value =
            serde_json::from_slice(&std::fs::read(folder.join(&path))?)?;
        assert_eq!(written, *trace, "{path}");
        let done = dive(&folder, &["validate-trace", "Files.tla", "--trace", &path])?;
        assert_eq!(done.status.code(), Some(0), "{path}: {}", text(&done));
    }
    std::fs::remove_dir_all(&folder)?;
    Ok(())
}

/// The module's states, checked in turn: each satisfies the step before it,
/// so a behavior through them has one state for each.
fn replays(folder: &Path, run: &Path) -> Checked {
    std::fs::copy(run.join("violation.tla"), folder.join("violation.tla"))?;
    std::fs::write(
        folder.join("Replay.tla"),
        "---- MODULE Replay ----\nEXTENDS violation\n\
         Step == \\/ (State0 /\\ Next /\\ State1') \\/ (State1 /\\ Next /\\ State2')\n====\n",
    )?;
    std::fs::write(
        folder.join("Replay.cfg"),
        "CONSTANT Procs = {p1, p2}\np1 = p1\np2 = p2\nINIT State0\nNEXT Step\nCHECK_DEADLOCK FALSE\n",
    )?;
    let done = dive(folder, &["check", "Replay.tla", "--output", "json"])?;
    assert_eq!(done.status.code(), Some(0), "{}", text(&done));
    let report: serde_json::Value = serde_json::from_slice(&done.stdout)?;
    assert_eq!(report["statistics"]["distinct"], 3, "{report}");
    Ok(())
}
