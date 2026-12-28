//! `dive check --strategy symbolic` on the Rust engine under a signal and a
//! time limit: SIGTERM, SIGINT and SIGHUP during the check print the
//! `interrupted` row, as `check.py`'s supervisor does, and exit 5, Core's
//! status for a stopped check (ADR 0173).

#![cfg(unix)]

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// MCKVS with four transactions: its search runs for minutes, far longer
/// than the tests wait.
const WIDE: &str = "CONSTANTS
    Key = {k1, k2}
    Val = {v1, v2}
    TxId = {t1, t2, t3, t4}
    NoVal = NoVal

SPECIFICATION
    Spec

INVARIANTS
    TypeInvariant
    TxLifecycle
";

/// The KVS modules of the dive-api symbolic tests and `WIDE` as `MCKVS.cfg`.
fn kvs(name: &str) -> std::io::Result<Directory> {
    let folder =
        std::env::temp_dir().join(format!("dive-cli-symbolic-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder)?;
    let fixtures =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../dive-api/tests/fixtures/symbolic-kvs");
    for module in ["KeyValueStore.tla", "MCKVS.tla"] {
        std::fs::copy(fixtures.join(module), folder.join(module))?;
    }
    std::fs::write(folder.join("MCKVS.cfg"), WIDE)?;
    Ok(Directory(folder))
}

fn command(folder: &Path, extra: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_dive"));
    command
        .current_dir(folder)
        .args(["check", "MCKVS.tla", "--strategy", "symbolic"])
        .args(extra)
        .env("PATH", "/nonexistent")
        .env_remove("DIVE_COMPAT")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

/// Binding can still be in progress at the earliest interruption.
/// Once KVS is expanding, require the entire sample in the terminal row.
fn stopped(stdout: &str, reason: &str, expanding: bool) -> Checked {
    let row: serde_json::Value = serde_json::from_str(stdout)?;
    let progress = if let Some(sample) = row.get("progress") {
        let number = |key: &str| {
            sample[key]
                .as_u64()
                .ok_or_else(|| format!("expected {key} in {row}"))
        };
        let depth = number("depth")?;
        let states = number("admitted_states")?;
        let nodes = number("nodes")?;
        assert!(depth > 0 && states >= depth && nodes > 0, "{row}");
        format!(
            r#", "progress": {{"depth": {depth}, "admitted_states": {states}, "nodes": {nodes}}}"#
        )
    } else {
        assert!(!expanding, "missing layer sample in {row}");
        String::new()
    };
    assert_eq!(
        stdout,
        format!(
            "{{\"verdict\": \"stopped\", \"reason\": \"{reason}\"{progress}, \"format\": \"dive-symbolic-terminal-report-v1\", \"profile\": \"dive\"}}\n"
        )
    );
    Ok(())
}

#[test]
fn a_signal_during_the_check_prints_the_interrupted_row() -> Checked {
    let folder = kvs("signal")?;
    for (signal, wait) in [("TERM", 1500), ("INT", 300), ("HUP", 3000)] {
        let mut child = command(&folder.0, &[]).spawn()?;
        std::thread::sleep(Duration::from_millis(wait));
        assert!(
            child.try_wait()?.is_none(),
            "the check ended before SIG{signal}"
        );
        let sent = Command::new("kill")
            .arg(format!("-{signal}"))
            .arg(child.id().to_string())
            .status()?;
        assert!(sent.success());
        let sent_at = Instant::now();
        let output = child.wait_with_output()?;
        assert!(
            sent_at.elapsed() < Duration::from_secs(5),
            "SIG{signal} took {:?}",
            sent_at.elapsed()
        );
        let stdout = String::from_utf8(output.stdout)?;
        assert_eq!(output.status.code(), Some(5), "SIG{signal}: {stdout}");
        stopped(&stdout, "interrupted", wait >= 1500)?;
        assert_eq!(String::from_utf8(output.stderr)?, "");
    }
    Ok(())
}

#[test]
fn a_time_limit_stops_the_check() -> Checked {
    let folder = kvs("time-limit")?;
    for limit in ["1ms", "2s"] {
        let started = Instant::now();
        let output = command(&folder.0, &["--time-limit", limit]).output()?;
        assert!(started.elapsed() < Duration::from_secs(10), "{limit}");
        assert_eq!(output.status.code(), Some(5), "{limit}");
        stopped(
            &String::from_utf8(output.stdout)?,
            "time limit",
            limit == "2s",
        )?;
        assert_eq!(String::from_utf8(output.stderr)?, "");
    }
    Ok(())
}

/// A question about constants that no test finishes: the strategies bind the
/// model, which evaluates it, before their check begins (#2598).
const CONSTANT: &str = "---- MODULE Constant ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Inv == \\A a \\in 1..60000 : \\A b \\in 1..60000 : a + b > 0
====
";

#[test]
fn a_stop_ends_the_evaluation_of_a_constant_before_the_check() -> Checked {
    let folder = Directory(
        std::env::temp_dir().join(format!("dive-cli-symbolic-constant-{}", std::process::id())),
    );
    std::fs::create_dir_all(&folder.0)?;
    std::fs::write(folder.0.join("Constant.tla"), CONSTANT)?;
    std::fs::write(
        folder.0.join("Constant.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    for strategy in ["symbolic", "compiled", "auto"] {
        for limited in [true, false] {
            let mut check = Command::new(env!("CARGO_BIN_EXE_dive"));
            check
                .current_dir(&folder.0)
                .args(["check", "Constant.tla", "--strategy", strategy])
                .args(["--output", "json"])
                .env("PATH", "/nonexistent")
                .env_remove("DIVE_COMPAT")
                .stdout(Stdio::piped())
                .stderr(Stdio::null());
            if limited {
                check.args(["--time-limit", "1s"]);
            }
            let started = Instant::now();
            let mut child = check.spawn()?;
            if !limited {
                std::thread::sleep(Duration::from_secs(1));
                assert!(child.try_wait()?.is_none(), "{strategy} ended early");
                let sent = Command::new("kill")
                    .args(["-INT", &child.id().to_string()])
                    .status()?;
                assert!(sent.success());
            }
            while child.try_wait()?.is_none() {
                if started.elapsed() > Duration::from_secs(30) {
                    let _ = child.kill();
                    return Err(format!("{strategy}, limited {limited}: no stop").into());
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            let output = child.wait_with_output()?;
            assert_eq!(output.status.code(), Some(5), "{strategy} {limited}");
            let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
            assert_eq!(report["verdict"], "stopped", "{strategy}: {report}");
        }
    }
    Ok(())
}
