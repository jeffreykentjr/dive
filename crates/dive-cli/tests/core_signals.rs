//! Ctrl-C, SIGTERM and SIGHUP stop a Core `dive check` with a `stopped`
//! report and exit 5, as a spent `--time-limit` does (#1620).
#![cfg(target_os = "linux")]

use std::io::Read as _;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// A state space no test finishes.
const ENDLESS: &str = "---- MODULE Endless ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n====\n";

/// A constant invariant no test finishes: Core evaluates it at start-up.
const CONSTANT: &str = "---- MODULE Constant ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == \\A a \\in 1..60000 : \\A b \\in 1..60000 : a + b > 0\n====\n";

/// An `Init` whose plan grows until the compiler refuses it (#2914).
fn growing() -> String {
    use std::fmt::Write as _;
    let mut chain = "LET v0 == {x}\n".to_owned();
    for i in 1..40 {
        let j = i - 1;
        let _ = writeln!(chain, r"      v{i} == v{j} \X v{j}");
    }
    format!(
        "---- MODULE Growing ----\nEXTENDS Naturals\nVARIABLES x, y\n\
         Init == y = 0 /\\ {chain} IN x \\in 0..2 /\\ v39 # {{}}\n\
         Next == UNCHANGED <<x, y>>\n====\n"
    )
}

/// Whether process `pid` catches `signal`, from its `SigCgt` mask.
fn catches(pid: u32, signal: i32) -> bool {
    std::fs::read_to_string(format!("/proc/{pid}/status"))
        .ok()
        .and_then(|status| {
            let mask = status.lines().find_map(|l| l.strip_prefix("SigCgt:"))?;
            u64::from_str_radix(mask.trim(), 16).ok()
        })
        .is_some_and(|mask| mask & (1 << (signal - 1)) != 0)
}

#[test]
fn a_signal_stops_core_with_a_report() -> Result<(), Box<dyn std::error::Error>> {
    let folder = std::env::temp_dir().join(format!("dive-core-signals-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    std::fs::write(folder.join("Endless.tla"), ENDLESS)?;
    std::fs::write(folder.join("Endless.cfg"), "INIT Init\nNEXT Next\n")?;
    std::fs::write(folder.join("Constant.tla"), CONSTANT)?;
    std::fs::write(
        folder.join("Constant.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    std::fs::write(folder.join("Growing.tla"), growing())?;
    std::fs::write(folder.join("Growing.cfg"), "INIT Init\nNEXT Next\n")?;
    for (signal, output, file, delay) in [
        (signal_hook::consts::SIGINT, "json", "Endless.tla", 0),
        (signal_hook::consts::SIGTERM, "json", "Endless.tla", 0),
        (signal_hook::consts::SIGHUP, "human", "Endless.tla", 0),
        // Late enough that start-up is evaluating the invariant (#2598).
        (signal_hook::consts::SIGINT, "json", "Constant.tla", 1000),
        // While the plan is compiled.
        (signal_hook::consts::SIGINT, "json", "Growing.tla", 200),
    ] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder)
            .env_clear()
            .env("PATH", "/nonexistent")
            .args(["check", file, "--workers", "2", "--output", output])
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let started = Instant::now();
        while !catches(child.id(), signal) {
            if started.elapsed() > Duration::from_secs(60) {
                let _ = child.kill();
                return Err("the check never installed its handler".into());
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        std::thread::sleep(Duration::from_millis(delay));
        let sent = Command::new("kill")
            .args([format!("-{signal}"), child.id().to_string()])
            .status()?;
        assert!(sent.success(), "{signal}");
        let mut report = String::new();
        if let Some(mut stdout) = child.stdout.take() {
            stdout.read_to_string(&mut report)?;
        }
        let status = child.wait()?;
        assert_eq!(status.code(), Some(5), "{signal}: {status}: {report}");
        if output == "json" {
            let report: serde_json::Value = serde_json::from_str(&report)?;
            assert_eq!(report["verdict"], "stopped", "{report}");
            assert_eq!(report["stopped"]["resource"], "canceled", "{report}");
        } else {
            assert!(report.contains("canceled"), "{report}");
        }
    }
    let _ = std::fs::remove_dir_all(&folder);
    Ok(())
}
