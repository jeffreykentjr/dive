//! Every exported counterexample of a run that reads `TLC!JavaTime` records
//! the run's value, so the standalone validator replays it without
//! `--java-time` (D-054). This includes reads through a configuration
//! substitution (`T <- JavaTime`, `Op <- JavaTime`), liveness lassos and
//! DFID's finite witness, at 1 and 4 workers (DFID at 1) in both profiles.
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

type TestResult = Result<(), Box<dyn std::error::Error>>;

struct Scratch(PathBuf);

impl Scratch {
    fn new(label: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-java-time-replay-{label}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    /// Writes module `name` with `body` and its configuration `cfg`.
    fn spec(&self, name: &str, body: &str, cfg: &str) -> std::io::Result<PathBuf> {
        let file = self.0.join(format!("{name}.tla"));
        std::fs::write(
            &file,
            format!("---- MODULE {name} ----\nEXTENDS Naturals, TLC\n{body}====\n"),
        )?;
        std::fs::write(file.with_extension("cfg"), cfg)?;
        Ok(file)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Runs `dive <command> <file> --output json <extra>`, with `--compat=tlc`
/// in the TLC profile.
fn dive(command: &str, file: &Path, profile: &str, extra: &[&str]) -> Result<Value, String> {
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .arg(command)
        .arg(file)
        .args((profile == "tlc").then_some("--compat=tlc"))
        .args(["--output", "json"])
        .args(extra)
        .env_remove("DIVE_COMPAT")
        .env_remove("DIVE_CHAOS")
        .output()
        .map_err(|error| error.to_string())?;
    serde_json::from_slice(&output.stdout).map_err(|error| {
        format!(
            "{command}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

/// Asserts that `trace` records `JavaTime` 7 and that `dive validate-trace`
/// accepts it with no `--java-time`.
fn replays(file: &Path, profile: &str, trace: &Value, context: &str) -> TestResult {
    assert_eq!(trace["java_time"], 7, "{context}: {trace}");
    let path = file.with_extension(format!("{profile}.trace.json"));
    std::fs::write(&path, serde_json::to_vec(trace)?)?;
    let path = path.to_string_lossy().into_owned();
    let validation = dive("validate-trace", file, profile, &["--trace", &path])?;
    assert_eq!(validation["result"], "valid", "{context}: {validation}");
    Ok(())
}

fn check(file: &Path, profile: &str, workers: &str) -> Result<Value, String> {
    dive(
        "check",
        file,
        profile,
        &[
            "--workers",
            workers,
            "--seed=0",
            "--fp=0",
            "--java-time",
            "7",
        ],
    )
}

#[test]
fn a_configuration_redirect_to_java_time_is_recorded_and_replays() -> TestResult {
    let scratch = Scratch::new("redirect")?;
    let constant = scratch.spec(
        "Redir",
        "CONSTANT T\nVARIABLE x\nInit == x = T\nNext == x' = x\nSmall == x < 5\n",
        "CONSTANT T <- JavaTime\nINIT Init\nNEXT Next\nINVARIANT Small\n",
    )?;
    let definition = scratch.spec(
        "RedirOp",
        "VARIABLE x\nOp == 0\nInit == x = Op\nNext == x' = x\nSmall == x < 5\n",
        "CONSTANT Op <- JavaTime\nINIT Init\nNEXT Next\nINVARIANT Small\n",
    )?;
    for file in [&constant, &definition] {
        for profile in ["dive", "tlc"] {
            for workers in ["1", "4"] {
                let context = format!("{} {profile} w={workers}", file.display());
                let report = check(file, profile, workers)?;
                assert_eq!(report["options"]["java_time"], 7, "{context}: {report}");
                assert_eq!(
                    report["verdict"], "invariant-violation",
                    "{context}: {report}"
                );
                let full = format!("{context}: {report}");
                replays(file, profile, &report["counterexample"]["trace"], &full)?;

                // DFID runs on one worker.
                if workers == "1" {
                    let report = dive(
                        "dfid",
                        file,
                        profile,
                        &[
                            "--max-level",
                            "3",
                            "--workers",
                            workers,
                            "--seed=0",
                            "--java-time",
                            "7",
                        ],
                    )?;
                    assert_eq!(report["options"]["java_time"], 7, "{context}: {report}");
                    let full = format!("{context}: {report}");
                    replays(file, profile, &report["counterexample"]["trace"], &full)?;
                }

                let report = dive(
                    "simulate",
                    file,
                    profile,
                    &[
                        "--traces",
                        "2",
                        "--depth",
                        "3",
                        "--workers",
                        workers,
                        "--seed",
                        "0",
                        "--java-time",
                        "7",
                        "--keep-traces",
                        "all",
                    ],
                )?;
                assert_eq!(report["options"]["java_time"], 7, "{context}: {report}");
                let traces = report["traces"].as_array().ok_or("simulate traces")?;
                assert!(!traces.is_empty(), "{context}: {report}");
                for trace in traces {
                    let full = format!("{context}: {report}");
                    replays(file, profile, &trace["document"], &full)?;
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_liveness_counterexample_records_and_replays_java_time() -> TestResult {
    let scratch = Scratch::new("liveness")?;
    let file = scratch.spec(
        "JtLive",
        "VARIABLE x\nInit == x = JavaTime\nNext == x' = x\nLive == <>(x = 0)\n",
        "INIT Init\nNEXT Next\nPROPERTY Live\n",
    )?;
    for profile in ["dive", "tlc"] {
        for workers in ["1", "4"] {
            let context = format!("{profile} w={workers}");
            let report = check(&file, profile, workers)?;
            assert_eq!(
                report["verdict"], "liveness-violation",
                "{context}: {report}"
            );
            assert_eq!(report["options"]["java_time"], 7, "{context}: {report}");
            replays(&file, profile, &report["counterexample"]["trace"], &context)?;
        }
    }
    Ok(())
}

#[test]
fn an_alias_renders_the_run_java_time() -> TestResult {
    let scratch = Scratch::new("alias")?;
    let file = scratch.spec(
        "JtAlias",
        "VARIABLE x\nInit == x = 0\nNext == x' = x\nAl == [x |-> x, t |-> JavaTime]\n",
        "INIT Init\nNEXT Next\nALIAS Al\n",
    )?;
    for profile in ["dive", "tlc"] {
        for workers in ["1", "4"] {
            let report = dive(
                "simulate",
                &file,
                profile,
                &[
                    "--traces",
                    "1",
                    "--depth",
                    "2",
                    "--workers",
                    workers,
                    "--seed",
                    "0",
                    "--java-time",
                    "7",
                    "--keep-traces",
                    "all",
                ],
            )?;
            let text = report.to_string();
            assert!(!text.contains("not rendered"), "{text}");
            assert!(text.contains("\"t\":7"), "{profile} w={workers}: {text}");
        }
    }
    Ok(())
}
