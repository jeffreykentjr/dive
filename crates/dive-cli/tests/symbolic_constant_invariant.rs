//! A constant invariant under the symbolic strategies: TRUE is TLC's warning
//! and does not change the verdict; any other constant is the configuration
//! error `dive check` reports. The exit codes are those of the TLC goldens.

use std::path::Path;
use std::process::{Command, Output};

const STRATEGIES: [&[&str]; 4] = [
    &["--strategy", "symbolic"],
    &["--strategy", "compiled"],
    &["--strategy", "symbolic-path", "--path-bound", "4"],
    &["--strategy", "auto"],
];

fn check(name: &str, options: &[&str]) -> std::io::Result<Output> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-constant-invariant/specifications")
        .join(name);
    Command::new(env!("CARGO_BIN_EXE_dive"))
        .arg("check")
        .arg(folder.join(format!("{name}.tla")))
        .args(options)
        .env_remove("DIVE_COMPAT")
        .output()
}

fn exits(name: &str, options: &[&str], code: i32) -> std::io::Result<()> {
    let done = check(name, options)?;
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&done.stdout),
        String::from_utf8_lossy(&done.stderr)
    );
    assert_eq!(done.status.code(), Some(code), "{name} {options:?}: {text}");
    Ok(())
}

#[test]
fn a_true_constant_invariant_warns_and_keeps_the_verdict() -> std::io::Result<()> {
    for options in STRATEGIES {
        let done = check("ConstantTrue", options)?;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&done.stdout),
            String::from_utf8_lossy(&done.stderr)
        );
        // A bounded search that closes nothing has no verdict of its own.
        assert_eq!(done.status.code(), Some(0), "{options:?}: {text}");
        assert!(
            text.contains("is a constant-level formula"),
            "{options:?}: {text}"
        );
        exits("ConstantTrueViolated", options, 12)?;
        exits("ConstantTrueDeadlock", options, 11)?;
    }
    Ok(())
}

#[test]
fn a_false_constant_invariant_is_the_error_dive_check_reports() -> std::io::Result<()> {
    let core = check("ConstantFalse", &[])?
        .status
        .code()
        .unwrap_or_default();
    assert_ne!(core, 0);
    for options in STRATEGIES {
        exits("ConstantFalse", options, core)?;
    }
    Ok(())
}
