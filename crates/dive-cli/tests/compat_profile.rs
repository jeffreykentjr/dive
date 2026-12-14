//! One profile rule for `dive check`, Core and the symbolic strategies:
//! `--compat=P`, `--compat P` and `DIVE_COMPAT=P` take `tlc` or `dive`, the
//! flag wins over the environment, and any other value is a usage error.

use std::path::PathBuf;
use std::process::{Command, Output};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Model(PathBuf);

impl Model {
    fn new(test: &str) -> std::io::Result<Self> {
        let folder =
            std::env::temp_dir().join(format!("dive-compat-{test}-{}", std::process::id()));
        std::fs::create_dir_all(&folder)?;
        std::fs::write(
            folder.join("Flag.tla"),
            "---- MODULE Flag ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == x' = IF x = 2 THEN 0 ELSE x + 1\nTypeOK == x \\in 0..2\n====\n",
        )?;
        std::fs::write(
            folder.join("Flag.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        )?;
        Ok(Self(folder))
    }

    fn check(&self, environment: Option<&str>, args: &[&str]) -> std::io::Result<Output> {
        let mut command = Command::new(env!("CARGO_BIN_EXE_dive"));
        command
            .current_dir(&self.0)
            .env_clear()
            .env("PATH", "/nonexistent")
            .args(["check", "Flag.tla", "--output", "json"])
            .args(args);
        if let Some(profile) = environment {
            command.env("DIVE_COMPAT", profile);
        }
        command.output()
    }
}

impl Drop for Model {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `(DIVE_COMPAT, flags, profile)` for every spelling and the precedence
/// of the flag over the environment.
const SPELLINGS: [(Option<&str>, &[&str], &str); 9] = [
    (None, &[], "dive"),
    (None, &["--compat=tlc"], "tlc"),
    (None, &["--compat", "tlc"], "tlc"),
    (Some("tlc"), &[], "tlc"),
    (None, &["--compat=dive"], "dive"),
    (None, &["--compat", "dive"], "dive"),
    (Some("dive"), &[], "dive"),
    (Some("tlc"), &["--compat=dive"], "dive"),
    (Some("TLC"), &["--compat", "tlc"], "tlc"),
];

/// `(DIVE_COMPAT, flags)` that name no profile.
const UNKNOWN: [(Option<&str>, &[&str]); 4] = [
    (Some("TLC"), &[]),
    (None, &["--compat=TLC"]),
    (None, &["--compat", "none"]),
    (Some("dive"), &["--compat="]),
];

#[test]
fn core_takes_each_spelling_and_the_flag_first() -> Checked {
    let model = Model::new("core")?;
    for (environment, flags, profile) in SPELLINGS {
        let run = model.check(environment, flags)?;
        assert!(run.status.success(), "{environment:?} {flags:?}: {run:?}");
        let report: serde_json::Value = serde_json::from_slice(&run.stdout)?;
        assert_eq!(
            report["options"]["profile"], profile,
            "{environment:?} {flags:?}"
        );
    }
    for (environment, flags) in UNKNOWN {
        let run = model.check(environment, flags)?;
        assert_eq!(
            run.status.code(),
            Some(2),
            "{environment:?} {flags:?}: {run:?}"
        );
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(stderr.contains("expects `tlc` or `dive`"), "{stderr}");
    }
    Ok(())
}

#[test]
fn the_symbolic_strategies_take_the_same_rule() -> Checked {
    let model = Model::new("symbolic")?;
    let symbolic = ["--strategy", "symbolic", "--type-invariant", "TypeOK"];
    for (environment, flags, _) in SPELLINGS {
        let run = model.check(environment, &[&symbolic[..], flags].concat())?;
        assert!(run.status.success(), "{environment:?} {flags:?}: {run:?}");
    }
    for (environment, flags) in UNKNOWN {
        let run = model.check(environment, &[&symbolic[..], flags].concat())?;
        assert_eq!(
            run.status.code(),
            Some(2),
            "{environment:?} {flags:?}: {run:?}"
        );
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(stderr.contains("expects `tlc` or `dive`"), "{stderr}");
    }
    Ok(())
}

/// Finite induction refuses the TLC profile, and takes its profile by the
/// shared rule: an unknown `DIVE_COMPAT` is a usage error, not the TLC
/// profile.
#[test]
fn finite_induction_takes_the_same_rule() -> Checked {
    let model = Model::new("finite")?;
    let finite = ["--strategy", "finite-induction"];
    for (environment, flags) in [(Some("tlc"), &[][..]), (None, &["--compat=tlc"][..])] {
        let run = model.check(environment, &[&finite[..], flags].concat())?;
        // Refused by name, Core's unsupported status (ADR 0173).
        assert_eq!(
            run.status.code(),
            Some(3),
            "{environment:?} {flags:?}: {run:?}"
        );
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(!stderr.contains("expects `tlc` or `dive`"), "{run:?}");
    }
    for (environment, flags) in UNKNOWN {
        let run = model.check(environment, &[&finite[..], flags].concat())?;
        assert_eq!(
            run.status.code(),
            Some(2),
            "{environment:?} {flags:?}: {run:?}"
        );
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(stderr.contains("expects `tlc` or `dive`"), "{stderr}");
    }
    Ok(())
}
