//! Invariants at symbolic startup. TRUE produces TLC's warning. Other
//! constants and missing names produce the configuration error from Core.

use std::path::Path;
use std::process::{Command, Output};

const STRATEGIES: [&[&str]; 4] = [
    &["--strategy", "symbolic"],
    &["--strategy", "compiled"],
    &["--strategy", "symbolic-path", "--path-bound", "4"],
    &["--strategy", "auto", "--output", "json"],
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

#[test]
fn an_undefined_invariant_is_a_configuration_error_in_both_profiles() -> std::io::Result<()> {
    let dir = std::env::temp_dir().join(format!("dive-missing-invariant-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let spec = dir.join("Missing.tla");
    std::fs::write(
        &spec,
        "---- MODULE Missing ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
    )?;
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Attacks2\n",
    )?;
    for options in STRATEGIES {
        for profile in ["--compat=dive", "--compat=tlc"] {
            for (convention, status) in [("tlc", 151), ("native", 1)] {
                let done = Command::new(env!("CARGO_BIN_EXE_dive"))
                    .arg("check")
                    .arg(&spec)
                    .args(options)
                    .args([profile, "--output", "json", "--exit-codes", convention])
                    .env_remove("DIVE_COMPAT")
                    .output()?;
                let text = String::from_utf8_lossy(&done.stdout);
                assert_eq!(
                    done.status.code(),
                    Some(status),
                    "{options:?} {profile} {convention}: {text}"
                );
                let report: serde_json::Value = serde_json::from_slice(&done.stdout)?;
                assert_eq!(report["verdict"], "model-error", "{text}");
                assert_eq!(
                    report["tlc"]["name"], "TLC_CONFIG_SPECIFIED_NOT_DEFINED",
                    "{text}"
                );
                assert!(text.contains("Attacks2"), "{text}");
            }
        }
    }
    std::fs::remove_dir_all(dir)
}

#[test]
fn a_constant_from_a_searched_module_is_read() -> std::io::Result<()> {
    for flag in ["--library-path", "--module-path"] {
        let folder = std::env::temp_dir().join(format!(
            "dive-constant-invariant{flag}-{}",
            std::process::id()
        ));
        let library = folder.join("library");
        std::fs::create_dir_all(&library)?;
        std::fs::write(
            folder.join("M.tla"),
            "---- MODULE M ----\nEXTENDS Lib\nVARIABLE x\nTypeOK == x \\in {0}\n\
             Init == x = 0\nNext == x' = x\n====\n",
        )?;
        std::fs::write(
            folder.join("M.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
        )?;
        for (value, code) in [("TRUE", 0), ("FALSE", 151)] {
            std::fs::write(
                library.join("Lib.tla"),
                format!("---- MODULE Lib ----\nInv == {value}\n====\n"),
            )?;
            for options in STRATEGIES {
                let done = Command::new(env!("CARGO_BIN_EXE_dive"))
                    .arg("check")
                    .arg(folder.join("M.tla"))
                    .args(options)
                    .arg(flag)
                    .arg(&library)
                    .env_remove("DIVE_COMPAT")
                    .output()?;
                let text = format!(
                    "{}{}",
                    String::from_utf8_lossy(&done.stdout),
                    String::from_utf8_lossy(&done.stderr)
                );
                assert_eq!(done.status.code(), Some(code), "{flag} {options:?}: {text}");
                // With a search path `auto` is `dive check`, whose report
                // does not print the warning.
                if value == "TRUE" && options[1] != "auto" {
                    assert!(
                        text.contains("is a constant-level formula"),
                        "{flag} {options:?}: {text}"
                    );
                }
            }
        }
        std::fs::remove_dir_all(&folder)?;
    }
    Ok(())
}

#[test]
fn a_later_revision_does_not_hide_an_earlier_result() -> std::io::Result<()> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-constant-invariant/specifications");
    let broken = folder.join("ConstantFalse");
    for (first, verdict) in [
        ("ConstantTrueViolated", "invariant-violation"),
        ("ConstantTrueDeadlock", "deadlock"),
    ] {
        let done = Command::new(env!("CARGO_BIN_EXE_dive"))
            .arg("check")
            .arg(folder.join(first).join(format!("{first}.tla")))
            .args(["--strategy", "symbolic", "--recheck"])
            .arg(broken.join("ConstantFalse.tla"))
            .arg(broken.join("ConstantFalse.cfg"))
            .env_remove("DIVE_COMPAT")
            .output()?;
        let text = String::from_utf8_lossy(&done.stdout);
        assert!(
            text.lines().next().is_some_and(|row| row.contains(verdict)),
            "{first}: {text}"
        );
        assert_ne!(done.status.code(), Some(151), "{first}: {text}");
    }
    Ok(())
}

#[test]
fn dive_check_prints_the_warning_for_each_constant_invariant_once() -> std::io::Result<()> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-constant-invariant/specifications/ConstantTrue");
    let live = std::env::temp_dir().join(format!("dive-constant-live-{}", std::process::id()));
    std::fs::create_dir_all(&live)?;
    let module = std::fs::read_to_string(folder.join("ConstantTrue.tla"))?;
    std::fs::write(
        live.join("ConstantTrue.tla"),
        module.replace("\n====", "\nLive == <>TRUE\n===="),
    )?;
    let config = std::fs::read_to_string(folder.join("ConstantTrue.cfg"))?;
    std::fs::write(
        live.join("ConstantTrue.cfg"),
        format!("{config}\nPROPERTY Live\n"),
    )?;
    for folder in [folder.as_path(), live.as_path()] {
        for options in [&[][..], &["--compat=tlc"], &["--workers", "4"]] {
            let done = Command::new(env!("CARGO_BIN_EXE_dive"))
                .arg("check")
                .arg(folder.join("ConstantTrue.tla"))
                .args(options)
                .env_remove("DIVE_COMPAT")
                .output()?;
            let text = String::from_utf8_lossy(&done.stdout);
            assert_eq!(done.status.code(), Some(0), "{options:?}: {text}");
            for name in ["Inv", "Also"] {
                let warning = format!("Warning: The invariant {name} is a constant-level formula");
                assert_eq!(text.matches(&warning).count(), 1, "{options:?}: {text}");
            }
        }
    }
    std::fs::remove_dir_all(live)
}

#[test]
fn failed_assumptions_keep_earlier_invariant_warnings() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-assume-warnings-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let path = dir.join("Assumptions.tla");
    std::fs::write(
        path.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv Also\n",
    )?;
    for assumption in ["FALSE", r"1 \div 0 = 0"] {
        std::fs::write(
            &path,
            format!(
                r"---- MODULE Assumptions ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Inv == TRUE
Also == 1 = 1
ASSUME {assumption}
===="
            ),
        )?;
        for profile in [&[][..], &["--compat=tlc"]] {
            let run = |extra: &[&str]| {
                Command::new(env!("CARGO_BIN_EXE_dive"))
                    .arg("check")
                    .arg(&path)
                    .args(profile)
                    .args(extra)
                    .env_remove("DIVE_COMPAT")
                    .output()
            };
            let human = run(&[])?;
            let text = String::from_utf8_lossy(&human.stdout);
            assert!(!human.status.success(), "{text}");
            let json = run(&["--output", "json"])?;
            assert_eq!(json.status, human.status);
            let result: serde_json::Value = serde_json::from_slice(&json.stdout)?;
            let warnings = result["warnings"].as_array().ok_or("no warnings")?;
            assert_eq!(warnings.len(), 2, "{result}");
            for (i, name) in ["Inv", "Also"].iter().enumerate() {
                let line = format!("The invariant {name} is a constant-level formula");
                assert_eq!(text.matches(&line).count(), 1, "{text}");
                assert_eq!(warnings[i]["code"], 2149);
                assert!(
                    warnings[i]["message"]
                        .as_str()
                        .is_some_and(|s| s.starts_with(&line))
                );
            }
        }
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn invariant_warnings_precede_liveness_even_if_assume_fails()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-sym-assume-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let path = dir.join("Warnings.tla");
    std::fs::write(
        path.with_extension("cfg"),
        "CONSTANT S = {p1,p2}\nINIT Init\nNEXT Next\nINVARIANT Inv Also\nSYMMETRY Sym\nPROPERTY Live\n",
    )?;
    for (assumption, exit) in [("FALSE", 10), (r"1 \div 0 = 0", 10), ("TRUE", 0)] {
        std::fs::write(
            &path,
            format!(
                r"---- MODULE Warnings ----
EXTENDS Naturals, TLC
CONSTANT S
VARIABLE x
Init == x = 0
Next == x' = 1-x
Inv == TRUE
Also == 1 = 1
Sym == Permutations(S)
Live == <>TRUE
ASSUME {assumption}
===="
            ),
        )?;
        for profile in [&[][..], &["--compat=tlc"]] {
            let run = |extra: &[&str]| {
                Command::new(env!("CARGO_BIN_EXE_dive"))
                    .arg("check")
                    .arg(&path)
                    .args(profile)
                    .args(extra)
                    .env_remove("DIVE_COMPAT")
                    .output()
            };
            let human = run(&[])?;
            let text = String::from_utf8_lossy(&human.stdout);
            assert_eq!(human.status.code(), Some(exit), "{text}");
            let mut lines = text.lines().filter_map(|s| s.strip_prefix("Warning: "));
            for prefix in [
                "The invariant Inv ",
                "The invariant Also ",
                "Declaring symmetry during liveness",
            ] {
                assert!(
                    lines.next().is_some_and(|s| s.starts_with(prefix)),
                    "{text}"
                );
            }
            assert!(lines.next().is_none(), "{text}");
            let json = run(&["--output", "json"])?;
            assert_eq!(json.status, human.status);
            let result: serde_json::Value = serde_json::from_slice(&json.stdout)?;
            let warnings = result["warnings"].as_array().ok_or("no warnings")?;
            let codes: Vec<_> = warnings.iter().filter_map(|w| w["code"].as_u64()).collect();
            assert_eq!(codes, [2149, 2149, 2279], "{result}");
            assert_eq!(warnings.len(), 3);
        }
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
