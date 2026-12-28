//! `[][Next]_v` where `v` leaves out a variable: TLC warns at startup and
//! takes its steps from `Next` alone. An error after the warning is still
//! reported as the error.

use std::path::Path;
use std::process::Command;

const STRATEGIES: [&[&str]; 3] = [
    &["--strategy", "symbolic"],
    &["--strategy", "compiled"],
    &["--strategy", "symbolic-path", "--path-bound", "6"],
];

fn check(name: &str, options: &[&str]) -> std::io::Result<(Option<i32>, String)> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-subscript/specifications")
        .join(name);
    check_file(&folder.join(format!("{name}.tla")), options)
}

fn check_file(module: &Path, options: &[&str]) -> std::io::Result<(Option<i32>, String)> {
    let done = Command::new(env!("CARGO_BIN_EXE_dive"))
        .arg("check")
        .arg(module)
        .args(options)
        .env_remove("DIVE_COMPAT")
        .output()?;
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&done.stdout),
        String::from_utf8_lossy(&done.stderr)
    );
    Ok((done.status.code(), text))
}

#[test]
fn a_left_out_variable_is_a_warning() -> std::io::Result<()> {
    for options in STRATEGIES {
        for (name, code, warning) in [
            ("Subscript", 0, "contain the state variable y"),
            ("SubscriptComputed", 0, "contain the state variable y"),
            ("SubscriptViolated", 12, "contain the state variable y"),
            ("SubscriptLive", 13, "contain the state variable y"),
        ] {
            let (exit, text) = check(name, options)?;
            assert_eq!(exit, Some(code), "{name} {options:?}: {text}");
            assert_eq!(
                text.matches(warning).count(),
                1,
                "{name} {options:?}: {text}"
            );
        }
    }
    Ok(())
}

/// Every strategy ends with Core's error or refuses.
fn fails(module: &Path) -> std::io::Result<()> {
    let (core, text) = check_file(module, &[])?;
    assert!(!matches!(core, Some(0 | 2 | 3) | None), "{text}");
    for options in STRATEGIES {
        let (exit, text) = check_file(module, options)?;
        assert!(
            exit == core || exit == Some(3),
            "{} {options:?}: {exit:?}, Core {core:?}: {text}",
            module.display()
        );
    }
    let (auto, text) = check_file(module, &["--strategy", "auto"])?;
    assert_eq!(auto, core, "{}: {text}", module.display());
    Ok(())
}

#[test]
fn an_error_after_the_warning_is_no_success() -> std::io::Result<()> {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-subscript/specifications");
    for name in ["SubscriptAssume", "SubscriptFalse", "SubscriptUnassigned"] {
        fails(&corpus.join(name).join(format!("{name}.tla")))?;
    }
    let dir = std::env::temp_dir().join(format!("dive-subscript-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let module = dir.join("M.tla");
    std::fs::write(dir.join("M.cfg"), "SPECIFICATION Spec\nINVARIANT TypeOK\n")?;
    // `Init` or `Next` cannot be evaluated.
    for (init, next) in [("1 \\div x", "x"), ("0", "1 \\div x")] {
        std::fs::write(
            &module,
            format!(
                r"---- MODULE M ----
EXTENDS Integers
VARIABLES x, y
TypeOK == x = 0 /\ y \in 0..1
Init == x = 0 /\ y = {init}
Next == x' = x /\ y' = {next}
Spec == Init /\ [][Next]_x
===="
            ),
        )?;
        fails(&module)?;
    }
    std::fs::remove_dir_all(dir)
}

/// `y = 0` holds after every step of `Next`. It is no invariant of
/// `Init /\ [][Next]_x`, where a step that keeps `x` may change `y`.
/// `Whole` is the same model with every variable in the subscript.
fn write_proof_models(dir: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    for (name, subscript) in [("Whole", "<<x, y>>"), ("Partial", "x")] {
        std::fs::write(
            dir.join(format!("{name}.tla")),
            format!(
                r"---- MODULE {name} ----
EXTENDS Integers
VARIABLES x, y
TypeInvariant == x \in 0..1 /\ y \in 0..1
Inv == y = 0
Candidate == TypeInvariant /\ Inv
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = 0
Spec == Init /\ [][Next]_{subscript}
===="
            ),
        )?;
        std::fs::write(
            dir.join(format!("{name}.cfg")),
            "SPECIFICATION Spec\nINVARIANT TypeInvariant Inv\n",
        )?;
    }
    Ok(())
}

/// The exit status and output of a proof of `name` in `dir`.
fn prove(dir: &Path, name: &str, options: &[&str]) -> std::io::Result<(Option<i32>, String)> {
    let done = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(dir)
        .args(["check", &format!("{name}.tla"), "--output", "json"])
        .args(options)
        .env_remove("DIVE_COMPAT")
        .output()?;
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&done.stdout),
        String::from_utf8_lossy(&done.stderr)
    );
    Ok((done.status.code(), text))
}

/// Every option that claims a proof, or checks a saved one, proves `Whole`
/// and refuses `Partial`.
#[test]
fn a_proof_refuses_a_left_out_variable() -> std::io::Result<()> {
    let dir = std::env::temp_dir().join(format!("dive-subscript-proof-{}", std::process::id()));
    write_proof_models(&dir)?;
    let symbolic = ["--strategy", "symbolic"];
    let finite = ["--strategy", "finite-induction"];
    let path = ["--strategy", "symbolic-path", "--path-bound", "2"];
    let named = [
        "--type-invariant",
        "TypeInvariant",
        "--candidate",
        "Candidate",
    ];
    let routes: [(&[&str], &[&str]); 11] = [
        (&path, &["--k-induction", "1"]),
        (
            &path,
            &["--k-induction", "2", "--write-path-receipt", "path.json"],
        ),
        (&symbolic, &["--prove-inductive"]),
        (
            &symbolic,
            &[&["--prove-inductive", "--property", "Inv"][..], &named].concat(),
        ),
        (&symbolic, &["--property-proof", "Inv"]),
        // Each saved predicate is written for `Whole` first, so the next
        // line offers `Partial` a predicate that proves the other model.
        (&symbolic, &["--write-predicate", "closure.json"]),
        (&symbolic, &["--verify-predicate", "closure.json"]),
        (
            &symbolic,
            &[
                "--property-proof",
                "Inv",
                "--write-predicate",
                "property.json",
            ],
        ),
        (
            &symbolic,
            &[
                "--property-proof",
                "Inv",
                "--verify-predicate",
                "property.json",
            ],
        ),
        (&finite, &["--write-predicate", "finite.json"]),
        (&finite, &["--verify-predicate", "finite.json"]),
    ];
    for (strategy, proof) in routes {
        let options = [strategy, proof].concat();
        let (exit, text) = prove(&dir, "Whole", &options)?;
        assert_eq!(exit, Some(0), "Whole {options:?}: {text}");
        let (exit, text) = prove(&dir, "Partial", &options)?;
        refused(exit, &text, &options);
    }
    // A later revision of a session is refused as the first one is.
    for proof in [&["--prove-inductive"][..], &["--property-proof", "Inv"]] {
        let recheck = ["--recheck", "Partial.tla", "Partial.cfg"];
        let options = [&symbolic[..], proof, &recheck].concat();
        let (exit, text) = prove(&dir, "Whole", &options)?;
        refused(exit, &text, &options);
    }
    std::fs::remove_dir_all(dir)
}

fn refused(exit: Option<i32>, text: &str, options: &[&str]) {
    assert_eq!(exit, Some(3), "{options:?}: {text}");
    assert!(
        text.contains("stuttering subscript omits variables")
            || text.contains("finite induction requires pure bound definitions"),
        "{options:?}: {text}"
    );
}

/// The solver answers that every obligation holds, so only the refusal
/// keeps `Partial` from being proved.
#[cfg(unix)]
#[test]
fn an_smt_proof_refuses_a_left_out_variable() -> std::io::Result<()> {
    use std::os::unix::fs::PermissionsExt;

    let dir = std::env::temp_dir().join(format!("dive-subscript-smt-{}", std::process::id()));
    write_proof_models(&dir)?;
    let solver = dir.join("solver.py");
    std::fs::write(
        &solver,
        "#!/usr/bin/env python3\nimport sys\n\
         print('unsat\\n' * sys.stdin.read().count('(check-sat)'), end='')\n",
    )?;
    std::fs::set_permissions(&solver, std::fs::Permissions::from_mode(0o755))?;
    let solver = solver.to_string_lossy();
    let options = [
        "--strategy",
        "smt",
        "--prove-inductive",
        "--solver",
        &*solver,
    ];
    let (exit, text) = prove(&dir, "Whole", &options)?;
    assert_eq!(exit, Some(0), "{text}");
    assert!(text.contains("\"model_proved\": true"), "{text}");
    let (exit, text) = prove(&dir, "Partial", &options)?;
    refused(exit, &text, &options);
    std::fs::remove_dir_all(dir)
}

#[test]
fn a_property_no_behavior_satisfies_keeps_its_place() -> std::io::Result<()> {
    for name in [
        "SubscriptNever",
        "SubscriptNeverInit",
        "SubscriptNeverError",
    ] {
        let (core, text) = check(name, &[])?;
        assert!(!matches!(core, Some(0 | 2 | 3) | None), "{name}: {text}");
        for options in STRATEGIES {
            let (exit, text) = check(name, options)?;
            assert_eq!(exit, core, "{name} {options:?}: {text}");
            assert_eq!(
                text.matches("contain the state variable y").count(),
                1,
                "{name} {options:?}: {text}"
            );
        }
    }
    Ok(())
}
