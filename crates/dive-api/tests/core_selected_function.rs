//! A function selected from another value and applied as an action (#2505):
//! Core enumerates its body as the pinned TLC does, in both profiles.

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

type Outcome<T> = Result<T, Box<dyn std::error::Error>>;

/// The exit code and the generated and distinct states.
fn check(file: &Path, compat_tlc: bool) -> Outcome<(i32, Option<u64>, Option<u64>)> {
    let request = CheckRequest {
        file: file.to_path_buf(),
        config: Some(file.with_extension("cfg")),
        workers: Some(1),
        compat_tlc,
        seed: Some(0),
        fp: Some(0),
        ..Default::default()
    };
    let outcome = check_file_core_opts(&request, "")?;
    let doc = outcome.to_json();
    Ok((
        i32::from(outcome.exit_code_for(ExitConvention::Tlc)),
        doc["statistics"]["generated"].as_u64(),
        doc["statistics"]["distinct"].as_u64(),
    ))
}

/// Checks `next` from `x = 0` beside `defs`.
fn check_text(
    defs: &str,
    next: &str,
    compat_tlc: bool,
) -> Outcome<(i32, Option<u64>, Option<u64>)> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let folder = std::env::temp_dir().join(format!(
        "dive-selected-function-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&folder)?;
    let file = folder.join("Selected.tla");
    std::fs::write(
        &file,
        format!(
            "---- MODULE Selected ----\nEXTENDS Integers\nVARIABLE x\n{defs}\nInit == x = 0\nNext == {next}\n====\n"
        ),
    )?;
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )?;
    let found = check(&file, compat_tlc);
    std::fs::remove_dir_all(&folder)?;
    found
}

/// Every model of the corpus, by its golden. The two registered count
/// differences are D-079 and D-080.
#[test]
fn corpus_counts_are_tlc_counts() -> Outcome<()> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let models = "selected-function-action/specifications/SelectedFunction";
    let mut seen = 0;
    for entry in std::fs::read_dir(root.join("corpus").join(models))? {
        let file = entry?.path();
        if file.extension().is_none_or(|e| e != "tla") {
            continue;
        }
        seen += 1;
        let name = file
            .file_stem()
            .and_then(|n| n.to_str())
            .unwrap_or_default();
        let golden: serde_json::Value = serde_json::from_slice(&std::fs::read(
            root.join("golden/tlc-2026.10.06.014338")
                .join(models)
                .join(format!("{name}.cfg.json")),
        )?)?;
        let golden = &golden["result"];
        let exit = golden["exit_code"].as_i64();
        let tlc = golden["counts"]["states_generated"].as_u64();
        let generated = match name {
            "BuiltArgument" => {
                assert_eq!(tlc, Some(3));
                Some(5)
            }
            "ExceptApplied" => {
                assert_eq!(tlc, Some(5));
                Some(3)
            }
            _ => tlc,
        };
        for compat_tlc in [false, true] {
            let found = check(&file, compat_tlc)?;
            assert_eq!(Some(i64::from(found.0)), exit, "{name} {compat_tlc}");
            if exit == Some(0) {
                assert_eq!(found.1, generated, "{name} {compat_tlc}");
                assert_eq!(
                    found.2,
                    golden["counts"]["distinct_states"].as_u64(),
                    "{name} {compat_tlc}"
                );
            }
        }
    }
    assert_eq!(seen, 19);
    Ok(())
}

/// The exit code and counts are the pinned TLC's unless a comment says so.
#[test]
fn selections_that_must_not_be_enumerated_blindly() -> Outcome<()> {
    const TWO: &str = "L == [k \\in {1, 2} |-> k = k \\/ x = x]";
    for (defs, next, exit, generated, distinct) in [
        // The guard comes after the last assignment: one Boolean.
        (TWO, "x' = 1 - x /\\ [a |-> L].a[1]", 0, 3, 2),
        // A bound value is built.
        (
            TWO,
            "(\\E r \\in {[a |-> L]} : r.a[1]) /\\ x' = 1 - x",
            0,
            3,
            2,
        ),
        // The updated entry is another function.
        (
            TWO,
            "[[a |-> 1] EXCEPT !.a = L].a[1] /\\ x' = 1 - x",
            0,
            5,
            2,
        ),
        (
            TWO,
            "[[a |-> L, n |-> 1] EXCEPT !.n = @ + 1].a[1] /\\ x' = 1 - x",
            0,
            5,
            2,
        ),
        // D-080: TLC finds 2 distinct states here.
        (TWO, "[L EXCEPT ![1] = FALSE][1] /\\ x' = 1 - x", 0, 1, 1),
        (
            TWO,
            "[[a |-> L] EXCEPT !.a[1] = FALSE].a[1] /\\ x' = 1 - x",
            0,
            1,
            1,
        ),
        // A constant definition is built at start-up, also where only a LET
        // or an instance names it.
        (
            "R == [a |-> [k \\in 0..1 |-> k = k \\/ k < 2]]",
            "(LET m == [a |-> R, b |-> {x}] IN m.a).a[1] /\\ x' = 1 - x",
            0,
            3,
            2,
        ),
        (
            "---- MODULE Sub ----\nVARIABLE v\nR == [a |-> [k \\in {0, 1} |-> k = k \\/ k = k]]\n====\nI == INSTANCE Sub WITH v <- x",
            "(LET m == [a |-> I!R] IN m.a).a[1] /\\ x' = 1 - x",
            0,
            3,
            2,
        ),
        // An error after several successors of one disjunct: validation
        // counts the same successors.
        (
            TWO,
            "([a |-> L].a[1] \\/ 1 \\div x > 0) /\\ x' = 1 - x",
            255,
            0,
            0,
        ),
        // An error in a part that TLC evaluates is not skipped.
        (
            TWO,
            "[a |-> L, b |-> 1 \\div x].a[1] /\\ x' = 1 - x",
            255,
            0,
            0,
        ),
        (TWO, "<<L, 1 \\div x>>[1][1] /\\ x' = 1 - x", 255, 0, 0),
        (
            TWO,
            "[[a |-> L, b |-> 1] EXCEPT !.b = 1 \\div x].a[1] /\\ x' = 1 - x",
            255,
            0,
            0,
        ),
    ] {
        for compat_tlc in [false, true] {
            let found = check_text(defs, next, compat_tlc)?;
            assert_eq!(found.0, exit, "{next} {compat_tlc}: {found:?}");
            if exit == 0 {
                assert_eq!(
                    (found.1, found.2),
                    (Some(generated), Some(distinct)),
                    "{next} {compat_tlc}"
                );
            }
        }
    }
    Ok(())
}
