//! `--time-limit` stops operations on large sets with `--compat=tlc`, in the
//! check and in the confirmation of a counterexample (#2844).

use std::process::Command;
use std::time::{Duration, Instant};

#[test]
fn a_time_limit_stops_large_set_operations() -> Result<(), Box<dyn std::error::Error>> {
    let ints = |k: u8| format!("{{i * {k} + 0 * x : i \\in 1..400000}}");
    let pairs = |k: u8| format!("{{<<i * {k}, x>> : i \\in 1..400000}}");
    let models = [
        // Not violated: the check itself has to stop.
        format!("Cardinality({} \\cap {}) = 200000", pairs(1), pairs(2)),
        // Violated: the confirmation has to stop.
        format!("~(Cardinality({} \\cap {}) > 5)", ints(2), ints(3)),
        format!("~(Cardinality({} \\ {}) > 5)", ints(2), ints(3)),
        format!("~(Cardinality({} \\cup {}) > 5)", ints(2), ints(3)),
        format!("~(Cardinality(UNION {{{}, {}}}) > 5)", ints(2), ints(3)),
    ];
    let folder = std::env::temp_dir().join(format!("dive-tlc-set-stops-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    std::fs::write(
        folder.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    for invariant in models {
        std::fs::write(
            folder.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1\nInv == x > 0 => {invariant}\n====\n"
            ),
        )?;
        let start = Instant::now();
        let output = Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder)
            .args(["check", "M.tla", "--compat=tlc", "--output", "json"])
            .args(["--workers", "1", "--time-limit", "4s"])
            .output()?;
        let what = format!("{invariant}: {output:?}");
        assert!(start.elapsed() < Duration::from_secs(30), "{what}");
        let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
        if invariant.starts_with('~') {
            // The violation stands, and the report says it is unconfirmed.
            assert_eq!(output.status.code(), Some(12), "{what}");
            let notes = report["notes"].to_string();
            assert!(notes.contains("was not independently validated"), "{what}");
        } else {
            assert_eq!(output.status.code(), Some(5), "{what}");
            assert_eq!(report["verdict"], "stopped", "{what}");
            assert_eq!(report["stopped"]["resource"], "time", "{what}");
        }
    }
    std::fs::remove_dir_all(&folder)?;
    Ok(())
}
