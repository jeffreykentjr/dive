//! `--time-limit` stops `dive simulate` and `dive dfid` while they evaluate
//! constant definitions, before the first state (#2672).

use std::process::Command;

/// No test finishes evaluating `Slow`: a loop, and a recursion, which Core
/// leaves to the independent evaluator when it prepares its plan.
const SLOW: [(&str, &str); 2] = [
    (
        "Loop",
        r"Slow == \A a \in 1..60000 : \A b \in 1..60000 : a + b > 0",
    ),
    (
        "Recursion",
        "RECURSIVE F(_)\nF(n) == IF n < 2 THEN n ELSE F(n - 1) + F(n - 2)\nSlow == F(70) > 0",
    ),
];

#[test]
fn a_time_limit_stops_the_evaluation_of_constants() -> Result<(), Box<dyn std::error::Error>> {
    let folder = std::env::temp_dir().join(format!("dive-mode-loading-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let places = [
        ("Guard", "Next == Slow /\\ x' = 1 - x", ""),
        ("Invariant", "Next == x' = 1 - x", "INVARIANT Slow\n"),
        ("Assume", "Next == x' = 1 - x\nASSUME Slow", ""),
    ];
    let models = SLOW
        .iter()
        .flat_map(|slow| places.iter().map(move |place| (slow, place)));
    for ((kind, slow), (place, text, role)) in models {
        let name = format!("{kind}{place}");
        std::fs::write(
            folder.join(format!("{name}.tla")),
            format!(
                "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\n{slow}\nInit == x = 0\n{text}\n====\n"
            ),
        )?;
        std::fs::write(
            folder.join(format!("{name}.cfg")),
            format!("INIT Init\nNEXT Next\n{role}"),
        )?;
        for mode in [
            &["simulate", "--traces", "1", "--depth", "3"][..],
            &["dfid", "--max-level", "3"],
        ] {
            for compat in ["dive", "tlc"] {
                let output = Command::new(env!("CARGO_BIN_EXE_dive"))
                    .current_dir(&folder)
                    .env("DIVE_COMPAT", compat)
                    .args(mode)
                    .arg(format!("{name}.tla"))
                    .args(["--seed", "0", "--output", "json", "--time-limit", "1s"])
                    .output()?;
                let what = format!("{name} {mode:?} {compat}: {output:?}");
                assert_eq!(output.status.code(), Some(5), "{what}");
                let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
                assert_eq!(report["result"], "stopped", "{what}");
                assert_eq!(report["stopped"]["resource"], "time", "{what}");
                assert_eq!(report["statistics"]["generated"].as_u64().unwrap_or(0), 0);
            }
        }
    }
    std::fs::remove_dir_all(&folder)?;
    Ok(())
}
