//! Every engine reports an evaluation error of an `Init` branch, whichever
//! state a finding would start from. The trace validator does not: it looks
//! only for the trace's first state. The occupancy strategy admits no
//! disjunctive `Init` and refuses the model.

use std::fs;
use std::process::Command;

const MODULE: &str = r"---- MODULE InitError ----
EXTENDS Naturals
VARIABLES x, y
Init == \/ /\ x = 1
           /\ y = x \div 0
        \/ /\ x = 0
           /\ y = 0
Next == UNCHANGED <<x, y>>
TypeInvariant == x \in 0..1 /\ y \in 0..1
Bad == x # 0
====
";

#[test]
fn every_engine_reports_the_error_of_another_init_branch() -> std::io::Result<()> {
    let folder = std::env::temp_dir().join(format!("dive-init-errors-{}", std::process::id()));
    fs::create_dir_all(&folder)?;
    fs::write(folder.join("InitError.tla"), MODULE)?;
    let routes: [&[&str]; 8] = [
        &[],
        &["--strategy", "auto"],
        &["--strategy", "symbolic"],
        &["--strategy", "compiled"],
        &["--strategy", "occupancy"],
        &["--strategy", "finite-induction"],
        &["--strategy", "symbolic-path", "--path-bound", "2"],
        &["--strategy", "bounded-path", "--path-bound", "2"],
    ];
    for invariants in ["TypeInvariant", "TypeInvariant Bad"] {
        fs::write(
            folder.join("InitError.cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANTS {invariants}\n"),
        )?;
        for route in routes {
            let output = Command::new(env!("CARGO_BIN_EXE_dive"))
                .current_dir(&folder)
                .args(["check", "InitError.tla", "--output", "json"])
                .args(route)
                .output()?;
            let text = format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(!output.status.success(), "{route:?}: {text}");
            let reported = if route.contains(&"occupancy") {
                text.contains("unsupported")
            } else {
                ["division by zero", "DivisionByZero", "\\\\div is 0"]
                    .iter()
                    .any(|words| text.contains(words))
            };
            assert!(reported, "{route:?} with {invariants}: {text}");
        }
    }
    fs::remove_dir_all(&folder)
}
