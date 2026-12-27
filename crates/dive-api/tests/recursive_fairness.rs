//! Fairness and `ENABLED` in a temporal formula on a recursive operator that
//! assigns variables (issue #2560).
//!
//! Every model was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0. Each generates 10 states, 3 distinct, and exits 0 or
//! 13. A property that holds has a twin that does not: its negation.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::{Path, PathBuf};

use dive_api::{CheckRequest, ExitConvention, check_file};
use serde_json::{Value, json};

/// A recursive operator, its call `{A}`, and whether each of `FORMULAS`
/// holds.
struct Case {
    name: &'static str,
    defs: &'static str,
    call: &'static str,
    holds: [bool; 6],
}

/// The fairness of the specification and the property.
const FORMULAS: [(&str, &str); 6] = [
    ("WF_x({A})", "[]<>(x = 2)"),
    ("WF_x({A})", "<>(x # 0)"),
    ("SF_x({A})", "WF_x({A})"),
    ("WF_x({A})", "[]<><<{A}>>_x"),
    ("TRUE", "[]<>(ENABLED <<{A}>>_x)"),
    ("TRUE", "<>[](~ENABLED <<{A}>>_x)"),
];

const CASES: &[Case] = &[
    Case {
        name: "Reset",
        defs: "RECURSIVE A(_)\nA(k) == IF k = 0 THEN x' = 0 ELSE A(k - 1)",
        call: "A(x)",
        holds: [false, false, true, false, false, false],
    },
    Case {
        name: "Upward",
        defs: "RECURSIVE A(_)\nA(k) == IF k = 0 THEN x' \\in {0, 2} /\\ x' > x ELSE A(k - 1)",
        call: "A(x)",
        holds: [true, true, true, false, false, false],
    },
    Case {
        name: "Alternatives",
        defs: "RECURSIVE A(_)\nA(k) == x' = k \\/ (k > 0 /\\ A(k - 1))",
        call: "A(2)",
        holds: [false, true, true, true, true, false],
    },
    Case {
        name: "Unchanged",
        defs: "RECURSIVE A(_)\nA(k) == IF k = 0 THEN UNCHANGED x ELSE A(k - 1)",
        call: "A(x)",
        holds: [false, false, true, false, false, true],
    },
    Case {
        name: "AssignedArgument",
        defs: "RECURSIVE A(_, _)\nA(k, p) == IF k = 0 THEN p \\in 0..2 ELSE A(k - 1, p)",
        call: "A(x, x')",
        holds: [false, true, true, true, true, false],
    },
    Case {
        name: "QueryInside",
        defs: "RECURSIVE A(_, _)\nA(k, p) == IF k = 0 THEN p = 1 /\\ ENABLED (x' = 1) ELSE A(k - 1, p)",
        call: "A(1, x')",
        holds: [false, true, true, false, false, false],
    },
];

struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn check(dir: &Path, case: &Case, formula: usize, negated: bool, compat_tlc: bool) -> Value {
    let (fairness, property) = FORMULAS[formula];
    let not = if negated { "~" } else { "" };
    let module = format!(
        "---- MODULE Model ----\nEXTENDS Integers\nVARIABLE x\n{}\nInit == x = 0\nNext == x' \\in 0..2\n\
         Spec == Init /\\ [][Next]_x /\\ {fairness}\nLive == {not}({property})\n====\n",
        case.defs
    )
    .replace("{A}", case.call);
    let file = dir.join("Model.tla");
    std::fs::write(&file, module).expect("module");
    std::fs::write(
        file.with_extension("cfg"),
        "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("cfg");
    let report = check_file(&CheckRequest {
        file,
        compat_tlc,
        seed: Some(0),
        fp: Some(0),
        workers: Some(1),
        ..CheckRequest::default()
    })
    .expect("checked");
    let mut doc = report.to_json();
    doc["exit"] = json!(report.exit_code_for(ExitConvention::Tlc));
    doc
}

#[test]
fn fairness_on_a_recursive_action_matches_tlc() {
    let dir =
        Dir(std::env::temp_dir().join(format!("dive-recursive-fairness-{}", std::process::id())));
    std::fs::create_dir_all(&dir.0).expect("temp dir");
    for case in CASES {
        for (formula, &holds) in case.holds.iter().enumerate() {
            for compat_tlc in [false, true] {
                let twins: &[bool] = if holds { &[false, true] } else { &[false] };
                for &negated in twins {
                    let at = format!(
                        "{} formula {formula} negated={negated} compat={compat_tlc}",
                        case.name
                    );
                    let doc = check(&dir.0, case, formula, negated, compat_tlc);
                    let success = holds && !negated;
                    assert_eq!(doc["exit"], if success { 0 } else { 13 }, "{at}: {doc:#}");
                    assert_eq!(doc["statistics"]["generated"], 10, "{at}");
                    assert_eq!(doc["statistics"]["distinct"], 3, "{at}");
                    if !success {
                        assert_eq!(doc["property"], "Live", "{at}");
                        assert_eq!(doc["counterexample"]["validation"], "valid", "{at}");
                    }
                }
            }
        }
    }
}
