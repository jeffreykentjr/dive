//! A recursive operator used as an action assigns variables and has one
//! successor per way through its body, as any other action has (issues #2534
//! and #2538).
//!
//! Every case was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0, with its lazy-value cache on and off: with `x < 5`
//! as the invariant it exits 0 with the counts given, and with the
//! invariant of `violated` it exits 12.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::{Path, PathBuf};

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::{Value, json};

struct Case {
    name: &'static str,
    defs: &'static str,
    init: &'static str,
    next: &'static str,
    /// Generated and distinct states, and the depth.
    counts: [u64; 3],
    /// An invariant some reachable state violates.
    violated: Option<&'static str>,
}

macro_rules! case {
    ($name:literal, $defs:literal, $next:literal, $counts:expr, $violated:expr) => {
        Case {
            name: $name,
            defs: $defs,
            init: "x = 0",
            next: $next,
            counts: $counts,
            violated: $violated,
        }
    };
}

const CASES: &[Case] = &[
    // The six actions of #2534.
    case!(
        "StateArgument",
        "RECURSIVE A(_)\nA(k) == IF k = 0 THEN x' = 0 ELSE A(k - 1)",
        "A(x)",
        [2, 1, 1],
        None
    ),
    case!(
        "Alternatives",
        r"RECURSIVE A(_)
A(k) == x' = k \/ (k > 0 /\ A(k - 1))",
        "A(2)",
        [10, 3, 2],
        Some("x < 1")
    ),
    case!(
        "AlternativesInElse",
        r"RECURSIVE A(_)
A(k) == IF k = 0 THEN x' = 0 ELSE x' = k \/ A(k - 1)",
        "A(2)",
        [10, 3, 2],
        Some("x < 1")
    ),
    case!(
        "Guarded",
        r"RECURSIVE A(_)
A(k) == k > 0 /\ (x' = k \/ A(k - 1))",
        "A(2)",
        [7, 3, 2],
        Some("x < 1")
    ),
    case!(
        "GuardedElse",
        r"RECURSIVE A(_)
A(k) == IF k = 0 THEN x' = 0 ELSE k > 0 /\ A(k - 1)",
        "A(2)",
        [2, 1, 1],
        None
    ),
    case!(
        "CaseArm",
        "RECURSIVE A(_)\nA(k) == CASE k = 0 -> x' = 0 [] OTHER -> A(k - 1)",
        "A(2)",
        [2, 1, 1],
        None
    ),
    // The argument is the variable the body assigns (#2538).
    case!(
        "AssignedArgument",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN p = 1 /\ ENABLED (x' = 1) ELSE R(n - 1, p)",
        r"R(1, x') /\ x' = 1",
        [3, 2, 2],
        Some("x < 1")
    ),
    case!(
        "AssignedCapture",
        r"N(q) == LET RECURSIVE R(_, _)
  R(n, p) == IF n = 0 THEN p = 1 /\ ENABLED (x' = 1) ELSE R(n - 1, p)
 IN R(1, x') /\ x' = 1",
        "N(2)",
        [3, 2, 2],
        Some("x < 1")
    ),
    case!(
        "AssignedAlternatives",
        r"RECURSIVE A(_, _)
A(k, p) == p = k \/ (k > 0 /\ A(k - 1, p))",
        "A(2, x')",
        [10, 3, 2],
        Some("x < 1")
    ),
    case!(
        "ActionArgument",
        r"RECURSIVE A(_, _)
A(k, p) == IF k = 0 THEN p ELSE x' = k \/ A(k - 1, p)",
        "A(2, x' = 4)",
        [13, 4, 2],
        Some("x # 2")
    ),
    // An operand is read again after another alternative has assigned `x`.
    case!(
        "OperandAcrossAlternatives",
        r"RECURSIVE A(_, _)
A(k, p) == IF k = 0 THEN p > 2 ELSE (x' = 1 \/ x' = 2) /\ A(k - 1, p + 0)",
        "A(1, x' + 1)",
        [3, 2, 2],
        Some("x # 2")
    ),
    // The rest of the action runs in its own frame after a call.
    case!(
        "ThenConjunct",
        r"RECURSIVE A(_)
A(k) == IF k = 0 THEN x' \in 0..2 ELSE A(k - 1)",
        r"\E i \in {1} : A(x) /\ x' # x /\ i = 1",
        [7, 3, 2],
        Some("x < 1")
    ),
    // Calls that have returned do not count toward the limit of 64.
    case!(
        "CallsInSequence",
        "RECURSIVE A(_)\nA(k) == IF k = 0 THEN x' = 0 ELSE A(k - 1)",
        r"A(x + 40) /\ A(x + 40) /\ A(x + 40)",
        [2, 1, 1],
        None
    ),
    case!(
        "CallTwice",
        r"RECURSIVE A(_)
A(k) == IF k = 0 THEN x' = 1 ELSE A(k - 1) /\ A(k - 1)",
        "A(2)",
        [3, 2, 2],
        Some("x < 1")
    ),
    case!(
        "OverSet",
        r"RECURSIVE A(_)
A(s) == s # {} /\ LET e == CHOOSE i \in s : \A j \in s : i <= j IN x' = e \/ A(s \ {e})",
        "A({1, 2, x})",
        [8, 3, 2],
        Some("x < 1")
    ),
    case!(
        "Captured",
        r"N(q) == LET RECURSIVE A(_)
  A(k) == IF k = 0 THEN x' \in 0..q ELSE A(k - 1) IN A(x)",
        "N(2)",
        [10, 3, 2],
        Some("x < 1")
    ),
    case!(
        "Quantified",
        r"RECURSIVE A(_)
A(k) == k >= 0 /\ (x' = k \/ \E i \in 1..2 : A(k - i))",
        "A(2)",
        [13, 3, 2],
        Some("x < 1")
    ),
    case!(
        "Changing",
        r"RECURSIVE A(_)
A(k) == IF k = 0 THEN <<x' \in 0..2>>_x ELSE A(k - 1)",
        "A(x)",
        [7, 3, 2],
        Some("x < 1")
    ),
    case!(
        "InEnabled",
        r"RECURSIVE A(_)
A(k) == IF k = 0 THEN x' \in 1..3 /\ x' = 2 ELSE A(k - 1)",
        r"ENABLED A(x) /\ x' = 1",
        [3, 2, 2],
        Some("x < 1")
    ),
    case!(
        "OperatorArgument",
        r"RECURSIVE A(_)
A(k) == IF k = 0 THEN x' = 0 ELSE A(k - 1)
H(F(_)) == F(x) \/ x' = 3",
        "H(A)",
        [5, 2, 2],
        Some("x < 1")
    ),
    Case {
        name: "Initial",
        defs: "RECURSIVE A(_)\nA(k) == IF k = 0 THEN x = 0 ELSE k > 0 /\\ A(k - 1)",
        init: "A(2)",
        next: "UNCHANGED x",
        counts: [2, 1, 1],
        violated: Some("x = 1"),
    },
];

struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn write(dir: &Path, case: &Case, suffix: &str, invariant: &str) -> PathBuf {
    let name = format!("{}{suffix}", case.name);
    let file = dir.join(format!("{name}.tla"));
    let module = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\n{}\nInit == {}\nNext == {}\nInv == {invariant}\n====\n",
        case.defs, case.init, case.next
    );
    std::fs::write(&file, module).expect("module");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("cfg");
    file
}

fn check(file: &Path, compat_tlc: bool, workers: usize) -> Value {
    let request = CheckRequest {
        config: Some(file.with_extension("cfg")),
        file: file.to_path_buf(),
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    let mut doc = report.to_json();
    doc["exit"] = json!(report.exit_code_for(ExitConvention::Tlc));
    doc
}

fn validation(file: &Path, compat_tlc: bool, trace: &Value) -> Validation {
    let options = TraceOptions {
        compat_tlc,
        run: Some((0, 0)),
        ..TraceOptions::default()
    };
    let model = SpecModel::load(file, &file.with_extension("cfg"), &options).expect("model");
    let trace = TraceDoc::from_json(trace).expect("trace");
    model.validate(&trace).validation
}

#[test]
fn recursive_actions_assign_variables() {
    let dir =
        Dir(std::env::temp_dir().join(format!("dive-recursive-actions-{}", std::process::id())));
    std::fs::create_dir_all(&dir.0).expect("temp dir");
    for case in CASES {
        let holds = write(&dir.0, case, "Holds", "x < 5");
        let violated = case
            .violated
            .map(|inv| write(&dir.0, case, "Violated", inv));
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let at = format!("{} compat={compat_tlc} workers={workers}", case.name);
                let good = check(&holds, compat_tlc, workers);
                assert_eq!(good["exit"], 0, "{at}: {good:#}");
                let counts = &good["statistics"];
                assert_eq!(
                    [&counts["generated"], &counts["distinct"], &counts["depth"]],
                    [case.counts[0], case.counts[1], case.counts[2]],
                    "{at}"
                );
                let Some(violated) = &violated else { continue };
                let bad = check(violated, compat_tlc, workers);
                assert_eq!(bad["exit"], 12, "{at}: {bad:#}");
                assert_eq!(bad["property"], "Inv", "{at}");
                assert_eq!(
                    validation(violated, compat_tlc, &bad["counterexample"]["trace"]),
                    Validation::Valid,
                    "{at}"
                );
            }
        }
    }
}
