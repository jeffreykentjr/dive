//! `ENABLED` in an initial predicate asks about the initial state being
//! built: its action reads the values assigned so far as the current state
//! and its primed variables are the query's own (issue #2537).
//!
//! Every predicate `P` below holds exactly where `x = 1`. Every case was run
//! on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0. With `P`, 4 states are generated, 2 distinct,
//! depth 1 (exit 0). With `~P`, an initial state violates `x = 1` (exit 12).
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::{Path, PathBuf};

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::{Value, json};

/// Definitions, a predicate `P`, and an initial predicate over `{P}`.
struct Case(&'static str, &'static str, &'static str, &'static str);

const LAST: &str = r"x \in 0..2 /\ y \in 0..1 /\ {P}";
const MIDDLE: &str = r"x \in 0..2 /\ {P} /\ y \in 0..1";

const CASES: &[Case] = &[
    Case("Direct", "", r"(ENABLED (x' = 1 /\ x = 1))", LAST),
    Case("DirectNext", "", r"(ENABLED (x' = x + 1 /\ x' = 2))", LAST),
    Case("Unchanged", "", r"(ENABLED (UNCHANGED x /\ x' = 1))", LAST),
    Case(
        "Angle",
        "",
        r"(ENABLED <<x' \in 0..1 /\ x > 0 /\ x' + x = 1>>_x)",
        LAST,
    ),
    Case(
        "Nested",
        "",
        r"(ENABLED (x' \in 0..2 /\ x' = x /\ ENABLED (x' = x + 1 /\ x' = 2)))",
        LAST,
    ),
    Case(
        "Argument",
        r"Q(p) == ENABLED (x' = 0 /\ p = 1)",
        "Q(x)",
        LAST,
    ),
    Case(
        "Expression",
        r"Q(p) == ENABLED (x' = 0 /\ p = 2)",
        "Q(x + 1)",
        LAST,
    ),
    Case(
        "Primed",
        r"Q(p) == ENABLED (x' = 2 /\ p' = 2 /\ p = 1)",
        "Q(x)",
        LAST,
    ),
    Case(
        "BeforeY",
        r"Q(p) == ENABLED (x' = 0 /\ p = 1)",
        "Q(x)",
        MIDDLE,
    ),
    Case(
        "Definition",
        "D == x + 1\nQ == ENABLED (x' = 0 /\\ D' = 1 /\\ D = 2)",
        "Q",
        LAST,
    ),
    Case(
        "LetInside",
        "",
        r"(ENABLED (x' = 0 /\ LET v == x + 1 IN v = 2 /\ v < 3))",
        LAST,
    ),
    Case(
        "LetAround",
        r"Q(p) == LET v == p + 1 IN ENABLED (x' = 0 /\ v = 2) /\ v = 2 /\ ENABLED (x' = 2 /\ v = 2)",
        "Q(x)",
        LAST,
    ),
    Case(
        "LetAroundInit",
        "",
        r"(ENABLED (x' = 0 /\ v = 2))",
        r"LET v == x + 1 IN x \in 0..2 /\ y \in 0..1 /\ {P} /\ v \in 1..3",
    ),
    Case(
        "LetHoldsQuery",
        "",
        "e",
        r"LET e == ENABLED (x' = 0 /\ x = 1) IN x \in 0..2 /\ y \in 0..1 /\ {P}",
    ),
    Case(
        "LetAction",
        r"Q(p) == LET A == x' = p /\ x' = 1 IN ENABLED A",
        "Q(x)",
        LAST,
    ),
    Case(
        "Recursive",
        "RECURSIVE R(_, _)\nR(n, p) == IF n = 0 THEN ENABLED (x' = 0 /\\ p = x /\\ x = 1) ELSE R(n - 1, p)",
        "R(2, x + 0)",
        LAST,
    ),
    Case(
        "RecursiveInside",
        "RECURSIVE R(_, _)\nR(n, p) == IF n = 0 THEN p = 1 ELSE R(n - 1, p)",
        r"(ENABLED (x' = x /\ R(1, x')))",
        LAST,
    ),
    Case(
        "NestedRecursive",
        "Q(p) == LET v == p + 1\n RECURSIVE R(_)\n R(n) == IF n = 0 THEN ENABLED (x' = 0 /\\ v = 2 /\\ x = 1) ELSE R(n - 1) IN R(1)",
        "Q(x)",
        LAST,
    ),
    Case(
        "RecursiveFunction",
        r"Q(p) == LET f[n \in 0..2] == IF n = 0 THEN ENABLED (x' = 0 /\ p = 1) ELSE f[n - 1] IN f[2]",
        "Q(x)",
        LAST,
    ),
    Case(
        "Domain",
        r"Q(p) == ENABLED (x' = 0 /\ p = 1)",
        "Q(i)",
        r"y \in 0..1 /\ x \in {i \in 0..2 : {P}}",
    ),
    Case(
        "Instance",
        "I == INSTANCE EnabledInner",
        r"(I!Q(x) /\ I!S)",
        LAST,
    ),
    Case(
        "InstanceParameter",
        "I(C) == INSTANCE EnabledInnerC",
        "I(1)!Q(x)",
        LAST,
    ),
];

const INNER: &str = "---- MODULE EnabledInner ----\nEXTENDS Integers\nVARIABLES x, y\nQ(p) == ENABLED (x' = 0 /\\ p = 1)\nS == ENABLED (x' = x + 1 /\\ x' = 2)\n====\n";
const INNER_C: &str = "---- MODULE EnabledInnerC ----\nEXTENDS Integers\nCONSTANT C\nVARIABLES x, y\nQ(p) == ENABLED (x' = 0 /\\ p = C /\\ x = C)\n====\n";

struct Dir(PathBuf);

impl Dir {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("dive-enabled-{tag}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("temp dir");
        std::fs::write(dir.join("EnabledInner.tla"), INNER).expect("module");
        std::fs::write(dir.join("EnabledInnerC.tla"), INNER_C).expect("module");
        Self(dir)
    }

    fn write(&self, name: &str, defs: &str, init: &str) -> PathBuf {
        let file = self.0.join(format!("{name}.tla"));
        let module = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x, y\n{defs}\nInit == {init}\nNext == UNCHANGED <<x, y>>\nInv == x = 1\n====\n"
        );
        std::fs::write(&file, module).expect("module");
        std::fs::write(
            file.with_extension("cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("cfg");
        file
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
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

fn check(file: &Path, compat_tlc: bool, workers: usize, switches: &str) -> Value {
    let request = CheckRequest {
        config: Some(file.with_extension("cfg")),
        file: file.to_path_buf(),
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, switches).expect("core runs");
    let mut doc = report.to_json();
    doc["exit"] = json!(report.exit_code_for(ExitConvention::Tlc));
    doc
}

#[test]
fn a_query_in_init_reads_the_state_being_built() {
    let dir = Dir::new("init");
    for Case(name, defs, predicate, init) in CASES {
        let with = |p: &str| init.replace("{P}", p);
        let only = dir.write(&format!("{name}Only"), defs, &with(predicate));
        let rest = dir.write(
            &format!("{name}Rest"),
            defs,
            &with(&format!("~{predicate}")),
        );
        for compat_tlc in [false, true] {
            for (workers, switches) in [(1, ""), (4, ""), (1, "-memo,-step-memo")] {
                let at = format!("{name} compat={compat_tlc} {workers} {switches}");
                let good = check(&only, compat_tlc, workers, switches);
                assert_eq!(good["exit"], 0, "{at}: {good:#}");
                let counts = &good["statistics"];
                assert_eq!(
                    [&counts["generated"], &counts["distinct"], &counts["depth"]],
                    [4, 2, 1],
                    "{at}"
                );
                let bad = check(&rest, compat_tlc, workers, switches);
                assert_eq!(bad["exit"], 12, "{at}: {bad:#}");
                assert_eq!(bad["property"], "Inv", "{at}");
                let trace = &bad["counterexample"]["trace"];
                assert_eq!(
                    validation(&rest, compat_tlc, trace),
                    Validation::Valid,
                    "{at}"
                );
                // The same state is not initial under the other predicate.
                assert!(
                    matches!(validation(&only, compat_tlc, trace), Validation::Invalid(_)),
                    "{at}: a forged initial state was accepted"
                );
            }
        }
    }
}

/// A query that reads a variable `Init` has not assigned yet is an
/// evaluation error in TLC (exit 75), never an answer.
#[test]
fn a_query_in_init_cannot_read_an_unassigned_variable() {
    let dir = Dir::new("unassigned");
    for (name, action) in [
        ("Read", r"x' = 1 /\ y = 0"),
        ("Keep", r"x' = 1 /\ UNCHANGED y"),
    ] {
        let init = MIDDLE.replace("{P}", &format!("(ENABLED ({action}))"));
        let file = dir.write(name, "", &init);
        for compat_tlc in [false, true] {
            let doc = check(&file, compat_tlc, 1, "");
            assert_eq!(doc["exit"], 75, "{name} compat={compat_tlc}: {doc:#}");
        }
    }
}
