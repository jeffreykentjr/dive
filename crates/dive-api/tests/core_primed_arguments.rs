//! An operator argument or `LET` value that reads a primed variable stands
//! for its expression: it is read against the successor being built where it
//! is used, that of an `ENABLED` query included. A value bound by a
//! quantifier, `CHOOSE` or a function argument stays what it was
//! (issue #2508).
//!
//! Every case was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0, with its lazy-value cache on and off. A step that is
//! taken violates `Inv` (exit 12, x = 0 to the state with y = 1). A step that
//! is not taken leaves 1 state generated, 1 distinct, depth 1 (exit 0).
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::{Path, PathBuf};

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::{Value, json};

/// Definitions, a next-state step that is taken, and one that is not. The
/// two differ in one test, so each one's behavior is a forged one of the
/// other.
struct Case {
    name: &'static str,
    defs: &'static str,
    taken: &'static str,
    not_taken: &'static str,
}

/// A case whose operator, applied as `call`, holds; its negation does not.
macro_rules! holds {
    ($name:literal, $defs:literal, $call:literal) => {
        Case {
            name: $name,
            defs: $defs,
            taken: concat!("x' = 5 /\\ ", $call, " /\\ y' = 1"),
            not_taken: concat!("x' = 5 /\\ ~", $call, " /\\ y' = 1"),
        }
    };
}

/// A case whose operator, applied as `call`, is false; its negation holds.
macro_rules! fails {
    ($name:literal, $defs:literal, $call:literal) => {
        Case {
            name: $name,
            defs: $defs,
            taken: concat!("x' = 5 /\\ ~", $call, " /\\ y' = 1"),
            not_taken: concat!("x' = 5 /\\ ", $call, " /\\ y' = 1"),
        }
    };
}

const CASES: &[Case] = &[
    holds!(
        "RecursiveArgument",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN ENABLED (x' = 1 /\ p = 5) ELSE R(n - 1, p + 1)",
        "R(3, x' + 1)"
    ),
    // The operand is read outside the query, inside it, and outside again.
    holds!(
        "RecursiveBothSides",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN p = 5 /\ ENABLED (x' = 1 /\ p = 1) /\ p = 5 ELSE R(n - 1, p)",
        "R(2, x')"
    ),
    // The recursive call itself is made inside the query.
    holds!(
        "RecursiveCallInQuery",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN p = 1 ELSE ENABLED (x' = 1 /\ R(n - 1, p))",
        "R(2, x')"
    ),
    holds!(
        "RecursiveThroughLet",
        r"RECURSIVE R(_, _)
R(n, p) == LET v == p + n
           IN  IF n = 0 THEN ENABLED (x' \in 0..2 /\ v = 2) ELSE R(n - 1, v)",
        "R(1, x')"
    ),
    holds!(
        "RecursiveMutual",
        r"RECURSIVE R(_, _), S(_, _)
R(n, p) == IF n = 0 THEN ENABLED (x' = 1 /\ p = 1) ELSE S(n - 1, p)
S(n, p) == IF n = 0 THEN ENABLED (x' = 2 /\ p = 2) ELSE R(n - 1, p)",
        "R(2, x')"
    ),
    holds!(
        "RecursiveCapture",
        r"Op(p) == LET v == p + 1
             RECURSIVE R(_)
             R(n) == IF n = 0 THEN ENABLED (x' \in 0..2 /\ v = 2) ELSE R(n - 1)
         IN  R(2)",
        "Op(x')"
    ),
    holds!(
        "RecursiveFunctionCapture",
        r"Op(p) == LET f[n \in 0..2] == IF n = 0 THEN ENABLED (x' = 1 /\ p = 1) ELSE f[n - 1]
         IN  f[2]",
        "Op(x')"
    ),
    // `p` is `x'`, so `p = 1` assigns it.
    holds!(
        "RecursiveTarget",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN ENABLED (p = 1 /\ x' = 1) ELSE R(n - 1, p)",
        "R(2, x')"
    ),
    holds!(
        "RecursiveTargetSet",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN ENABLED (p \in 0..2 /\ x' = 2) ELSE R(n - 1, p)",
        "R(2, x')"
    ),
    // The operand reaches a nested recursive definition as a capture.
    holds!(
        "RecursiveTargetCapture",
        r"Op(q) == LET RECURSIVE L(_)
             L(m) == IF m = 0 THEN ENABLED (q = 1 /\ x' = 1) ELSE L(m - 1)
         IN  L(1)
RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN Op(p) ELSE R(n - 1, p)",
        "R(2, x')"
    ),
    holds!(
        "RecursiveTargetFunction",
        r"Op(q) == LET f[m \in 0..1] == IF m = 0 THEN ENABLED (q = 1 /\ x' = 1) ELSE f[m - 1]
         IN  f[1]
RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN Op(p) ELSE R(n - 1, p)",
        "R(2, x')"
    ),
    holds!(
        "RecursiveTargetLet",
        r"Op(p) == LET v == p
             f[n \in 0..1] == IF n = 0 THEN ENABLED (v = 1 /\ x' = 1) ELSE f[n - 1]
         IN  f[1]",
        "Op(LET w == x' IN w)"
    ),
    // The captured operand runs a query of its own.
    holds!(
        "RecursiveActionQuery",
        r"Op(p) == LET RECURSIVE L(_)
             L(m) == IF m = 0 THEN ENABLED p ELSE L(m - 1)
         IN  L(1)",
        r"Op(x' = 1 /\ ENABLED (x' = 2))"
    ),
    // The operand is the query's action, and assigns.
    holds!(
        "RecursiveAction",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN ENABLED p ELSE R(n - 1, p)",
        "R(2, x' = 1)"
    ),
    fails!(
        "RecursiveActionConflict",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN ENABLED p ELSE R(n - 1, p)",
        r"R(2, x' = 1 /\ y' = 0 /\ x' = 2)"
    ),
    holds!(
        "RecursiveActionBox",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN ENABLED [p]_x ELSE R(n - 1, p)",
        r"R(2, (x' = 1 /\ y' = 0 /\ ENABLED (x' = 2 /\ y' = 1 /\ x' = 1)))"
    ),
    // The caller's frame holds `i` while the callee's items are pending.
    holds!(
        "RecursiveActionTwice",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN \E k \in 1..2 : ENABLED (p /\ x' > k /\ p /\ k = 1) ELSE R(n - 1, p)",
        r"R(2, \E i \in 0..2 : x' = i)"
    ),
    holds!(
        "RecursiveActionPassedOn",
        r"RECURSIVE R(_, _), S(_, _, _)
R(n, p) == IF n = 0 THEN ENABLED (p /\ y' = 2) ELSE S(n - 1, x, p /\ x' > 0)
S(n, a, q) == R(n, q)",
        r"R(2, x' \in 0..2)"
    ),
    holds!(
        "RecursiveActionFunction",
        r"Op(p) == LET f[n \in 0..2] == IF n = 0 THEN ENABLED (p /\ x' > 1) ELSE f[n - 1]
         IN  f[2]",
        r"Op(x' \in 0..2)"
    ),
    holds!(
        "RecursiveActionCapture",
        r"Op(q) == LET v == q /\ y' = 0
             RECURSIVE L(_)
             L(m) == IF m = 0 THEN ENABLED (v /\ x' > 1) ELSE L(m - 1)
         IN  L(1)
RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN Op(p /\ x' # 0) ELSE R(n - 1, p)",
        r"R(2, x' \in 0..2)"
    ),
    holds!(
        "LetInQuery",
        r"Op(p) == LET v == p IN ENABLED (x' \in 0..2 /\ v = 2)",
        "Op([k |-> x'].k)"
    ),
    holds!(
        "LetChain",
        r"Op(p) == LET v == p + 1
             w == v + 1
         IN  ENABLED (x' \in 0..2 /\ w = 4)",
        "Op(x')"
    ),
    holds!(
        "NestedQueries",
        r"Op(p) == LET v == p + 0
         IN  ENABLED (x' \in 0..2 /\ v = 1 /\ ENABLED (x' = 2 /\ v = 2) /\ v = 1)",
        "Op(x')"
    ),
    // The action binds locals of its own (issue #2540).
    holds!(
        "BinderInLetAction",
        r"Op(p) == LET v == \E j \in 0..1 : p /\ j = 1
 IN LET RECURSIVE L(_)
      L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1) IN L(1)",
        "Op(x' = 1)"
    ),
    fails!(
        "BinderInLetActionFalse",
        r"Op(p) == LET v == \E j \in 0..1 : p /\ x' = j /\ j = 0
 IN LET RECURSIVE L(_)
      L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1) IN L(1)",
        "Op(x' = 1)"
    ),
    holds!(
        "LetInLetAction",
        r"Op(p) == LET v == LET w == p IN w /\ y' = 1 /\ w
 IN LET RECURSIVE L(_)
      L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1) IN L(1)",
        "Op(x' = 1)"
    ),
    fails!(
        "LetInLetActionFalse",
        r"Op(p) == LET v == LET w == x' + 1 IN p /\ w = 3
 IN LET RECURSIVE L(_)
      L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1) IN L(1)",
        "Op(x' = 1)"
    ),
    holds!(
        "OperatorInLetAction",
        r"Op(p) == LET v == LET H(q) == \E j \in {q} : x' = j IN H(2) /\ p
 IN LET RECURSIVE L(_)
      L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1) IN L(1)",
        "Op(x' = 2)"
    ),
    holds!(
        "NestedInLetAction",
        r"Op(p) == LET v == \E j \in 0..2 : x' = j /\ LET RECURSIVE K(_)
        K(i) == IF i = 0 THEN j = 2 /\ p ELSE K(i - 1) IN K(1)
 IN LET RECURSIVE L(_)
      L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1) IN L(1)",
        "Op(x' = 2)"
    ),
    holds!(
        "BinderInCaller",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN LET v == \E j \in 0..1 : p /\ j = 1
    IN LET RECURSIVE L(_)
         L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1) IN L(1)
 ELSE R(n - 1, p)",
        "R(1, x' = 1)"
    ),
    // Bound values keep the enclosing step's value, x' = 5.
    fails!(
        "BoundValue",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN \E e \in {p} : ENABLED (x' = 1 /\ e = 1) ELSE R(n - 1, p)",
        "R(2, x')"
    ),
    fails!(
        "ChosenValue",
        r"Op(p) == LET c == CHOOSE e \in 0..9 : e = p IN \A e \in {c} : ENABLED (x' = 1 /\ e = 1)",
        "Op(x')"
    ),
    // No `ENABLED`: the candidates of `x' \in 0..2` differ.
    Case {
        name: "LetInAction",
        defs: r"Op(p, k) == LET v == p + 1
                w == v + v
            IN  x' \in 0..2 /\ w = k",
        taken: r"Op(x', 6) /\ y' = 1",
        not_taken: r"Op(x', 7) /\ y' = 1",
    },
];

struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn write(dir: &Path, case: &Case, taken: bool) -> PathBuf {
    let step = if taken { case.taken } else { case.not_taken };
    let name = format!("{}{}", case.name, if taken { "Taken" } else { "Not" });
    let file = dir.join(format!("{name}.tla"));
    let module = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x, y\n{}\nInit == x = 0 /\\ y = 0\nNext == {step}\nInv == y = 0\n====\n",
        case.defs
    );
    std::fs::write(&file, module).expect("module");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("cfg");
    file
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
fn primed_arguments_read_the_successor_being_built() {
    let dir = Dir(std::env::temp_dir().join(format!("dive-primed-args-{}", std::process::id())));
    std::fs::create_dir_all(&dir.0).expect("temp dir");
    for case in CASES {
        let taken = write(&dir.0, case, true);
        let not_taken = write(&dir.0, case, false);
        for compat_tlc in [false, true] {
            for (workers, switches) in [(1, ""), (4, ""), (1, "-memo,-step-memo")] {
                let at = format!("{} compat={compat_tlc} {workers} {switches}", case.name);
                let bad = check(&taken, compat_tlc, workers, switches);
                assert_eq!(bad["exit"], 12, "{at}: {bad:#}");
                assert_eq!(bad["property"], "Inv", "{at}");
                let trace = &bad["counterexample"]["trace"];
                assert_eq!(
                    validation(&taken, compat_tlc, trace),
                    Validation::Valid,
                    "{at}"
                );
                // The same states are no behavior of the other step.
                assert!(
                    matches!(
                        validation(&not_taken, compat_tlc, trace),
                        Validation::Invalid(_)
                    ),
                    "{at}: a forged step was accepted"
                );
                let good = check(&not_taken, compat_tlc, workers, switches);
                assert_eq!(good["exit"], 0, "{at}: {good:#}");
                let counts = &good["statistics"];
                assert_eq!(
                    [&counts["generated"], &counts["distinct"], &counts["depth"]],
                    [1, 1, 1],
                    "{at}"
                );
            }
        }
    }
}
