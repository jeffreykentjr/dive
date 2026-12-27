//! A nested recursive definition that asks `ENABLED` about an argument its
//! calls swap, about a captured `LET` value, or about an argument its caller
//! changes (issue #2553).
//!
//! Every case was run on pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0, with its lazy-value cache on and off. The step ends
//! in the query or in its negation: the true one of the two violates
//! `x # 1` (exit 12) and the other has no step (exit 0).
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::{Path, PathBuf};

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::{Value, json};

/// The definitions, and queries with their value.
struct Case(&'static str, &'static str, &'static [(&'static str, bool)]);

const CASES: &[Case] = &[
    Case(
        "Swapped",
        r"Q(p, q) == LET RECURSIVE S(_, _, _)
               S(n, a, b) == IF n = 0 THEN ENABLED (a /\ ~b) ELSE S(n - 1, b, a)
           IN S(1, p, q)",
        &[
            ("Q((x' = 1), (x > 0))", false),
            ("Q((x > 0), (x' = 1))", true),
            ("Q((x' = 1), (x' = 2))", true),
            ("Q((x = 0), (x' = 1))", false),
        ],
    ),
    Case(
        "Rotated",
        r"Q(p, q, r) == LET RECURSIVE S(_, _, _, _)
                  S(n, a, b, c) == IF n = 0 THEN ENABLED (a /\ b /\ ~c) ELSE S(n - 1, b, c, a)
              IN S(2, p, q, r)",
        &[
            ("Q((x' = 1), (x = 0), (x > 0))", false),
            ("Q((x = 0), (x > 0), (x' = 1))", true),
        ],
    ),
    Case(
        "SwappedValues",
        r"Q(p, q) == LET RECURSIVE S(_, _, _)
               S(n, a, b) == IF n = 0 THEN ENABLED (x' = 1 /\ a = b) ELSE S(n - 1, b + 1, a)
           IN S(1, p, q)",
        &[("Q(x', 0)", true), ("Q(0, x')", false), ("Q(2, x')", true)],
    ),
    Case(
        "SwappedInBoth",
        r"Q(p, q) == LET RECURSIVE S(_, _, _)
               S(n, a, b) ==
                 LET RECURSIVE T(_, _, _)
                     T(m, c, d) == IF m = 0 THEN ENABLED (c /\ ~d /\ (a \/ b)) ELSE T(m - 1, d, c)
                 IN IF n = 0 THEN T(1, a, b) ELSE S(n - 1, b, a)
           IN S(1, p, q)",
        &[
            ("Q((x' = 1), (x > 0))", true),
            ("Q((x > 0), (x' = 1))", false),
        ],
    ),
    // The recursive call itself is inside the query.
    Case(
        "QueryAroundCall",
        r"Q(p) == LET RECURSIVE S(_, _)
            S(n, a) == IF n = 0 THEN a ELSE ENABLED (x' = 1 /\ S(n - 1, a))
        IN S(1, p)",
        &[("Q((x' = 1))", true), ("Q((x' = 2))", false)],
    ),
    Case(
        "Captured",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0
           THEN LET v == <<p>>_x
                IN LET RECURSIVE L(_)
                       L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1)
                   IN L(0)
           ELSE R(n - 1, p)",
        &[
            ("R(1, (x = 1))", false),
            ("R(1, (x' = 1))", true),
            ("R(1, (x' = x))", false),
        ],
    ),
    Case(
        "CapturedAction",
        r"RECURSIVE R(_, _)
R(n, p) == IF n = 0
           THEN LET v == x' \in 0..2 /\ y' = 0 /\ x' # 1 /\ p
                IN LET RECURSIVE L(_, _)
                       L(m, k) == IF m = 0 THEN ENABLED v ELSE L(m - 1, k + 1)
                   IN L(1, 0)
           ELSE R(n - 1, p)",
        &[
            ("R(1, TRUE)", true),
            ("R(1, FALSE)", false),
            ("R(1, x' = 1)", false),
            ("R(1, x' = 2)", true),
        ],
    ),
    // `S` is compiled inside `R`, and calls it.
    Case(
        "CapturedMutual",
        r"RECURSIVE R(_, _), S(_, _)
R(n, p) == IF n = 0
           THEN LET v == <<p>>_x
                IN LET RECURSIVE L(_)
                       L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1)
                   IN L(0)
           ELSE S(n - 1, p)
S(n, p) == IF n = 0 THEN ENABLED (x' = 2 /\ p) ELSE R(n - 1, p)",
        &[
            ("R(2, (x = 1))", false),
            ("R(2, (x' = 1))", true),
            ("R(1, (x = 0))", true),
            ("R(3, (x = 1))", false),
        ],
    ),
    Case(
        "CapturedInFunction",
        r"Q(p) == LET f[k \in 0..2] ==
              IF k = 0
              THEN LET v == <<p>>_x
                   IN LET RECURSIVE L(_)
                          L(m) == IF m = 0 THEN ENABLED v ELSE L(m - 1)
                      IN L(0)
              ELSE f[k - 1]
        IN f[2]",
        &[("Q((x = 1))", false), ("Q((x' = 1))", true)],
    ),
    Case(
        "Changing",
        r"Q(p) == LET RECURSIVE L(_)
            L(m) == IF m = 0 THEN ENABLED p ELSE L(m - 1)
        IN L(0)
RECURSIVE R(_, _, _)
R(n, p, q) == IF n = 0 THEN Q(p) ELSE R(n - 1, q, <<q>>_<<x, y>>)",
        &[
            ("R(1, (x = 0), (x' = x + 1))", true),
            ("R(0, (x = 1), (x' = x))", false),
        ],
    ),
    Case(
        "Growing",
        r"Q(p) == LET RECURSIVE L(_)
            L(m) == IF m = 0 THEN ENABLED (p /\ x' = 1) ELSE L(m - 1)
        IN L(1)
RECURSIVE R(_, _)
R(n, p) == IF n = 0 THEN Q(p) ELSE R(n - 1, p /\ y' = 0)",
        &[
            ("R(1, (x = 0))", true),
            ("R(1, (x = 1))", false),
            ("R(1, (x' = 1))", true),
            ("R(1, (x' = 2))", false),
        ],
    ),
];

struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn write(dir: &Path, name: &str, defs: &str, query: &str) -> PathBuf {
    let file = dir.join(format!("{name}.tla"));
    let module = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x, y\n{defs}\nInit == x = 0 /\\ y = 0\nNext == x' = 1 /\\ y' = 0 /\\ {query}\nInv == x # 1\n====\n"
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
fn nested_recursion_queries_the_argument_of_its_call() {
    let dir = Dir(std::env::temp_dir().join(format!("dive-nested-queries-{}", std::process::id())));
    std::fs::create_dir_all(&dir.0).expect("temp dir");
    for Case(name, defs, queries) in CASES {
        for (i, (query, value)) in queries.iter().enumerate() {
            for (twin, step) in [
                ("", (*query).to_owned()),
                ("Negated", format!("~({query})")),
            ] {
                let taken = *value == twin.is_empty();
                let file = write(&dir.0, &format!("{name}{i}{twin}"), defs, &step);
                for (compat_tlc, workers) in [(false, 1), (false, 4), (true, 1), (true, 4)] {
                    let at = format!("{name} {step} compat={compat_tlc} workers={workers}");
                    let doc = check(&file, compat_tlc, workers);
                    assert_eq!(doc["exit"], if taken { 12 } else { 0 }, "{at}: {doc:#}");
                    let states = if taken { 2 } else { 1 };
                    assert_eq!(doc["statistics"]["generated"], states, "{at}");
                    assert_eq!(doc["statistics"]["distinct"], states, "{at}");
                    if taken {
                        assert_eq!(
                            validation(&file, compat_tlc, &doc["counterexample"]["trace"]),
                            Validation::Valid,
                            "{at}"
                        );
                    }
                }
            }
        }
    }
}
