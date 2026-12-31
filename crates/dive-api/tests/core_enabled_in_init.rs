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
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n{defs}\nInit == {init}\nNext == UNCHANGED <<x, y>>\nInv == x = 1\n====\n"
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

/// Definitions and a predicate that holds where `TLCGet("level")` is `{K}`
/// in the query. `{L}` stands for the read.
const LEVELS: &[(&str, &str, &str)] = &[
    ("Read", "", r"ENABLED (x' = 0 /\ {L} = {K})"),
    ("Defined", "Lv == {L}", r"ENABLED (x' = 0 /\ Lv = {K})"),
    ("Passed", "Id(a) == a", r"ENABLED (x' = 0 /\ Id({L}) = {K})"),
    (
        "PassedOperator",
        "Lv(a) == {L} + a\nAp(F(_)) == F(0)",
        r"ENABLED (x' = 0 /\ Ap(Lv) = {K})",
    ),
    ("Let", "", r"ENABLED (x' = 0 /\ LET v == {L} IN v = {K})"),
    ("Assigned", "", r"ENABLED (x' = {L} /\ x' = {K})"),
    ("Subscript", "", r"ENABLED <<x' = x + 1 /\ {L} = {K}>>_x"),
    (
        "Nested",
        "",
        r"ENABLED (x' = 0 /\ ENABLED (x' = 1 /\ {L} = {K}))",
    ),
    (
        "Around",
        "",
        r"{L} = 0 /\ ENABLED (x' = 0 /\ {L} = {K}) /\ {L} = 0",
    ),
    // A value bound outside the query is 0 there and 1 in the query.
    (
        "LetAround",
        "",
        r"LET v == {L} IN IF v = 0 THEN ENABLED (x' = 0 /\ v = {K}) ELSE FALSE",
    ),
    (
        "LetQueryFirst",
        "",
        r"LET v == {L} IN IF ENABLED (x' = 0 /\ v = {K}) THEN v = 0 ELSE FALSE",
    ),
    (
        "LetOfState",
        "",
        r"LET v == {L} + x - x IN v = 0 /\ ENABLED (x' = 0 /\ v = {K} /\ v < 3)",
    ),
    (
        "ArgumentAround",
        r"Q(p) == IF p = 0 THEN ENABLED (x' = 0 /\ p = {K}) ELSE FALSE",
        "Q({L})",
    ),
];

const LEVEL: &str = "---- MODULE EnabledLevel ----\nEXTENDS Integers\nCONSTANT c\nVARIABLES x, y\nQ(k) == IF c = 0 THEN ENABLED (x' = 0 /\\ c = k) ELSE FALSE\n====\n";

/// The state being built has level 1 in the query, though the level is 0 in
/// the predicate around it (issue #2909). On the pinned TLC, every predicate
/// below gives exit 12 with `{K}` = 1, violated by `x = 0`, and exit 0 without
/// a state with 0 or 2.
#[test]
fn a_query_in_init_reads_level_one() {
    let dir = Dir::new("level");
    for (name, defs, predicate) in LEVELS {
        let [zero, one, two] = [0, 1, 2].map(|k| {
            let read = |text: &str| {
                text.replace("{L}", "TLCGet(\"level\")")
                    .replace("{K}", &k.to_string())
            };
            let init = LAST.replace("{P}", &format!("({})", read(predicate)));
            dir.write(&format!("{name}{k}"), &read(defs), &init)
        });
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let at = format!("{name} compat={compat_tlc} {workers}");
                for file in [&zero, &two] {
                    let good = check(file, compat_tlc, workers, "");
                    assert_eq!(good["exit"], 0, "{at}: {good:#}");
                    assert_eq!(good["statistics"]["distinct"], 0, "{at}");
                }
                let bad = check(&one, compat_tlc, workers, "");
                assert_eq!(bad["exit"], 12, "{at}: {bad:#}");
                let trace = &bad["counterexample"]["trace"];
                assert_eq!(
                    validation(&one, compat_tlc, trace),
                    Validation::Valid,
                    "{at}"
                );
                assert!(
                    matches!(validation(&zero, compat_tlc, trace), Validation::Invalid(_)),
                    "{at}: a forged initial state was accepted"
                );
            }
        }
    }
}

/// Predicates whose recursive operator asks `ENABLED` about an argument that
/// reads the level behind a call. TLC evaluates the argument in the query.
const HIDDEN: &[(&str, &str)] = &[
    ("Visible", "Q(1, {L}, {K})"),
    ("Operator", "Q(1, L(1), {K})"),
    ("AtOnce", "Q(0, L(1), {K})"),
    ("Function", "Q(1, F[1], {K})"),
    ("Tuple", "Q(0, <<L(1)>>, <<{K}>>)"),
    ("LetValue", "(LET v == L(1) IN Q(0, v, {K}))"),
    ("LetPart", "(LET v == <<L(1), 2>> IN Q(0, v[1], {K}))"),
    ("Passed", "Pass(L(1), {K})"),
    ("PassedOperator", "Apply(L, {K})"),
    ("Instance", "Q(1, I!Id(L(1)), {K})"),
    ("Configured", "Q(1, C(1), {K})"),
    ("Outer", "Outer(1, L(1), {K})"),
];

const HIDDEN_DEFS: &str = r"RECURSIVE L(_)
L(n) == IF n = 0 THEN {L} ELSE L(n - 1)
F[n \in 0..1] == IF n = 0 THEN {L} ELSE F[n - 1]
RECURSIVE Q(_, _, _)
Q(n, a, k) == IF n = 0 THEN ENABLED (x' = 0 /\ a = k) ELSE Q(n - 1, a, k)
RECURSIVE Outer(_, _, _)
Outer(n, a, k) == IF n = 0 THEN Q(0, a, k) ELSE Outer(n - 1, a, k)
Pass(b, k) == Q(1, b, k)
Apply(G(_), k) == Q(1, G(1), k)
CONSTANT C(_)
I == INSTANCE EnabledIdentity";

/// On the pinned TLC each predicate gives exit 12 with `{K}` = 1 and exit 0
/// with 0, and `~` before it exchanges the two. Core evaluates the argument
/// at the call, where the level is 0, so it refuses all four. It answers
/// a call inside the query and a call of an operator that asks no `ENABLED`.
#[test]
fn a_level_read_behind_a_call_is_refused() {
    let dir = Dir::new("level-hidden");
    std::fs::write(
        dir.0.join("EnabledIdentity.tla"),
        "---- MODULE EnabledIdentity ----\nId(a) == a\n====\n",
    )
    .expect("module");
    let run = |name: &str, predicate: &str, k: i64, not: bool, compat: bool| {
        let read = |text: &str| {
            text.replace("{L}", "TLCGet(\"level\")")
                .replace("{K}", &k.to_string())
        };
        let predicate = format!("{}({})", if not { "~" } else { "" }, read(predicate));
        let name = format!("{name}{k}{not}");
        let file = dir.write(&name, &read(HIDDEN_DEFS), &LAST.replace("{P}", &predicate));
        let config = file.with_extension("cfg");
        let text = std::fs::read_to_string(&config).expect("cfg");
        std::fs::write(&config, format!("{text}CONSTANT C <- L\n")).expect("cfg");
        check(&file, compat, 1, "")
    };
    for compat in [false, true] {
        for (k, not) in [(0, false), (0, true), (1, false), (1, true)] {
            for (name, predicate) in HIDDEN {
                let doc = run(name, predicate, k, not, compat);
                assert_eq!(doc["exit"], 3, "{name} {k} {not} {compat}: {doc:#}");
            }
            let holds = if (k == 1) == not { 0 } else { 12 };
            for (name, predicate) in [
                ("Inside", r"ENABLED (x' = 0 /\ Q(1, L(1), {K}))"),
                ("NoQuery", r"ENABLED (x' = 0 /\ {K} = 1) /\ L(L(1)) = 0"),
            ] {
                let doc = run(name, predicate, k, not, compat);
                assert_eq!(doc["exit"], holds, "{name} {k} {not} {compat}: {doc:#}");
            }
        }
    }
}

/// Values around a query that name `N`. Each holds for `{K}` = 2 only when
/// `N` is 2.
const FIXED: &[(&str, &str)] = &[
    (
        "LetCall",
        r"(LET v == N + R(C) IN ENABLED (x' = 0 /\ v = {K}))",
    ),
    (
        "LetLevel",
        r"(LET v == N + {L} IN ENABLED (x' = 0 /\ v = {K} + 1))",
    ),
    ("ArgumentCall", "Q(N + R(C), {K})"),
    ("ArgumentLevel", "Q(N + {L}, {K} + 1)"),
];

const FIXED_DEFS: &str = r"RECURSIVE R(_)
R(n) == IF n = 0 THEN 0 ELSE R(n - 1)
Q(p, k) == ENABLED (x' = 0 /\ p = k)
CONSTANT C";

/// A definition whose value start-up fixed has no effect in the query,
/// whatever its body does. On the pinned TLC each predicate gives exit 12
/// with `{K}` = 2 and exit 0 with 1.
#[test]
fn a_value_fixed_at_startup_is_read_in_a_query() {
    let dir = Dir::new("level-fixed");
    for (kind, body, line) in [
        ("Configured", "RandomElement(1..3)", "CONSTANT N = 2\n"),
        ("Register", "TLCGet(7)", "CONSTANT N = 2\n"),
        ("Level", "{L}", "CONSTANT N = 2\n"),
        ("Drawn", "RandomElement({2})", ""),
        ("Printed", r#"IF PrintT("n") THEN 2 ELSE 0"#, ""),
    ] {
        for (name, predicate) in FIXED {
            for (k, exit) in [(1, 0), (2, 12)] {
                let read = |text: &str| {
                    text.replace("{L}", "TLCGet(\"level\")")
                        .replace("{K}", &k.to_string())
                };
                let defs = format!("{FIXED_DEFS}\nN == {}", read(body));
                let init = LAST.replace("{P}", &read(predicate));
                let file = dir.write(&format!("{kind}{name}{k}"), &defs, &init);
                let config = file.with_extension("cfg");
                let text = std::fs::read_to_string(&config).expect("cfg");
                std::fs::write(&config, format!("{text}CONSTANT C = 1\n{line}")).expect("cfg");
                for compat in [false, true] {
                    let doc = check(&file, compat, 1, "");
                    assert_eq!(doc["exit"], exit, "{kind} {name} {k} {compat}: {doc:#}");
                }
            }
        }
    }
}

/// A value bound outside the query that reads the level and prints would
/// print again in the query. Core refuses `ENABLED` in an instance beside an
/// effect, and so an instance given the level.
#[test]
fn a_query_in_init_refuses_a_level_it_cannot_read_again() {
    let dir = Dir::new("level-refused");
    std::fs::write(dir.0.join("EnabledLevel.tla"), LEVEL).expect("module");
    for (name, defs, predicate) in [
        (
            "Printed",
            "",
            r#"(LET v == IF PrintT("p") THEN TLCGet("level") ELSE 5 IN IF v = 0 THEN ENABLED (x' = 0 /\ v = 1) ELSE FALSE)"#,
        ),
        (
            "Instance",
            r#"I == INSTANCE EnabledLevel WITH c <- TLCGet("level")"#,
            "I!Q(1)",
        ),
    ] {
        let file = dir.write(name, defs, &LAST.replace("{P}", predicate));
        for compat_tlc in [false, true] {
            let doc = check(&file, compat_tlc, 1, "");
            assert_eq!(doc["exit"], 3, "{name} compat={compat_tlc}: {doc:#}");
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
