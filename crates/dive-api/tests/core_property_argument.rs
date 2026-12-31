//! An expression with the level of a constant that a property passes to one of
//! its operators, although its value changes during the search (issue #2915).
//!
//! TLC evaluates the argument in each state. Every exit code was run on
//! pinned TLC tlc-2026.10.06.014338, jar SHA-256
//! 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d, one
//! worker, seed 0, fp 0.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use serde_json::{Value, json};

fn check(tag: &str, property: &str, compat_tlc: bool, workers: usize) -> Value {
    let dir = std::env::temp_dir().join(format!(
        "dive-property-argument-{tag}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    let doubled = (3..=16)
        .map(|n| format!("Twice{n}(p) == Twice{}(p + p)", n - 1))
        .collect::<Vec<_>>()
        .join("\n");
    std::fs::write(
        &file,
        format!(
            r#"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Level == TLCGet("level")
Same(p) == p
Equal(p, k) == p = k
Always(p) == []p
Below(v, k) == [](v < k)
Through(v, k) == Always(Same(v) < k)
Within(v, k) == Always(Same(v) < k)
Around(v, k) == LET Inner(n) == Always(Same(v) < n) IN Inner(k)
Beside(v, k) == Always(Same(k) < 4) /\ v = v
Steps(v, k) == [][v < k]_x
Plus(v, k) == [](v + x < k)
Chosen == RandomElement(1..3)
Sum == Chosen + 0
Drawn == RandomElement({{2}})
Printed == IF PrintT("once") THEN 2 ELSE 0
Given == TLCGet("level")
Again == 7
CONSTANT Named
Kept == TLCGet("level")
Each == RandomElement({{2}})
Twice1(p) == [](p < 8)
Twice2(p) == Twice1(p + p)
{doubled}
---- MODULE N ----
EXTENDS Integers
CONSTANT c
Holds(k) == [](c < k)
====
I(c) == INSTANCE N
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == {property}
====
"#
        ),
    )
    .expect("module");
    let config = file.with_extension("cfg");
    std::fs::write(
        &config,
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\nCONSTANT Chosen = 2\nCONSTANT Given = 2\nCONSTANT Again <- Each\nCONSTANT Named <- Kept\n",
    )
    .expect("cfg");
    let request = CheckRequest {
        config: Some(config),
        file,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    let mut doc = report.to_json();
    doc["exit"] = json!(report.exit_code_for(ExitConvention::Tlc));
    std::fs::remove_dir_all(&dir).expect("removed");
    doc
}

/// `K` runs from 0 to 4; the levels are 1, 2 and 3.
const LEVELS: &[(&str, [i64; 5])] = &[
    ("Equal(Level, K)", [13, 0, 13, 13, 13]),
    ("Always(Level < K)", [12, 12, 12, 12, 0]),
    ("Always(Level # K)", [0, 12, 12, 12, 0]),
    ("Below(TLCGet(\"level\"), K)", [12, 12, 12, 12, 0]),
    ("Through(Level, K)", [12, 12, 12, 12, 0]),
    ("Beside(Level, K)", [0, 0, 0, 0, 12]),
    ("(LET v == Level IN Always(v < K))", [12, 12, 12, 12, 0]),
    (r"(\A i \in {K} : Below(Level, i))", [12, 12, 12, 12, 0]),
    ("I(Level)!Holds(K)", [12, 12, 12, 12, 0]),
    ("Steps(Level, K)", [13, 13, 13, 0, 0]),
];

#[test]
fn an_argument_reads_the_level_of_each_state() {
    for (i, (form, exits)) in LEVELS.iter().enumerate() {
        for (k, exit) in exits.iter().enumerate() {
            let property = form.replace('K', &k.to_string());
            for (compat, workers) in [(false, 1), (true, 1), (false, 4)] {
                let doc = check(
                    &format!("{i}-{k}-{compat}-{workers}"),
                    &property,
                    compat,
                    workers,
                );
                assert_eq!(doc["exit"], *exit, "{property}: {doc}");
            }
        }
    }
}

/// The value of these arguments is fixed at start-up: by the configuration,
/// whatever the definition would evaluate, or by the one evaluation of a
/// constant definition. Each form holds for the second number only.
#[test]
fn an_argument_fixed_at_startup_keeps_its_value() {
    for (i, (form, violated, holds)) in [
        ("Plus(Chosen, K)", 4, 5),
        ("Plus(Sum, K)", 4, 5),
        ("Plus(Drawn, K)", 4, 5),
        ("Plus(Printed, K)", 4, 5),
        ("Plus(Given, K)", 4, 5),
        ("Below(Chosen + x, K)", 4, 5),
        ("Below(Level + Chosen, K)", 5, 6),
        ("Through(Drawn, K)", 2, 3),
        // Each operator names its argument twice.
        ("Twice4(K)", 1, 0),
        ("Twice16(K)", 1, 0),
    ]
    .iter()
    .enumerate()
    {
        for (k, exit) in [(violated, 12), (holds, 0)] {
            let property = form.replace('K', &k.to_string());
            for (compat, workers) in [(false, 1), (true, 1), (false, 4)] {
                let tag = format!("fixed{i}-{k}-{compat}-{workers}");
                let doc = check(&tag, &property, compat, workers);
                assert_eq!(doc["exit"], exit, "{property}: {doc}");
            }
        }
    }
}

/// The configuration has `CONSTANT Named <- Kept`. TLC then keeps level 1 for
/// `Kept`, so it gives exit 0 for the first two and exit 12 for the last. Core
/// reads the level of each state in all of them (D-086).
#[test]
fn a_level_definition_named_in_the_configuration_is_read_in_each_state() {
    for (i, property) in ["Below(Kept, 2)", "[](Kept < 2)", "Below(Named, 2)"]
        .iter()
        .enumerate()
    {
        for compat in [false, true] {
            let doc = check(&format!("named{i}-{compat}"), property, compat, 1);
            assert_eq!(doc["exit"], 12, "{property}: {doc}");
        }
    }
}

/// TLC: exit 12 for each. The core has no place for an argument written in
/// the body of a `LET` operator.
#[test]
fn a_level_inside_a_let_operator_is_refused() {
    for k in 1..=3 {
        let property = format!("Around(Level, {k})");
        let doc = check(&format!("around{k}"), &property, false, 1);
        assert_eq!(doc["exit"], 3, "{property}: {doc}");
    }
}

/// TLC: exit 12 for each. The core does not evaluate these in a property.
/// TLC draws the value of `Again`, which the configuration replaces with a
/// random definition, at each use: with a large set, `Again = Again` fails.
#[test]
fn an_argument_with_another_changing_value_is_refused() {
    for (i, value) in [
        r#"TLCGet("distinct")"#,
        r#"TLCGet("generated")"#,
        "RandomElement({2})",
        "Again",
    ]
    .iter()
    .enumerate()
    {
        for form in ["Below", "Through", "Within", "Around"] {
            let property = format!("{form}({value}, 2)");
            let doc = check(&format!("{form}{i}"), &property, false, 1);
            assert_eq!(doc["exit"], 3, "{property}: {doc}");
        }
    }
}
