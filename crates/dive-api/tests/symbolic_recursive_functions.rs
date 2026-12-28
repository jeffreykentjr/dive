//! Recursive functions `f[x \in S] == e` in the symbolic strategies: the
//! models of `conformance/corpus/symbolic-recursive-functions` against TLC,
//! and inline shapes against Core.

use crate::symbolic_golden;

use dive_api::symbolic::{Json, Row, Status, Strategy};
use symbolic_golden::{Checked, check, golden, inline, number, paths};

const CORPUS: &str = "symbolic-recursive-functions";
const COUNTS: [(&str, &str); 3] = [
    ("distinct", "distinct_states"),
    ("generated", "states_generated"),
    ("depth", "depth"),
];

fn reason(row: &Row) -> &str {
    row.get("reason").and_then(Json::as_str).unwrap_or_default()
}

fn counted(name: &str, strategy: Strategy, compat_tlc: bool) -> Checked {
    let expected = golden(CORPUS, name)?;
    assert_eq!(expected["verdict"], "success", "{name}");
    let (status, row) = check(CORPUS, name, strategy, compat_tlc)?;
    assert_eq!(status, Status::Success, "{name}: {row:?}");
    for (ours, theirs) in COUNTS {
        assert_eq!(
            number(&row, ours),
            expected["counts"][theirs].as_u64(),
            "{name} {ours}: {row:?}"
        );
    }
    Ok(())
}

/// Sums over a set that depends on the state, a function walked in action
/// position, one undefined at an argument nobody reads, and configured
/// replacements of a function and of what its body names.
#[test]
fn searches_match_tlc() -> Checked {
    for name in [
        "RecursiveValues",
        "RecursiveGuards",
        "RecursiveCounts",
        "RecursiveUndefined",
        "RecursiveUndefinedArgument",
        "RecursiveReplaced",
        "RecursiveShapes",
        "RecursiveInfinite",
        "RecursiveQueue",
    ] {
        for compat_tlc in [false, true] {
            // TLC's order of model values is its own, and `CHOOSE` takes it.
            if compat_tlc && name == "RecursiveValues" {
                continue;
            }
            counted(name, Strategy::Symbolic, compat_tlc)?;
            counted(name, Strategy::compiled(1), compat_tlc)?;
        }
        symbolic_golden::paths_match_tlc(CORPUS, &[name])?;
    }
    Ok(())
}

#[test]
fn permutations_of_a_changing_set_match_tlc() -> Checked {
    counted("RecursiveSchedules", Strategy::Symbolic, false)?;
    counted("RecursiveSchedules", Strategy::Symbolic, true)?;
    symbolic_golden::paths_match_tlc(CORPUS, &["RecursiveSchedules"])
}

#[test]
fn a_wrong_sum_is_found_at_the_depth_of_tlc() -> Checked {
    let expected = golden(CORPUS, "RecursiveBroken")?;
    assert_eq!(expected["verdict"], "safety-violation");
    for strategy in [Strategy::Symbolic, Strategy::compiled(1), paths()] {
        let (status, row) = check(CORPUS, "RecursiveBroken", strategy, false)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        let depth =
            number(&row, "depth").or_else(|| number(&row, "path_depth").map(|steps| steps + 1));
        assert_eq!(depth, expected["counts"]["depth"].as_u64(), "{row:?}");
    }
    Ok(())
}

/// The same function read at every argument, and one applied outside its
/// domain: TLC stops with an error.
#[test]
fn an_argument_without_a_value_is_never_passed_over() -> Checked {
    for name in [
        "RecursiveUndefinedWhole",
        "RecursiveUndefinedAgain",
        "RecursiveUndefinedWalk",
        "RecursiveOutside",
        "RecursiveInfiniteOutside",
    ] {
        let expected = golden(CORPUS, name)?;
        assert_eq!(expected["verdict"], "evaluation-error", "{name}");
        for strategy in [Strategy::Symbolic, Strategy::compiled(1), paths()] {
            for compat_tlc in [false, true] {
                let (status, row) = check(CORPUS, name, strategy.clone(), compat_tlc)?;
                if status != Status::Unsupported {
                    let exit = expected["exit_code"].as_u64().ok_or("exit")?;
                    symbolic_golden::evaluation(status, &row, exit, true);
                }
            }
        }
    }
    Ok(())
}

/// A model over one integer `x` that takes the values 0 to 3.
fn counter(definitions: &str, invariant: &str) -> String {
    format!(
        "---- MODULE Model ----
EXTENDS Integers, FiniteSets
VARIABLE x
{definitions}
TypeOK == x \\in 0..3
Init == x = 0
Next == x' = (x + 1) % 4
Inv == {invariant}
====
"
    )
}

/// A recursion that is not shown to end is read a bounded number of times
/// when an argument it reaches has no value. Reading each level twice would
/// not finish. The answer is that of TLC or Core, or a refusal that names the
/// recursion or the missing value.
#[test]
fn an_endless_recursion_that_meets_a_missing_value_ends_at_once() -> Checked {
    let ends = |name: &str, status: Status, row: &Row, expected: &str| {
        if status == Status::Unsupported {
            assert!(
                [
                    "recursive function f does not end within the depth limit",
                    "division by zero",
                ]
                .contains(&reason(row)),
                "{name}: {row:?}"
            );
        } else {
            assert_eq!(
                row.get("verdict").and_then(Json::as_str),
                Some(expected),
                "{name}: {row:?}"
            );
        }
    };
    let expected = golden(CORPUS, "RecursiveUndefinedMutual")?;
    assert_eq!(expected["verdict"], "evaluation-error");
    for strategy in [Strategy::Symbolic, Strategy::compiled(1), paths()] {
        let (status, row) = check(CORPUS, "RecursiveUndefinedMutual", strategy, false)?;
        ends("mutual", status, &row, "evaluation-error");
    }

    let mutual = |missing: &str, base: &str, use_of: &str| {
        format!(
            r"f[n \in 0..3] == IF n = 1 THEN {missing} ELSE IF n <= 0 THEN {base} ELSE
                LET h[m \in 0..3] == IF m = 0 THEN 2 ELSE f[m - 1] IN {use_of}"
        )
    };
    let division = mutual(r"1 \div (n - 1)", "1", "h[n - 1]");
    let outside = mutual("f[n + 9]", "x", "h[n - 1] + h[n]");
    for (name, definitions, invariant) in [
        ("constant", &division, "f[3] # 9"),
        ("unread", &division, r"x \in {1, 3} \/ f[x] # 9"),
        ("outside", &outside, r"~(f[x] > 9 /\ f[x] = 5) \/ x = 1"),
        (
            "walked",
            &outside,
            r"Cardinality({q \in 0..2 : LET u == f[x] v == f[x] IN ~(f[x] > 9)}) = 3",
        ),
    ] {
        let (core, status, row) = inline(
            &format!("recursive-endless-{name}"),
            &counter(definitions, invariant),
            CONFIG,
        )?;
        let expected = core["verdict"].as_str().ok_or("no verdict")?;
        ends(name, status, &row, expected);
    }
    Ok(())
}

/// A refusal at the end of a long recursion whose every level is read ahead
/// of its use: the refusal is kept for each argument.
#[test]
fn a_refused_argument_is_read_once() -> Checked {
    let definitions = r"f[n \in 0..60] == IF n = 0
        THEN (1 \div n) + Cardinality({k \in Nat : k > n})
        ELSE LET v == f[n - 1] IN v + 1";
    let (status, row) = symbolic_golden::strategy(
        "recursive-refused",
        &counter(definitions, "f[60 - x] # 9"),
        CONFIG,
        Strategy::Symbolic,
    )?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}

/// A model over an integer `x`, a set `s` and a map `m`.
fn module(definitions: &str, init: &str, next: &str, invariant: &str) -> String {
    format!(
        "---- MODULE Model ----
EXTENDS Integers, FiniteSets, Sequences, TLC
VARIABLES x, s, m
{definitions}
TypeOK == x \\in 0..3 /\\ s \\in SUBSET (1..3) /\\ m \\in [1..3 -> 0..2]
Init == x \\in 0..1 /\\ s = {{}} /\\ m = [k \\in 1..3 |-> 0] /\\ {init}
Next == {next}
Inv == {invariant}
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
const STEP: &str = r"x < 3 /\ x' = x + 1 /\ s' = s \cup {x + 1} /\ m' = [m EXCEPT ![1] = x % 3]";

/// `module` has Core's verdict and counts.
fn agrees(name: &str, module: &str) -> Checked {
    let (core, status, row) = inline(&format!("recursive-{name}"), module, CONFIG)?;
    assert_eq!(core["verdict"], "success", "{name}: {core}");
    assert_eq!(status, Status::Success, "{name}: {row:?}");
    for (key, _) in COUNTS {
        assert_eq!(
            number(&row, key),
            core["statistics"][key].as_u64(),
            "{name} {key}: {row:?}"
        );
    }
    Ok(())
}

#[test]
fn values_agree_with_core() -> Checked {
    for (name, definitions, invariant) in [
        (
            "parameter",
            r"Add(p) == LET f[n \in 0..3] == IF n = 0 THEN p ELSE f[n - 1] + 1 IN f[2]",
            r"Add(x) = x + 2 /\ Add(1) = 3 /\ Add(m[1]) = m[1] + 2",
        ),
        (
            "captured-let",
            r"A == LET k == x f[n \in 0..3] == IF n = 0 THEN k ELSE f[n - 1] IN f[3]
B == LET k == 1 IN LET f[n \in 0..3] == IF n = 0 THEN k ELSE f[n - 1] + k IN f[x]",
            r"A = x /\ B = x + 1",
        ),
        (
            "alias",
            r"f[n \in 0..3] == IF n = 0 THEN 0 ELSE IF n = 2 THEN 1 \div 0 ELSE n
h == f
Pick(g(_), n) == g(n)
At(g, n) == g[n]",
            r"h[1] = 1 /\ At(f, 3) = 3 /\ (LET g == f IN g[1]) = 1 /\ Pick(LAMBDA n : f[n], 0) = 0",
        ),
        (
            "two-calls-each",
            r"fib[n \in 0..12] == IF n < 2 THEN n ELSE fib[n - 1] + fib[n - 2]",
            "fib[12] = 144 /\\ fib[x] <= 2",
        ),
        (
            "guarded-context",
            r"f[n \in 0..3] == IF n = 0 THEN 0 ELSE IF n = x THEN 1 \div (3 - n) ELSE f[n - 1]",
            r"(x < 3 => f[x] >= 0) /\ (x = 2 => f[3] = 1 \/ f[3] = 0)",
        ),
        // The binding reads the call at -1, which has no value and does not
        // end. Its use reads neither.
        (
            "unread-operator",
            r"RECURSIVE Op(_)
Op(n) == LET v == 6 \div (n + 1) + Op(n - 1) IN IF n = 0 THEN 0 ELSE v",
            r"Op(2) = 5 /\ Op(x) >= 0",
        ),
        (
            "primed-argument",
            r"f[n \in 0..4] == IF n = 0 THEN 0 ELSE f[n - 1] + 1",
            r"f[4] = 4",
        ),
    ] {
        let next = format!(
            "{STEP}{}",
            if name == "primed-argument" {
                r" /\ f[x'] = f[x] + 1 /\ (f[x])' = x + 1"
            } else {
                ""
            }
        );
        let source = module(definitions, "TRUE", &next, invariant);
        agrees(name, &source)?;
    }
    // The second name repeats a call that `Init` has refused once.
    let source = module(
        r"f[n \in 0..3] == IF n = 0 THEN 1 \div n ELSE f[n - 1]",
        "(LET unread == f[2] again == f[2] IN x < 9)",
        STEP,
        "TRUE",
    );
    agrees("unread-in-init", &source)
}

/// Core takes a recursive predicate as one Boolean (D-029), so walked guards
/// are counted against TLC, in `RecursiveCounts`. These are values in both.
#[test]
fn generated_counts_agree_with_core() -> Checked {
    let f = r"f[n \in 0..3] == n = 0 \/ x < 2 \/ (n > 0 /\ f[n - 1])
g[n \in 0..3] == IF n = 0 THEN {0} ELSE g[n - 1] \cup {n % 2, x % 3}";
    for (name, guard) in [
        ("negated", "~(~f[x])"),
        ("quantified-set", r"(\E e \in g[x] : e <= x)"),
        ("quantified-members", r"(\A e \in g[x] : e \in 0..2)"),
    ] {
        let next = format!(r"{guard} /\ {STEP}");
        agrees(name, &module(f, "TRUE", &next, "TRUE"))?;
    }
    Ok(())
}

/// Each is refused by the name of the function, never given a verdict.
#[test]
fn what_has_no_proved_value_is_refused_by_name() -> Checked {
    let endless = "recursive function f does not end within the depth limit";
    for (name, definitions, invariant, expected) in [
        ("endless", r"f[n \in 0..3] == f[n]", "f[x] = 0", endless),
        (
            "endless-in-some-state",
            r"f[n \in 0..3] == IF n = 0 THEN 0 ELSE IF x = 3 THEN f[n] ELSE f[n - 1]",
            "f[x] = 0",
            endless,
        ),
        (
            "endless-boolean",
            r"f[n \in 0..3] == n = 0 \/ f[(n + 1) % 3]",
            r"f[1]",
            endless,
        ),
        (
            "random",
            r"f[n \in 0..3] == IF n = 0 THEN RandomElement({1, 2}) ELSE f[n - 1]",
            "f[x] > 0",
            "RandomElement",
        ),
        (
            "register",
            r"f[n \in 0..3] == IF n = 0 THEN TLCGet(1) ELSE f[n - 1]",
            "f[x] > 0",
            "TLCGet",
        ),
        (
            "level",
            r#"f[n \in 0..3] == IF n = 0 THEN TLCGet("level") ELSE f[n - 1]"#,
            "f[x] > 0",
            "function f whose value is not fixed",
        ),
        (
            "clock",
            r"f[n \in 0..3] == IF n = 0 THEN JavaTime ELSE f[n - 1]",
            "f[x] > 0",
            "JavaTime",
        ),
        (
            "infinite",
            r"f[n \in Nat] == IF n = 0 THEN 0 ELSE f[n - 1]",
            "f # [n \\in 0..1 |-> x]",
            "recursive function f as a value over an infinite domain",
        ),
    ] {
        for guard in [false, true] {
            // A property in a guard is met by the action walk.
            let next = if guard {
                format!(r"({invariant}) /\ {STEP}")
            } else {
                STEP.to_owned()
            };
            let property = if guard { "TRUE" } else { invariant };
            let source = module(definitions, "TRUE", &next, property);
            for strategy in [Strategy::Symbolic, paths(), Strategy::compiled(1)] {
                let (status, row) = symbolic_golden::strategy(
                    &format!("recursive-{name}"),
                    &source,
                    CONFIG,
                    strategy,
                )?;
                if name == "endless-boolean" && !guard {
                    // 1, 2, 0 ends. As a guard every arm is walked, also that
                    // of 0, and TLC overflows its stack.
                    assert_eq!(status, Status::Success, "{name}: {row:?}");
                    continue;
                }
                assert_eq!(status, Status::Unsupported, "{name} {guard}: {row:?}");
                assert!(reason(&row).contains(expected), "{name} {guard}: {row:?}");
            }
        }
    }
    Ok(())
}

/// The level differs between the states of a run (D-086), so no value that
/// depends on it is kept, however the body reaches it.
#[test]
fn a_level_read_is_refused_by_name() -> Checked {
    for (name, definitions, invariant) in [
        (
            "direct",
            r#"f[n \in 0..3] == IF n = 0 THEN TLCGet("level") ELSE f[n - 1]"#,
            "f[x] < 3",
        ),
        (
            "operator",
            r#"Level(k) == TLCGet("level") + k
Use(F(_), k) == F(k)
f[n \in 0..3] == IF n = 0 THEN Use(Level, 0) ELSE f[n - 1]"#,
            "f[x] < 3",
        ),
        (
            "captured-operator",
            r#"Level(k) == TLCGet("level") + k
Use(F(_), k) == LET f[n \in 0..3] == IF n = 0 THEN F(0) ELSE f[n - 1] IN f[k]"#,
            "Use(Level, x) < 3",
        ),
        (
            "captured-value",
            r"Use(p, k) == LET f[n \in 0..3] == IF n = 0 THEN p ELSE f[n - 1] IN f[k]",
            r#"Use(TLCGet("level"), x) < 3"#,
        ),
    ] {
        let source = module(definitions, "TRUE", STEP, invariant);
        for strategy in [Strategy::Symbolic, paths(), Strategy::compiled(1)] {
            let (status, row) = symbolic_golden::strategy(
                &format!("recursive-level-{name}"),
                &source,
                CONFIG,
                strategy,
            )?;
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
            let named = ["TLCGet", "function f whose value is not fixed"];
            assert!(
                named.iter().any(|text| reason(&row).contains(text)),
                "{name}: {row:?}"
            );
        }
    }
    Ok(())
}

/// A name bound outside `e'` to the value of `f` at the current state must
/// not pass for its value at the next one, however often `f` was read. TLC
/// reads the name again and takes each step.
#[test]
fn a_kept_result_is_not_read_under_a_prime() -> Checked {
    for (name, uses) in [
        ("let", "LET a == f[1] b == f[1] IN a = b /\\ b' = x'"),
        ("argument", "f[1] = p /\\ Same(f[1])"),
        ("application", "f[1] = p /\\ (f[1])' = x'"),
    ] {
        let definitions = format!(
            "Same(v) == v' = x'\nOp(p) == LET f[n \\in 0..3] == IF n = 0 THEN p ELSE f[n - 1] IN {uses}"
        );
        let next = format!(r"{STEP} /\ Op(x)");
        let (status, row) = symbolic_golden::strategy(
            &format!("recursive-prime-{name}"),
            &module(&definitions, "TRUE", &next, "TRUE"),
            CONFIG,
            Strategy::Symbolic,
        )?;
        if status == Status::Success {
            // Two initial states, and a step from each of 0, 1 and 2 on
            // either way.
            assert_eq!(number(&row, "distinct"), Some(7), "{name}: {row:?}");
        } else {
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        }
    }
    Ok(())
}
