//! Lazy sets and action tests in the default profile where one operand decides
//! and another has no value. The run stops with that operand's error, as TLC
//! does. An operand that is no set, or that nothing asks to evaluate, does not
//! change the answer.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// The exit code of `dive check` for a model with `x` from 0 to 2.
fn check(name: &str, guard: &str, inv: &str) -> Result<Option<i32>, Box<dyn std::error::Error>> {
    check_with(name, "", "", guard, inv)
}

/// [`check`] with a declaration in the module and lines in the `.cfg` file.
fn check_with(
    name: &str,
    declared: &str,
    cfg: &str,
    guard: &str,
    inv: &str,
) -> Result<Option<i32>, Box<dyn std::error::Error>> {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-skipped-operands-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences\n{declared}\nVARIABLE x\nId(p) == p\n\
             Init == x = 0\nNext == x < 2 /\\ {guard} /\\ x' = x + 1\nInv == {inv}\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{cfg}"),
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--config", "M.cfg"])
        .output()?;
    Ok(output.status.code())
}

/// `S` holds `{1}`, and `{3}` is not in it.
const S: &str = r"SUBSET (1..2)";

#[test]
fn an_operand_without_a_value_stops_the_run() -> TestResult {
    for (name, test) in [
        ("minus", format!(r"{{3}} \in ({S} \ {{1 \div x}})")),
        ("head", format!(r"{{3}} \in ({S} \ Head(<<>>))")),
        (
            "map",
            format!(r"{{1}} \in ({S} \ ({S} \cup {{y \div x : y \in 1..2}}))"),
        ),
        ("cup", format!(r"{{1}} \in ({S} \cup ({S} \ {{1 \div x}}))")),
        ("cap", format!(r"{{3}} \in ({S} \cap ({S} \ Head(<<>>)))")),
        (
            "let",
            format!(r"{{1}} \in Id({S} \ (LET d == Head(<<>>) IN {S} \cup d))"),
        ),
        (
            "parameter",
            format!(r"{{1}} \in ({S} \ Id({S} \cup Head(<<>>)))"),
        ),
        (
            "domain",
            format!(r"{{3}} \in {{e \in {S} \ {{1 \div x}} : TRUE}}"),
        ),
        (
            "arm",
            format!(r"{{3}} \in ({S} \ (IF x = 0 THEN Head(<<>>) ELSE {S}))"),
        ),
    ] {
        let guard = check(&format!("{name}-guard"), &format!("~({test})"), "TRUE")?;
        assert_eq!(guard, Some(255), "~({test}) as a guard");
        for inv in [test.clone(), format!("~({test})")] {
            let exit = check(&format!("{name}-inv"), "TRUE", &inv)?;
            assert_eq!(exit, Some(75), "{inv} as an invariant");
        }
    }
    Ok(())
}

#[test]
fn an_operand_that_cannot_change_the_answer_is_passed_over() -> TestResult {
    for (name, inv) in [
        ("no-set", format!(r"{{1}} \in ({S} \cup ({S} \ x))")),
        ("no-set-minus", format!(r"{{3}} \notin ({S} \ x)")),
        ("infinite", format!(r"{{1}} \in ({S} \cup ({S} \ Nat))")),
        ("open", format!(r"{{1}} \notin ({S} \ ({S} \cup {{x}}))")),
        (
            "untaken",
            format!(r"{{3}} \notin ({S} \ (IF x > 5 THEN Head(<<>>) ELSE {S}))"),
        ),
        (
            "predicate",
            format!(r"{{3}} \notin {{e \in {S} : 1 \div x = 1}}"),
        ),
        (
            "union",
            format!(r"{{3}} \notin ({S} \ UNION {{{S}, {S} \cup Nat}})"),
        ),
        ("union-no-set", format!(r"{{3}} \notin ({S} \ UNION {{x}})")),
        (
            "union-part-no-set",
            format!(r"{{3}} \notin ({S} \ UNION {{{{}}, <<1>>, TRUE}})"),
        ),
        (
            "union-map-no-set",
            format!(r"{{3}} \notin ({S} \ UNION {{y + x : y \in 1..2}})"),
        ),
        (
            "union-functions",
            r"[i \in 1..20 |-> 10] \notin ([1..20 -> 0..9] \ UNION {1})".to_owned(),
        ),
    ] {
        assert_eq!(check(name, "TRUE", &inv)?, Some(0), "{inv}");
    }
    // The violation is confirmed as well, and a union that is asked, or that
    // has a member without a value, still stops the run.
    for (name, inv, exit) in [
        (
            "union-violated",
            format!(r"{{3}} \in ({S} \ UNION {{x}})"),
            12,
        ),
        ("union-asked", format!(r"{{1}} \in ({S} \ UNION {{x}})"), 75),
        (
            "union-no-value",
            format!(r"{{3}} \notin ({S} \ UNION {{x, Head(<<>>)}})"),
            75,
        ),
        (
            "union-filter-no-value",
            format!(r"{{3}} \notin ({S} \ UNION {{x, {{k \in {{x}} : Head(<<>>)}}}})"),
            75,
        ),
        // TLC lists the left side of the inner or outer difference, so it asks
        // the union.
        (
            "union-listed-inside",
            format!(r"{{3}} \notin ({S} \ ({{1}} \ UNION {{1}}))"),
            75,
        ),
        (
            "union-listed-left",
            r"{3} \in (({{1}, {2}} \ UNION {{1}}) \ UNION {1})".to_owned(),
            75,
        ),
        (
            "union-listed-symbolic",
            format!(r"{{3}} \in ({S} \ ({{{{3}}}} \cap UNION {{Nat, 1}}))"),
            3,
        ),
        (
            "union-lazy-symbolic",
            r"{9} \in (SUBSET (1..x + 2) \ UNION {Nat, 1})".to_owned(),
            12,
        ),
        (
            "union-member-no-value",
            r"<<0, 2>> \in ([1..2 -> 0..1] \ UNION {{TRUE} \ UNION {q + x : q \in 1..2}})"
                .to_owned(),
            75,
        ),
        (
            "union-map-no-value",
            format!(r"{{3}} \notin ({S} \ UNION {{1 \div (y - 2) : y \in 1..2}})"),
            75,
        ),
    ] {
        assert_eq!(check(name, "TRUE", &inv)?, Some(exit), "{inv}");
    }
    Ok(())
}

/// TLC lists a filter over a set it can list, so the condition is evaluated on
/// every element, whichever element the answer needs.
#[test]
fn the_condition_of_a_listed_filter_is_evaluated() -> TestResult {
    for (name, filter) in [
        ("every", r"{k \in {{1}} : Head(<<>>)}"),
        ("one", r"{k \in {{1}, {2}} : k = {1} /\ Head(<<>>)}"),
        (
            "part",
            r"{k \in {{1}} \cup ({{2}} \ {{1}}) : 1 \in k \/ Head(<<>>)}",
        ),
        ("cap", r"{k \in SUBSET (1..2) \cap {{2}} : Head(<<>>)}"),
        ("open", r"{k \in {{1}, 2} : 1 = TRUE /\ Head(<<>>)}"),
        ("nested", r"{k \in {j \in {{1}} : 1 \in j} : 1 \div x = 1}"),
        ("let", r"(LET d == {k \in {{1}} : Head(<<>>)} IN d)"),
        // The condition is open for one element and fails for another.
        (
            "open-first",
            r"[s |-> {k \in {1, 2} : IF k = 1 THEN 1 = TRUE ELSE Head(<<>>)}].s",
        ),
        (
            "open-last",
            r"[s |-> {k \in {1, 2} : IF k = 2 THEN 1 = TRUE ELSE Head(<<>>)}].s",
        ),
        (
            "open-kinds",
            r#"[s |-> {k \in {{"a"}, <<1>>} : 1 \in k}].s"#,
        ),
    ] {
        for test in [
            format!(r"{{2}} \in ({S} \ {filter})"),
            format!(r"{{3}} \in ({S} \cup ({S} \ {filter}))"),
        ] {
            for inv in [test.clone(), format!("~({test})")] {
                let exit = check(&format!("{name}-filter"), "TRUE", &inv)?;
                assert_eq!(exit, Some(75), "{inv}");
            }
        }
    }
    Ok(())
}

/// TLA+ leaves `1 = "a"` open, and it decides whether `Head(<<>>)` is
/// evaluated. TLC stops at the comparison.
#[test]
fn a_part_that_fails_under_one_reading_stops_the_run() -> TestResult {
    for (name, set, exit) in [
        ("if", r#"{IF 1 = "a" THEN 1 ELSE Head(<<>>)}"#, 3),
        (
            "if-else",
            r#"{IF 1 = "a" THEN Head(<<>>) ELSE 1 = "b"}"#,
            75,
        ),
        (
            "if-tuple",
            r#"{IF 1 = "a" THEN <<1>> ELSE <<Head(<<>>)>>}"#,
            75,
        ),
        (
            "nested",
            r#"{IF 1 = "a" THEN 1 ELSE (IF 1 = "b" THEN 2 ELSE Head(<<>>))}"#,
            75,
        ),
        ("case", r#"{CASE 1 = "a" -> 1 [] OTHER -> Head(<<>>)}"#, 3),
        (
            "case-guard",
            r#"{CASE 1 = "a" -> 1 [] Head(<<>>) -> 2 [] OTHER -> 3}"#,
            3,
        ),
        (
            "choose",
            r#"{CHOOSE k \in {1, 2} : IF k = 1 THEN 1 = "a" ELSE Head(<<>>)}"#,
            3,
        ),
        (
            "filter",
            r#"{k \in {1, 2} : IF 1 = "a" THEN TRUE ELSE Head(<<>>)}"#,
            3,
        ),
    ] {
        for inv in [
            format!(r"{{3}} \in ({S} \ {set})"),
            format!(r"{{3}} \notin ({S} \ {set})"),
        ] {
            let found = check(&format!("{name}-reading"), "TRUE", &inv)?;
            assert_eq!(found, Some(exit), "{inv}");
        }
    }
    // Every reading gives 1.
    let agreed = r#"{IF 1 = "a" THEN (IF 1 # "a" THEN Head(<<>>) ELSE 1) ELSE 1}"#;
    let inv = format!(r"{{3}} \notin ({S} \ {agreed})");
    assert_eq!(check("agreed-reading", "TRUE", &inv)?, Some(0), "{inv}");
    Ok(())
}

/// An open comparison rules out the reading in which the part after it fails,
/// so the formula is true whatever TLA+ leaves open. A violation of its
/// negation passes the replay.
#[test]
fn a_failure_that_no_reading_reaches_stops_nothing() -> TestResult {
    let fails = "Head(<<>>) = 1";
    for (name, inv) in [
        (
            "or",
            format!(r#"1 # "a" \/ (IF 2 = "a" THEN {fails} ELSE TRUE)"#),
        ),
        (
            "or-list",
            format!(r#"\/ x > 5 \/ x + 1 # "a" \/ (IF x + 2 = "a" THEN {fails} ELSE TRUE)"#),
        ),
        (
            "implies",
            format!(r#"x + 1 = "a" => (CASE x + 2 = "a" -> {fails} [] OTHER -> TRUE)"#),
        ),
        (
            "same",
            format!(r#"x = "b" => (IF x = "a" THEN {fails} ELSE x = "b")"#),
        ),
        (
            "and",
            format!(r#"x = "b" => (x # "a" /\ (IF x = "a" THEN {fails} ELSE TRUE))"#),
        ),
        (
            "exists",
            format!(
                r#"\E k \in 1..2 : IF k = 1 THEN x # "a" ELSE (IF x + 1 = "a" THEN {fails} ELSE TRUE)"#
            ),
        ),
    ] {
        // Make even a constant expression a state invariant. TLC treats
        // a constant FALSE as a configuration error.
        let inv = format!(r"x >= 0 /\ ({inv})");
        assert_eq!(check(name, "TRUE", &inv)?, Some(0), "{inv}");
        let inv = format!("~({inv})");
        assert_eq!(check(name, "TRUE", &inv)?, Some(12), "{inv}");
    }
    // The failure is reached if `x = "a"`.
    for inv in [
        format!(r#"x = "b" \/ (IF x = "a" THEN {fails} ELSE TRUE)"#),
        format!(r#"x # "a" => (IF x = "b" THEN {fails} ELSE TRUE)"#),
    ] {
        for inv in [inv.clone(), format!("~({inv})")] {
            let exit = check("reached", "TRUE", &inv)?;
            assert!(matches!(exit, Some(3 | 75)), "{inv}: {exit:?}");
        }
    }
    Ok(())
}

/// Check the invariant, replay a claimed violation at x = 0, then check
/// again with TLC comparisons. A refusal must never validate the claim.
fn initial_replay(name: &str, declared: &str, inv: &str) -> std::io::Result<[Option<i32>; 3]> {
    initial_replay_with(name, declared, "", inv)
}

/// [`initial_replay`] with lines in the `.cfg` file.
fn initial_replay_with(
    name: &str,
    declared: &str,
    cfg: &str,
    inv: &str,
) -> std::io::Result<[Option<i32>; 3]> {
    let folder = Folder(
        std::env::temp_dir().join(format!("dive-initial-replay-{name}-{}", std::process::id())),
    );
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{cfg}"),
    )?;
    fs::write(
        folder.0.join("trace.json"),
        r#"{"format":"dive-trace","version":1,"variables":["x"],"states":[{"values":{"x":0}}],
            "ending":{"kind":"invariant","name":"Inv"}}"#,
    )?;
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder.0)
            .env_remove("DIVE_COMPAT")
            .args(args)
            .output()
    };
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nVARIABLE x\n{declared}\n\
             Init == x = 0\nNext == x' = x\nInv == {inv}\n====\n"
        ),
    )?;
    let check = run(&["check", "M.tla"])?;
    let replay = run(&["validate-trace", "M.tla", "--trace", "trace.json"])?;
    let tlc = run(&["check", "M.tla", "--compat=tlc"])?;
    Ok([check.status.code(), replay.status.code(), tlc.status.code()])
}

/// The inner disjunction can be TRUE or FALSE but never reaches Head.
/// A third, failing reading would prevent the outer TRUE from deciding.
#[test]
fn an_open_boolean_may_still_leave_the_whole_formula_decided() -> TestResult {
    let test = r#"((1 # "a" \/ 2 = "a") \/ (IF 1 # "a" THEN Head(<<>>) = 2 ELSE 1 # "a"))"#;
    for (neg, expected) in [("", [Some(0), Some(1)]), ("~", [Some(12), Some(0)])] {
        let inv = format!(r"x = 0 /\ {neg}({test} \/ TRUE)");
        let exits = initial_replay("open-bool", "", &inv)?;
        assert_eq!(exits[..2], expected, "{inv}");
        assert_eq!(exits[2], Some(75), "{inv}");
    }
    // TRUE if 1 = "a", a failure if 2 = "a", FALSE otherwise.
    let test = r#"(1 = "a" \/ (IF 2 = "a" THEN Head(<<>>) = 2 ELSE FALSE))"#;
    for neg in ["", "~"] {
        let inv = format!(r"x = 0 /\ {neg}({test} \/ TRUE)");
        let exits = initial_replay("mixed-bool", "", &inv)?;
        assert!(
            matches!(exits, [Some(3 | 75), Some(1 | 3), Some(75)]),
            "{inv}: {exits:?}"
        );
    }
    Ok(())
}

/// The element `"a"` may be in the filter's set, and the condition fails for
/// it. A constant definition is computed before the search.
#[test]
fn the_condition_is_evaluated_for_an_element_that_may_be_there() -> TestResult {
    for (name, filter) in [
        ("minus", r#"{k \in ({"a", 2} \ {1, 2}) : Head(<<>>) = 1}"#),
        ("cap", r#"{k \in ({"a", 2} \cap {1, 3}) : Head(<<>>) = 1}"#),
        (
            "filter",
            r#"{k \in {j \in {"a", 2} : j = 1} : Head(<<>>) = 1}"#,
        ),
        (
            "part",
            r#"{k \in ({"a", 2} \ {1, 2}) : IF k = 2 THEN TRUE ELSE Head(<<>>) = 1}"#,
        ),
    ] {
        for (kind, declared, inv) in [
            ("constant", format!(r"F == 2 \in {filter}"), "F".to_owned()),
            ("inline", String::new(), format!(r"2 \in {filter}")),
        ] {
            for inv in [inv.clone(), format!("~({inv})")] {
                let inv = format!(r"x = 0 /\ {inv}");
                let exits = initial_replay(name, &declared, &inv)?;
                assert!(
                    matches!(exits, [Some(3 | 75), Some(1 | 3), Some(3 | 75)]),
                    "{kind} {filter} {inv}: {exits:?}"
                );
            }
        }
    }
    Ok(())
}

/// `"a"` is in these domains only if it equals an integer that is in them
/// anyway, so the condition holds or fails there as it does for that integer.
#[test]
fn a_value_that_can_only_equal_another_element_is_no_failure() -> TestResult {
    for (name, set) in [
        (
            "filter",
            r#"{k \in {j \in {3, "a"} : j = x + 3} : k % 2 = 0}"#,
        ),
        ("cap", r#"{k \in ({"a", 1} \cap {"b", 1}) : k + 1 > 2}"#),
        (
            "minus",
            r#"{k \in ({j \in {3, "a"} : j = x + 3} \ {"b", 4}) : k % 2 = 0}"#,
        ),
    ] {
        for (neg, expected) in [("", [Some(12), Some(0)]), ("~", [Some(0), Some(1)])] {
            for (kind, declared, claim) in [
                ("inline", String::new(), format!(r"5 \in {set}")),
                ("named", format!(r"F == 5 \in {set}"), "F".to_owned()),
            ] {
                let inv = format!(r"x = 0 /\ {neg}({claim})");
                let exits = initial_replay(&format!("same-{name}"), &declared, &inv)?;
                assert_eq!(exits[..2], expected, "{kind} {set} {inv}");
            }
        }
    }
    // `"a"` is an element of its own unless it equals 2, and `"a" + 1` fails.
    let set = r#"{k \in ({"a", 1} \ {2}) : k + 1 > 2}"#;
    for neg in ["", "~"] {
        let inv = format!(r"x = 0 /\ {neg}(5 \in {set})");
        let exits = initial_replay("same-not", "", &inv)?;
        assert!(
            matches!(exits, [Some(3 | 75), Some(1 | 3), Some(3 | 75)]),
            "{inv}: {exits:?}"
        );
    }
    // The value asked is no element of these whatever `"a"` and 2 equal, so
    // only the condition on the possible element can stop the run. It has a
    // value where that element is one in the first two, and none in the others.
    for (name, set, has_value) in [
        (
            "powerset",
            r"{k \in ((SUBSET {1, 2}) \cap {2}) : Cardinality(k) = 1}",
            true,
        ),
        (
            "powerset-set",
            r"{k \in ((SUBSET {1, 2}) \cap {2}) : Cardinality(k) = 1}",
            true,
        ),
        // 9 may equal more subsets than one reading can decide.
        (
            "powerset-large",
            r"{k \in ((SUBSET (1..5)) \cap {9}) : k # {}}",
            true,
        ),
        ("cap", r#"{k \in ({"a"} \cap {2}) : k + 1 > 2}"#, false),
        ("minus", r#"{k \in ({"a"} \ {2}) : k + 1 > 2}"#, false),
        (
            "beside",
            r#"(SUBSET (1..2) \ {k \in ({"a"} \ {2}) : k + x > 2})"#,
            false,
        ),
        (
            "powerset-minus",
            r"{k \in ({2} \ SUBSET {1, 2}) : Cardinality(k) = 1}",
            false,
        ),
    ] {
        let asked = match name {
            "beside" | "powerset-set" => "{3}",
            "cap" | "minus" => r#""b""#,
            _ => "-1",
        };
        for (neg, expected) in [("", [Some(12), Some(0)]), ("~", [Some(0), Some(1)])] {
            for (declared, claim) in [
                (String::new(), format!(r"{asked} \in {set}")),
                (format!("S == {set}"), format!(r"{asked} \in S")),
            ] {
                let inv = format!(r"x = 0 /\ {neg}({claim})");
                let exits = initial_replay(&format!("only-{name}"), &declared, &inv)?;
                if has_value {
                    assert_eq!(exits[..2], expected, "{set} {inv}");
                } else {
                    assert!(
                        matches!(exits, [Some(75), Some(1), Some(3 | 75)]),
                        "{set} {inv}: {exits:?}"
                    );
                }
            }
        }
    }
    // `"a"` can only be an element as 1, where the condition has a value.
    let declared = r#"S == {k \in ({1} \ {"b"}) : k % 2 = 0}"#;
    for (neg, expected) in [("", [Some(0), Some(1)]), ("~", [Some(12), Some(0)])] {
        let inv = format!(r#"x = 0 /\ {neg}("a" \in S \/ TRUE)"#);
        let exits = initial_replay("as-listed", declared, &inv)?;
        assert_eq!(exits[..2], expected, "{inv}");
    }
    Ok(())
}

/// The condition fails on `TRUE`, which is in none of these sets, but too many
/// readings are open to show it. Replay may then refuse the violation, not
/// reject it.
#[test]
fn an_undecided_failure_of_a_filter_rejects_no_violation() -> TestResult {
    for set in [
        r#"{k \in ({j \in ({1, "a", "b", TRUE} \ (1..3)) : j = x + 2} \cap {40}) : k + 1 > 2}"#,
        r"{k \in (({<<i>> : i \in 1..40} \cap Nat) \cap (Int \ {TRUE, 3})) : k % 2 = 0}",
    ] {
        let exits = initial_replay("undecided", "", &format!(r"x = 0 /\ 3 \in {set}"))?;
        assert!(
            matches!(exits, [Some(3 | 12), Some(0 | 3), _]),
            "{set}: {exits:?}"
        );
        let exits = initial_replay("undecided", "", &format!(r"x = 0 /\ ~(3 \in {set})"))?;
        assert!(
            matches!(exits, [Some(0 | 3), Some(1 | 3), _]),
            "~ {set}: {exits:?}"
        );
    }
    Ok(())
}

/// Checking possible elements must not run a filter's effects speculatively.
#[test]
fn replay_refuses_a_possible_effect_in_a_filter() -> TestResult {
    let inv = r#"x = 0 /\ 2 \in {k \in ({"a", 2} \ {1, 2}) : PrintT(k)}"#;
    let exits = initial_replay("effect", "", inv)?;
    assert_eq!(exits[1], Some(3), "{inv}: {exits:?}");
    // The condition is an operator given as an argument.
    let filter = r#"Fl(Q(_), a) == a \in {k \in ({"a", 2} \ {1, 2}) : Q(k)}"#;
    let declared = format!("P(j) == PrintT(j)\n{filter}");
    let exits = initial_replay("effect-argument", &declared, r"x = 0 /\ Fl(P, 2)")?;
    assert_eq!(exits[1], Some(3), "{exits:?}");
    let filter = r#"Fl(Q(_), a) == a \in {k \in ({1, 2} \ {"a"}) : Q(k)}"#;
    let declared = format!("P(j) == j > 0\n{filter}");
    for (neg, expected) in [("", [Some(12), Some(0)]), ("~", [Some(0), Some(1)])] {
        let inv = format!(r"x = 0 /\ {neg}Fl(P, 7)");
        let exits = initial_replay("pure-argument", &declared, &inv)?;
        assert_eq!(exits[..2], expected, "{inv}");
    }
    Ok(())
}

#[test]
fn a_condition_that_nothing_evaluates_changes_no_answer() -> TestResult {
    for (name, inv) in [
        (
            "lazy-domain",
            format!(r"{{3}} \notin ({S} \ {{k \in {S} : Head(<<>>)}})"),
        ),
        (
            "constant-domain",
            format!(r"{{3}} \notin ({S} \ {{k \in ({{{{1}}}} \cup {S}) : 1 \div x = 1}})"),
        ),
        (
            "empty-domain",
            format!(r"{{2}} \in ({S} \ {{k \in {{}} : Head(<<>>)}})"),
        ),
        (
            "dropped",
            format!(r"{{2}} \in ({S} \ {{k \in {{{{1}}}} \ {{{{1}}}} : Head(<<>>)}})"),
        ),
        // Listing the interval would take minutes.
        (
            "interval",
            r"5 \in (Nat \ {k \in 1..2000000000 : k > x + 7 /\ k % 2 = 0})".to_owned(),
        ),
    ] {
        assert_eq!(check(name, "TRUE", &inv)?, Some(0), "{inv}");
    }
    Ok(())
}

/// An untyped model value is unequal to every set. A typed one cannot be
/// compared with a set, which stops the run unless the set asked about is
/// itself a member, or there is no member.
#[test]
fn a_model_value_beside_a_powerset() -> TestResult {
    for (name, inv, exit) in [
        ("untyped", format!(r"d \notin {S}"), 0),
        ("untyped-violated", format!(r"d \in {S}"), 12),
        ("untyped-union", format!(r"d \in ({S} \cup {{{{3}}}})"), 12),
        ("typed", format!(r"{{1}} \in ({S} \cup {{e}})"), 0),
        ("typed-not", format!(r"{{1}} \notin ({S} \cup {{e}})"), 12),
        (
            "typed-left-not",
            format!(r"{{1}} \notin ({{e}} \cup {S})"),
            12,
        ),
        (
            "typed-absent",
            format!(r"{{3}} \notin ({S} \cup {{e}})"),
            75,
        ),
        ("typed-empty", format!(r"e \in ({S} \ {S})"), 12),
        ("typed-other", format!(r"e \in ({S} \ {{{{1}}}})"), 75),
        (
            "typed-disjoint",
            format!(r"e \in (({{1, 2}} \X {{d}}) \cap [1..2 -> {S}])"),
            12,
        ),
    ] {
        let found = check_with(
            name,
            "CONSTANTS d, e",
            "CONSTANTS d = d e = T_e\n",
            "TRUE",
            &format!("x < 5 /\\ {inv}"),
        )?;
        assert_eq!(found, Some(exit), "{inv}");
    }
    Ok(())
}

/// A set used twice is built and asked once. Doing so per use would take 2^60
/// steps here, which no machine finishes, so the test does not rest on time.
#[test]
fn a_chain_of_definitions_is_evaluated_once() -> TestResult {
    let mut set = format!(r"{S} \ {{{{x}}}}");
    for i in 0..60 {
        set = format!(r"LET d{i} == {set} IN d{i} \cup d{i}");
    }
    let inv = format!(r"{{3}} \notin ({set})");
    assert_eq!(check("chain", "TRUE", &inv)?, Some(0));
    // A filter over the chain asks what its parts are once, too.
    let mut set = r"{{x}} \cap {{x}, {1}}".to_owned();
    for i in 0..60 {
        set = format!(r"LET d{i} == {set} IN d{i} \cup d{i}");
    }
    let inv = format!(r"{{3}} \notin ({S} \ {{k \in ({set}) : Cardinality(k) > 0}})");
    assert_eq!(
        check_with(
            "filtered-chain",
            "LOCAL INSTANCE FiniteSets",
            "",
            "TRUE",
            &inv
        )?,
        Some(0)
    );
    Ok(())
}

/// A disjunct can decide past an unspecified Boolean, but not past a
/// failure in a reachable arm or guard of a CASE (#2881).
#[test]
fn enabled_checks_the_whole_case_under_each_reading() -> TestResult {
    for test in [
        r#"CASE 1 = "a" -> TRUE [] OTHER -> Head(<<>>) = 1"#,
        r#"CASE 1 = "a" -> Head(<<>>) = 1 [] OTHER -> FALSE"#,
        r#"CASE 1 = "a" -> TRUE [] Head(<<>>) = 1 -> FALSE [] OTHER -> TRUE"#,
        r#"CASE 1 = "a" -> TRUE"#,
        r#"CASE 1 = "a" -> TRUE [] 1 = "b" -> FALSE [] OTHER -> Head(<<>>) = 1"#,
        r#"IF 1 = "a" THEN TRUE ELSE Head(<<>>) = 1"#,
    ] {
        for tail in ["", r" /\ x' = 1"] {
            for neg in ["", "~"] {
                let inv = format!(r"x = 0 /\ {neg}ENABLED ((({test}) \/ TRUE){tail})");
                let exits = initial_replay("case", "", &inv)?;
                assert_eq!(exits, [Some(3), Some(3), Some(75)], "{inv}");
            }
        }
    }
    for test in [
        r#"CASE 1 = "a" -> TRUE [] OTHER -> FALSE"#,
        r#"CASE 1 = "a" -> TRUE [] 1 # "a" -> TRUE [] OTHER -> Head(<<>>) = 1"#,
    ] {
        let inv = format!(r"x >= 0 /\ ENABLED (({test}) \/ TRUE)");
        assert_eq!(check("case-ok", "TRUE", &inv)?, Some(0), "{inv}");
    }
    Ok(())
}

/// Each formula fails if `2 = "a"` or in a reading that is not run on its own,
/// and has a Boolean in the others. An operand beside it does not decide then
/// (#2908).
#[test]
fn an_unfinished_reading_lets_no_other_operand_decide() -> TestResult {
    let fails = "Head(<<>>) = 1";
    let mut tests = Vec::new();
    for set in [
        r#"({1, 2} \ {"a"})"#,
        r#"((1..3) \ {"a"})"#,
        r#"({1, 2, "a"} \ {"a"})"#,
        r#"({1, 2, 3} \ ({"a"} \cup {"b"}))"#,
        r#"({1, 2, "a"} \cap ({1, 2, "a"} \ {"a"}))"#,
    ] {
        tests.extend([
            format!(r#"CASE 1 \in {{k \in {set} : FALSE}} -> TRUE [] 2 # "a" -> FALSE"#),
            format!(r"CASE 2 \in {set} -> TRUE"),
            format!(r"IF 2 \in {set} THEN TRUE ELSE {fails}"),
            format!(r"CASE x = 0 -> (CASE 2 \in {set} -> TRUE [] FALSE -> FALSE)"),
        ]);
    }
    // One reading stands for `"a"` being any of the other integers.
    // In `1..100` there are more readings than dive runs.
    for set in ["Nat", "Int", "1..100"] {
        tests.extend([
            format!(r#"IF "a" \in {set} THEN (IF "a" = 70 THEN {fails} ELSE TRUE) ELSE TRUE"#),
            format!(r#"CASE "a" \in {set} -> (CASE "a" # 70 -> TRUE) [] OTHER -> TRUE"#),
        ]);
    }
    // Eight equalities have more readings than dive runs, and it reaches the
    // first of them last.
    tests.push(format!(
        r#"IF <<1 = "a", 2 = "b", 3 = "c", 4 = "d", 5 = "e", 6 = "f", 7 = "g", 8 = "h">>[1] THEN {fails} ELSE TRUE"#
    ));
    for test in tests {
        for (beside, other) in [(r"\/", "TRUE"), (r"/\", "FALSE")] {
            for neg in ["", "~"] {
                let inv = format!(r"x = 0 /\ {neg}(({test}) {beside} {other})");
                let exits = initial_replay("unfinished", "", &inv)?;
                assert!(
                    matches!(exits, [Some(3 | 75), Some(1 | 3), Some(3 | 75)]),
                    "{inv}: {exits:?}"
                );
            }
        }
    }
    Ok(())
}

/// Comparisons and memberships have a Boolean under every reading, also under
/// those that are not run, so an operand beside them still decides.
#[test]
fn an_unfinished_reading_of_a_plain_test_leaves_the_others_to_decide() -> TestResult {
    let nested = (0..34).fold(r#"(({"a"} \cup (1..70)) \ {3})"#.to_owned(), |set, i| {
        format!(r"{{k{i} \in {set} : k{i} \notin {{7}}}}")
    });
    let nested = format!(r#"("a" \in Nat /\ 5 \in {nested}) \/ 5 \in {nested}"#);
    for (name, declared, test) in [
        ("nat", "", r#""a" \in Nat"#),
        ("if", "", r#"IF "a" \in Int THEN x = 0 ELSE "a" # 5"#),
        ("exists", "", r#"\E k \in {"a", <<1>>} : k \in Nat"#),
        ("filter", "", r#"3 \in {k \in {1, "a"} : k \in Nat}"#),
        ("minus", "", r#"2 \in ({1, 2, "a"} \ {"a"})"#),
        (
            "large",
            "",
            r#"5 \in {k \in (({"a"} \cup (1..10000)) \ {3}) : k # 7}"#,
        ),
        (
            "large-bound",
            "",
            r#"\E s \in {{"a"} \cup (1..10000)} : ("a" \in Nat /\ 5 \in s) \/ TRUE"#,
        ),
        (
            "large-compared",
            "",
            r#"\E s \in {{"a"} \cup (1..10000)} : ((IF "a" \in Nat THEN 5 \in s ELSE FALSE) = TRUE) \/ TRUE"#,
        ),
        ("nested", "", &nested),
        ("subset", "", r"1 \in SUBSET Nat"),
        ("seq", "", r"1 \in Seq(Nat)"),
        ("product", "", r"{x} \in Nat \X Nat"),
        ("functions", "", r#""a" \in [Nat -> Nat]"#),
        ("records", "", r"<<1, 2>> \in [a : Nat]"),
        ("beside-seq", "", r"1 \in Seq(Nat) \cup {3}"),
        ("subset-set", "", r#"{1, "a"} \in SUBSET Int"#),
        (
            "subset-if",
            "",
            r#"(IF x = 0 THEN "a" ELSE "b") \in SUBSET Nat"#,
        ),
        (
            "named",
            r"T(S, e) == e \in S \/ e \in Int",
            r#"T(Nat, "a")"#,
        ),
        (
            "let",
            "",
            r#"LET s == {"a", x} IN \A k \in s : k = 1 \/ k \in Nat"#,
        ),
    ] {
        for (beside, other, holds) in [(r"\/", "TRUE", true), (r"/\", "FALSE", false)] {
            for neg in [false, true] {
                let sign = if neg { "~" } else { "" };
                let inv = format!(r"x = 0 /\ {sign}(({test}) {beside} {other})");
                let exits = initial_replay(&format!("plain-{name}"), declared, &inv)?;
                let expected = if holds == neg {
                    [Some(12), Some(0)]
                } else {
                    [Some(0), Some(1)]
                };
                assert_eq!(exits[..2], expected, "{inv}");
            }
        }
    }
    Ok(())
}

/// A part that reads no variable, parameter or bound name has the value it is
/// evaluated to under every reading, so an operand beside it still decides.
/// One without a value stops the run.
#[test]
fn a_part_that_reads_nothing_decides_by_its_value() -> TestResult {
    let declared = "KD == 5 \\div 2\nF(n) == 7 \\div n";
    for (part, has_value) in [
        (r"5 \div 2 = 2", true),
        ("2^3 = 8", true),
        ("KD = 2", true),
        ("Head(<<3>>) = 3", true),
        (r"[k \in {1, 2} |-> k][2] = 2", true),
        (r"(CHOOSE k \in {1, 2} : k # 1) = 2", true),
        ("(CASE TRUE -> 1) = 1", true),
        (r"UNION {{1}, {2}} = {1, 2}", true),
        (r"(LET z == 9 \div 4 IN z = 2)", true),
        ("x < F(2)", true),
        ("(LET z == F(2) IN x < z)", true),
        (r"5 \div 0 = 2", false),
        ("Head(<<>>) = 3", false),
        ("x < F(0)", false),
        (r"[k \in {1, 2} |-> k][3] = 2", false),
    ] {
        let joined = format!(r#""a" \in Nat /\ {part}"#);
        // Only its form shows that the comparison has a value.
        let compared = format!(r#"(IF "a" \in Nat THEN {part} ELSE x = 1) = TRUE"#);
        for ((test, neg), (beside, other, holds)) in [
            (&joined, false),
            (&joined, true),
            (&compared, false),
            (&compared, true),
        ]
        .into_iter()
        .flat_map(|test| {
            [(r"\/", "TRUE", true), (r"/\", "FALSE", false)].map(|other| (test, other))
        }) {
            let sign = if neg { "~" } else { "" };
            let inv = format!(r"x = 0 /\ {sign}(({test}) {beside} {other})");
            let exits = initial_replay("constant-part", declared, &inv)?;
            if !has_value {
                assert!(
                    matches!(exits, [Some(3 | 75), Some(1 | 3), Some(3 | 75)]),
                    "{inv}: {exits:?}"
                );
            } else if holds == neg {
                assert_eq!(exits[..2], [Some(12), Some(0)], "{inv}");
            } else {
                assert_eq!(exits[..2], [Some(0), Some(1)], "{inv}");
            }
        }
    }
    Ok(())
}

/// Workers that meet the same constant part at once end the run, with one
/// worker's answer.
#[test]
fn workers_ask_for_one_part_at_once() -> TestResult {
    let folder =
        Folder(std::env::temp_dir().join(format!("dive-parts-at-once-{}", std::process::id())));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    for (inv, expected) in [
        (r#"("a" \in Nat /\ x < 5000 \div 2) \/ TRUE"#, 0),
        (r#"~(("a" \in Nat /\ x < 5000 \div 2) \/ x < 3)"#, 12),
        (r"~(-1 \in {k \in ((SUBSET (1..5)) \cap {9}) : k # {}})", 0),
    ] {
        fs::write(
            folder.0.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in 1..64\n\
                 Next == x < 2000 /\\ x' = x + 64\nInv == {inv}\n====\n"
            ),
        )?;
        for workers in ["1", "8"] {
            for _ in 0..5 {
                let mut run = Command::new(env!("CARGO_BIN_EXE_dive"))
                    .current_dir(&folder.0)
                    .env_remove("DIVE_COMPAT")
                    .args(["check", "M.tla", "--workers", workers])
                    .stdout(std::process::Stdio::null())
                    .stderr(std::process::Stdio::null())
                    .spawn()?;
                let end = std::time::Instant::now() + std::time::Duration::from_mins(1);
                let code = loop {
                    if let Some(status) = run.try_wait()? {
                        break status.code();
                    }
                    if std::time::Instant::now() > end {
                        run.kill()?;
                        run.wait()?;
                        return Err(format!("{inv} hangs with {workers} workers").into());
                    }
                    std::thread::sleep(std::time::Duration::from_millis(5));
                };
                assert_eq!(code, Some(expected), "{inv} with {workers} workers");
            }
        }
    }
    Ok(())
}

/// An operand that has a value, whatever its form, cannot fail under another
/// reading. So `B /\ "a" \in Nat` gives a Boolean under every reading, and an
/// operand beside it decides, also when the validator evaluates the inner
/// conjunction as one expression. One that fails under a reading stops the run.
#[test]
fn an_operand_with_a_value_leaves_the_others_to_decide() -> TestResult {
    let declared = r#"RECURSIVE R(_), Fails(_), Last(_, _)
R(k) == IF k = 0 THEN TRUE ELSE R(k - 1)
Fails(k) == IF k = 0 THEN Head(<<>>) = 1 ELSE Fails(k - 1)
Last(k, b) == IF k = 0 THEN b ELSE Last(k - 1, b)
F[k \in 0..2] == IF k = 0 THEN 0 ELSE k + F[k - 1]
Ap(P(_), k) == P(k)
G(b) == b /\ R(x)
Rare == IF "b" \in Nat THEN (IF "b" = 70 THEN Fails(x) ELSE TRUE) ELSE TRUE"#;
    let open = r#""a" \in Nat"#;
    let mut tests: Vec<(String, bool)> = Vec::new();
    for value in [
        "R(1)",
        "R(x)",
        "F[x + 1] = 1",
        r"(CHOOSE k \in 1..3 : k > x) = 1",
        "Ap(R, 1)",
        r"7 \div (x + 1) = 7",
        "ENABLED Next",
    ] {
        tests.extend([
            (format!(r"({value}) /\ {open}"), true),
            (format!(r"{open} /\ ({value})"), true),
            (
                format!(r"\n      /\ {value}\n      /\ {open}").replace(r"\n", "\n"),
                true,
            ),
        ]);
    }
    for (test, has_value) in [
        (r"~R(1) \/ {o}", true),
        ("R(x) => {o}", true),
        ("{o} => ~R(x)", true),
        ("~(R(x) /\\ {o})", true),
        ("IF R(x) THEN {o} ELSE TRUE", true),
        ("IF {o} THEN R(x) ELSE FALSE", true),
        ("IF R(x) /\\ {o} THEN {o} ELSE R(x)", true),
        ("CASE R(x) -> {o} [] OTHER -> TRUE", true),
        ("({o}) <=> R(x)", true),
        ("R(x) <=> ({o})", true),
        (r"\A k \in 0..2 : R(k) /\ {o}", true),
        (r"\E k \in 0..2 : ~R(k) \/ {o}", true),
        (r"LET b == {o} IN b /\ R(x)", true),
        ("G({o})", true),
        (r"(IF {o} THEN 7 \div 2 ELSE 1) > 0", true),
        (r"(IF {o} THEN 7 \div (x + 1) ELSE 1) > 0", false),
        // `Rare` fails under a reading that dive does not run, and nothing
        // evaluates it once the part before it is open.
        ("CASE {o} -> R(x) [] Rare -> TRUE [] OTHER -> TRUE", false),
        ("({o}) <=> Rare", false),
        // The first conjunct rules out the reading in which the second one
        // fails or gives a number.
        (r#"1 = "a" /\ (IF 1 = "a" THEN R(x) ELSE Fails(x))"#, true),
        (r#"1 = "a" /\ (IF 1 = "a" THEN R(x) ELSE 5)"#, true),
        (r#"1 # "a" /\ (IF 1 = "a" THEN R(x) ELSE Fails(x))"#, false),
        (r#"1 = "a" /\ (IF {o} THEN R(x) ELSE 5)"#, true),
        (
            r"{o} /\ -1 \in {k \in ((SUBSET (1..5)) \cap {9}) : k # {}}",
            true,
        ),
        ("IF {o} THEN R(x) ELSE 5", false),
        ("IF 1 = \"a\" THEN R(x) ELSE 5", false),
        ("LET b == IF {o} THEN 5 ELSE 6 IN b", false),
        (r"Fails(1) /\ {o}", false),
        (r"{o} /\ Fails(x)", false),
        ("{o} => Fails(x)", false),
        ("IF {o} THEN Fails(x) ELSE R(x)", false),
        ("CASE {o} -> R(x) [] Fails(x) -> TRUE", false),
        ("({o}) <=> Fails(x)", false),
        (r"\A k \in 0..2 : {o} /\ (k = 2 => Fails(k))", false),
        ("R(x) /\\ (IF {o} THEN 1 ELSE R(x))", false),
    ] {
        tests.push((test.replace("{o}", open), has_value));
    }
    for (test, has_value) in tests {
        for (beside, other, holds) in [
            (r"\/", "TRUE", true),
            (r"/\", "FALSE", false),
            (r"/\", "x > 5", false),
        ] {
            for neg in [false, true] {
                let sign = if neg { "~" } else { "" };
                let inv = format!(r"{sign}(({test}) {beside} (x = 0 /\ {other}))");
                let exits = initial_replay("with-a-value", declared, &inv)?;
                if !has_value {
                    assert!(
                        matches!(exits, [Some(3 | 75), Some(1 | 3), Some(3 | 75)]),
                        "{inv}: {exits:?}"
                    );
                } else if holds == neg {
                    assert_eq!(exits[..2], [Some(12), Some(0)], "{inv}");
                } else {
                    assert_eq!(exits[..2], [Some(0), Some(1)], "{inv}");
                }
            }
        }
    }
    Ok(())
}

/// The first conjunct rules the 5 out, and that is known without the readings
/// of the third, which dive cannot finish.
#[test]
fn a_conjunct_rules_out_the_failure_of_the_next_one() -> TestResult {
    let inner = r#"(1 = "a" /\ (IF 1 = "a" THEN x = 0 ELSE 5)) /\ "b" \in Nat"#;
    for (sign, expected) in [("", [Some(0), Some(1)]), ("~", [Some(12), Some(0)])] {
        let inv = format!(r"{sign}(({inner}) \/ TRUE)");
        let exits = initial_replay("ruled-out", "", &inv)?;
        assert_eq!(exits[..2], expected, "{inv}");
    }
    Ok(())
}

/// Core takes the values of a recursive call's arguments before its body.
#[test]
fn an_open_argument_of_a_recursive_call_is_refused() -> TestResult {
    let declared = "RECURSIVE Last(_, _)\nLast(k, b) == IF k = 0 THEN b ELSE Last(k - 1, b)";
    let inv = r#"Last(1, "a" \in Nat /\ x = 0) \/ TRUE"#;
    assert_eq!(initial_replay("argument", declared, inv)?[0], Some(3));
    Ok(())
}

/// Under a reading that gives `"b" = 1` a value, `"b" \in Nat` stays open, and
/// the failure beside it is still one. An operator passed as an argument gives
/// what its body gives. An effect shows an argument that must have a value.
#[test]
fn an_operand_open_under_a_reading_hides_no_failure() -> TestResult {
    let declared = r"RECURSIVE Fails(_), R(_)
Fails(k) == IF k = 0 THEN Head(<<>>) = 1 ELSE Fails(k - 1)
R(k) == IF k = 0 THEN TRUE ELSE R(k - 1)
Ap(P(_), k) == P(k)
Twice(P(_), k) == Ap(P, k) /\ Ap(LAMBDA v : P(v), k)
IsN(s) == s \in Nat
Rare(s) == IF s \in Nat THEN (IF s = 70 THEN Fails(x) ELSE TRUE) ELSE TRUE";
    for (test, has_value) in [
        (r#"Ap(LAMBDA w : "a" \in Nat, 1)"#, true),
        (r#"Ap(LAMBDA w : "a" \in Nat /\ x = 0, 1)"#, true),
        (r#"Ap(LAMBDA w : "a" \in Nat /\ R(w), 1)"#, true),
        (r#"Ap(IsN, "a")"#, true),
        (r#"Twice(IsN, "a")"#, true),
        (r#"(LET f(w) == "a" \in Nat /\ w = 1 IN Ap(f, 1))"#, true),
        (r#"("b" = 1 /\ "b" \in Nat /\ R(1))"#, true),
        (r#"("b" = 1 /\ "b" \in Nat /\ Fails(1))"#, false),
        (
            r#"(("b" = 1 /\ "b" \in Nat /\ Fails(1)) /\ "a" # x)"#,
            false,
        ),
        (r#"("a" \in {1, {1}} /\ Rare("a") /\ "a" = TRUE)"#, false),
        (r#"PrintT("b" = 1 /\ Fails(1))"#, false),
        (r#"Ap(LAMBDA w : "a" \in Nat /\ Fails(w), 1)"#, false),
        (r#"Ap(Rare, "a")"#, false),
    ] {
        for (sign, expected) in [("", [Some(0), Some(1)]), ("~", [Some(12), Some(0)])] {
            let inv = format!(r"{sign}({test} \/ x = 0)");
            let exits = initial_replay("under-a-reading", declared, &inv)?;
            if has_value {
                assert_eq!(exits[..2], expected, "{inv}");
            } else {
                assert!(
                    matches!(exits, [Some(3 | 75), Some(1 | 3), Some(3 | 75)]),
                    "{inv}: {exits:?}"
                );
            }
        }
    }
    // The check and the replay each ask for the proof.
    for test in [
        r#"("b" \in SUBSET {1} /\ Rare("b"))"#,
        r#"("a" = TRUE /\ (Rare("a") /\ "a" \in 0..2))"#,
    ] {
        for sign in ["", "~"] {
            let inv = format!(r"{sign}({test} /\ x > 5)");
            let exits = initial_replay("under-a-reading", declared, &inv)?;
            assert_eq!(exits[..2], [Some(3), Some(3)], "{inv}");
        }
    }
    // `PrintT` is reached once, and the operand beside it is a Boolean under
    // every reading.
    let test =
        r#"((PrintT("p") \/ "a" = 0 \/ "a" \in 0..2) /\ (IF "a" # 1 THEN "a" = 1 ELSE "b" # 0))"#;
    for (sign, expected) in [("", [Some(12), Some(0)]), ("~", [Some(0), Some(1)])] {
        let inv = format!(r"{sign}({test} /\ x > 5)");
        let exits = initial_replay("under-a-reading", declared, &inv)?;
        assert_eq!(exits[..2], expected, "{inv}");
    }
    // A failure stays one in every expression around it.
    for test in [
        r#"(\E k \in 1..2 : "b" = k /\ Fails(k))"#,
        r#"(CASE ("b" = 1 /\ Fails(1)) -> TRUE [] OTHER -> TRUE)"#,
        r#"((CHOOSE k \in {5} : "b" = 1 /\ Fails(1)) = 5)"#,
    ] {
        for sign in ["", "~"] {
            let inv = format!(r"{sign}({test} \/ x = 0)");
            let exits = initial_replay("under-a-reading", declared, &inv)?;
            assert_eq!(exits[..2], [Some(75), Some(1)], "{inv}");
        }
    }
    Ok(())
}

/// No value for which the condition is FALSE is in the filter, whatever the
/// domain holds: a typed model value there, which cannot be compared with the
/// value asked about, does not count. A condition that compares it does.
#[test]
fn a_typed_model_value_in_a_domain_stops_only_what_compares_it() -> TestResult {
    let cfg = "CONSTANT tm = T_1\n";
    for (test, holds) in [
        (
            r#"5 \in {k \in ({tm} \cup ({"a"} \ {1})) : FALSE}"#,
            Some(false),
        ),
        (
            r#"5 \in {k \in ({tm} \cup ({"a"} \cap {"a", 1})) : FALSE}"#,
            Some(false),
        ),
        (
            r#"5 \in {k \in ({tm} \cup {j \in {"a"} : j # 1}) : FALSE}"#,
            Some(false),
        ),
        (r#"5 \in {k \in ({tm} \cup ({"a"} \ {1})) : k = 3}"#, None),
        (r#"5 \in {k \in ({tm} \cup ({"a"} \ {1})) : TRUE}"#, None),
    ] {
        for sign in ["", "~"] {
            let inv = format!(r"x = 0 /\ {sign}({test})");
            let exits = initial_replay_with("typed-domain", "CONSTANT tm", cfg, &inv)?;
            match holds.map(|holds| holds == sign.is_empty()) {
                Some(true) => assert_eq!(exits[..2], [Some(0), Some(1)], "{inv}"),
                Some(false) => assert_eq!(exits[..2], [Some(12), Some(0)], "{inv}"),
                None => assert_eq!(exits[..2], [Some(75), Some(1)], "{inv}"),
            }
        }
    }
    Ok(())
}

/// The error of a typed model value beside a value that a set may not hold is
/// not that of the set (#3058): in the claims that are refuted, the set is
/// empty under every reading. Where a reading keeps the value, and over `Nat`
/// and `Int`, the error stands.
#[test]
fn a_typed_model_value_is_compared_with_what_a_set_holds() -> TestResult {
    let (refuted, stopped) = (([12, 0], [0, 1]), ([75, 1], [75, 1]));
    for (asked, (positive, negative)) in [
        (r#"tm \in {k \in ({"a"} \ {1}) : "a" = 1}"#, refuted),
        (r#"tm \in {k \in ({"a"} \ {1}) : k # "a"}"#, refuted),
        (
            r#"tm \in {k \in {j \in {"a", 1} : j # 1} : "a" = 1}"#,
            refuted,
        ),
        (
            r#"tm \in {k \in {j \in {"a", 1} : j # 1} : k # "a"}"#,
            refuted,
        ),
        (
            r#"tm \in {k \in ({"a"} \ {1}) : k = "a" => x > 5}"#,
            refuted,
        ),
        (r#"{tm} \subseteq {k \in ({"a"} \ {1}) : "a" = 1}"#, refuted),
        (
            r#"{tm} \subseteq {k \in ({"a"} \ {1}) : k = "a" => x > 5}"#,
            refuted,
        ),
        (
            r#"tm \in ({k \in ({"a"} \ {2}) : "a" = 2 => k = 1} \cap {k \in ({1, 2} \ {"a"}) : k = 0})"#,
            refuted,
        ),
        (
            r#"tm \in {k \in ({"a", 2} \ {2}) : \E u \in ({"a"} \ {0}) : u = k /\ u = 2}"#,
            refuted,
        ),
        // A reading may make `tm` and `"a"` one element of `{tm, "a"}`.
        (
            r#"({k \in {"a"} : k \in {tm, "a"}} = {1}) /\ x > 5"#,
            refuted,
        ),
        (
            r#"({k \in ({"a"} \cap {0, 1}) : k \in {tm, "a"}} = {1}) /\ x > 5"#,
            refuted,
        ),
        // These sets fail on `tm` without naming its type, or hold it in a part.
        (
            r#"tm \in {z \in {w \in 1..2 : w \notin {"a"}} : x > 5}"#,
            refuted,
        ),
        (r#"tm \in ({w \in 1..2 : w \notin {"a"}} \ 1..2)"#, refuted),
        (r#"tm \in {s \in SUBSET ({"a"} \ {1}) : x > 5}"#, refuted),
        (
            r#"{tm} \in SUBSET {k \in ({"a"} \ {1}) : "a" = 1}"#,
            refuted,
        ),
        (
            r#"tm \in {f \in [1..1 -> {1, 2}] : f[1] = "a" /\ x > 5}"#,
            refuted,
        ),
        (
            r#"[i \in 1..1 |-> tm] \in [1..1 -> {k \in ({"a"} \ {1}) : "a" = 1}]"#,
            refuted,
        ),
        (
            r#"[f |-> tm] \in [f : {k \in ({"a"} \ {1}) : "a" = 1}]"#,
            refuted,
        ),
        (
            r#"<<tm, 1>> \in ({k \in ({"a"} \ {1}) : "a" = 1} \X {1})"#,
            refuted,
        ),
        (
            r#"<<tm>> \in Seq({k \in ({"a"} \ {1}) : "a" = 1})"#,
            refuted,
        ),
        (r#"tm \in {k \in ({"a"} \ {1}) : "a" # 1}"#, stopped),
        (r#"tm \in {w \in 1..2 : w \notin {"a"}}"#, stopped),
        (r#"tm \in SUBSET ({"a"} \ {1})"#, stopped),
        (r#"tm \in {k \in ({"a"} \ {1}) : k = 3}"#, stopped),
        (r"tm \in {k \in Int : k # 0}", stopped),
        (r"tm \in {k \in Nat : k # 0}", stopped),
        (r"1 \in {k \in Int : k # tm}", stopped),
        (r"1 \in {k \in Nat : k # tm}", stopped),
        (r#"tm \in {k \in Int : k # "a"}"#, stopped),
        (r#"tm \in {k \in Nat : k # "a"}"#, stopped),
    ] {
        for (sign, expected) in [("", positive), ("~", negative)] {
            let inv = format!(r"{sign}(x = 0 /\ {asked})");
            let exits =
                initial_replay_with("typed-element", "CONSTANT tm", "CONSTANT tm = T_1\n", &inv)?;
            assert_eq!(exits[..2], expected.map(Some), "{inv}");
        }
    }
    Ok(())
}

/// dive does not know what a reading that leaves an effect out would give. An
/// effect before the open comparison is left out by none.
#[test]
fn an_effect_after_an_open_operand_proves_no_value() -> TestResult {
    for (test, before) in [
        (r#"PrintT("p") /\ "a" # 2"#, true),
        (r#"("b" = 1) <=> PrintT("p")"#, false),
        (r#"IF PrintT("p") THEN "a" = 2 ELSE x = 0"#, true),
    ] {
        for (sign, answer) in [("", [Some(0), Some(1)]), ("~", [Some(12), Some(0)])] {
            let inv = format!(r"{sign}(({test}) \/ x = 0)");
            let exits = initial_replay("effect-proves", "", &inv)?;
            let expected = if before { answer } else { [Some(3), Some(3)] };
            assert_eq!(exits[..2], expected, "{inv}");
        }
    }
    Ok(())
}

/// No reading that dive runs makes these operands fail, and it cannot show
/// that none does. That is a refusal, not the error of a failing operand.
#[test]
fn a_possible_failure_is_refused() -> TestResult {
    let declared = r"RECURSIVE Fails(_)
Fails(k) == IF k = 0 THEN Head(<<>>) = 1 ELSE Fails(k - 1)
Rare(s) == IF s \in Nat THEN (IF s = 70 THEN Fails(x) ELSE TRUE) ELSE FALSE";
    for test in [r#"Rare("b")"#, r#"x < 5 /\ Rare("b")"#] {
        for (sign, outer) in [("", r"\/"), ("~", r"\/"), ("", "=>"), ("~", "=>")] {
            let inv = format!(r"{sign}(({test}) {outer} x = 0)");
            let exits = initial_replay("possible-failure", declared, &inv)?;
            assert_eq!(exits[..2], [Some(3), Some(3)], "{inv}");
        }
    }
    for (test, exits) in [
        // The value of the invariant is known to depend on the reading.
        (r#"Rare("b")"#, [Some(75), Some(1)]),
        (r#"x < 5 /\ Rare("b")"#, [Some(75), Some(1)]),
        (r#"~(Rare("b") /\ x < 5)"#, [Some(75), Some(1)]),
        (r#"Rare("b") /\ x > 5"#, [Some(3), Some(3)]),
        (r#"IF Rare("b") THEN x > 5 ELSE FALSE"#, [Some(3), Some(3)]),
        (
            r#"CASE Rare("b") -> x > 5 [] OTHER -> FALSE"#,
            [Some(3), Some(3)],
        ),
        (r#"[f |-> Rare("b"), g |-> x].g = 0"#, [Some(3), Some(3)]),
    ] {
        let found = initial_replay("possible-failure-whole", declared, test)?;
        assert_eq!(found[..2], exits, "{test}");
    }
    Ok(())
}

/// Every form that gives a Boolean where its operands do lets another operand
/// decide. dive has no other proof for the operand here, which calls a
/// recursive operator.
#[test]
fn a_connective_of_operands_with_a_value_has_one() -> TestResult {
    let declared = r#"---- MODULE Inner ----
CONSTANT p
Same == p
====
RECURSIVE R(_)
R(k) == IF k = 0 THEN TRUE ELSE R(k - 1)
Open == R(1) /\ "a" \in Nat
Of(k) == R(k) /\ "a" \in Nat
Ap(P(_), k) == P(k)
Named == Open /\ R(1)
I == INSTANCE Inner WITH p <- Open"#;
    for form in [
        r"R(x) /\ Open",
        r"~R(x) \/ Open",
        "~Open",
        "R(x) => Open",
        "Open <=> R(x)",
        "IF Open THEN R(x) ELSE FALSE",
        "CASE R(x) -> Open [] OTHER -> FALSE",
        r"\E k \in 0..1 : Of(k)",
        r"\A k \in 0..1 : Of(k)",
        "LET b == Open IN b",
        "LET f(k) == Of(k) IN f(1)",
        "label :: Open",
        "Named!1",
        "Of(1)",
        "Ap(Of, 1)",
        "Ap(LAMBDA k : Of(k), 1)",
        "I!Same",
    ] {
        for (sign, expected) in [("", [Some(0), Some(1)]), ("~", [Some(12), Some(0)])] {
            let inv = format!(r"{sign}(({form}) \/ x = 0)");
            let exits = initial_replay("passes-on", declared, &inv)?;
            assert_eq!(exits[..2], expected, "{inv}");
        }
    }
    Ok(())
}

/// The value of a `CHOOSE` is an element of its set and no answer of its
/// condition. Where the condition may be FALSE for each element, no operand
/// beside it decides (#3019).
#[test]
fn a_choice_that_may_fail_lets_nothing_decide() -> TestResult {
    let declared = r"RECURSIVE R(_)
R(k) == IF k = 0 THEN TRUE ELSE R(k - 1)
Ap(P(_), k) == P(k)
G(b) == b /\ R(x)";
    for condition in [
        r#"IF "b" \in Nat THEN "b" # 70 ELSE TRUE"#,
        r#"~("b" \in Nat /\ "b" = 70)"#,
        r#""b" \in Nat => "b" < 70"#,
    ] {
        for form in [
            r"CHOOSE b \in {TRUE} : #",
            r"CHOOSE b \in BOOLEAN : b /\ (#)",
            r"CHOOSE k \in {5} : #",
            r"[f |-> CHOOSE b \in {TRUE} : #].f",
            r"(CHOOSE r \in {[f |-> TRUE]} : #).f",
            r"R(x) /\ (CHOOSE b \in {TRUE} : #)",
            r"IF (CHOOSE b \in {TRUE} : #) THEN R(x) ELSE TRUE",
            r"LET c == CHOOSE b \in {TRUE} : # IN c",
            r"G(CHOOSE b \in {TRUE} : #)",
            r"\E k \in 1..2 : CHOOSE b \in {TRUE} : #",
            r"Ap(LAMBDA w : CHOOSE b \in {TRUE} : #, 1)",
            r"~(CHOOSE b \in {FALSE} : #)",
        ] {
            let test = form.replace('#', condition);
            for sign in ["", "~"] {
                let inv = format!(r"{sign}(({test}) \/ x = 0)");
                let exits = initial_replay("choice", declared, &inv)?;
                assert!(
                    matches!(exits, [Some(3 | 75), Some(1 | 3), Some(75)]),
                    "{inv}: {exits:?}"
                );
            }
        }
    }
    // Both readings give the two choices one value; the check and the replay
    // answer alike.
    for open in [r#""a" \in Nat"#, r#""b" \in Nat"#] {
        let choice = format!(r"(CHOOSE b \in {{TRUE, FALSE}} : ({open}) = b)");
        for test in [
            format!("IF {choice} THEN TRUE ELSE TRUE"),
            format!(r"{choice} \/ TRUE"),
        ] {
            for (sign, answer) in [("", [Some(0), Some(1)]), ("~", [Some(12), Some(0)])] {
                let inv = format!("{sign}({test})");
                let exits = initial_replay("choice-of-both", declared, &inv)?;
                assert!(
                    exits[..2] == answer || exits[..2] == [Some(3), Some(3)],
                    "{inv}: {exits:?}"
                );
            }
        }
    }
    Ok(())
}

/// In a guard too, an operand that dive cannot show to have a value is refused
/// where another one may decide. The error stands where the guard depends on
/// the reading.
#[test]
fn a_possible_failure_in_a_guard_is_refused() -> TestResult {
    let declared = "RECURSIVE Last(_, _)\nLast(k, b) == IF k = 0 THEN b ELSE Last(k - 1, b)";
    let open = r#"Last(2, "a" \in Nat)"#;
    for (guard, exit) in [
        (format!(r"({open} \/ x < 5)"), Some(3)),
        (
            r#"(~([v \in 1..2 |-> "a" \in Nat][2]) \/ x < 5)"#.to_owned(),
            Some(3),
        ),
        (
            format!(r"(\E k \in 1..2 : IF k = 1 THEN {open} ELSE TRUE)"),
            Some(3),
        ),
        (format!(r"(\A k \in 1..2 : {open} /\ k = 2)"), Some(3)),
        (
            format!(r"(\A k \in 1..2 : IF k = 1 THEN {open} ELSE x > 5)"),
            Some(3),
        ),
        (format!(r"(IF {open} THEN x < 5 ELSE TRUE)"), Some(3)),
        (format!(r"({open} => x < 5)"), Some(3)),
        (format!(r"({open} \/ x > 5)"), Some(75)),
        (format!(r"(\E k \in 1..2 : k = 2 /\ {open})"), Some(75)),
        (
            format!(r"(\A k \in 1..2 : IF k = 1 THEN {open} ELSE TRUE)"),
            Some(75),
        ),
    ] {
        let found = check_with("possible-guard", declared, "", &guard, "TRUE")?;
        assert_eq!(found, exit, "{guard}");
    }
    Ok(())
}

/// A simulation reports the error of the search itself, which must not stop
/// with one where the invariant may have a value.
#[test]
fn a_simulation_refuses_a_possible_failure() -> TestResult {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-possible-failure-simulated-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )?;
    for (inv, exit) in [
        (r#"IF Rare("b") THEN x > 5 ELSE FALSE"#, Some(3)),
        (r#"~(Rare("b") /\ x > 5)"#, Some(3)),
        (r#"Rare("b")"#, Some(13)),
    ] {
        fs::write(
            folder.0.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nRECURSIVE Fails(_)\n\
                 Fails(k) == IF k = 0 THEN Head(<<>>) = 1 ELSE Fails(k - 1)\n\
                 Rare(s) == IF s \\in Nat THEN (IF s = 70 THEN Fails(x) ELSE TRUE) ELSE FALSE\n\
                 Init == x = 0\nNext == x' = x\nInv == {inv}\n====\n"
            ),
        )?;
        let output = Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder.0)
            .env_remove("DIVE_COMPAT")
            .args(["simulate", "M.tla", "--traces", "1", "--depth", "2"])
            .output()?;
        assert_eq!(
            output.status.code(),
            exit,
            "{inv}: {}",
            String::from_utf8_lossy(&output.stdout)
        );
    }
    Ok(())
}

/// An effect that is not reached, or is reached once whatever TLA+ leaves
/// unspecified, takes no answer away (#3045, #3046). A string that a reading
/// makes TRUE is a Boolean there.
#[test]
fn a_formula_with_one_value_keeps_it() -> TestResult {
    let declared = "Skip(b, c) == b\nfp[k \\in 0..1] == PrintT(k)";
    for test in [
        r#"(fp[x] /\ "a" = 1)"#,
        // `fp` is evaluated once, when the run starts.
        r#"("a" = 1 /\ fp[x])"#,
        r#"Skip("a" = 0, PrintT("p"))"#,
        r#"Skip("a" \in Nat, "b" = 1 \/ PrintT("p"))"#,
        r#"(IF x = 0 THEN "b" = 5 ELSE PrintT("p"))"#,
        r#"((x < 1 \/ PrintT("p")) => "b" = 5)"#,
        r#"(CASE x > 5 -> PrintT("p") [] OTHER -> "b" = 5)"#,
        r#"(("b" = 5) <=> (x = 0 \/ PrintT("p")))"#,
        r#"(IF "b" = 5 THEN x = 0 \/ PrintT("p") ELSE TRUE)"#,
        r#"(PrintT("p") /\ "b" = 5)"#,
        r#"(IF PrintT("p") THEN "b" = 5 ELSE FALSE)"#,
        r#"(IF "a" = TRUE THEN "a" ELSE FALSE)"#,
        r#"(CASE "a" = TRUE -> "a" [] OTHER -> TRUE)"#,
        r#"("a" = TRUE => "a")"#,
    ] {
        for (inv, expected) in [
            (format!(r"{test} \/ TRUE"), [Some(0), Some(1)]),
            (format!(r"{test} /\ x > 5"), [Some(12), Some(0)]),
            (format!(r"~({test} \/ x = 0)"), [Some(12), Some(0)]),
        ] {
            let exits = initial_replay("one-value", declared, &inv)?;
            assert_eq!(exits[..2], expected, "{inv}");
        }
    }
    // The whole is TRUE under both readings.
    for inv in [
        r#"CASE "a" = TRUE -> "a" [] OTHER -> TRUE"#,
        r#""a" = TRUE => "a""#,
    ] {
        let exits = initial_replay("one-value", declared, inv)?;
        assert_eq!(exits[..2], [Some(0), Some(1)], "{inv}");
    }
    // Whether the effect is reached depends on the reading.
    for test in [
        r#"("b" = 5 /\ PrintT("p"))"#,
        r#"("b" = 5 \/ PrintT("p"))"#,
        r#"(IF "b" = 5 THEN PrintT("p") ELSE TRUE)"#,
        r#"(("b" = 5) <=> PrintT("p"))"#,
    ] {
        for inv in [format!(r"{test} \/ TRUE"), format!(r"{test} /\ x > 5")] {
            let exits = initial_replay("one-value", declared, &inv)?;
            assert_eq!(exits[0], Some(3), "{inv}");
        }
    }
    Ok(())
}

/// An effect before an open operand happens once.
#[test]
fn a_line_before_an_open_operand_is_printed_once() -> TestResult {
    let folder =
        Folder(std::env::temp_dir().join(format!("dive-printed-once-{}", std::process::id())));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )?;
    for (inv, exit) in [
        (r#"(PrintT("line") /\ "b" = 5) \/ TRUE"#, Some(0)),
        (r#"(PrintT("line") /\ "b" = 5) /\ x > 5"#, Some(12)),
        (
            r#"(IF PrintT("line") THEN "b" = 5 ELSE FALSE) \/ TRUE"#,
            Some(0),
        ),
    ] {
        fs::write(
            folder.0.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == {inv}\n====\n"
            ),
        )?;
        let output = Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder.0)
            .env_remove("DIVE_COMPAT")
            .args(["check", "M.tla", "--workers", "1"])
            .output()?;
        let text = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), exit, "{inv}: {text}");
        let printed = text
            .lines()
            .filter(|line| line.trim() == "\"line\"")
            .count();
        assert_eq!(printed, 1, "{inv}: {text}");
    }
    Ok(())
}

/// A simulation that builds its successors does not settle a guard as a whole,
/// so the `\A` itself refuses the possible failure.
#[test]
fn a_generated_step_refuses_a_possible_failure_in_a_guard() -> TestResult {
    let folder =
        Folder(std::env::temp_dir().join(format!("dive-generated-guard-{}", std::process::id())));
    fs::create_dir_all(&folder.0)?;
    fs::write(folder.0.join("M.cfg"), "INIT Init\nNEXT Next\n")?;
    fs::write(
        folder.0.join("M.tla"),
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nRECURSIVE Last(_, _)\n\
         Last(k, b) == IF k = 0 THEN b ELSE Last(k - 1, b)\nInit == x = 0\n\
         Next == x < 2 /\\ (\\A k \\in 1..2 : IF k = 1 THEN Last(2, \"a\" \\in Nat) ELSE x > 5) /\\ x' = x + 1\n====\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args([
            "simulate",
            "M.tla",
            "--generate",
            "--traces",
            "1",
            "--depth",
            "2",
        ])
        .output()?;
    assert_eq!(
        output.status.code(),
        Some(3),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(())
}
