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
            3,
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
    let folder = Folder(
        std::env::temp_dir().join(format!("dive-initial-replay-{name}-{}", std::process::id())),
    );
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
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
            matches!(exits, [Some(3 | 12), Some(3), _]),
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
