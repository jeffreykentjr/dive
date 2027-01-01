//! Properties of a module that receives an operator through `INSTANCE`, and
//! of `SelectSeq` tests that read the next state. Each violated model has a
//! twin that holds, and every violation comes with a validated trace. The
//! exit codes are the pinned TLC's.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

const CORE: &[&str] = &[];
const TLC: &[&str] = &["--compat=tlc"];
const AUTO: &[&str] = &["--strategy", "auto"];
const SYMBOLIC: &[&str] = &["--strategy", "symbolic"];

const G: &str = "---- MODULE G ----\nEXTENDS Naturals, Sequences\nCONSTANT F(_)\n\
                 V == F(<<1, 2>>)\nW(s) == F(s)\n\
                 Kept(s) == Len(SelectSeq(s, LAMBDA e : e > F(s)))\n====\n";
const PAIR: &str = "---- MODULE P ----\nCONSTANT F(_, _)\nV(a, b) == F(a, b)\n====\n";

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Checks a model on each route: the exit code, and for a violation that the
/// report holds a trace the independent validator accepted.
fn check(name: &str, module: &str, cfg: &str, routes: &[&[&str]], exit: i32) -> TestResult {
    check_with(name, G, module, cfg, routes, exit)
}

/// [`check`] with `inner` as the instantiated module `G`.
fn check_with(
    name: &str,
    inner: &str,
    module: &str,
    cfg: &str,
    routes: &[&[&str]],
    exit: i32,
) -> TestResult {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-instance-operators-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(folder.0.join("G.tla"), inner)?;
    fs::write(folder.0.join("P.tla"), PAIR)?;
    fs::write(folder.0.join("M.tla"), module)?;
    fs::write(folder.0.join("M.cfg"), cfg)?;
    for route in routes {
        let output = Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder.0)
            .env_remove("DIVE_COMPAT")
            .args(["check", "M.tla", "--output", "json"])
            .args(*route)
            .output()?;
        assert_eq!(
            output.status.code(),
            Some(exit),
            "{name} {route:?}: {output:?}"
        );
        if matches!(exit, 12 | 13) {
            let last = String::from_utf8(output.stdout)?;
            let row: serde_json::Value = serde_json::from_str(&last)
                .or_else(|_| serde_json::from_str(last.lines().last().unwrap_or_default()))?;
            let validated =
                row["counterexample"]["validation"] == "valid" || row["trace_validated"] == true;
            assert!(validated, "{name} {route:?}: {row}");
        }
    }
    Ok(())
}

fn module(head: &str, init: &str, next: &str, property: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences\n{head}\nVARIABLE x\n\
         TypeOK == x \\in 0..9\nInit == {init}\nNext == {next}\nProp == {property}\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
const ALL: &[&[&str]] = &[CORE, TLC, AUTO, SYMBOLIC];

/// The initial predicate, the action or the property reads the operator:
/// a standard, a user-defined or a recursive one. Without fairness the
/// action's model may stay in its first state.
#[test]
fn a_property_over_an_instance_that_receives_an_operator() -> TestResult {
    let user = "L(s) == Len(s)\nJ == INSTANCE G WITH F <- L";
    let recursive = "RECURSIVE L(_)\nL(s) == IF s = <<>> THEN 0 ELSE 1 + L(Tail(s))\n\
                     J == INSTANCE G WITH F <- L";
    for (name, head) in [
        ("len", "J == INSTANCE G WITH F <- Len"),
        ("user", user),
        ("recursive", recursive),
    ] {
        for (part, init, next, bad, good) in [
            ("init", "x = J!V", "x' = x", "<>(x = 5)", "<>(x = 2)"),
            (
                "next",
                "x = 7",
                "x' = J!V",
                "<>(x = 2)",
                "<>(x \\in {2, 7})",
            ),
            (
                "property",
                "x = 7",
                "x' = x",
                "<>(x = J!W(<<x, 1>>))",
                "[](x > J!W(<<x, 1>>))",
            ),
        ] {
            let case = format!("{name}-{part}");
            check(&case, &module(head, init, next, bad), CFG, ALL, 13)?;
            check(&case, &module(head, init, next, good), CFG, ALL, 0)?;
        }
    }
    Ok(())
}

/// A comparison as the operator, in a predicate the property enters through
/// the instance, and an operator the configuration supplies.
#[test]
fn a_property_reads_a_predicate_and_a_configured_operator_of_an_instance() -> TestResult {
    let less = "J == INSTANCE P WITH F <- <";
    for (goal, exit) in [("<>(J!V(x, 1))", 13), ("<>(J!V(x, 2))", 0)] {
        check(
            "less",
            &module(less, "x = 1", "x' = x", goal),
            CFG,
            ALL,
            exit,
        )?;
    }
    let configured = "CONSTANT C(_)\nL(s) == Len(s)\nJ == INSTANCE G WITH F <- C";
    let cfg = format!("{CFG}CONSTANT C <- L\n");
    for (goal, exit) in [("<>(x = 5)", 13), ("<>(x = J!V)", 0)] {
        let text = module(configured, "x = J!V", "x' = x", goal);
        check("configured", &text, &cfg, ALL, exit)?;
    }
    let replaced = "Seven(s) == 7\nJ == INSTANCE G WITH F <- Len";
    let cfg = format!("{CFG}CONSTANT Len <- Seven\n");
    for (goal, exit) in [("<>(x = 2)", 13), ("<>(x = 7)", 0)] {
        let text = module(replaced, "x = J!V", "x' = x", goal);
        check("replaced", &text, &cfg, ALL, exit)?;
    }
    Ok(())
}

/// `SelectSeq` inside the instance, with a test that reads the operator. The
/// symbolic strategies refuse a `LAMBDA` under an instance by name.
#[test]
fn an_instance_filters_a_sequence_with_the_operator_it_receives() -> TestResult {
    for (goal, exit) in [
        ("<>(x = J!Kept(<<x, 1>>))", 13),
        ("<>(x > J!Kept(<<x, 1>>))", 0),
    ] {
        for head in [
            "J == INSTANCE G WITH F <- Len",
            "L(s) == Len(s)\nJ == INSTANCE G WITH F <- L",
        ] {
            let text = module(head, "x = 7", "x' = x", goal);
            check("filter", &text, CFG, &[CORE, TLC, AUTO], exit)?;
        }
    }
    Ok(())
}

/// A `SelectSeq` test that reads the next state, in `ENABLED` of an action
/// that receives `a'`, and in a step of the property.
#[test]
fn a_sequence_test_reads_the_next_state() -> TestResult {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\nPROPERTY Prop\n\
               CHECK_DEADLOCK FALSE\n";
    for (test, call) in [("k", "Step(a')"), ("a'", "Step(1)")] {
        for (goal, exit) in [("<>(a = 1)", 13), ("[](a = 0)", 0)] {
            let text = format!(
                "---- MODULE M ----\nEXTENDS Naturals, Sequences\nVARIABLES a, c\n\
                 TypeOK == a \\in 0..2 /\\ c \\in {{<<1, 2>>, <<1>>, <<2>>, <<>>}}\n\
                 Init == a = 0 /\\ c = <<1, 2>>\nNext == UNCHANGED <<a, c>>\n\
                 Step(k) == a' \\in {{1, 2}} /\\ c' = SelectSeq(c, LAMBDA e : e /= {test})\n\
                 Inv == ENABLED {call}\nProp == {goal}\n====\n"
            );
            check("enabled", &text, cfg, ALL, exit)?;
        }
    }
    for (kept, exit) in [("<<1>>", 13), ("<<2>>", 0)] {
        let text = module(
            "",
            "x = 1",
            "x' = x",
            &format!("<>[](SelectSeq(<<1, 2>>, LAMBDA e : e > x) = {kept})"),
        );
        check("state", &text, CFG, &[CORE, TLC, AUTO], exit)?;
        let goal = format!(
            "WF_x(x' = 1 - x) => []<><<SelectSeq(<<0, 2>>, LAMBDA e : e > x') = {}>>_x",
            if exit == 0 { "<<2>>" } else { "<<0>>" }
        );
        let text = module("", "x = 0", "x' = 1 - x", &goal);
        check("step", &text, CFG, &[CORE, TLC, AUTO], exit)?;
    }
    Ok(())
}

/// The instance renames `v` as well as receiving the operator, which the
/// module applies to `v'` in an argument, under `ENABLED`, `WF` and `SF`. The
/// answers are those TLC gives without the renaming. With it, TLC takes the two
/// `v'` as unrelated (D-081), and `--compat=tlc` answers the same or refuses.
#[test]
fn an_operator_applied_to_a_renamed_primed_variable() -> TestResult {
    let fair = "P == WF_v(Act(F(v', 0)) /\\ F(v', 0) = 1)";
    let never = "P == WF_v(Act(F(v', 0)) /\\ F(v', 0) = 0)";
    let strong = "P == SF_v(v' = 0 /\\ Act(F(v', 0)))";
    for operator in ["+", "LAMBDA a, b : a + b"] {
        for (body, goal, exit, tlc) in [
            // No step makes `v'` both 0 and 1. TLC stops on the renamed model,
            // where nothing gives the argument's `v'` a value.
            ("P == Can(F(v', 0) = 1)", "[]<>J!P", 13, 3),
            ("P == Can(F(v', 0) = 1)", "[]<>(~J!P)", 0, 3),
            ("P == Can(F(v', 0) = 0)", "[]<>J!P", 0, 3),
            ("P == Can(F(v', 0) = 0)", "[]<>(~J!P)", 13, 3),
            // The step to 1 is enabled forever and never taken.
            (fair, "J!P", 13, 0),
            (fair, "J!P => []<>(X = 1)", 0, 13),
            // No step makes `v'` both 0 and 1, so fairness asks nothing.
            (never, "J!P", 0, 0),
            (never, "J!P => []<>(X = 1)", 13, 13),
            (strong, "J!P", 0, 0),
            (strong, "J!P => []<>(X = 1)", 13, 13),
        ] {
            let name = "renamed";
            let inner = format!(
                "---- MODULE G ----\nEXTENDS Integers\nCONSTANT F(_, _)\nVARIABLE v\n\
                 Can(A) == ENABLED (v' = 0 /\\ A)\n\
                 Act(n) == v' \\in {{0, 1}} /\\ n = 1\n{body}\n====\n"
            );
            let root = |variable: &str| {
                format!(
                    "---- MODULE M ----\nEXTENDS Integers\nVARIABLE {variable}\n\
                     J == INSTANCE G WITH v <- {variable}, F <- {operator}\n\
                     TypeOK == {variable} \\in 0..1\nInit == {variable} = 0\n\
                     Next == UNCHANGED {variable}\nProp == {}\n====\n",
                    goal.replace('X', variable)
                )
            };
            check_with(name, &inner, &root("x"), CFG, &[CORE, AUTO], exit)?;
            check_with(name, &inner, &root("x"), CFG, &[TLC], tlc)?;
            check_with(name, &inner, &root("v"), CFG, &[CORE, TLC, AUTO], exit)?;
        }
    }
    Ok(())
}

/// An instance binds two variables to one, or one to an expression, so `v'`
/// and `w'` are separate unknowns under `ENABLED`, `WF` and `SF`. Every
/// strategy answers as TLC does, also when the property has an initial
/// conjunct. Under `--compat=tlc` the symbolic strategies refuse.
#[test]
fn fairness_over_bound_variables_beside_an_initial_conjunct() -> TestResult {
    let compiled: &[&str] = &["--strategy", "compiled"];
    let path: &[&str] = &["--strategy", "symbolic-path", "--path-bound", "4"];
    let compat = [SYMBOLIC, compiled, path].map(|route| [route, &["--compat=tlc"]].concat());
    let compat = compat.each_ref().map(Vec::as_slice);
    for (declared, passed) in [("CONSTANT F(_)", "F <- U, "), ("F(a) == a", "")] {
        // The action is enabled in every state, and no step takes it.
        for (bound, relation) in [("x", "#"), ("(x + 1) % 2", "=")] {
            for (property, exit) in [
                ("WF_v(A)", 13),
                ("SF_<<v, w>>(A)", 13),
                ("[]<>(ENABLED A)", 0),
            ] {
                let inner = format!(
                    "---- MODULE G ----\nEXTENDS Integers\n{declared}\nVARIABLES v, w\n\
                     A == v' \\in 0..2 /\\ w' \\in 0..2 /\\ F(v') {relation} w'\n\
                     P == v < 9 /\\ {property}\n====\n"
                );
                let module = format!(
                    "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nU(a) == a\n\
                     J == INSTANCE G WITH {passed}v <- x, w <- {bound}\nTypeOK == x \\in 0..1\n\
                     Init == x = 0\nNext == x' = 1 - x\n\
                     Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nProp == J!P\n====\n"
                );
                let cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Prop\n";
                let routes = [CORE, AUTO, SYMBOLIC, compiled, path];
                check_with("bound", &inner, &module, cfg, &routes, exit)?;
                check_with("bound", &inner, &module, cfg, &compat, 3)?;
            }
        }
    }
    Ok(())
}

/// A safety property of an instance that receives a standard operator or a
/// `LAMBDA`: `[]Inv` and `[][A]_v` written inside the instance, and a state
/// or step formula of it used outside.
#[test]
fn a_safety_property_of_an_instance_that_receives_an_operator() -> TestResult {
    const INNER: &str = "---- MODULE G ----\nEXTENDS Naturals\nCONSTANT F(_)\nVARIABLE v\n\
                         Inv == F(v) # 2\nTwice(Op(_), m) == Op(m) + Op(m)\n\
                         Box == []Inv\nStep == [][F(v') # 2]_v\n\
                         Passed == [](Twice(F, v) # 4)\nRECURSIVE Last(_)\n\
                         Last(n) == IF n = 0 THEN F(v) ELSE Last(n - 1)\n\
                         Recursive == [](Last(2) # 2)\n====\n";
    for (name, instance, call) in [
        (
            "len",
            r"J == INSTANCE G WITH F <- Len, v <- [i \in 1..x |-> 0]",
            "J",
        ),
        (
            "lambda",
            "J == INSTANCE G WITH F <- LAMBDA a : a, v <- x",
            "J",
        ),
        (
            "capture",
            "J(k) == INSTANCE G WITH F <- LAMBDA a : a + k, v <- x - 1",
            "J(1)",
        ),
    ] {
        for (form, property, violated) in [
            ("box", "J!Box", 12),
            ("step", "J!Step", 13),
            ("invariant", "[](J!Inv)", 12),
            ("primed", "[][J!Inv']_x", 13),
            ("passed", "J!Passed", 12),
            ("recursive", "J!Recursive", 12),
        ] {
            let property = property.replace('J', call);
            for (count, exit) in [(2, 0), (3, violated)] {
                // A `LAMBDA` that reads `k` inside a recursion is refused.
                let exit = if (name, form) == ("capture", "recursive") {
                    3
                } else {
                    exit
                };
                let module = format!(
                    "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\n{instance}\n\
                     TypeOK == x \\in 0..2\nInit == x = 0\nNext == x' = (x + 1) % {count}\n\
                     Prop == {property}\n====\n"
                );
                let name = format!("safety-{name}-{form}-{count}");
                check_with(&name, INNER, &module, CFG, &[CORE, TLC, AUTO], exit)?;
            }
        }
    }
    Ok(())
}

/// A step formula of the instance that takes an action of the root module as
/// an argument, beside the operator the instance receives. `x` counts from 0
/// to 2 and starts again.
#[test]
fn a_step_formula_that_takes_an_action_as_an_argument() -> TestResult {
    const INNER: &str = "---- MODULE G ----\nEXTENDS Naturals\nCONSTANT F(_)\nVARIABLE v\n\
                         Either(A) == [][A \\/ F(v') = F(0)]_v\n\
                         Both(A) == [][A /\\ F(v') # 2]_v\n====\n";
    for (name, instance, holds, violated) in [
        (
            "standard",
            r"J == INSTANCE G WITH F <- Len, v <- [i \in 1..x |-> 0]",
            "J!Either(x' = (x + 1) % 3)",
            "J!Both(x' = x + 1)",
        ),
        (
            "definition",
            "U(a) == a + 0\nJ == INSTANCE G WITH F <- U, v <- x",
            "J!Either(x' = x + 1)",
            "J!Either(x < 1 /\\ x' = x + 1)",
        ),
        (
            "lambda",
            "J == INSTANCE G WITH F <- LAMBDA a : a, v <- x",
            "J!Either(Up)",
            "J!Either(x' = 0)",
        ),
        // `v'` is `x' - 1`, so `F(v') = F(0)` holds for the step to 1 alone.
        (
            "capture",
            "J(k) == INSTANCE G WITH F <- LAMBDA a : a + k, v <- x - 1",
            "J(1)!Either(x' = (x + 1) % 3)",
            "J(1)!Either(Up)",
        ),
    ] {
        for (property, exit) in [(holds, 0), (violated, 13)] {
            let module = format!(
                "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\n{instance}\n\
                 Up == x' = x + 1\nTypeOK == x \\in 0..2\nInit == x = 0\n\
                 Next == x' = (x + 1) % 3\nProp == {property}\n====\n"
            );
            let name = format!("argument-{name}-{exit}");
            check_with(&name, INNER, &module, CFG, &[CORE, TLC, AUTO], exit)?;
        }
    }
    Ok(())
}

/// An instance binds the variables of an action to constants, and an operator
/// primes them by its parameters. `p'` is then the instance's own unknown, as
/// `v'` is in the formula written out: the action is enabled unless its one
/// target is the current state, and no step takes it (D-081).
#[test]
fn fairness_over_variables_bound_to_constants_and_passed() -> TestResult {
    for (bound, moves) in [
        ("v <- 0, w <- 0", true),
        ("v <- K, w <- K", true),
        ("v <- 0, w <- 1", false),
        ("v <- x, w <- 0", true),
    ] {
        for (claim, idle) in [
            ("WF_s(v' = 0 /\\ w' = 1)", false),
            ("Weak(v, w)", false),
            ("Strong(v, w)", false),
            ("Twice(v, w)", false),
            ("Weak(V, w)", false),
            ("LET u == v IN Weak(u, w)", false),
            ("LET F(p, q) == WF_s(p' = 0 /\\ q' = 1) IN F(v, w)", false),
            ("[]<>Can(v, w)", true),
            ("<>[]~Can(v, w)", false),
        ] {
            let inner = format!(
                "---- MODULE G ----\nEXTENDS Integers\nVARIABLES v, w\ns == <<v, w>>\nV == v\n\
                 Weak(p, q) == WF_s(p' = 0 /\\ q' = 1)\n\
                 Strong(p, q) == SF_s(p' = 0 /\\ q' = 1)\nTwice(p, q) == Weak(p, q)\n\
                 Can(p, q) == ENABLED <<p' = 0 /\\ q' = 1>>_s\nP == {claim}\n====\n"
            );
            let module = format!(
                "---- MODULE M ----\nEXTENDS Integers\nCONSTANT K\nVARIABLE x\n\
                 I == INSTANCE G WITH {bound}\nInit == x = 0\nNext == x' = x\n\
                 Spec == Init /\\ [][Next]_x\nProp == I!P\n====\n"
            );
            let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCONSTANT K = 0\nCHECK_DEADLOCK FALSE\n";
            let exit = if moves == idle { 0 } else { 13 };
            check_with("constants", &inner, &module, cfg, &[CORE], exit)
                .map_err(|error| format!("{bound} {claim}: {error}"))?;
        }
    }
    Ok(())
}

const CELL: &str = "---- MODULE G ----\nEXTENDS Integers\nVARIABLE a\nA == a\nB == A\n\
                    L == LET t == a IN t\nMore == a + 1\n====\n";

/// [`module`] with `head`, which names the variable, after its declaration.
fn over(head: &str, init: &str, next: &str, property: &str) -> String {
    module("", init, next, property).replacen("VARIABLE x\n", &format!("VARIABLE x\n{head}\n"), 1)
}

/// A definition of an instance names the variable the instance binds, so an
/// equality or a membership with it assigns that variable, and tests it once
/// it has a value. Each action moves `x` through 0, 1 and 2; the twin bounds
/// it by 1.
#[test]
fn an_action_assigns_a_variable_through_a_definition_of_an_instance() -> TestResult {
    let head = "J == INSTANCE G WITH a <- x\nF == x\nK == INSTANCE G WITH a <- F\n\
                Put(q, e) == q' = e";
    for (case, next) in [
        ("equality", "J!A' = (x + 1) % 3"),
        ("chain", "J!B' = (x + 1) % 3"),
        ("let", "J!L' = (x + 1) % 3"),
        ("through-definition", "K!A' = (x + 1) % 3"),
        ("membership", "J!A' \\in {(x + 1) % 3}"),
        ("operator", "Put(J!A, (x + 1) % 3)"),
        ("let-value", "LET t == J!A IN t' = (x + 1) % 3"),
        ("test", "x' \\in 0..2 /\\ J!A' = (x + 1) % 3"),
        ("enabled", "ENABLED (J!A' = 7) /\\ x' = (x + 1) % 3"),
        ("unchanged", "x' = (x + 1) % 3 /\\ ~UNCHANGED J!More"),
    ] {
        for (init, start) in [("x = 0", "x"), ("J!A = 0", "definition")] {
            let name = format!("assign-{case}-{start}");
            let good = over(head, init, next, "[](x < 3)");
            let bad = over(head, init, next, "[](x < 2)");
            check_with(&name, CELL, &good, CFG, &[CORE, TLC], 0)?;
            check_with(&name, CELL, &bad, CFG, &[CORE, TLC], 12)?;
        }
    }
    Ok(())
}

/// A definition of an instance that names an expression or a constant is
/// tested: false leaves no step, and an unassigned variable is an error. So
/// is a definition of an instance with a parameter, whatever it is given.
#[test]
fn an_action_tests_an_expression_of_an_instance() -> TestResult {
    let head = "J == INSTANCE G WITH a <- 1 - x\nC == INSTANCE G WITH a <- 0\n\
                H == INSTANCE G WITH a <- x\nL == LET t == x IN t\n\
                N(p) == INSTANCE G WITH a <- p";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    for (case, next, exit) in [
        ("holds", "x' = 1 - x /\\ J!A' = x", 0),
        ("fails", "x' = 1 - x /\\ J!A' = 1 - x", 11),
        ("unassigned", "J!A' = x /\\ x' = 1 - x", 75),
        ("constant-holds", "C!A' = 0 /\\ x' = 1 - x", 0),
        ("constant-fails", "C!A' = 1 /\\ x' = 1 - x", 11),
        ("parameter-holds", "x' = 1 - x /\\ N(x)!A' = 1 - x", 0),
        ("parameter-unassigned", "N(x)!A' = 1 - x", 75),
        ("unchanged-holds", "x' = x /\\ UNCHANGED H!More", 0),
        ("unchanged-fails", "x' = 1 - x /\\ UNCHANGED H!More", 11),
        ("unchanged-unassigned", "UNCHANGED H!More /\\ x' = x", 75),
        ("unchanged-let", "UNCHANGED L", 0),
    ] {
        let model = over(head, "x = 0", next, "TRUE");
        check_with(
            &format!("test-{case}"),
            CELL,
            &model,
            cfg,
            &[CORE, TLC],
            exit,
        )?;
    }
    Ok(())
}

/// A tuple of variables that an instance defines keeps them unchanged, as a
/// written one does. TLC stops with exit 75 at each of these steps (D-089).
/// The twin's violation has a trace the validator accepts.
#[test]
fn a_step_leaves_a_tuple_of_an_instance_unchanged() -> TestResult {
    const PAIR_OF: &str = "---- MODULE G ----\nEXTENDS Integers\nVARIABLES a, b\n\
                           V == <<a, b>>\nW == <<b, <<V>>>>\nPart == <<a, b, a + 1>>\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (case, next) in [
        ("tuple", "n' = 1 - n /\\ UNCHANGED J!V"),
        ("nested", "n' = 1 - n /\\ UNCHANGED J!W"),
        ("among-others", "UNCHANGED <<J!V, y>> /\\ n' = 1 - n"),
        ("with-expression", "UNCHANGED J!Part /\\ n' = 1 - n"),
        ("subscript", "n' = 1 - n /\\ [FALSE]_(J!V)"),
        (
            "enabled",
            "ENABLED (UNCHANGED J!V /\\ n' = 5) /\\ n' = 1 - n /\\ UNCHANGED <<x, y>>",
        ),
    ] {
        for (bound, exit) in [(2, 0), (1, 12)] {
            let model = format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y, n\n\
                 J == INSTANCE G WITH a <- x, b <- y\nInit == x = 0 /\\ y = 0 /\\ n = 0\n\
                 Next == {next}\nInv == n < {bound} /\\ x = 0 /\\ y = 0\n====\n"
            );
            let name = format!("unchanged-{case}-{bound}");
            check_with(&name, PAIR_OF, &model, cfg, &[CORE, TLC, AUTO], exit)?;
        }
    }
    Ok(())
}

/// With an argument of the instance or of the operator, the step compares the
/// tuple, as TLC does, and assigns nothing (D-089). A tuple whose
/// variables have values is compared in both.
#[test]
fn a_step_compares_a_tuple_of_an_instance_with_an_argument() -> TestResult {
    const PAIR_OF: &str = "---- MODULE G ----\nVARIABLES a, b\nV == <<a, b>>\n\
                           F(p) == <<a, p>>\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (case, next, exit) in [
        ("instance", "n' = 1 - n /\\ UNCHANGED P(x)!V", 75),
        ("operator", "n' = 1 - n /\\ UNCHANGED J!F(y)", 75),
        ("subscript", "n' = 1 - n /\\ [FALSE]_(P(x)!V)", 75),
        (
            "instance-after",
            "n' = 1 - n /\\ x' = x /\\ y' = y /\\ UNCHANGED P(x)!V",
            12,
        ),
        (
            "operator-after",
            "n' = 1 - n /\\ x' = x /\\ y' = y /\\ UNCHANGED J!F(y)",
            12,
        ),
        (
            "instance-changed",
            "n' = 1 - n /\\ x' = 1 - x /\\ y' = y /\\ UNCHANGED P(x)!V",
            0,
        ),
    ] {
        let model = format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y, n\n\
             J == INSTANCE G WITH a <- x, b <- y\nP(p) == INSTANCE G WITH a <- y, b <- p\n\
             Init == x = 0 /\\ y = 0 /\\ n = 0\nNext == {next}\nInv == n = 0\n====\n"
        );
        let name = format!("argument-{case}");
        check_with(&name, PAIR_OF, &model, cfg, &[CORE, TLC, AUTO], exit)?;
    }
    Ok(())
}
