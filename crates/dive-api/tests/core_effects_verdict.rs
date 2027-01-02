//! D-090: a violation, a deadlock or an evaluation error in a specification
//! that prints or writes TLC registers. Core reports what it reports without the effect, the
//! independent validator confirms the counterexample, and each line is
//! printed once.
#![allow(clippy::expect_used, reason = "finite model controls")]

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file};
use serde_json::{Value, json};
use std::sync::atomic::{AtomicUsize, Ordering};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n";

/// The model, with one place each for an effect in `Init`, the next-state
/// relation, a guard under `ENABLED`, and the invariant.
struct Spec<'a> {
    init: &'a str,
    next: &'a str,
    guard: &'a str,
    inv: &'a str,
    /// The invariant, the action property's formula and the bound of `x`.
    ending: (&'a str, &'a str, &'a str),
}

impl Spec<'_> {
    fn text(&self) -> String {
        let Self {
            init,
            next,
            guard,
            inv,
            ending: (invariant, step, bound),
        } = self;
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
             Init == {init} /\\ x = 0\n\
             Next == /\\ ENABLED ({guard} /\\ x' = 7)\n        /\\ {next}\n        /\\ {bound}\n        \
             /\\ x' \\in {{x + 1, x + 2}}\n\
             Inv == {inv} /\\ {invariant}\nProp == [][{step}]_x\n====\n"
        )
    }
}

fn run(text: &str, cfg: &str, workers: usize, tlc: bool) -> Value {
    run_with(None, text, cfg, workers, tlc)
}

/// [`run`] with the module `Lib` beside `M`.
fn run_with(lib: Option<&str>, text: &str, cfg: &str, workers: usize, tlc: bool) -> Value {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "dive-effects-verdict-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("directory");
    std::fs::write(dir.join("M.tla"), text).expect("module");
    std::fs::write(dir.join("M.cfg"), cfg).expect("configuration");
    if let Some(lib) = lib {
        std::fs::write(dir.join("Lib.tla"), lib).expect("library");
    }
    let report = check_file(&CheckRequest {
        file: dir.join("M.tla"),
        compat_tlc: tlc,
        seed: Some(0),
        fp: Some(0),
        workers: Some(workers),
        ..Default::default()
    })
    .expect("check")
    .to_json_with_exit_convention(ExitConvention::Tlc);
    std::fs::remove_dir_all(dir).expect("cleanup");
    report
}

fn result(report: &Value) -> Value {
    json!({
        "verdict": report["verdict"],
        "property": report["property"],
        "exit": report["exit_code"],
        "statistics": report["statistics"],
        "states": report["counterexample"]["states"],
    })
}

fn confirmed(text: &str, report: &Value) -> Validation {
    let model =
        SpecModel::from_source("M.tla", text, CFG, &TraceOptions::default()).expect("model");
    let trace = TraceDoc::from_json(&report["counterexample"]["trace"]).expect("trace");
    model.validate(&trace).validation
}

const NONE: &str = "TRUE";
const ENDINGS: [((&str, &str, &str), &str); 4] = [
    (("x < 3", "TRUE", "TRUE"), "invariant-violation"),
    (("x # 0", "TRUE", "TRUE"), "invariant-violation"),
    (("TRUE", "x' # 3", "TRUE"), "action-property-violation"),
    (("TRUE", "TRUE", "x < 3"), "deadlock"),
];

#[test]
fn an_effect_leaves_a_violation_and_a_deadlock_as_they_are() {
    for (ending, verdict) in ENDINGS {
        let plain = Spec {
            init: NONE,
            next: NONE,
            guard: NONE,
            inv: NONE,
            ending,
        };
        let expected = result(&run(&plain.text(), CFG, 1, false));
        assert_eq!(expected["verdict"], verdict, "{expected}");
        for effect in ["PrintT(<<\"x\", 1>>)", "Print(1, TRUE)", "TLCSet(1, 5)"] {
            for spec in [
                Spec {
                    init: effect,
                    ..plain
                },
                Spec {
                    next: effect,
                    ..plain
                },
                Spec {
                    guard: effect,
                    ..plain
                },
                Spec {
                    inv: effect,
                    ..plain
                },
            ] {
                let text = spec.text();
                let mut lines = None;
                for tlc in [false, true] {
                    for workers in [1, 4] {
                        let at = format!("{text}\n{workers} {tlc}");
                        let report = run(&text, CFG, workers, tlc);
                        assert_eq!(result(&report), expected, "{at}{report:#}");
                        assert_eq!(confirmed(&text, &report), Validation::Valid, "{at}");
                        // In the order of one worker, at any number of them.
                        let lines = lines.get_or_insert_with(|| report["output"].clone());
                        assert_eq!(&report["output"], lines, "{at}");
                    }
                }
            }
        }
    }
}

#[test]
fn each_line_is_printed_once_as_the_search_evaluated_it() {
    let text = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
                Next == PrintT(<<\"from\", x>>) /\\ x' = x + 1\n\
                Inv == PrintT(<<\"at\", x>>) /\\ x < 2\nProp == [][TRUE]_x\n====\n";
    for tlc in [false, true] {
        for workers in [1, 4] {
            let report = run(text, CFG, workers, tlc);
            assert_eq!(report["verdict"], "invariant-violation", "{report:#}");
            // TLC prints the last three lines again for the trace.
            assert_eq!(
                report["output"],
                json!([
                    "<<\"at\", 0>>",
                    "<<\"from\", 0>>",
                    "<<\"at\", 1>>",
                    "<<\"from\", 1>>",
                    "<<\"at\", 2>>"
                ]),
                "{report:#}"
            );
        }
    }
}

#[test]
fn a_run_that_prints_and_warns_reports_both() {
    let text = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
                Next == PrintT(x) /\\ x' = 1 - x /\\ UNCHANGED x /\\ y' = 1\n====\n";
    // Of the same width, since the warning gives the column.
    let plain = text.replace("PrintT(x)", "TRUE     ");
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for workers in [1, 4] {
        let expected = run(&plain, cfg, workers, false);
        let report = run(text, cfg, workers, false);
        assert_eq!(report["verdict"], "success", "{report:#}");
        assert_eq!(result(&report), result(&expected), "{report:#}");
        let mut output = vec![json!("0")];
        output.extend(expected["output"].as_array().expect("output").clone());
        assert!(output.len() > 1, "{expected:#}");
        assert_eq!(report["output"], json!(output), "{report:#}");
    }
}

/// A string is not a register: `TLCSet` of one acts on the run, or is read
/// by name. Each keeps its refusal, or TLC's error for a name TLC does not
/// know.
#[test]
fn a_string_key_is_never_taken_for_a_register() {
    for (key, value, named) in [
        ("exit", "TRUE", "TLCSet(\"exit\")"),
        ("exit", "FALSE", "TLCSet(\"exit\")"),
        ("pause", "TRUE", "TLCSet(\"pause\")"),
        ("pause", "FALSE", "TLCSet(\"pause\")"),
        ("-Dtlc2.x", "1", "TLCSet(\"-Dtlc2.x\")"),
        ("s:slot", "1", "TLCSet or TLCGet in a run"),
        ("level", "1", ""),
        ("config", "1", ""),
        ("all", "1", ""),
    ] {
        let text = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
             Next == TLCSet(\"{key}\", {value}) /\\ x' = x + 1\nInv == x < 2\n\
             Prop == [][TRUE]_x\n====\n"
        );
        for tlc in [false, true] {
            let report = run(&text, CFG, 1, tlc);
            assert!(
                ["unsupported", "evaluation-error"]
                    .contains(&report["verdict"].as_str().unwrap_or("")),
                "{key} {tlc}: {report:#}"
            );
            assert!(report["counterexample"]["trace"].is_null(), "{report:#}");
            assert!(
                report["message"]
                    .as_str()
                    .is_some_and(|m| m.contains(named)),
                "{key} {tlc}: {report:#}"
            );
        }
    }
}

/// The usual way to start a register, an `ASSUME`, with several initial
/// states. Pinned TLC ends each with exit 12, 13 or 11.
#[test]
fn a_register_that_an_assume_starts_leaves_the_verdict_as_it_is() {
    let cfg = "CONSTANTS P = {p1, p2} N = 1\nINIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n";
    for (ending, verdict) in ENDINGS {
        let (inv, step, bound) = ending;
        let text = |assume: &str, start: &str, effect: &str| {
            format!(
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nCONSTANTS P, N\nVARIABLES x, p\n{assume}\n\
                 Read == TLCGet(1)\nSym == Permutations(P)\n\
                 Init == x \\in 0..N /\\ p \\in P /\\ {start}\n\
                 Next == {bound} /\\ {effect:12} /\\ x' = x + 1 /\\ p' = p\n\
                 Inv == {inv}\nProp == [][{step}]_<<x, p>>\n====\n"
            )
        };
        for symmetry in ["", "SYMMETRY Sym\n"] {
            let cfg = format!("{cfg}{symmetry}");
            for tlc in [false, true] {
                // `TLCSet` keeps the default profile from the reduction (D-016).
                let seen = |report: &Value| {
                    let mut seen = result(report);
                    if !symmetry.is_empty() && !tlc {
                        seen["statistics"] = Value::Null;
                        seen["states"] = Value::Null;
                    }
                    seen
                };
                let plain = seen(&run(&text("", NONE, NONE), &cfg, 1, tlc));
                assert_eq!(plain["verdict"], verdict, "{plain}");
                for assume in ["ASSUME TLCSet(1, 0)", "ASSUME PrintT(0)"] {
                    for effect in ["PrintT(x)", "TLCSet(1, x)"] {
                        for start in [NONE, effect] {
                            let text = text(assume, start, effect);
                            for workers in [1, 4] {
                                let at = format!("{text}{cfg}{workers} {tlc}");
                                let report = run(&text, &cfg, workers, tlc);
                                assert_eq!(seen(&report), plain, "{at}{report:#}");
                                let confirmed = &report["counterexample"]["validation"];
                                assert_eq!(confirmed, "valid", "{at}");
                            }
                        }
                    }
                }
            }
        }
    }
}

/// A run that reads a register it can have written keeps its refusal, also
/// where the index is not a constant.
#[test]
fn a_register_read_after_start_up_keeps_the_refusal() {
    for (init, next, inv) in [
        (NONE, "TLCSet(1, x) /\\ TLCGet(1) = x", NONE),
        (NONE, "TLCSet(1, x)", "TLCGet(1) \\in Nat"),
        (NONE, "TLCSet(1, x) /\\ TLCGet(x + 1) \\in Nat", NONE),
        (
            NONE,
            "TLCSet(1, x) /\\ TLCGet(\"all\") = TLCGet(\"all\")",
            NONE,
        ),
        ("TLCGet(1) = 0", "TLCSet(1, 1)", NONE),
    ] {
        let text = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, 0)\n\
             Init == {init} /\\ x = 0\nNext == {next} /\\ x' = x + 1\n\
             Inv == {inv} /\\ x < 2\nProp == [][TRUE]_x\n====\n"
        );
        for tlc in [false, true] {
            let report = run(&text, CFG, 1, tlc);
            assert_eq!(report["verdict"], "unsupported", "{text}{report:#}");
            assert_eq!(report["exit_code"], 3, "{report:#}");
            assert!(report["counterexample"].is_null(), "{report:#}");
        }
    }
}

/// The register that `Init` sets from `x` holds the value of the initial
/// state generated last. A violation of a run that reads it is refused.
/// Pinned TLC ends each model with exit 12.
#[test]
fn a_read_of_a_register_that_several_initial_states_set_keeps_the_refusal() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\n";
    for init in [
        "x \\in {0, 1} /\\ TLCSet(1, x)",
        "x = 0 \\/ (x = 1 /\\ TLCSet(1, 99))",
        "\\E y \\in {0, 1} : x = y /\\ TLCSet(1, y)",
    ] {
        for (read, next, inv, con) in [
            (NONE, "TLCGet(1) \\in Nat", NONE, NONE),
            (NONE, "(TLCGet(1) # 1 \\/ x < 9)", NONE, NONE),
            (NONE, "ENABLED (TLCGet(1) \\in Nat /\\ x' = 7)", NONE, NONE),
            (NONE, NONE, "TLCGet(1) \\in Nat", NONE),
            (NONE, NONE, NONE, "TLCGet(1) \\in Nat"),
            ("TLCGet(1) \\in Nat", NONE, NONE, NONE),
        ] {
            let text = format!(
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, 42)\n\
                 Init == ({init}) /\\ {read}\nNext == {next} /\\ x' = x + 1\n\
                 Inv == {inv} /\\ x < 3\nCon == {con} /\\ x < 9\n====\n"
            );
            for tlc in [false, true] {
                for workers in [1, 4] {
                    let report = run(&text, cfg, workers, tlc);
                    let at = format!("{text}{workers} {tlc}{report:#}");
                    assert_eq!(report["verdict"], "unsupported", "{at}");
                    assert!(report["counterexample"].is_null(), "{at}");
                }
            }
        }
    }
}

/// The checks of an error model, each with an effect and an error that `x`
/// decides.
const ERROR_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n\
    CONSTRAINT Con\nACTION_CONSTRAINT Act\n";

/// The model in which `effect` stands in every formula, and the formula
/// `failing` does not evaluate once `x` is 2 (0 in `Init`).
fn failing(effect: &str, failing: &str) -> String {
    let at = |name: &str, x: &str| {
        let divisor = if name == failing { x } else { "1" };
        format!("{effect} /\\ 1 \\div ({divisor}) # 5")
    };
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\n\
         Init == x = 0 /\\ {}\n\
         Next == {} /\\ x' \\in {{x + 1, x + 2}} /\\ x < 9\n\
         Inv == {}\nCon == {}\nAct == {}\nProp == [][{}]_x\n====\n",
        at("Init", "x"),
        at("Next", "x - 2"),
        at("Inv", "x - 2"),
        at("Con", "x - 2"),
        at("Act", "x' - 2"),
        at("Prop", "x' - 2"),
    )
}

#[test]
fn an_effect_leaves_an_evaluation_error_as_it_is() {
    for place in ["Init", "Next", "Inv", "Con", "Act", "Prop"] {
        // As wide as the effects, so that every position is the same.
        let plain = result(&run(&failing("( 1 + 1 = 2 )", place), ERROR_CFG, 1, false));
        assert_eq!(plain["verdict"], "evaluation-error", "{place}: {plain}");
        for effect in ["PrintT(<<x>>)", "Print(x,TRUE)", "TLCSet(1,  x)"] {
            let text = failing(effect, place);
            let mut lines = None;
            for tlc in [false, true] {
                let plain = result(&run(&failing("( 1 + 1 = 2 )", place), ERROR_CFG, 1, tlc));
                for workers in [1, 4] {
                    let at = format!("{text}\n{workers} {tlc}");
                    let report = run(&text, ERROR_CFG, workers, tlc);
                    assert_eq!(result(&report), plain, "{at}{report:#}");
                    if place != "Init" {
                        assert_eq!(report["counterexample"]["validation"], "valid", "{at}");
                    }
                    let lines = lines.get_or_insert_with(|| report["output"].clone());
                    assert_eq!(&report["output"], lines, "{at}");
                }
            }
        }
    }
}

#[test]
fn an_error_in_the_argument_of_an_effect_is_found() {
    for effect in ["PrintT(@)", "Print(@, TRUE)", "TLCSet(1, @)"] {
        for (place, divisor) in [
            ("init", "x"),
            ("next", "x - 2"),
            ("guard", "x - 2"),
            ("inv", "x - 2"),
        ] {
            let effect = effect.replace('@', &format!("1 \\div ({divisor})"));
            let mut spec = Spec {
                init: NONE,
                next: NONE,
                guard: NONE,
                inv: NONE,
                ending: ("TRUE", "TRUE", "x < 9"),
            };
            let init = format!("x = 0 /\\ {effect}");
            match place {
                "init" => spec.init = &init,
                "next" => spec.next = &effect,
                "guard" => spec.guard = &effect,
                _ => spec.inv = &effect,
            }
            let text = spec.text();
            for tlc in [false, true] {
                for workers in [1, 4] {
                    let report = run(&text, CFG, workers, tlc);
                    let at = format!("{text}\n{workers} {tlc}{report:#}");
                    assert_eq!(report["verdict"], "evaluation-error", "{at}");
                    if place != "init" {
                        assert_eq!(report["counterexample"]["validation"], "valid", "{at}");
                    }
                }
            }
        }
    }
}

/// Core evaluates the failing state's step again to find the error TLC ends
/// with, and the evaluator evaluates the error itself again. Neither prints.
#[test]
fn the_lines_before_an_error_are_printed_once() {
    let text = "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\n\
                Next == PrintT(<<\"from\", x>>) /\\ x' \\in {x + 1, x + 2}\n\
                Inv == PrintT(<<\"at\", x>>) /\\ 1 \\div (x - 1) # 5\n====\n";
    for tlc in [false, true] {
        for workers in [1, 4] {
            let report = run(text, "INIT Init\nNEXT Next\nINVARIANT Inv\n", workers, tlc);
            assert_eq!(report["verdict"], "evaluation-error", "{report:#}");
            let lines = [r#"<<"at", 0>>"#, r#"<<"from", 0>>"#, r#"<<"at", 1>>"#];
            assert_eq!(report["output"], json!(lines), "{report:#}");
        }
    }
}

/// A named effect that is used twice is still refused, also when a use is a
/// whole conjunct: pinned TLC evaluates it at each use, and the default
/// profile gives a name one value (D-050).
#[test]
fn an_effect_in_a_let_used_twice_is_refused() {
    let (print, draw) = ("PrintT(x)", "RandomElement({TRUE, FALSE})");
    for next in [
        "LET p == @ IN p /\\ x < 2 /\\ p /\\ x' = x + 1",
        "LET p == @ IN p /\\ x < 2 /\\ ~p /\\ x' = x + 1",
        "LET p == @ IN ~p /\\ x < 2 /\\ p /\\ x' = x + 1",
        "LET p == @ IN x' = x + 1 /\\ p /\\ p",
        "LET p == @ IN (p \\/ ~p) /\\ x < 2 /\\ x' = x + 1",
        "LET p == @ IN (~p \\/ p) /\\ x < 2 /\\ x' = x + 1",
        "LET p == @ IN (p /\\ x < 2 /\\ x' = x + 1) \\/ (~p /\\ x < 2 /\\ x' = x + 2)",
        "\\E k \\in {1, 2} : LET p == @ IN p /\\ x < 2 /\\ ~p /\\ x' = x + k",
        "\\E k \\in {1, 2} : LET p == @ IN (p /\\ x < 3 /\\ x' = x + 1) \\/ (p /\\ x < 3 /\\ x' = x + 2)",
        "\\E k \\in {1}, j \\in {1} : LET p == @ IN (p /\\ x < 3 /\\ x' = x + k) \\/ (p /\\ x < 3 /\\ x' = x + j)",
        "Twice(@) /\\ x' = x + 1",
        "LET p == @ IN (IF p THEN p ELSE TRUE) /\\ x < 2 /\\ x' = x + 1",
        "LET p == @ IN (IF x < 1 THEN p ELSE TRUE) /\\ x < 2 /\\ p /\\ x' = x + 1",
        "LET p == @ IN (CASE p -> p [] OTHER -> TRUE) /\\ x < 2 /\\ x' = x + 1",
    ] {
        for effect in [print, draw] {
            refused("x = 0", &next.replace('@', effect));
        }
    }
    refused(
        "x = 0",
        "LET p == PrintT(x) IN LET q == p IN q /\\ x < 2 /\\ ~p /\\ x' = x + 1",
    );
    // A value that reads the state `Init` builds is evaluated at each use.
    for init in [
        "x = 0 /\\ (LET p == @ IN IF p THEN p ELSE TRUE)",
        "x = 0 /\\ (LET p == @ IN (p = TRUE) = (p = TRUE))",
    ] {
        let next = "x < 2 /\\ x' = x + 1";
        refused(&init.replace('@', "(RandomElement({x, 1}) = 0)"), next);
    }
    // Without a draw TLC evaluates it at each use too, as long as a variable
    // has no value yet.
    let text = "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n\
        Init == x = 0 /\\ (LET p == PrintT(x) IN IF p THEN p ELSE TRUE) /\\ y = 0\n\
        Next == x < 2 /\\ x' = x + 1 /\\ y' = y\nInv == x < 9\n====\n";
    for tlc in [false, true] {
        let report = run(text, SAFETY, 1, tlc);
        assert_eq!(report["verdict"], "success", "{report:#}");
        let printed = report["output"].as_array().map_or(0, Vec::len);
        assert_eq!(printed, 2, "{report:#}");
    }
    // Each action split from the `LET` binds the name again.
    refused(
        "x = 0",
        "LET p == RandomElement({TRUE, FALSE}) IN (p /\\ x' = 1) \\/ (\\E k \\in {2, 3} : ~p /\\ x' = k)",
    );
}

/// Two readings of a name that draws are refused unless they read one kept
/// value in one expression: also where one stands in the value of another
/// name, in `ENABLED`, in an argument or in a recursive operator (#3085).
#[test]
fn a_draw_read_through_another_name_is_refused() {
    let draw = "LET s == RandomElement({TRUE, FALSE}) IN";
    for read in [
        "LET w == (s => ENABLED (s /\\ x' = 1)) IN w",
        "LET w == (ENABLED (s /\\ x' = 1)) = s IN w",
        "LET w == (ENABLED (s /\\ x' = 1)) = s IN w = TRUE",
        "LET w == (s => ENABLED (LET z == s IN z /\\ x' = 1)) IN w",
        "LET w == s IN w => ENABLED (s /\\ x' = 1)",
        "LET w == s IN w /\\ ~s",
        "Id(s => ENABLED (s /\\ x' = 1))",
        "Id(s = ENABLED (LET z == s IN z /\\ x' = 1))",
        "LET w == s IN IF x = 0 THEN w ELSE (w => ENABLED (s /\\ x' = 1))",
        "LET RECURSIVE F(_) F(n) == IF n = 0 THEN s /\\ x' = x ELSE F(n - 1) IN ~s \\/ F(1)",
    ] {
        refused("x = 0", &format!("({draw} {read}) /\\ x' = (x + 1) % 3"));
        refused("x = 0", &format!("{draw} ({read}) /\\ x' = (x + 1) % 3"));
    }
}

/// A declaration that an `INSTANCE` substitutes is a name too. One that draws
/// has one value, or is refused (#3085).
#[test]
fn a_substituted_draw_has_one_value_or_is_refused() {
    for (kind, draw) in [
        ("CONSTANT", "RandomElement({TRUE, FALSE})"),
        ("VARIABLE", "RandomElement({TRUE, FALSE})"),
        ("VARIABLE", "RandomElement({x = 0, x # 0})"),
    ] {
        for (body, runs) in [
            ("(s => s)", false),
            ("(~s \\/ s)", false),
            ("s /\\ ~s", false),
            ("((s = TRUE) => s)", false),
            ("IF ~s THEN TRUE ELSE s", false),
            ("(CASE ~s -> TRUE [] OTHER -> s)", false),
            ("(s => (TRUE /\\ s))", false),
            ("(s => ENABLED (s /\\ x' = 1))", false),
            ("UNCHANGED s", draw == "RandomElement({TRUE, FALSE})"),
            ("s = s'", draw == "RandomElement({TRUE, FALSE})"),
            ("s' = s'", draw == "RandomElement({TRUE, FALSE})"),
            ("s = s", true),
            ("(s \\/ TRUE)", true),
            ("(LET w == s IN w = w)", true),
            ("s \\in BOOLEAN", true),
        ] {
            for (call, top) in [
                ("LET I == INSTANCE Lib WITH s <- @ IN I!B", ""),
                ("J!B", "J == INSTANCE Lib WITH s <- @"),
                ("J(@)!B", "J(s) == INSTANCE Lib"),
            ] {
                let lib = format!(
                    "---- MODULE Lib ----\nEXTENDS Integers\nVARIABLE x\n{kind} s\nB == ({body}) /\\ x' = (x + 1) % 3\n====\n"
                );
                let next = call.replace('@', draw);
                let text = module("x = 0", &next).replace(
                    "Id(p) == p",
                    &format!("Id(p) == p\n{}", top.replace('@', draw)),
                );
                // The other forms can have a start-up value, or none under a
                // prime.
                let exact = top.is_empty();
                for workers in [1, 4] {
                    let report = run_with(Some(&lib), &text, SAFETY, workers, false);
                    let ran = report["verdict"] == "success";
                    assert!(
                        ran || report["verdict"] == "unsupported",
                        "{lib}{text}{report:#}"
                    );
                    if exact {
                        assert_eq!(ran, runs, "{lib}{text}{report:#}");
                    }
                    if ran && body != "s /\\ ~s" {
                        assert_eq!(report["statistics"]["distinct"], 3, "{lib}{text}");
                    }
                }
            }
        }
    }
}

/// A selection from a name that draws, and `UNCHANGED` of one, read the value
/// that the name keeps.
#[test]
fn a_part_of_a_name_that_draws_is_not_drawn_again() {
    let draw = "RandomElement({TRUE, FALSE})";
    for next in [
        "LET s == <<@, 1>> IN (s[1] => s[1]) /\\ x' = (x + 1) % 3",
        "LET s == [a |-> @] IN (~s.a \\/ s.a) /\\ x' = (x + 1) % 3",
        "LET s == @ IN UNCHANGED s /\\ x' = (x + 1) % 3",
    ] {
        refused("x = 0", &next.replace('@', draw));
    }
}

/// An action that a `LET` names and that draws is one action in the default
/// profile (D-050), so it is refused where it could draw twice. One use runs,
/// as does any number of uses without a draw.
#[test]
fn an_action_name_that_draws_is_used_once() {
    for next in [
        "LET A == x' = RandomElement(1..3) IN A /\\ A",
        "LET A == x' = RandomElement(1..3) IN A /\\ x < 9 /\\ A",
        "LET A == x' = RandomElement(1..3) IN A \\/ A",
        "LET A == x' = RandomElement(1..3) IN (x < 2 /\\ A) \\/ (x > 1 /\\ A)",
        "LET A == x' = RandomElement(1..3) IN ENABLED A /\\ A",
        "LET A == x' = RandomElement(1..3) IN \\E k \\in {1, 2} : k > x /\\ A",
        "LET A == x' = RandomElement(1..3) B == A IN B /\\ A",
        "LET A == x' = RandomElement(1..3) IN \\E k \\in {1, 2} : A",
        "LET A == x' = RandomElement(1..3) B(k) == A IN B(1) \\/ B(2)",
        "LET A == x' = RandomElement({1, 2}) IN A \\/ (x' = 2 /\\ ~A)",
        "LET A == x' = RandomElement({1, 2}) IN (x' = 2 /\\ ~A) \\/ A",
        "LET A == x' = RandomElement({1, 2}) IN A \\/ (x' = 2 /\\ ~Id(A))",
        "LET A == x' = RandomElement({1, 2}) B == A IN A \\/ (x' = 2 /\\ ~B)",
        "LET A == x' = RandomElement({1, 2}) B == ~A IN A \\/ (x' = 2 /\\ B)",
        "LET A == x' = RandomElement({1, 2}) B(k) == A IN B(1) \\/ (x' = 2 /\\ ~B(1))",
        "LET A == x' = RandomElement({1, 2}) IN A \\/ (\\E k \\in {2} : x' = k /\\ ~A)",
        "LET A == x' = RandomElement({1, 2}) IN A \\/ (IF x = 0 THEN x' = 2 /\\ ~A ELSE FALSE)",
    ] {
        refused("x = 0", next);
    }
    for next in [
        "LET A == x' = RandomElement(1..3) IN A",
        "LET A == x' = RandomElement(1..3) IN x < 2 /\\ A",
        "LET A == x' = RandomElement(1..3) IN IF x < 2 THEN A ELSE A",
        "LET A == x' = RandomElement(1..3) IN ENABLED A /\\ x' = 1",
        "LET A == x < 3 /\\ x' = x + 1 IN A /\\ A",
        "LET A == x < 3 /\\ x' = x + 1 IN A \\/ A",
        "LET A == (LET p == PrintT(x) IN p) /\\ x' = 1 IN A /\\ A",
        "\\E k \\in {1, 2} : LET A == x' = RandomElement(1..k) IN A",
        "Draw(1) \\/ Draw(2)",
    ] {
        let text = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\n\
             Draw(k) == LET A == x' = RandomElement(1..k) IN A\n\
             Next == {next}\nInv == x < 9\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        for workers in [1, 4] {
            let report = run(&text, cfg, workers, false);
            assert_eq!(report["verdict"], "success", "{next}: {report:#}");
        }
    }
}

const SAFETY: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn module(init: &str, next: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nId(p) == p\n\
         Twice(p) == p /\\ x < 2 /\\ ~p\nInit == {init}\nNext == {next}\nInv == x < 9\n====\n"
    )
}

/// Checks that the default profile refuses the shared effect in `init` or the
/// step `next`.
fn refused(init: &str, next: &str) {
    let text = module(init, next);
    for workers in [1, 4] {
        let report = run(&text, SAFETY, workers, false);
        assert_eq!(
            report["verdict"], "unsupported",
            "{init} {next}: {report:#}"
        );
        let why = report.to_string();
        assert!(
            why.contains("used in more than one conjunct"),
            "{text}{why}"
        );
    }
}

/// Pinned TLC's generated states, distinct states and printed lines, for an
/// effect that a `LET` names and one conjunct uses (#2987).
#[test]
fn an_effect_in_a_let_happens_where_it_is_used() {
    for (next, generated, distinct, lines) in [
        ("LET p == @ IN p /\\ x < 2 /\\ x' = x + 1", 3, 3, 3),
        ("LET p == @ IN (p /\\ x < 2) /\\ x' = x + 1", 3, 3, 3),
        ("LET p == @ IN x < 2 /\\ x' = x + 1 /\\ p", 3, 3, 2),
        (
            "LET p == @ IN p /\\ ENABLED (x' = x + 1) /\\ x < 2 /\\ x' = x + 1",
            3,
            3,
            3,
        ),
        (
            "\\E k \\in {1, 2} : LET p == @ IN p /\\ x < 2 /\\ x' = x + k",
            5,
            4,
            8,
        ),
        (
            "x < 2 /\\ (LET p == @ IN p /\\ TRUE) /\\ (LET q == @ IN q /\\ x' = x + 1)",
            3,
            3,
            4,
        ),
        // Each value of `k` evaluates the `LET`, whether or not it reads `k`
        // and whether or not another name has an equal value.
        (
            "\\E k \\in {1, 2} : LET p == @ IN p /\\ x < 3 /\\ x' = x + 1",
            7,
            4,
            8,
        ),
        (
            "\\E k \\in {1, 2} : \\E j \\in {k} : LET p == @ IN p /\\ x < 3 /\\ x' = x + j",
            7,
            5,
            10,
        ),
        (
            "(\\E k \\in {1, 2} : LET p == @ IN p /\\ x < 3 /\\ x' = x + k) \\/ (\\E j \\in {1, 2} : LET p == @ IN p /\\ x < 3 /\\ x' = x + j)",
            13,
            5,
            20,
        ),
        // One arm of a conditional runs.
        (
            "LET p == @ IN (IF x < 1 THEN p ELSE p) /\\ x < 2 /\\ x' = x + 1",
            3,
            3,
            3,
        ),
        (
            "LET p == @ IN IF x < 1 THEN p /\\ x' = x + 1 ELSE p /\\ x < 2 /\\ x' = x + 1",
            3,
            3,
            3,
        ),
        (
            "LET p == @ IN (CASE x < 1 -> p [] x < 2 -> p [] OTHER -> p) /\\ x < 2 /\\ x' = x + 1",
            3,
            3,
            3,
        ),
    ] {
        for (effect, lines) in [("PrintT(x)", lines), ("TLCSet(1, x)", 0)] {
            let text = format!(
                "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\n\
                 Next == {}\nInv == x < 9\n====\n",
                next.replace('@', effect)
            );
            let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
            for tlc in [false, true] {
                for workers in [1, 4] {
                    let report = run(&text, cfg, workers, tlc);
                    let at = format!("{text}{workers} {tlc}{report:#}");
                    assert_eq!(report["verdict"], "success", "{at}");
                    assert_eq!(report["statistics"]["generated"], generated, "{at}");
                    assert_eq!(report["statistics"]["distinct"], distinct, "{at}");
                    let printed = report["output"].as_array().map_or(0, Vec::len);
                    assert_eq!(printed, lines, "{at}");
                }
            }
        }
    }
}
