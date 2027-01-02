//! TLC normalizes the temporal properties before it evaluates an `ASSUME` or
//! an initial state, so a tautology (2253, exit 77) is reported before either
//! fails. In the TLC profile, so is a formula TLC cannot handle (D-048). It
//! evaluates the state predicates of the properties on the initial states
//! before it reports anything but the violation of an earlier initial state.
//! The exit codes are the pinned TLC's.

#![allow(clippy::unwrap_used, reason = "test setup and assertions")]

use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use dive_api::ExitConvention::{Native, Tlc};
use dive_api::symbolic::{self, CheckRequest, ExitStatus, Outcome, PathReceipt, Strategy};

const TAUTOLOGY: &str = "([]<>Bad) => TRUE";
const HOLDS: &str = "<>(x = 1)";

struct Ended {
    tlc: u8,
    native: u8,
    row: serde_json::Value,
}

/// Checks `property` over `x' = 1 - x` from `x = 0`, beside `premise`.
fn check(property: &str, premise: &str, invariant: &str, compat_tlc: bool) -> Ended {
    check_text(
        &format!(
            "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n{premise}\n\
             Init == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
             Bad == IF x = 0 THEN 1 \\div 0 = 0 ELSE TRUE\nInv == {invariant}\n\
             P == {property}\n====\n"
        ),
        compat_tlc,
    )
}

/// Checks `property` from the initial states 0, 1 and 2 in that order, each
/// of which only `next` leaves. `B(n)` is undefined in the state `n`.
fn check_initial(property: &str, next: &str, invariant: &str, compat_tlc: bool) -> Ended {
    check_text(
        &format!(
            "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n\
             Init == x \\in {{0, 1, 2}}\nNext == {next}\nSpec == Init /\\ [][Next]_x\n\
             B(n) == x = n => 1 \\div (x - n) = 0\nInv == {invariant}\n\
             P == {property}\n====\n"
        ),
        compat_tlc,
    )
}

fn check_text(text: &str, compat_tlc: bool) -> Ended {
    check_model(
        text,
        "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY P\n",
        compat_tlc,
    )
}

fn check_model(text: &str, configuration: &str, compat_tlc: bool) -> Ended {
    with_files(text, configuration, |module, config| {
        check_files(module, config, compat_tlc)
    })
}

/// What `check` says of the module `text`.
fn with_files(text: &str, configuration: &str, check: impl Fn(&Path, &Path) -> Ended) -> Ended {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let folder = std::env::temp_dir().join(format!(
        "dive-symbolic-startup-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&folder).unwrap();
    let module = folder.join("Startup.tla");
    let config = folder.join("Startup.cfg");
    std::fs::write(&module, text).unwrap();
    std::fs::write(&config, configuration).unwrap();
    let ended = check(&module, &config);
    std::fs::remove_dir_all(&folder).unwrap();
    ended
}

/// The answer of `symbolic`. `compiled`, and `symbolic-path` with a bound that
/// covers every state of these models, must end the same way, with the same
/// state beside an evaluation error.
fn check_files(module: &Path, config: &Path, compat_tlc: bool) -> Ended {
    let request = |strategy| {
        let mut request = CheckRequest::new(module.into(), config.into(), strategy);
        request.compat_tlc = compat_tlc;
        request
    };
    let ended = check_request(&request(Strategy::Symbolic));
    let path = Strategy::symbolic_path(vec![16], None, PathReceipt::default());
    for strategy in [path, Strategy::compiled(1)] {
        let other = check_request(&request(strategy));
        assert_eq!(
            (other.tlc, other.native),
            (ended.tlc, ended.native),
            "{} {}",
            other.row,
            ended.row
        );
        if ended.row["verdict"] == "evaluation-error" {
            assert_eq!(other.row["trace"], ended.row["trace"], "{}", other.row);
        }
    }
    ended
}

fn check_request(request: &CheckRequest) -> Ended {
    let mut exit = ExitStatus::default();
    let mut rows = Vec::new();
    let outcome = symbolic::check(request, &mut |row| {
        exit.observe(row);
        rows.push(serde_json::from_str(&row.dumps().unwrap()).unwrap());
    })
    .unwrap();
    let Outcome::Done(status) = outcome else {
        unreachable!("{outcome:?}")
    };
    Ended {
        tlc: exit.code(status, Tlc),
        native: exit.code(status, Native),
        row: rows.pop().unwrap(),
    }
}

#[test]
fn a_tautology_comes_before_an_assumption_and_an_initial_state() {
    for (property, premise, invariant) in [
        (TAUTOLOGY, "", "TRUE"),
        (TAUTOLOGY, "ASSUME FALSE", "TRUE"),
        (TAUTOLOGY, "ASSUME 1 \\div 0 = 0", "TRUE"),
        (TAUTOLOGY, "", "x = 1"),
        (TAUTOLOGY, "ASSUME FALSE", "x = 1"),
        ("\\A i \\in {} : <>(x = i)", "ASSUME FALSE", "TRUE"),
    ] {
        for compat in [false, true] {
            let ended = check(property, premise, invariant, compat);
            let at = format!("{property} {premise} {invariant} {compat}: {}", ended.row);
            assert_eq!((ended.tlc, ended.native), (77, 13), "{at}");
            assert_eq!(ended.row["verdict"], "evaluation-error", "{at}");
            assert_eq!(ended.row["tlc_code"], 2253, "{at}");
            assert_eq!(
                ended.row["error_class"], "TLC_LIVE_FORMULA_TAUTOLOGY",
                "{at}"
            );
        }
    }
}

#[test]
fn a_formula_tlc_cannot_handle_ends_only_the_tlc_profile() {
    for (property, code) in [
        ("[]<>(x = 0) <=> []<>(x = 1)", 2213),
        ("<><<Next>>_x", 2214),
    ] {
        let ended = check(property, "ASSUME FALSE", "TRUE", true);
        assert_eq!((ended.tlc, ended.native), (255, 1), "{}", ended.row);
        assert_eq!(ended.row["verdict"], "model-error", "{}", ended.row);
        assert_eq!(ended.row["tlc_code"], code, "{}", ended.row);
        let ended = check(property, "", "TRUE", false);
        assert!([0, 3].contains(&ended.tlc), "{}", ended.row);
    }
}

#[test]
fn other_properties_leave_the_order_as_it_was() {
    for compat in [false, true] {
        for (property, premise, invariant, exit) in [
            (HOLDS, "ASSUME FALSE", "TRUE", 10),
            (HOLDS, "ASSUME FALSE", "x = 1", 10),
            (HOLDS, "", "x = 1", 12),
            (HOLDS, "", "TRUE", 0),
            ("<>(x = 2)", "", "TRUE", 13),
        ] {
            let ended = check(property, premise, invariant, compat);
            assert_eq!(
                ended.tlc, exit,
                "{property} {premise} {invariant} {compat}: {}",
                ended.row
            );
        }
    }
}

/// The models of the corpus where a temporal property fails to evaluate on an
/// initial state, beside a violation of another kind.
#[test]
fn an_undefined_property_on_an_initial_state_ends_the_check_as_in_tlc() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    for model in [
        "ConsDead",
        "ConsInv",
        "ConsOnly",
        "DeadOther",
        "Inst",
        "InvLater",
        "InvOther",
        "InvSame",
        "LeadsTo",
        "LiveViol",
        "OpArgs",
        "FcnDomain",
        "FcnInv",
        "HeadEmpty",
        "HeadInv",
        "RecField",
        "WfImplies",
    ] {
        let golden = std::fs::read(root.join(format!(
            "golden/tlc-2026.10.06.014338/temporal-init-error-order/specifications/{model}/{model}.cfg.json"
        )))
        .unwrap();
        let golden = &serde_json::from_slice::<serde_json::Value>(&golden).unwrap()["result"];
        let folder = root.join(format!(
            "corpus/temporal-init-error-order/specifications/{model}"
        ));
        for compat in [false, true] {
            let ended = check_files(
                &folder.join(format!("{model}.tla")),
                &folder.join(format!("{model}.cfg")),
                compat,
            );
            let at = format!("{model} {compat}: {}", ended.row);
            assert_eq!(
                Some(u64::from(ended.tlc)),
                golden["exit_code"].as_u64(),
                "{at}"
            );
            if ended.tlc == 255 {
                assert_eq!(ended.native, 13, "{at}");
                assert_eq!(ended.row["verdict"], "evaluation-error", "{at}");
                assert_eq!(ended.row["error_class"], golden["error_class"], "{at}");
                let counts = &golden["counts"];
                assert_eq!(ended.row["distinct"], counts["distinct_states"], "{at}");
                assert_eq!(ended.row["generated"], counts["states_generated"], "{at}");
                assert_eq!(printed(&ended.row), golden_state(golden), "{at}");
            }
        }
    }
}

/// The state and the first broken predicate that the pinned TLC prints with
/// the error, where an initial state breaks one.
#[test]
fn an_error_carries_the_initial_state_that_breaks_a_predicate() {
    let sum = |a, b| format!("<>(x = {a} => 1 \\div (x - {b}) = 0)");
    for (property, configuration, exit, broken) in [
        (sum(0, 0), "INVARIANT Inv", 255, Some(("invariant", "Inv"))),
        (sum(1, 1), "INVARIANT Inv", 255, Some(("invariant", "Inv"))),
        (
            sum(0, 0),
            "INVARIANT Low Inv",
            255,
            Some(("invariant", "Low")),
        ),
        (
            sum(0, 0),
            "INVARIANT Inv Low",
            255,
            Some(("invariant", "Inv")),
        ),
        // `Q` is a state predicate, which only the initial states must satisfy.
        (sum(0, 0) + " /\\ Q", "", 255, Some(("property", "Q"))),
        (sum(1, 1) + " /\\ Q", "", 255, Some(("property", "Q"))),
        // The constraint excludes the state, and TLC still checks it.
        (
            sum(0, 0),
            "CONSTRAINT Inv\nINVARIANT Inv",
            255,
            Some(("invariant", "Inv")),
        ),
        // The evaluator's own error, with the violating state.
        (
            "<>(x = 0 => [i \\in {1} |-> i][x] = 1)".to_owned(),
            "INVARIANT Inv",
            255,
            Some(("invariant", "Inv")),
        ),
        (sum(0, 0), "INVARIANT Any", 255, None),
        // Errors on two states, and a value that is not a Boolean.
        (
            "<>(x < 2 => 1 \\div (x - x) = 0)".to_owned(),
            "INVARIANT Inv",
            75,
            None,
        ),
        (
            "<>(IF x = 0 THEN x ELSE FALSE)".to_owned(),
            "INVARIANT Inv",
            255,
            Some(("invariant", "Inv")),
        ),
    ] {
        for compat in [false, true] {
            let ended = check_model(
                &format!(
                    "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n\
                     Init == x \\in {{0, 1, 2}}\nNext == x' = x\nSpec == Init /\\ [][Next]_x\n\
                     Inv == x # 1\nLow == x < 1\nQ == x # 1\nAny == x < 3\n\
                     P == {property}\n====\n"
                ),
                &format!("SPECIFICATION Spec\n{configuration}\nPROPERTY P\n"),
                compat,
            );
            let at = format!("{property} {configuration} {compat}: {}", ended.row);
            assert_eq!(ended.tlc, exit, "{at}");
            assert_eq!(ended.row["verdict"], "evaluation-error", "{at}");
            let ending = &ended.row["trace"]["ending"];
            assert_eq!(ending, &ended.row["ending"], "{at}");
            let found = ending["kind"].as_str().zip(ending["name"].as_str());
            assert_eq!(found, broken, "{at}");
            let state = broken.map(|_| "x = 1".to_owned());
            assert_eq!(printed(&ended.row), state, "{at}");
        }
    }
}

/// A compiled check stages the state for `--trace`, whether its search found
/// the violation or could not run. The exit and the state are the pinned
/// TLC's.
#[test]
fn a_compiled_check_writes_the_initial_state_with_the_error() {
    let folder = std::env::temp_dir().join(format!("dive-compiled-startup-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let module = folder.join("Startup.tla");
    let config = folder.join("Startup.cfg");
    let file = folder.join("trace.json");
    std::fs::write(&config, "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY P\n").unwrap();
    // The packed search does not read `ToString`.
    for (next, found) in [("x", true), ("x + 0 * Len(ToString(x))", false)] {
        std::fs::write(
            &module,
            format!(
                "---- MODULE Startup ----\nEXTENDS Naturals, Sequences, TLC\nVARIABLE x\n\
                 Init == x \\in {{0, 1}}\nNext == x' = {next}\nSpec == Init /\\ [][Next]_x\n\
                 Inv == x # 1\nP == <>(x = 0 => 1 \\div x = 0)\n====\n"
            ),
        )
        .unwrap();
        for compat in [false, true] {
            let mut request =
                CheckRequest::new(module.clone(), config.clone(), Strategy::compiled(1));
            request.compat_tlc = compat;
            let inline = check_request(&request);
            request.trace = Some(file.clone());
            let ended = check_request(&request);
            let at = format!("{next} {compat}: {}", ended.row);
            assert_eq!((ended.tlc, inline.tlc), (255, 255), "{at}");
            assert_eq!(ended.row["error_class"], "GENERAL", "{at}");
            assert_eq!(ended.row["witness_strategy"], "core", "{at}");
            assert_eq!(ended.row["trace_validated"], true, "{at}");
            assert_eq!(
                ended.row["trace_file"].as_str(),
                Some(&*file.to_string_lossy()),
                "{at}"
            );
            let bytes = std::fs::read(&file).unwrap();
            std::fs::remove_file(&file).unwrap();
            let trace: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(trace, inline.row["trace"], "{at}");
            assert_eq!(trace["ending"]["kind"], "invariant", "{at}");
            assert_eq!(trace["ending"]["name"], "Inv", "{at}");
            assert_eq!(trace["ending"], ended.row["ending"], "{at}");
            assert_eq!(printed(&inline.row).as_deref(), Some("x = 1"), "{at}");
            // Without the property, the search itself answers or refuses.
            std::fs::write(&config, "SPECIFICATION Spec\nINVARIANT Inv\n").unwrap();
            request.trace = None;
            let search = check_request(&request);
            assert_eq!(search.tlc, if found { 12 } else { 3 }, "{}", search.row);
            std::fs::write(&config, "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY P\n").unwrap();
        }
    }
    std::fs::remove_dir_all(&folder).unwrap();
}

/// The violating initial state in `row`, as TLC prints one variable.
fn printed(row: &serde_json::Value) -> Option<String> {
    let states = row["trace"]["states"].as_array()?;
    assert_eq!((states.len(), &row["trace_validated"]), (1, &true.into()));
    Some(format!("x = {}", states[0]["values"]["x"]))
}

fn golden_state(golden: &serde_json::Value) -> Option<String> {
    let steps = golden["trace"]["steps"].as_array()?;
    Some(steps[0]["state"].as_str()?.to_owned())
}

/// A predicate that TLC does not reach leaves the violation as it was.
#[test]
fn only_a_predicate_that_is_evaluated_comes_first() {
    const DEAD: &str = "FALSE /\\ x' = x";
    for (property, next, invariant, exit) in [
        // Every initial state is asked before the first one is expanded.
        ("<>B(2)", DEAD, "TRUE", 255),
        ("<>B(2)", "x' = x", "x # 0", 12),
        ("<>B(0)", "x' = x", "x # 1", 255),
        ("<>B(3)", DEAD, "TRUE", 11),
        // The violation needs both disjuncts false.
        ("<>(x = 1) \\/ <>B(1)", DEAD, "TRUE", 11),
        // B(1) is not reached, and B(2) is undefined only after the violation.
        ("<>(x = 1) \\/ <>(B(1) /\\ B(2))", "x' = x", "x # 1", 12),
        ("<>(x = 1) \\/ <>(B(1) /\\ B(2))", "x' = x", "x # 2", 255),
        ("(x = 1) ~> B(1)", DEAD, "TRUE", 255),
        ("(x = 1) ~> B(0)", DEAD, "TRUE", 11),
        // These are asked when a state is expanded, after its deadlock.
        ("[]<>B(1)", DEAD, "TRUE", 11),
        ("<>[]B(1)", DEAD, "TRUE", 11),
        ("[]<>B(0)", "x' = x", "x # 1", 12),
        // A predicate with a value that is not a Boolean.
        ("<>(IF x = 1 THEN x ELSE TRUE)", DEAD, "TRUE", 255),
        ("<>(x = 1 => x)", DEAD, "TRUE", 255),
        // A formula with ENABLED is evaluated as a whole.
        ("<>(ENABLED Next /\\ B(1))", DEAD, "TRUE", 11),
        ("<>(ENABLED Next /\\ B(1))", "x' = x", "x # 2", 255),
        (
            "<>(x = 1 => ENABLED (x' = 1 \\div (x - x)))",
            "x' = x",
            "x # 0",
            12,
        ),
        // Errors on two states that TLC queues.
        ("<>(1 \\div (x - x) = 0)", DEAD, "TRUE", 75),
        ("<>(1 \\div (x - x) = 0)", "x' = x", "x # 1", 75),
        ("<>(1 \\div (x - x) = 0)", "x' = x", "x # 0", 255),
        // TLC reads the left side of `~>` first, and a state predicate before `<>`.
        ("(1 \\div (x - x) = 0) ~> (x # 1)", DEAD, "TRUE", 75),
        ("(x # 1) ~> (1 \\div (x - x) = 0)", DEAD, "TRUE", 75),
        ("(x = 1) ~> (1 \\div (x - x) = 0)", DEAD, "TRUE", 255),
        ("<>(x # 1) \\/ 1 \\div (x - x) = 0", DEAD, "TRUE", 75),
        ("<>(x # 1) \\/ <>(1 \\div (x - x) = 0)", DEAD, "TRUE", 255),
    ] {
        for compat in [false, true] {
            let ended = check_initial(property, next, invariant, compat);
            assert_eq!(
                ended.tlc, exit,
                "{property} {next} {invariant} {compat}: {}",
                ended.row
            );
        }
    }
}

/// TLC evaluates a state formula as a whole, so a part that `ENABLED` guards
/// is not evaluated on its own. It ends with 0 where this is refused.
#[test]
fn a_part_that_an_enabled_value_guards_does_not_end_the_check() {
    let enabled = "(ENABLED (x < 1 /\\ x' = 1))";
    for (property, exit) in [
        (format!("<>({enabled} = FALSE /\\ 1 \\div x = 1)"), 3),
        (format!("<>({enabled} = TRUE /\\ 1 \\div x = 1)"), 255),
        (
            format!("<>(IF x = 9 THEN 1 \\div x = 1 ELSE {enabled} = FALSE)"),
            3,
        ),
        (
            format!("<>(IF x = 0 THEN 1 \\div x = 1 ELSE {enabled} = FALSE)"),
            255,
        ),
        (
            format!("<>({enabled} = FALSE) /\\ [](x = 1 => 1 \\div x = 1)"),
            0,
        ),
    ] {
        for compat in [false, true] {
            let ended = check(&property, "", "TRUE", compat);
            assert_eq!(ended.tlc, exit, "{property} {compat}: {}", ended.row);
        }
    }
}

/// Checks `property` from `x = 0`, a deadlock, where `U` is undefined.
fn check_undefined(property: &str, compat_tlc: bool) -> Ended {
    check_text(
        &format!(
            "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == FALSE /\\ x' = x\nSpec == Init /\\ [][Next]_x\n\
             U == 1 \\div x = 1\nNB == IF x = 0 THEN 3 ELSE TRUE\nInv == TRUE\n\
             P == {property}\n====\n"
        ),
        compat_tlc,
    )
}

/// The exits are the pinned TLC's.
#[test]
fn an_error_met_in_every_order_of_the_predicates_comes_first() {
    for (property, exit) in [
        ("<>U", 255),
        ("<><>U", 255),
        ("<>U => [](x = 0)", 255),
        ("[](x = 0) => U", 255),
        ("((x = 0) ~> U) \\/ <>(x = 5)", 255),
        // Another predicate of the node is false.
        ("<>U \\/ x = 0", 11),
        ("<>U => <>(x = 0)", 11),
        ("((x = 0) ~> U) \\/ <>(x = 0)", 11),
        (
            "\\E i \\in {0, 5} : <>(x = i) \\/ ((U ~> (x = 5)) \\/ ((x = 0) <=> NB))",
            11,
        ),
        ("\\E i \\in {0, 1} : <>(x = i => <>(x = 0 => U))", 11),
        // A property that is constantly false leaves TLC no formula to read.
        ("<>U /\\ ~(TRUE \\/ <>U)", 11),
        // Nested `[]` and `<>` are one and a constant is dropped, so `U` is
        // asked on cycles only.
        ("[]<>U", 11),
        ("[]<><>U", 11),
        ("[][]<>U", 11),
        ("<>[][]U", 11),
        ("<><>[]U", 11),
        ("[]<><>U \\/ <>(x = 5)", 11),
        ("<>[]~<>U", 11),
        ("[]~[]~<>U", 11),
        ("[]<>~[]U", 11),
        ("~(TRUE ~> U)", 11),
        ("~(TRUE ~> (U \\/ ENABLED Next))", 11),
        ("[]<>(x = 1) \\/ <>[](x = 0) \\/ (x = 0 ~> U)", 255),
    ] {
        for compat in [false, true] {
            let ended = check_undefined(property, compat);
            assert_eq!(ended.tlc, exit, "{property} {compat}: {}", ended.row);
        }
    }
}

/// TLC evaluates `U` before the predicate that is false, and exits 255. Its
/// order is not followed, so the deadlock is reported.
#[test]
fn an_error_met_in_some_orders_leaves_the_violation() {
    for property in [
        "<>(x = 0) \\/ U",
        "[](x = 5) => U",
        "~(x = 0) \\/ ((<>U \\/ <>(x = 0)) /\\ [](x # 5))",
    ] {
        for compat in [false, true] {
            let ended = check_undefined(property, compat);
            assert_eq!(ended.tlc, 11, "{property} {compat}: {}", ended.row);
        }
    }
}

/// Reading each operator of a chain twice would take 2^64 steps.
#[test]
fn long_chains_of_temporal_operators_are_read_once() {
    let always = "[]".repeat(64);
    let eventually = "<>".repeat(64);
    for (property, exit) in [
        (format!("{eventually}U"), 255),
        (format!("[]{eventually}U"), 11),
        (format!("{always}(x = 5) => U"), 11),
    ] {
        let ended = check_undefined(&property, false);
        assert_eq!(ended.tlc, exit, "{property}: {}", ended.row);
    }
}

/// TLC checks the invariant on `x = 1`, which the constraint excludes, and
/// asks the property only on the states it queued before.
#[test]
fn an_excluded_initial_state_can_end_the_enumeration() {
    for (undefined, exit) in [(0, 255), (1, 12), (2, 12)] {
        for compat in [false, true] {
            let ended = check_model(
                &format!(
                    "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n\
                     Init == x \\in {{0, 1, 2}}\nNext == x' = x\nSpec == Init /\\ [][Next]_x\n\
                     Inv == x # 1\n\
                     P == <>(x = {undefined} => 1 \\div (x - {undefined}) = 0)\n====\n"
                ),
                "SPECIFICATION Spec\nCONSTRAINT Inv\nINVARIANT Inv\nPROPERTY P\n",
                compat,
            );
            assert_eq!(ended.tlc, exit, "{undefined} {compat}: {}", ended.row);
        }
    }
}

/// TLC orders strings by where they first appear in the module, here `"zeta"`
/// first, and stops at the violation there. Among numbers the error is first.
#[test]
fn an_order_of_names_that_decides_leaves_the_violation() {
    let model = |domain: &str, read: &str| {
        format!(
            "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n\
             N(v) == {read}\nS == {domain}\nInit == \\E v \\in S : x = N(v)\n\
             Next == x' = x\nSpec == Init /\\ [][Next]_x\nInv == x # 2\n\
             P == <>(1 \\div x = 1)\n====\n"
        )
    };
    let configuration = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY P\n";
    for (text, exit) in [
        (
            model(
                "{\"alpha\", \"zeta\"}",
                "CASE v = \"zeta\" -> 2 [] OTHER -> 0",
            ),
            12,
        ),
        (model("{2, 0}", "v"), 255),
    ] {
        for compat in [false, true] {
            let ended = check_model(&text, configuration, compat);
            assert_eq!(ended.tlc, exit, "{text} {compat}: {}", ended.row);
        }
    }
}

/// `Inv` prints, so the initial states cannot be walked again, and symbolic
/// checking cannot read the properties. The violation stays as it was.
#[test]
fn a_property_that_cannot_be_evaluated_leaves_the_violation() {
    for property in [
        "<>(ToString(x) # \"7\")",
        "<>(TLCEval(x) = x)",
        "<>(Cardinality(SUBSET {x}) > 0)",
        "<>(1 \\div x = 1)",
    ] {
        for compat in [false, true] {
            let ended = check_text(
                &format!(
                    "---- MODULE Startup ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE x\n\
                     Init == x \\in 0..15\nNext == x' = x\nSpec == Init /\\ [][Next]_x\n\
                     Inv == PrintT(\"i\") /\\ x # 0\nP == {property}\n====\n"
                ),
                compat,
            );
            assert_eq!(ended.tlc, 12, "{property} {compat}: {}", ended.row);
        }
    }
}

/// Properties that a finite prefix refutes, and ones that nothing refutes,
/// beside a predicate that is undefined on the initial state `x = 0`. The
/// exits are the pinned TLC's.
#[test]
fn an_undefined_property_ends_a_search_that_cannot_read_it() {
    const BAD: &str = "[](x = 1 => [](x = 1))";
    let check = |premise: &str, property: &str, compat: bool| {
        check_text(
            &format!(
                "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n{premise}\nInit == x = 0\n\
                 Next == x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x\nInv == x \\in 0..3\n\
                 U == 1 \\div x = 1\nNB == IF x = 0 THEN 3 ELSE TRUE\n\
                 E == ENABLED (x < 3 /\\ (x + 1)' = 4)\nP == {property}\n====\n"
            ),
            compat,
        )
    };
    for (property, exit) in [
        (format!("{BAD} /\\ <>U"), 255),
        (format!("{BAD} /\\ <>NB"), 255),
        (format!("{BAD} /\\ <>(x = 0 /\\ U)"), 255),
        (format!("{BAD} /\\ U"), 75),
        (format!("{BAD} /\\ (x = 0 \\/ U)"), 12),
        // False whatever `U` is.
        (format!("{BAD} /\\ ~(TRUE \\/ <>U)"), 12),
        ("~(<>U \\/ TRUE)".to_owned(), 12),
        ("<>U".to_owned(), 255),
        ("[](x # 5) /\\ <>U".to_owned(), 255),
        // `ENABLED` reads `x'` before a value is assigned.
        (format!("{BAD} /\\ <>E"), 151),
    ] {
        for compat in [false, true] {
            let ended = check("", &property, compat);
            assert_eq!(ended.tlc, exit, "{property} {compat}: {}", ended.row);
        }
    }
    // TLC meets `U` in a later state.
    for property in ["(x = 1 => <>U)", "[]<>U"] {
        let ended = check("", &format!("{BAD} /\\ {property}"), false);
        assert_eq!(ended.tlc, 3, "{property}: {}", ended.row);
    }
    // The assumption ends TLC's check with exit 10, and Core does not decide it.
    let ended = check("ASSUME {1, \"a\"} = {}", "<>U", false);
    assert_eq!(ended.tlc, 3, "{}", ended.row);
}

/// One property that a finite prefix refutes beside one that is undefined on
/// the initial state, or on a later one, in both orders, over a declared and an
/// inferred layout. The exits for the initial state are the pinned TLC's. On
/// the later state TLC can report the error, and the violation is reported here
/// (D-076).
#[test]
fn an_undefined_property_comes_before_the_prefix_of_another() {
    for refuted in ["~<>TRUE", "[](x = 1 => [](x = 1))"] {
        for (undefined, exit) in [("1 \\div x = 1", 255), ("1 \\div (x - 1) = 1", 12)] {
            for names in ["P Q", "Q P"] {
                for layout in ["INVARIANT Type\n", ""] {
                    for compat in [false, true] {
                        let ended = check_model(
                            &format!(
                                "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n\
                                 Init == x = 0\nNext == x' = (x + 1) % 3\n\
                                 Spec == Init /\\ [][Next]_x\nType == x \\in 0..3\n\
                                 P == {refuted}\nQ == <>({undefined})\n====\n"
                            ),
                            &format!("SPECIFICATION Spec\n{layout}PROPERTY {names}\n"),
                            compat,
                        );
                        let at = format!(
                            "{refuted} {undefined} {names} {layout} {compat}: {}",
                            ended.row
                        );
                        assert_eq!(ended.tlc, exit, "{at}");
                        if exit == 12 {
                            assert_eq!(ended.row["ending"]["name"], "P", "{at}");
                            assert_eq!(ended.row["trace_validated"], true, "{at}");
                        } else {
                            assert_eq!(ended.row["verdict"], "evaluation-error", "{at}");
                        }
                    }
                }
            }
        }
    }
}

/// As above, with an invariant or a part of `Q` that is false on the initial
/// state `x = 1`. The report carries that state and names what it violates. The
/// exits and the state are the pinned TLC's.
#[test]
fn an_undefined_property_beside_a_prefix_carries_the_violating_initial_state() {
    for refuted in ["~<>TRUE", "[](x = 0 => [](x = 0))"] {
        for (invariant, part, kind) in [("Inv", "TRUE", "invariant"), ("Type", "Inv", "property")] {
            for names in ["P Q", "Q P"] {
                for compat in [false, true] {
                    let ended = check_model(
                        &format!(
                            "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n\
                             Init == x \\in {{0, 1}}\nNext == x' = (x + 1) % 3\n\
                             Spec == Init /\\ [][Next]_x\nType == x \\in 0..3\nInv == x # 1\n\
                             P == {refuted}\nQ == <>(x = 0 => 1 \\div x = 1) /\\ {part}\n====\n"
                        ),
                        &format!("SPECIFICATION Spec\nINVARIANT {invariant}\nPROPERTY {names}\n"),
                        compat,
                    );
                    let at = format!("{refuted} {part} {names} {compat}: {}", ended.row);
                    assert_eq!(ended.tlc, 255, "{at}");
                    assert_eq!(ended.row["verdict"], "evaluation-error", "{at}");
                    assert_eq!(ended.row["ending"]["kind"], kind, "{at}");
                    assert_eq!(ended.row["ending"]["name"], "Inv", "{at}");
                    assert_eq!(printed(&ended.row).as_deref(), Some("x = 1"), "{at}");
                }
            }
        }
    }
}

/// The undefined predicate has a value on one of two initial states and none on
/// the other. Its twin has one on both. The exits are the pinned TLC's.
#[test]
fn a_property_undefined_on_one_initial_state_comes_before_a_prefix() {
    for refuted in ["~<>TRUE", "[](x = 0 => [](x = 0))"] {
        for (other, exit) in [("1 \\div (x - 1) = 7", 255), ("1 \\div (x + 1) = 7", 12)] {
            for names in ["P Q", "Q P"] {
                for compat in [false, true] {
                    let ended = check_model(
                        &format!(
                            "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLE x\n\
                             Init == x \\in {{0, 1}}\nNext == x' = (x + 1) % 3\n\
                             Spec == Init /\\ [][Next]_x\nType == x \\in 0..3\n\
                             P == <>({other})\nQ == {refuted}\n====\n"
                        ),
                        &format!("SPECIFICATION Spec\nINVARIANT Type\nPROPERTY {names}\n"),
                        compat,
                    );
                    let at = format!("{refuted} {other} {names} {compat}: {}", ended.row);
                    assert_eq!(ended.tlc, exit, "{at}");
                    if exit == 12 {
                        assert_eq!(ended.row["ending"]["name"], "Q", "{at}");
                    }
                }
            }
        }
    }
}

/// `P` splits into a state part that is false on one initial state and a `[]`
/// part that is false on the other. TLC reports the initial state it reads
/// first, `y = 0`, and exits 13 when the state part fails there. The `[]` part
/// comes first here, whichever state it fails on (D-055, #2530). `compiled` asks
/// Core for the behavior, which takes the state TLC takes.
#[test]
fn a_split_property_reports_its_invariant_part_first() {
    for (state, always, tlc) in [("y = 1", "y = 0", 13), ("y = 0", "y = 1", 12)] {
        let text = format!(
            "---- MODULE Startup ----\nEXTENDS Naturals\nVARIABLES x, y\n\
             Init == x = 0 /\\ y \\in 0..1\nNext == x = 0 /\\ x' = 0 /\\ y' = 1\n\
             Spec == Init /\\ [][Next]_<<x, y>>\nP == {state} /\\ [](x = 0 /\\ {always})\n====\n"
        );
        for (strategy, exit) in [
            (Strategy::Symbolic, 12),
            (
                Strategy::symbolic_path(vec![16], None, PathReceipt::default()),
                12,
            ),
            (Strategy::compiled(1), tlc),
        ] {
            let ended = with_files(
                &text,
                "SPECIFICATION Spec\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
                |module, config| {
                    check_request(&CheckRequest::new(
                        module.into(),
                        config.into(),
                        strategy.clone(),
                    ))
                },
            );
            let at = format!("{state} {always}, TLC {tlc}: {}", ended.row);
            assert_eq!(ended.tlc, exit, "{at}");
            assert_eq!(ended.row["trace_validated"], true, "{at}");
        }
    }
}
