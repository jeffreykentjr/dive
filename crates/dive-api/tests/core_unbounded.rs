//! A `CHOOSE`, `\A` or `\E` without a domain has no value in TLC. A check
//! reports TLC's evaluation error where it evaluates one, with the behavior,
//! and otherwise gives its verdict (#2966). Exits are those of the pinned TLC.

#![allow(clippy::expect_used, reason = "test fixture and assertions")]

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, SimulateRequest, check_file, simulate_file};
use serde_json::Value;
use std::path::PathBuf;

const INIT: &str = "Init == n = 0 /\\ x = 0\n";
const NEXT: &str = "Next == n < 3 /\\ n' = n + 1 /\\ x' = x\n";
const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
const INV: &str = "INVARIANT Inv\n";

struct Scratch(PathBuf);

impl Scratch {
    fn new(body: &str, config: &str) -> Self {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let directory = std::env::temp_dir().join(format!(
            "dive-core-unbounded-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        std::fs::create_dir(&directory).expect("scratch");
        let scratch = Self(directory);
        std::fs::write(scratch.0.join("N.tla"), HIDDEN).expect("instance");
        std::fs::write(scratch.file(), source(body)).expect("source");
        std::fs::write(scratch.file().with_extension("cfg"), config).expect("config");
        scratch
    }

    fn file(&self) -> PathBuf {
        self.0.join("M.tla")
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const HIDDEN: &str =
    "---- MODULE N ----\nEXTENDS Naturals\nNone == CHOOSE v : v \\notin Nat\n====\n";

fn source(body: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, FiniteSets\nVARIABLES n, x\n\
         None == CHOOSE v : v \\notin Nat\nI == INSTANCE N\n{body}====\n"
    )
}

/// The report, its text and its exit status under TLC's convention. A trace
/// it has is valid, and a changed one is not.
fn check(body: &str, config: &str, compat_tlc: bool, workers: usize) -> (u8, Value, String) {
    let scratch = Scratch::new(body, config);
    let report = check_file(&CheckRequest {
        file: scratch.file(),
        config: Some(scratch.file().with_extension("cfg")),
        compat_tlc,
        workers: Some(workers),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    })
    .expect("check");
    let document = report.to_json();
    let word = &document["counterexample"]["trace"];
    // `validate-trace` does not read the error of a `VIEW`; the check itself
    // validates it.
    if !word.is_null() && config.contains("VIEW") {
        assert_eq!(document["counterexample"]["validation"], "valid");
    } else if !word.is_null() {
        assert_eq!(document["counterexample"]["validation"], "valid");
        let options = TraceOptions {
            compat_tlc,
            ..TraceOptions::default()
        };
        let model = SpecModel::load(
            &scratch.file(),
            &scratch.file().with_extension("cfg"),
            &options,
        )
        .expect("model");
        let validate = |word: &Value| {
            let trace = TraceDoc::from_json(word).expect("trace");
            model.try_validate(&trace).expect("validation").validation
        };
        assert_eq!(validate(word), Validation::Valid, "{body}: {document}");
        let mut damaged = word.clone();
        damaged["states"][0]["values"]["n"] = serde_json::json!(7);
        assert!(!validate(&damaged).is_valid(), "{body}");
    }
    (
        report.exit_code_for(ExitConvention::Tlc),
        document,
        report.render_human(),
    )
}

fn exits(rows: &[(&str, &str, u8)]) {
    for &(body, config, expected) in rows {
        for compat in [false, true] {
            let mut first = None;
            for workers in [1, 4] {
                let (exit, document, _) = check(body, &format!("{CFG}{config}"), compat, workers);
                assert_eq!(exit, expected, "compat {compat}: {body}: {document}");
                let counts = document["statistics"]["distinct"].clone();
                assert_eq!(*first.get_or_insert(counts.clone()), counts, "{body}");
            }
        }
    }
}

/// `@` stands for the value of `n` at which the expression is evaluated.
fn at(body: &str, value: &str) -> String {
    body.replace('@', value)
}

#[test]
fn it_is_an_error_where_it_is_evaluated_and_nothing_elsewhere() {
    for (body, config) in [
        (
            format!("Init == n = 0 /\\ x = IF n = @ - 2 THEN None ELSE 0\n{NEXT}"),
            "",
        ),
        (
            format!("{INIT}Next == n < 3 /\\ n' = n + 1 /\\ x' = IF n = @ THEN None ELSE x\n"),
            "",
        ),
        (
            format!("{INIT}Next == n < 3 /\\ n' = n + 1 /\\ x' = IF n = @ THEN I!None ELSE x\n"),
            "",
        ),
        (
            format!(
                "{INIT}Next == n < 3 /\\ n' = n + 1 /\\ x' = IF n = @ THEN [a |-> None] ELSE x\n"
            ),
            "",
        ),
        (
            format!("{INIT}Next == n < 3 /\\ (n = @ => \\E v : v = 1) /\\ n' = n + 1 /\\ x' = x\n"),
            "",
        ),
        (
            format!(
                "{INIT}Next == IF n = @ THEN \\E v : n' = v /\\ x' = x ELSE n < 3 /\\ n' = n + 1 /\\ x' = x\n"
            ),
            "",
        ),
        (format!("{INIT}{NEXT}Inv == n = @ => \\A v : v = v\n"), INV),
        (
            format!("{INIT}{NEXT}Inv == n = @ => ~\\A v, w : v = w\n"),
            INV,
        ),
        (format!("{INIT}{NEXT}Inv == n = @ => None = None\n"), INV),
        (
            format!("{INIT}{NEXT}Inv == n = @ => (None # 1 \\/ TRUE)\n"),
            INV,
        ),
        (
            format!("{INIT}{NEXT}Inv == LET u == None IN n = @ => u # 1\n"),
            INV,
        ),
        (
            format!("{INIT}{NEXT}K(a, b) == a\nInv == n = @ => K(None, 1) # 1\n"),
            INV,
        ),
        (
            format!("{INIT}{NEXT}Inv == n = @ => ENABLED (None = 1 /\\ n' = 1 /\\ x' = 1)\n"),
            INV,
        ),
        (
            format!("{INIT}{NEXT}Con == n = @ => \\E v : v = n\n"),
            "CONSTRAINT Con\n",
        ),
        (
            format!("{INIT}{NEXT}Con == n = @ => \\E v : v = n\n"),
            "ACTION_CONSTRAINT Con\n",
        ),
        (
            format!("{INIT}{NEXT}Vw == <<n, IF n = @ THEN None ELSE 0>>\n"),
            "VIEW Vw\n",
        ),
    ] {
        let reached = if config == INV { 76 } else { 75 };
        exits(&[
            (&at(&body, "2"), config, reached),
            (&at(&body, "5"), config, 0),
        ]);
    }
    // At start-up TLC exits with another status.
    for (value, expected) in [("1", 10), ("2", 0)] {
        let body = format!("ASSUME {value} = 1 => \\E v : v = 1\n{INIT}{NEXT}");
        exits(&[(&body, "", expected)]);
    }
}

/// An error on an initial state has no step before it.
#[test]
fn it_is_an_error_on_an_initial_state() {
    for (body, config) in [
        ("Inv == n = 0 => None = 1\n", INV),
        ("Con == n = 0 => \\E v : v = n\n", "CONSTRAINT Con\n"),
        ("Vw == <<n, IF n = 0 THEN None ELSE 0>>\n", "VIEW Vw\n"),
    ] {
        exits(&[(&format!("{INIT}{NEXT}{body}"), config, 75)]);
    }
}

/// What does not read it has its value, and the opposite claim is violated.
#[test]
fn what_does_not_read_it_has_its_value() {
    for (claim, holds) in [
        ("TRUE \\/ None = 1", true),
        ("~(TRUE \\/ None = 1)", false),
        ("~(FALSE /\\ None = 1)", true),
        ("FALSE /\\ None = 1", false),
        ("LET u == None IN n = n", true),
        ("LET u == None IN n # n", false),
        ("K(None, n) = n", true),
        ("K(None, n) # n", false),
        ("{s \\in {} : None = s} = {}", true),
        ("{s \\in {} : None = s} # {}", false),
        ("~ENABLED (FALSE /\\ None = 1 /\\ n' = 1 /\\ x' = 1)", true),
        ("ENABLED (FALSE /\\ None = 1 /\\ n' = 1 /\\ x' = 1)", false),
    ] {
        let body = format!("K(a, b) == b\n{INIT}{NEXT}Inv == n = n /\\ ({claim})\n");
        exits(&[(&body, INV, if holds { 0 } else { 12 })]);
    }
}

/// A recursive call evaluates its arguments before TLC would, so an error in
/// one that the operator never reads is refused and not reported.
#[test]
fn an_argument_evaluated_early_is_refused() {
    let body = format!(
        "RECURSIVE R(_, _)\nR(a, k) == IF k = 0 THEN 0 ELSE R(a, k - 1)\n{INIT}{NEXT}Inv == R(None, n) = 0\n"
    );
    for compat in [false, true] {
        let (_, document, _) = check(&body, &format!("{CFG}{INV}"), compat, 1);
        assert_eq!(document["verdict"], "unsupported", "{document}");
    }
}

/// A violation before the error ends the check first, and the configuration
/// that replaces the definition leaves no error.
#[test]
fn an_earlier_violation_and_a_replaced_definition_decide() {
    let body = format!(
        "{INIT}Next == n < 3 /\\ n' = n + 1 /\\ x' = IF n = 2 THEN None ELSE x\nInv == n # 1\n"
    );
    exits(&[
        (&body, INV, 12),
        (&body, "", 75),
        (&body, "CONSTANT None = None\n", 0),
    ]);
}

#[test]
fn the_report_names_the_definition() {
    let next = "Next == n < 3 /\\ n' = n + 1 /\\ x' = IF n = 2 THEN None ELSE x\n";
    let hint = "None has no set to choose from. The configuration can give it a value: CONSTANT None = None";
    let (_, document, text) = check(&format!("{INIT}{next}"), CFG, false, 1);
    assert_eq!(
        document["cause"]["location"],
        "line 4, col 9 to line 4, col 31 of module M"
    );
    assert!(text.contains(hint), "{text}");
    assert_eq!(text.matches("None has no set").count(), 1, "{text}");
    assert_eq!(
        document["counterexample"]["trace"]["states"]
            .as_array()
            .map(Vec::len),
        Some(3)
    );
    for (body, name) in [
        ("Inv == n = 2 => \\A v : v = v\n", "Inv"),
        (
            "Inv == LET u == CHOOSE v : v # n IN n = 2 => u = 1\n",
            "Inv",
        ),
        ("Inv == n = 2 => I!None = 1\n", "I!None"),
    ] {
        let (_, _, text) = check(
            &format!("{INIT}{NEXT}{body}"),
            &format!("{CFG}{INV}"),
            false,
            1,
        );
        assert!(
            text.contains(&format!("The expression is in the definition of {name}.")),
            "{text}"
        );
    }
}

#[test]
fn a_simulation_meets_it_where_it_is_evaluated() {
    for (value, expected) in [("2", 255), ("5", 0)] {
        for workers in [1, 4] {
            let body = format!(
                "{INIT}Next == n < 3 /\\ n' = n + 1 /\\ x' = IF n = {value} THEN None ELSE x\n"
            );
            let scratch = Scratch::new(&body, CFG);
            let mut request = SimulateRequest::default();
            request.file = scratch.file();
            request.seed = Some(1);
            request.traces = 20;
            request.depth = Some(10);
            request.workers = Some(workers);
            let report = simulate_file(&request).expect("simulate");
            let document = report.to_json();
            assert_eq!(
                report.exit_code_for(ExitConvention::Tlc),
                expected,
                "{document}"
            );
            if expected != 0 {
                let message = document["message"].as_str().unwrap_or_default();
                assert!(message.contains("unbounded CHOOSE"), "{message}");
                assert!(message.contains("CONSTANT None = None"), "{message}");
            }
        }
    }
}
