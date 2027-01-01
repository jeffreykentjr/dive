//! No report shows a `-tool` marker, a Java name or a Rust value (issue
//! #2957). The texts come from the library's operators applied to arguments
//! of the wrong kind, and from each kind of error at each place a run
//! evaluates an expression.

#![allow(clippy::panic, reason = "test setup")]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use dive_api::{CheckRequest, SimulateRequest, check_file, simulate_file};
use dive_ir::StdOp;

/// Texts that belong to TLC's `-tool` output, to TLC's Java code or to a Rust
/// `Debug` value.
const FOREIGN: [&str; 19] = [
    "@!@!@",
    "Java method",
    "%1",
    "java.",
    "tlc2.",
    "TLC threw",
    "TLC expected",
    "can cause TLC",
    "Exception)",
    "ExprId(",
    "DefId(",
    "EvalError(",
    "EvaluationError {",
    "InternalError {",
    "Unsupported {",
    "Unsupported(",
    "Invalid(",
    "Inner {",
    "Failure {",
];

struct Specs(PathBuf);

impl Specs {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("dive-texts-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e}"));
        Self(dir)
    }

    fn write(&self, module: &str, cfg: &str) -> PathBuf {
        let file = self.0.join("M.tla");
        std::fs::write(&file, module).unwrap_or_else(|e| panic!("{e}"));
        std::fs::write(self.0.join("M.cfg"), cfg).unwrap_or_else(|e| panic!("{e}"));
        file
    }

    /// The verdict and the code of the error in the check of `module`, whose
    /// report has no foreign text.
    fn check(&self, module: &str, cfg: &str, compat_tlc: bool) -> (String, Option<u64>) {
        let community = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../dive-eval/tests/fixtures/community-modules");
        let report = check_file(&CheckRequest {
            file: self.write(module, cfg),
            library_paths: vec![community],
            workers: Some(1),
            seed: Some(0),
            compat_tlc,
            ..CheckRequest::default()
        })
        .unwrap_or_else(|e| panic!("{e}\n{module}"));
        let document = report.to_json();
        assert_plain(&report.render_human(), module);
        assert_plain(&document.to_string(), module);
        (
            report.verdict().to_owned(),
            document["cause"]["code"].as_u64(),
        )
    }
}

impl Drop for Specs {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn assert_plain(text: &str, module: &str) {
    for foreign in FOREIGN {
        assert!(
            !text.contains(foreign),
            "{foreign:?} in the report\n{text}\nof\n{module}"
        );
    }
}

/// Applications of `op`: every argument of one kind, and then an operator for
/// each argument in turn.
fn applications(op: StdOp) -> Vec<String> {
    let arity = usize::try_from(op.java_arity()).unwrap_or(0);
    let apply = |args: &[&str]| match (op.name(), args) {
        ("-.", [a]) => format!("-({a})"),
        (name, []) => name.to_owned(),
        (name, [a, b]) if !name.starts_with(char::is_alphanumeric) => {
            format!("({a}) {name} ({b})")
        }
        (name, args) => format!("{name}({})", args.join(", ")),
    };
    let mut out: Vec<String> = ["\"s\"", "0", "{}", "<<>>", "Nat"]
        .iter()
        .map(|kind| apply(&vec![*kind; arity]))
        .collect();
    for position in 0..arity {
        for operator in ["LAMBDA a : 0", "LAMBDA a, b : 0", "LAMBDA a, b : a \\div 0"] {
            let mut args = vec!["<<1, 2>>"; arity];
            args[position] = operator;
            out.push(apply(&args));
        }
    }
    out
}

#[test]
fn library_operators_report_wrong_arguments_in_terms_of_the_specification() {
    let modules = [
        "Naturals",
        "Integers",
        "Sequences",
        "FiniteSets",
        "Bags",
        "TLC",
        "Randomization",
        "BagsExt",
        "Bitwise",
        "DyadicRationals",
        "FiniteSetsExt",
        "Functions",
        "Graphs",
        "SequencesExt",
        "UndirectedGraphs",
    ];
    let specs = Specs::new("operators");
    let mut codes = BTreeSet::new();
    let mut failed = BTreeSet::new();
    for &op in StdOp::ALL {
        if !modules.contains(&op.module()) {
            continue;
        }
        for expression in applications(op) {
            let module = format!(
                "---- MODULE M ----\nEXTENDS Naturals, {}\nASSUME ({expression}) = 0\n====\n",
                op.module()
            );
            let (verdict, code) = specs.check(&module, "", false);
            if verdict == "evaluation-error" {
                codes.extend(code);
                failed.insert(op.name());
            }
        }
    }
    // A wrong argument, a failure inside an operator and an empty sequence.
    for code in [2154, 2169, 2266, 2283, 2184] {
        assert!(codes.contains(&code), "{code} is not in {codes:?}");
    }
    for name in [
        "+",
        "Head",
        "FoldLeft",
        "SetToSeq",
        "IsPrefix",
        "RandomElement",
    ] {
        assert!(failed.contains(name), "{name} is not in {failed:?}");
    }
}

/// Expressions over `n = 1` that fail to evaluate.
const FAILING: [&str; 14] = [
    "(n \\div 0) = 0",
    "(n + \"1\") = 0",
    "n < \"1\"",
    "n",
    "Head(<<>>) = n",
    "<<n>>[2] = n",
    "[a |-> n].b = n",
    "Assert(FALSE, \"no\")",
    "(CHOOSE x \\in {n} : FALSE) = n",
    "SelectSeq(<<n>>, LAMBDA x : x \\div 0 = 0) = <<>>",
    "(\\E x \\in Nat : x = n)",
    "(\\E <<a, b>> \\in {<<n>>} : a = b)",
    "IF n THEN TRUE ELSE FALSE",
    "n \\in {x \\in {1, 2} : x \\div 0 = 0}",
];

/// The module and its configuration with `failing` at each place that a check
/// evaluates.
fn places(failing: &str) -> Vec<(String, String)> {
    let module = |init: &str, next: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE n\n\
             Bad == n = 1 => {failing}\nValue == IF n = 1 THEN IF {failing} THEN 1 ELSE 2 ELSE 0\n\
             Init == {init}\nNext == {next}\nSpec == Init /\\ [][Next]_n /\\ WF_n(Next)\n\
             Step == [][Bad]_n\nLive == <>[]Bad\nAlias == [m |-> Value]\nInv == n < 1\n====\n"
        )
    };
    let plain = || module("n = 0", "n < 2 /\\ n' = n + 1");
    let behavior = "INIT Init\nNEXT Next\n";
    let mut out = vec![
        (
            module(&format!("n = 1 /\\ {failing}"), "n' = n"),
            behavior.to_owned(),
        ),
        (
            module("n = 0", "Bad /\\ n < 2 /\\ n' = n + 1"),
            behavior.to_owned(),
        ),
    ];
    for line in [
        "INVARIANT Bad",
        "CONSTRAINT Bad",
        "ACTION_CONSTRAINT Bad",
        "VIEW Value",
        "INVARIANT Inv\nALIAS Alias",
        "POSTCONDITION Bad",
    ] {
        out.push((plain(), format!("{behavior}{line}\n")));
    }
    out.push((
        module("n = 1", "n' = n"),
        format!("{behavior}INVARIANT Bad\n"),
    ));
    for line in ["PROPERTY Bad", "PROPERTY Step", "PROPERTY Live"] {
        out.push((plain(), format!("SPECIFICATION Spec\n{line}\n")));
    }
    out
}

#[test]
fn each_place_reports_each_error_in_terms_of_the_specification() {
    let specs = Specs::new("places");
    let mut failures = 0;
    for failing in FAILING {
        for (module, cfg) in places(failing) {
            for compat_tlc in [false, true] {
                let (verdict, _) = specs.check(&module, &cfg, compat_tlc);
                failures += usize::from(verdict == "evaluation-error");
            }
            let mut request = SimulateRequest::default();
            request.file = specs.write(&module, &cfg);
            request.seed = Some(1);
            request.depth = Some(5);
            request.traces = 2;
            // A combination that simulation rejects is an error of the call.
            match simulate_file(&request) {
                Ok(report) => assert_plain(&report.render_human(), &module),
                Err(error) => assert_plain(&error.to_string(), &module),
            }
        }
    }
    assert!(failures > 100, "{failures}");
}

#[test]
fn a_constant_error_and_a_warning_are_plain_too() {
    let specs = Specs::new("startup");
    let head = "---- MODULE M ----\nEXTENDS Integers, TLC\nCONSTANT C\nVARIABLE n\n\
                Init == n = 0\nNext == n < 2 /\\ n' = n + 1\n";
    for body in [
        "Sub == 1 \\div 0",
        "Sub == 1 + \"1\"",
        "Sub == {1, \"a\"}",
        "Sub == [x \\in {1} |-> 2]",
    ] {
        let module = format!("{head}{body}\nASSUME C = 1\n====\n");
        for compat_tlc in [false, true] {
            specs.check(
                &module,
                "CONSTANT C <- Sub\nINIT Init\nNEXT Next\n",
                compat_tlc,
            );
            specs.check(
                &module,
                "CONSTANT C = 1\nINIT Init\nNEXT Next\nSYMMETRY Sub\n",
                compat_tlc,
            );
        }
    }
    let module = "---- MODULE M ----\nEXTENDS Integers\nVARIABLES n, w\n\
                  Init == n = 0 /\\ w = 0\n\
                  Next == n < 3 /\\ w' = 1 /\\ UNCHANGED w /\\ n' = n + 1\n====\n";
    let file = specs.write(module, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
    let report = check_file(&CheckRequest {
        file,
        ..CheckRequest::default()
    })
    .unwrap_or_else(|e| panic!("{e}"));
    let text = report.render_human();
    assert!(
        text.contains(
            "Warning: The variable w was changed while it is specified as UNCHANGED at\n\
             line 5, col 38 to line 5, col 38 of module M\n"
        ),
        "{text}"
    );
    assert_plain(&text, module);
}

#[test]
fn an_operand_of_the_wrong_kind_is_named_with_its_position() {
    let specs = Specs::new("operand");
    let module = "---- MODULE M ----\nEXTENDS Integers\nASSUME 1 + \"1\" = 2\n====\n";
    let report = check_file(&CheckRequest {
        file: specs.write(module, ""),
        ..CheckRequest::default()
    })
    .unwrap_or_else(|e| panic!("{e}"));
    let document = report.to_json();
    assert_eq!(
        document["message"],
        "Evaluating assumption line 3, col 8 to line 3, col 18 of module M failed.\n\
         The second argument of + should be an integer, but instead it is:\n\"1\""
    );
    assert_eq!(document["cause"]["code"], 2154);
    assert_eq!(
        document["cause"]["name"],
        "TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE"
    );
}

#[test]
fn a_value_that_is_not_boolean_and_an_invariant_with_a_prime_are_plain() {
    let specs = Specs::new("boolean");
    let module = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\n\
                  Next == n < 2 /\\ n' = n + 1\nInv == n\nStep(f(_)) == f(n') = n\n\
                  Primed == Step(LAMBDA a : a)\n====\n";
    for (invariant, message) in [
        (
            "Inv",
            "Expected TRUE or FALSE, but found another value. \
             line 6, col 8 to line 6, col 8 of module M",
        ),
        (
            "Primed",
            "The invariant Primed is not a state predicate \
             (one with no primes or temporal operators).",
        ),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invariant}\n");
        let report = check_file(&CheckRequest {
            file: specs.write(module, &cfg),
            ..CheckRequest::default()
        })
        .unwrap_or_else(|e| panic!("{e}"));
        let text = report.render_human();
        assert!(text.contains(message), "{text}");
        assert_plain(&text, module);
        assert_plain(&report.to_json().to_string(), module);
    }
}
