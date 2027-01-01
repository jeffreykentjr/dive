//! An evaluation error names the innermost expression that failed, in the text
//! and in the JSON report (issue #2956).

#![allow(clippy::panic, reason = "test setup")]

use dive_api::{CheckRequest, check_file};

/// A condition that fails when `n` is 1, and the part of it that fails.
const FAILING: [(&str, &str); 22] = [
    ("<<n>>[2] = 0", "<<n>>[2]"),
    ("1 + s = 0", "1 + s"),
    ("s - 1 = 0", "s - 1"),
    ("2 * s = 0", "2 * s"),
    ("n \\in 0..s", "0..s"),
    ("1 < s", "1 < s"),
    ("s >= 1", "s >= 1"),
    ("n \\div 0 = 1", "n \\div 0"),
    ("n % 0 = 1", "n % 0"),
    ("Head(r) = 1", "Head(r)"),
    ("Tail(r) = r", "Tail(r)"),
    ("Len(n) = 1", "Len(n)"),
    ("Append(3, 1) = r", "Append(3, 1)"),
    ("1 \\in n", "1 \\in n"),
    ("Assert(FALSE, \"no\")", "Assert(FALSE, \"no\")"),
    ("Cardinality(n) = 1", "Cardinality(n)"),
    ("[a |-> n].b = 1", "[a |-> n].b"),
    ("~n", "~n"),
    ("DOMAIN n = {}", "DOMAIN n"),
    (
        "SelectSeq(<<n>>, LAMBDA x : x \\div 0 = 0) = r",
        "x \\div 0",
    ),
    ("1 \\in {x \\in {1, 2} : x \\div 0 = 0}", "x \\div 0"),
    ("Deep(n) = 1", "k \\div 0"),
];

/// The place of `part` in `module`, as reports write it.
fn position(module: &str, part: &str) -> String {
    let (line, text) = module
        .lines()
        .enumerate()
        .find(|(_, text)| text.contains(part))
        .unwrap_or_else(|| panic!("{part} in {module}"));
    let start = text.find(part).map_or(0, |at| at + 1);
    let line = line + 1;
    let end = start + part.len() - 1;
    format!("line {line}, col {start} to line {line}, col {end} of module M")
}

#[test]
fn an_error_in_a_step_or_an_invariant_names_the_expression_that_failed() {
    let dir = std::env::temp_dir().join(format!("dive-positions-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e}"));
    let file = dir.join("M.tla");
    for (failing, part) in FAILING {
        for (guard, invariant, first) in [
            (failing, "TRUE", 1),
            ("TRUE", failing, 1),
            ("TRUE", failing, 0),
        ] {
            let module = format!(
                "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\n\
                 VARIABLES n, r, s\nDeep(k) == IF k = 1 THEN k \\div 0 ELSE k\n\
                 Init == n = {first} /\\ r = <<>> /\\ s = \"1\"\n\
                 Next ==\n  /\\ n < 2\n  /\\ n = 1 => {guard}\n  /\\ n' = n + 1\n  /\\ UNCHANGED <<r, s>>\n\
                 Inv == n = 1 => {invariant}\n====\n"
            );
            let expected = position(&module, part);
            for compat_tlc in [false, true] {
                std::fs::write(&file, &module).unwrap_or_else(|e| panic!("{e}"));
                std::fs::write(
                    dir.join("M.cfg"),
                    "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
                )
                .unwrap_or_else(|e| panic!("{e}"));
                let report = check_file(&CheckRequest {
                    file: file.clone(),
                    compat_tlc,
                    ..CheckRequest::default()
                })
                .unwrap_or_else(|e| panic!("{e}"));
                let document = report.to_json();
                let text = report.render_human();
                assert_eq!(document["cause"]["location"], expected, "{text}\n{module}");
                assert!(text.contains(&expected), "{text}\n{module}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn an_error_in_an_assumption_names_the_expression_that_failed() {
    let dir = std::env::temp_dir().join(format!("dive-positions-assume-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e}"));
    let file = dir.join("M.tla");
    let module = "---- MODULE M ----\nEXTENDS Integers\nASSUME \\A x \\in 1..3 : 6 \\div (x - 2) # 0\n====\n";
    std::fs::write(&file, module).unwrap_or_else(|e| panic!("{e}"));
    std::fs::write(dir.join("M.cfg"), "").unwrap_or_else(|e| panic!("{e}"));
    let report = check_file(&CheckRequest {
        file,
        ..CheckRequest::default()
    })
    .unwrap_or_else(|e| panic!("{e}"));
    let text = report.render_human();
    let expected = position(module, "6 \\div (x - 2)");
    assert!(
        text.contains(&format!(
            "The second argument of \\div is 0.\nThe error occurred at {expected}.\n"
        )),
        "{text}"
    );
    let _ = std::fs::remove_dir_all(dir);
}

/// The report of `M` in a new directory, as JSON and as text.
fn reports(label: &str, module: &str, config: &str) -> (serde_json::Value, String) {
    let dir = std::env::temp_dir().join(format!("dive-positions-{label}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e}"));
    let file = dir.join("M.tla");
    std::fs::write(&file, module).unwrap_or_else(|e| panic!("{e}"));
    std::fs::write(dir.join("M.cfg"), config).unwrap_or_else(|e| panic!("{e}"));
    let report = check_file(&CheckRequest {
        file,
        ..CheckRequest::default()
    })
    .unwrap_or_else(|e| panic!("{e}"));
    let _ = std::fs::remove_dir_all(dir);
    (report.to_json(), report.render_human())
}

/// A fairness condition evaluates `Next` again; an error there has the same
/// cause and place as one that the search meets.
#[test]
fn an_error_met_in_a_fairness_condition_names_the_expression_that_failed() {
    for (failing, part) in [
        ("<<1>>[n + 5] = 1", "<<1>>[n + 5]"),
        ("[f |-> 0].ff = 1", "[f |-> 0].ff"),
    ] {
        for property in ["<>(n = 3)", "[]<>(n = 3)", "(n = 1) ~> (n = 3)"] {
            let module = format!(
                "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLES n, t, w\n\
                 vars == <<n, t, w>>\nInit == n = 0 /\\ t = 0 /\\ w = TRUE\n\
                 Next == n < 3 /\\ n' = n + 1 /\\ w' = (IF n = 0 THEN {failing} ELSE w) /\\ t' = t\n\
                 Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)\nQ == {property}\n====\n"
            );
            let (document, text) = reports(
                "fairness",
                &module,
                "SPECIFICATION Spec\nPROPERTY Q\nCHECK_DEADLOCK FALSE\n",
            );
            let expected = position(&module, part);
            assert_eq!(document["verdict"], "evaluation-error", "{text}");
            assert_eq!(
                document["cause"]["code"], document["tlc"]["code"],
                "{document}"
            );
            assert_eq!(document["cause"]["location"], expected, "{text}\n{module}");
            assert_eq!(text.matches(&expected).count(), 1, "{text}\n{module}");
        }
    }
}

#[test]
fn an_assumption_that_is_not_a_boolean_has_a_place() {
    let module = "---- MODULE M ----\nEXTENDS Integers\nASSUME 1 + 1\n====\n";
    let (document, text) = reports("number", module, "");
    assert_eq!(
        document["cause"]["location"],
        position(module, "1 + 1"),
        "{text}"
    );
}
