//! A cfg substitution that makes a definition call itself (#2139).
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::fmt::Write as _;
use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};

#[test]
fn a_self_referential_substitution_is_a_recursive_operator() {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/substitution-recursion/specifications");
    let guarded = corpus.join("GuardedSelfReference/GuardedSelfReference.tla");
    // Never terminates, so TLC overflows its stack; Core stops at its limit.
    let dir = std::env::temp_dir().join(format!("dive-selfsub-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let unbounded = dir.join("Unbounded.tla");
    std::fs::write(
        &unbounded,
        "---- MODULE Unbounded ----\nEXTENDS Naturals\nVARIABLE x\nOp == 1\nB == Op + 1\nInit == x = 0\nNext == x < Op /\\ x' = x + 1\n====\n",
    )
    .expect("spec");
    std::fs::write(
        unbounded.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCONSTANT Op <- B\n",
    )
    .expect("config");
    for (file, verdict) in [(guarded, "success"), (unbounded, "unsupported")] {
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file.with_extension("cfg")),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], verdict, "{}", file.display());
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}

/// Self-references that reach action splitting and `UNCHANGED`, on which
/// TLC overflows its stack: each is a named refusal, not an abort.
#[test]
fn an_unbounded_self_reference_in_an_action_is_refused() {
    let cases = [
        ("RECURSIVE Step\nStep == x' = 1 \\/ Step\nNext == Step", ""),
        (
            "Op == FALSE\nB == x' = 1 - x \\/ Op\nNext == B",
            "CONSTANT Op <- B\n",
        ),
        (
            "Op == x\nW == Op\nNext == x' = 1 - x /\\ UNCHANGED Op",
            "CONSTANT Op <- W\n",
        ),
        (
            "Op == x\nW == <<Op>>\nNext == x' = 1 - x /\\ UNCHANGED Op",
            "CONSTANT Op <- W\n",
        ),
        (
            "Op == x\nW == Op\nNext == Op' = 1 - x",
            "CONSTANT Op <- W\n",
        ),
        (
            "Next == x' = 1 - x\nRECURSIVE P\nP == []<>(x = 1) /\\ P",
            "PROPERTY P\n",
        ),
        (
            "Next == x' = 1 - x\nQ == TRUE\nP == []<>(x = 1) /\\ Q",
            "PROPERTY P\nCONSTANT Q <- P\n",
        ),
        (
            "Next == x' = 1 - x\nRECURSIVE P, Q\nQ == []<>(x = 1) /\\ P\nP == Q",
            "PROPERTY P\n",
        ),
        ("Next == LET RECURSIVE R\n R == x' = 1 - x \\/ R\n IN R", ""),
        (
            "Next == LET RECURSIVE R\n R == R\n IN x' = x /\\ UNCHANGED R",
            "",
        ),
        ("Next == LET RECURSIVE R\n R == R\n IN R' = 1", ""),
    ];
    let dir = std::env::temp_dir().join(format!("dive-selfaction-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    for (number, (body, cfg)) in cases.iter().enumerate() {
        let file = dir.join(format!("M{number}.tla"));
        std::fs::write(
            &file,
            format!("---- MODULE M{number} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n{body}\n====\n"),
        )
        .expect("spec");
        std::fs::write(
            file.with_extension("cfg"),
            format!("INIT Init\nNEXT Next\n{cfg}"),
        )
        .expect("config");
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file.with_extension("cfg")),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], "unsupported", "{body}: {report}");
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}

/// Only a definition inside itself is bounded: a long chain of distinct
/// actions splits.
#[test]
fn a_long_chain_of_actions_is_checked() {
    let mut chain = String::new();
    for i in 1..=300 {
        writeln!(chain, "A{i} == FALSE \\/ A{}", i - 1).expect("write to a string");
    }
    let dir = std::env::temp_dir().join(format!("dive-chain-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join("Chain.tla");
    std::fs::write(
        &file,
        format!("---- MODULE Chain ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nA0 == x' = 1 - x\n{chain}====\n"),
    )
    .expect("spec");
    std::fs::write(file.with_extension("cfg"), "INIT Init\nNEXT A300\n").expect("config");
    let report = check_file(&CheckRequest {
        config: Some(file.with_extension("cfg")),
        file: file.clone(),
        ..CheckRequest::default()
    })
    .expect("check")
    .to_json();
    assert_eq!(report["verdict"], "success", "{report}");
    assert_eq!(report["statistics"]["distinct"], 2, "{report}");
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}

/// A `LET RECURSIVE` value whose guard stops it is checked as TLC checks it.
#[test]
fn a_guarded_recursive_let_value_is_checked() {
    let dir = std::env::temp_dir().join(format!("dive-letguard-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join("LetGuard.tla");
    std::fs::write(
        &file,
        "---- MODULE LetGuard ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == LET RECURSIVE R\n R == x < 0 /\\ R\n IN x' = 1 - x \\/ R\n====\n",
    )
    .expect("spec");
    std::fs::write(file.with_extension("cfg"), "INIT Init\nNEXT Next\n").expect("config");
    let report = check_file(&CheckRequest {
        config: Some(file.with_extension("cfg")),
        file: file.clone(),
        ..CheckRequest::default()
    })
    .expect("check")
    .to_json();
    assert_eq!(report["verdict"], "success", "{report}");
    assert_eq!(report["statistics"]["distinct"], 2, "{report}");
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
}

/// Checks `body` after `Init == x = 0` and returns the report.
fn checked(name: &str, body: &str, cfg: &str) -> String {
    let dir = std::env::temp_dir().join(format!("dive-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    let file = dir.join("M.tla");
    std::fs::write(
        &file,
        format!("---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nvars == <<x>>\nInit == x = 0\nNext == x' = 1 - x\n{body}\n====\n"),
    )
    .expect("spec");
    std::fs::write(file.with_extension("cfg"), cfg).expect("config");
    let report = check_file(&CheckRequest {
        config: Some(file.with_extension("cfg")),
        file: file.clone(),
        ..CheckRequest::default()
    })
    .expect("check")
    .to_json();
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    format!(
        "{} {} {report}",
        report["verdict"], report["statistics"]["distinct"]
    )
}

/// Nesting one operator, recursion that stops, and `LET RECURSIVE` names
/// that do not use themselves are all checked.
#[test]
fn bounded_self_nesting_is_checked() {
    let by_two = "A(n) == x' = n \\/ \\E m \\in {k \\in {n - 1} : k > 0} : A(m)";
    let mutual = "RECURSIVE A(_), B(_)\nA(n) == x' = n \\/ \\E m \\in {k \\in {n - 1} : k > 0} : B(m)\nB(n) == A(n)\nN == A(200)";
    let plain_let = "LET RECURSIVE A\n A == x' = 1 - x\n IN";
    let cases = [
        ("W(p) == p /\\ TRUE\nSpec == W(W(W(Init))) /\\ [][Next]_vars".to_owned(), "SPECIFICATION Spec\n"),
        ("W(p) == p /\\ TRUE\nP == W(W(W([]<>(x < 2))))".to_owned(), "INIT Init\nNEXT Next\nPROPERTY P\n"),
        ("W(p) == p /\\ TRUE\nSpec == Init /\\ [][Next]_vars /\\ W(W(W(WF_vars(Next))))".to_owned(), "SPECIFICATION Spec\n"),
        ("And2(a, b) == a /\\ b\nSpec == And2(And2(And2(Init, TRUE), TRUE), TRUE) /\\ [][Next]_vars".to_owned(), "SPECIFICATION Spec\n"),
        (format!("RECURSIVE A(_)\n{by_two}\nN == A(200)"), "INIT Init\nNEXT N\n"),
        (mutual.to_owned(), "INIT Init\nNEXT N\n"),
        (format!("I == {plain_let} ENABLED A"), "INIT Init\nNEXT Next\nINVARIANT I\n"),
        (format!("Spec == Init /\\ [][Next]_vars /\\ {plain_let} WF_vars(A)"), "SPECIFICATION Spec\n"),
        ("Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)\nP == LET RECURSIVE A\n A == []<>(x = 1)\n IN A".to_owned(), "SPECIFICATION Spec\nPROPERTY P\n"),
    ];
    for (body, cfg) in cases {
        let report = checked("nesting", &body, cfg);
        assert!(report.starts_with("\"success\""), "{body}: {report}");
    }
}

/// A subscript that uses itself is refused, as TLC overflows its stack.
#[test]
fn a_self_referential_subscript_is_refused() {
    let report = checked(
        "subscript",
        "RECURSIVE W\nW == W\nSpec == Init /\\ [][Next]_W",
        "SPECIFICATION Spec\n",
    );
    assert!(report.starts_with("\"unsupported\""), "{report}");
}

/// A `LET RECURSIVE` value may use itself from a definition written inside
/// its body: checked where a guard stops it, refused where nothing does.
#[test]
fn self_use_inside_a_nested_definition_is_seen() {
    let spec =
        |value: &str| format!("Ap(F(_)) == F(1)\nN == LET RECURSIVE v\n v == {value}\n IN x' = v");
    let guarded = [
        "IF x = 9 THEN LET w == v IN w ELSE 1 - x",
        "IF x = 9 THEN Ap(LAMBDA z : v) ELSE 1 - x",
        "IF x = 9 THEN LET f[i \\in {1}] == v IN f[1] ELSE 1 - x",
    ];
    for value in guarded {
        let report = checked("nested", &spec(value), "INIT Init\nNEXT N\n");
        assert!(report.starts_with("\"success\" 2 "), "{value}: {report}");
    }
    for value in ["LET w == v IN w", "LET f[i \\in {1}] == v IN f[1]"] {
        let report = checked("nested", &spec(value), "INIT Init\nNEXT N\n");
        assert!(report.starts_with("\"unsupported\""), "{value}: {report}");
    }
}

/// The binder may enter a recursive action with a concrete parameter.
/// Its terminal arm assigns x' before the invariant or deadlock check.
#[test]
fn split_tail_calls_generate_and_replay_their_successors() -> Result<(), Box<dyn std::error::Error>>
{
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
    use dive_api::{ExitConvention, check_file_core_opts};

    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/symbolic-recursion/specifications/Countdown");
    let dir = std::env::temp_dir().join(format!("dive-tail-action-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Countdown.tla");
    let cfg = file.with_extension("cfg");
    let source = std::fs::read_to_string(root.join("Countdown.tla"))?;
    let config = std::fs::read_to_string(root.join("Deadlock.cfg"))?;
    for (next, bound, verdict, code, generated) in [
        ("Step(2)", 2, "deadlock", 11, 3),
        (r"Step(2) \/ Step(0)", 2, "deadlock", 11, 5),
        ("Step(3)", 1, "invariant-violation", 12, 3),
    ] {
        std::fs::write(
            &file,
            source
                .replace("Step(2)", next)
                .replace("0..2", &format!("0..{bound}")),
        )?;
        std::fs::write(&cfg, &config)?;
        for compat_tlc in [false, true] {
            let req = CheckRequest {
                file: file.clone(),
                config: Some(cfg.clone()),
                compat_tlc,
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                ..CheckRequest::default()
            };
            let report = check_file_core_opts(&req, "")?;
            let doc = report.to_json();
            assert_eq!(report.verdict(), verdict, "{doc}");
            assert_eq!(report.exit_code_for(ExitConvention::Tlc), code);
            assert_eq!(doc["statistics"]["generated"], generated);
            assert_eq!(doc["statistics"]["distinct"], 3);
            assert_eq!(doc["statistics"]["depth"], 3);
            let spec = SpecModel::load(
                &file,
                &cfg,
                &TraceOptions {
                    compat_tlc,
                    run: Some((0, 0)),
                    ..TraceOptions::default()
                },
            )?;
            let word = TraceDoc::from_json(&doc["counterexample"]["trace"])?;
            assert_eq!(spec.validate(&word).validation, Validation::Valid);
        }
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
