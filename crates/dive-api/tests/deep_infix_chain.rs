//! A definition whose body is a long chain of infix `/\` (#1748). The
//! parser accepts a syntax tree up to 2048 levels high and refuses a higher
//! one with `DIVE-S0040`; nothing below that height overflows a stack, in
//! a debug or a release build, wherever the frontend runs.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, InputFormat, Profile};
use dive_api::{CheckRequest, check_file};

/// `Next` is `c' = c /\ c' = c /\ ...` with `k` conjuncts.
fn chain(k: usize) -> String {
    let body = vec!["c' = c"; k].join(" /\\ ");
    format!(
        "---- MODULE Chain ----\nVARIABLE c\nInit == c = 0\nNext == {body}\n\
         TypeInvariant == c \\in {{0}}\nInv == c = 0\n====\n"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Inv\n";

/// Writes the chain and its configuration to a fresh directory.
fn write(k: usize) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dive-deep-infix-{}-{k}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a temporary directory");
    let spec = dir.join("Chain.tla");
    std::fs::write(&spec, chain(k)).expect("the spec is written");
    std::fs::write(dir.join("Chain.cfg"), CONFIG).expect("the config is written");
    spec
}

fn request(spec: &Path) -> CheckRequest {
    CheckRequest {
        config: Some(spec.with_extension("cfg")),
        file: spec.to_path_buf(),
        workers: Some(1),
        ..CheckRequest::default()
    }
}

/// 2000 conjuncts fit under the parser's height limit. SANY accepts the
/// module and TLC checks it; the analysis, the symbolic export and the Core
/// check all run on the caller's thread here, a test thread's small stack.
#[test]
fn a_chain_under_the_height_limit_is_analysed_exported_and_checked() {
    let analysis = dive_api::dive_sema::analyze_source(
        "Chain.tla",
        &chain(2000),
        &dive_api::dive_sema::Options::default(),
    );
    assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
    // Exporting either succeeds or refuses by name; it must not crash.
    let _ = symbolic::export(&analysis, CONFIG, InputFormat::Safety, Profile::Default);
    let report = check_file(&request(&write(2000))).expect("the check runs");
    assert!(
        matches!(report.verdict(), "success" | "unsupported"),
        "{}",
        report.render_human()
    );
}

/// 10,000 conjuncts exceed the parser's height limit, so every entry point
/// refuses with `DIVE-S0040`. (SANY overflows its stack on this module.)
#[test]
fn a_chain_over_the_height_limit_is_refused_by_name() {
    let analysis = dive_api::dive_sema::analyze_source(
        "Chain.tla",
        &chain(10_000),
        &dive_api::dive_sema::Options::default(),
    );
    assert!(!analysis.accepted());
    assert!(
        analysis
            .syntax_diagnostics()
            .iter()
            .any(|(_, d)| d.code.as_str() == "DIVE-S0040"),
        "{:?}",
        analysis.syntax_diagnostics()
    );
    let report = check_file(&request(&write(10_000))).expect("the check runs");
    assert!(
        report.render_human().contains("DIVE-S0040"),
        "{}",
        report.render_human()
    );
}
