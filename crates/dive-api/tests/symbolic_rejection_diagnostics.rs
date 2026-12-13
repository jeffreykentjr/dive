//! A module SANY rejects for a syntax error reaches the symbolic exporter's
//! refusal with that error's code, place and message (#1728): `*` and
//! `\div` share a precedence level and do not associate with each other.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::symbolic::{self, ExportError, InputFormat, Profile};

const MIXED: &str = "---- MODULE Mixed ----\nEXTENDS Integers\nCONSTANT N\nVARIABLE y\n\
Init == y = 0\nNext == y' = (0 - N) * 2 \\div 2\nTypeInvariant == y \\in {0}\n====\n";

#[test]
fn a_syntax_error_reaches_the_export_refusal_with_its_code_and_place() {
    let analysis = dive_api::dive_sema::analyze_source(
        "Mixed.tla",
        MIXED,
        &dive_api::dive_sema::Options::default(),
    );
    assert!(!analysis.accepted());
    let (_, syntax) = analysis
        .syntax_diagnostics()
        .first()
        .expect("SANY's parser rejects mixing * and \\div");
    let refused = symbolic::export(
        &analysis,
        "CONSTANT N = 1\nINIT Init\nNEXT Next\nINVARIANT TypeInvariant\n",
        InputFormat::Safety,
        Profile::Default,
    );
    let Err(ExportError::Rejected { message }) = refused else {
        unreachable!("the export is refused: {refused:?}");
    };
    assert!(
        message.contains("Mixed.tla:6:"),
        "the refusal names the line: {message}"
    );
    assert!(
        message.contains(&format!("[{}]", syntax.code.as_str())),
        "the refusal carries the code: {message}"
    );
    assert!(
        message.contains(&syntax.message),
        "the refusal carries the message: {message}"
    );
    assert!(
        message.contains("precedence conflict")
            && message.contains('*')
            && message.contains("\\div"),
        "the refusal names the operators: {message}"
    );
}
