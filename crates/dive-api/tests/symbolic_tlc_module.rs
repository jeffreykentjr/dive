//! The `TLC` module's operators (#1977).

use std::path::Path;

use crate::symbolic_golden;
use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Status, Strategy,
};

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-tlc-module";
const MODELS: &[&str] = &["TlcOps", "TlcOpsViolation"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, MODELS)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, MODELS)
}

#[test]
fn a_reached_assertion_reports_the_pinned_failure_and_replays() -> Checked {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let model = "symbolic-tlc-module/specifications/TlcAssertFails/TlcAssertFails";
    let path = root.join("corpus").join(model);
    let golden = root
        .join("golden/tlc-2026.10.06.014338")
        .join(model)
        .with_extension("cfg.json");
    let doc: serde_json::Value = serde_json::from_slice(&std::fs::read(golden)?)?;
    let expected = &doc["result"];
    assert_eq!(expected["exit_code"], 14);
    let source = Revision::new(path.with_extension("tla"), path.with_extension("cfg"));
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![5], None, PathReceipt::default()),
    ] {
        for compat in [false, true] {
            let mut request = CheckRequest::new(
                source.module.clone(),
                source.config.clone(),
                strategy.clone(),
            );
            request.compat_tlc = compat;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
            let [row] = rows.as_slice() else {
                return Err(format!("{rows:?}").into());
            };
            for key in ["verdict", "error_class"] {
                assert_eq!(
                    row.get(key).and_then(Json::as_str),
                    expected[key].as_str(),
                    "{row:?}"
                );
            }
            for (actual, want) in [
                ("tlc_code", &expected["verdict_code"]),
                ("tlc_exit_status", &expected["exit_code"]),
                ("generated", &expected["counts"]["states_generated"]),
                ("distinct", &expected["counts"]["distinct_states"]),
                ("depth", &expected["counts"]["depth"]),
            ] {
                assert_eq!(
                    row.get(actual),
                    Some(&Json::from(want.as_u64().ok_or("missing count")?)),
                    "{row:?}"
                );
            }
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            let word = row.get("trace").ok_or("missing assertion word")?;
            symbolic::validate_trace(
                &source,
                word,
                if compat { Replay::Tlc } else { Replay::Default },
            )?;
        }
    }
    Ok(())
}

#[test]
fn silent_assertion_confirmation_does_not_admit_other_effects_or_errors() -> Checked {
    for (name, guard) in [
        ("print-register", r#"Assert(x=1,"bound") /\ TLCGet(1)=0"#),
        ("print-division", r"1 \div x = 1"),
    ] {
        let module = format!(
            r"---- MODULE Model ----
EXTENDS Integers, TLC
VARIABLE x
TypeOK == x \in 0..1
Init == x=0
Next == PrintT(x) /\ {guard} /\ x'=1
===="
        );
        let (_, status, row) =
            symbolic_golden::inline(name, &module, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?;
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        assert!(row.get("reason").and_then(Json::as_str).is_some());
        assert!(row.get("trace").is_none());
    }
    Ok(())
}
