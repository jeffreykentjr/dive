//! Sequential graph capture combines name ordering and TLC composition.
#[path = "support/refused.rs"]
mod refused;
use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{ActionComposition, CheckRequest};
use serde_json::json;
use std::path::PathBuf;
type TestResult = Result<(), Box<dyn std::error::Error>>;
fn fixtures() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/name-cdot")
}
fn check_primary_cases(temporal: refused::Mode) -> TestResult {
    let oracle: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/name-cdot/oracle.json"))?;
    for case in oracle["cases"].as_array().ok_or("cases")? {
        for workers in [1, 4] {
            let mut request = CheckRequest {
                file: fixtures().join("NameCdot.tla"),
                config: Some(
                    fixtures().join(format!("{}.cfg", case["case"].as_str().ok_or("case")?)),
                ),
                compat_tlc: true,
                action_composition: Some(ActionComposition::Tlc),
                seed: Some(0),
                fp: Some(0),
                workers: Some(workers),
                ..Default::default()
            };
            assert!(request.temporal_refusal.is_none());
            if temporal == refused::Mode::FinalShort {
                request.temporal_refusal = Some(refused::FINAL_SHORT.into());
            }
            // Core runs TLC composition with its TLA+ meaning (D-022), so
            // the request has the `tla` request's result: a named refusal of
            // the runtime name. Pinned TLC holds `hold` with the oracle's
            // counts and violates `fail`.
            let report = dive_api::check_file(&request)?;
            let mut canonical = request.clone();
            canonical.action_composition = Some(ActionComposition::Tla);
            let expected = dive_api::check_file(&canonical)?.to_json();
            let json = report.to_json();
            assert_eq!(json["message"], expected["message"]);
            assert_eq!(json["options"]["action_composition"], "tla");
            assert_eq!(json["options"]["action_composition_requested"], "tlc");
            refused::assert_refused(
                &json,
                report.exit_code(),
                if temporal == refused::Mode::FinalShort {
                    refused::FINAL_SHORT
                } else {
                    "outside the proved startup domain"
                },
            );
        }
    }
    Ok(())
}
#[test]
fn explicit_final_keeps_primary_hold_and_safe_failure_without_ordinary_admission() -> TestResult {
    check_primary_cases(refused::Mode::FinalShort)
}
#[test]
fn ordinary_tlc_keeps_mixed_name_composition_primary_values_and_safe_refusal() -> TestResult {
    check_primary_cases(refused::Mode::Ordinary)
}
#[test]
fn independent_composed_words_validate_tla_and_keep_tlc_accounting_refused() -> TestResult {
    let composed =
        "---- MODULE Control ----\nVARIABLE x\nInit==x=0\nNext==(x'=1) \\cdot (x'=2)\n====\n";
    for compat_tlc in [false, true] {
        let opts = TraceOptions {
            compat_tlc,
            ..Default::default()
        };
        let analysis =
            dive_sema::analyze_source("Control.tla", composed, &dive_sema::Options::default());
        assert!(analysis.accepted());
        let ir = std::sync::Arc::new(dive_ir::lower(&analysis)?);
        let cfg = dive_config::parse("INIT Init\nNEXT Next\n")
            .into_config()
            .ok_or("config")?;
        let mut bind_opts = if compat_tlc {
            dive_model::BindOptions::tlc()
        } else {
            dive_model::BindOptions::default()
        };
        bind_opts.eval.action_composition = if compat_tlc {
            dive_eval::ActionComposition::Tlc
        } else {
            dive_eval::ActionComposition::Tla
        };
        let model = dive_model::bind(ir, &cfg, &bind_opts).map_err(|f| format!("{f:?}"))?;
        for x in [2, 9] {
            let doc = TraceDoc::behavior(vec![json!({"x":0}), json!({"x":x})])?;
            let validation = dive_trace::validate_doc(&model, &doc, &[]).0.validation;
            if compat_tlc {
                assert_eq!(
                    validation,
                    Validation::Unsupported(dive_trace::COMPOSITION_UNSUPPORTED.to_owned())
                );
            } else if x == 2 {
                assert_eq!(validation, Validation::Valid);
            } else {
                assert!(matches!(validation, Validation::Invalid(_)));
            }
            assert_eq!(model.evaluator.take_output(), [] as [String; 0]);
            // Public TLC TraceOptions retain composition=Off; the default
            // profile validates the composed 0 -> 2 relation independently.
            if !compat_tlc {
                let public = SpecModel::from_source(
                    "Control.tla",
                    composed,
                    "INIT Init\nNEXT Next\n",
                    &opts,
                )?;
                let validation = public.validate(&doc).validation;
                if x == 2 {
                    assert_eq!(validation, Validation::Valid);
                } else {
                    assert!(matches!(validation, Validation::Invalid(_)));
                }
            }
        }
        let plain = SpecModel::from_source(
            "Control.tla",
            &composed.replace("(x'=1) \\cdot (x'=2)", "x'=2"),
            "INIT Init\nNEXT Next\n",
            &opts,
        )?;
        let doc = TraceDoc::behavior(vec![json!({"x":0}), json!({"x":2})])?;
        assert_eq!(plain.validate(&doc).validation, Validation::Valid);
        let forged = TraceDoc::behavior(vec![json!({"x":0}), json!({"x":9})])?;
        assert!(matches!(
            plain.validate(&forged).validation,
            Validation::Invalid(_)
        ));
    }
    Ok(())
}

/// The one-character fragment's `SubSeq(s,2,2)` sits in a `CHOOSE` domain
/// behind `IF Len(s)=4`, which no reachable one-character state takes. Pinned
/// TLC `tlc-2026.10.06.014338` (`-workers 1 -fp 0 -seed 0`, action
/// composition on) reports success with 5 generated, 2 distinct states and
/// depth 2. dive formerly refused the WF atom with a `SubSeq` error (2183)
/// because its finite-binding preflight evaluated that untaken domain.
#[test]
fn original_short_fragment_matches_the_pinned_success() -> TestResult {
    let report = dive_api::check_file(&CheckRequest {
        file: fixtures().join("original/NameCdot.tla"),
        config: Some(fixtures().join("hold.cfg")),
        compat_tlc: true,
        action_composition: Some(ActionComposition::Tlc),
        temporal_refusal: Some(refused::FINAL_SHORT.into()),
        seed: Some(0),
        fp: Some(0),
        workers: Some(1),
        ..Default::default()
    })?;
    // Core runs TLC composition with its TLA+ meaning (D-022); the
    // explicit bounded final mode is refused by name.
    refused::assert_refused(&report.to_json(), report.exit_code(), refused::FINAL_SHORT);
    Ok(())
}
