//! Core runs the TLC composition option with composition's TLA+ meaning (D-022).
#[path = "support/refused.rs"]
mod refused;
use dive_api::trace::{TraceDoc, Validation};
use dive_api::{ActionComposition, CheckRequest};
use std::path::PathBuf;
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;
struct Spec(PathBuf);
impl Spec {
    fn new(source: &str, config: &str) -> Result<Self, Box<dyn std::error::Error>> {
        let directory = std::env::temp_dir().join(format!(
            "dive-ordinary-cdot-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_nanos()
        ));
        std::fs::create_dir(&directory)?;
        let file = directory.join("CompositionFinal.tla");
        std::fs::write(&file, source)?;
        std::fs::write(file.with_extension("cfg"), config)?;
        Ok(Self(file))
    }
    fn request(&self, workers: usize) -> CheckRequest {
        CheckRequest {
            file: self.0.clone(),
            compat_tlc: true,
            action_composition: Some(ActionComposition::Tlc),
            seed: Some(0),
            fp: Some(0),
            workers: Some(workers),
            ..CheckRequest::default()
        }
    }
}
impl Drop for Spec {
    fn drop(&mut self) {
        if let Some(parent) = self.0.parent() {
            let _ = std::fs::remove_dir_all(parent);
        }
    }
}
const SOURCE: &str = include_str!("fixtures/ordinary-cdot/CompositionFinal.tla");
const HOLD: &str = include_str!("fixtures/ordinary-cdot/hold.cfg");
const FAIL: &str = include_str!("fixtures/ordinary-cdot/fail.cfg");

/// The comparable observables of a report.
fn observed(report: &dive_api::CheckReport) -> serde_json::Value {
    let doc = report.to_json();
    serde_json::json!({"verdict": doc["verdict"], "property": doc["property"],
        "distinct": doc["statistics"]["distinct"], "generated": doc["statistics"]["generated"],
        "depth": doc["statistics"]["depth"], "exit": report.exit_code_for(dive_api::ExitConvention::Tlc),
        "validated": doc["counterexample"]["validation"]})
}

/// Core runs `--action-composition=tlc` with composition's TLA+ meaning
/// (D-022): the result of `--action-composition=tla`, reported as such.
fn assert_canonical(
    request: &CheckRequest,
) -> Result<dive_api::CheckReport, Box<dyn std::error::Error>> {
    let report = dive_api::check_file(request)?;
    let mut canonical = request.clone();
    canonical.action_composition = Some(ActionComposition::Tla);
    let expected = dive_api::check_file(&canonical)?;
    assert_eq!(observed(&report), observed(&expected));
    let options = &report.to_json()["options"];
    assert_eq!(options["action_composition"], "tla");
    assert_eq!(options["action_composition_requested"], "tlc");
    assert_eq!(options["profile"], "tlc+overrides");
    Ok(report)
}

#[test]
fn tlc_composition_runs_the_tla_meaning_with_tlc_verdicts_and_without_intermediates() -> TestResult
{
    let oracle: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/ordinary-cdot/oracle.json"))?;
    let cases = oracle["cases"].as_array().ok_or("primary cases")?;
    assert_eq!(cases.len(), 2);
    for case in cases {
        let holds = case["case"] == "hold";
        let spec = Spec::new(SOURCE, if holds { HOLD } else { FAIL })?;
        for workers in [1, 4] {
            // Pinned TLC: `hold` succeeds (2193) and `fail` violates `Fail`,
            // each after 2 distinct states at depth 2. TLC's generated count
            // includes the composition's intermediate states; Core's does not.
            let request = spec.request(workers);
            let report = assert_canonical(&request)?;
            let json = report.to_json();
            assert_eq!(json["verdict"], case["verdict"], "{json}");
            assert_eq!(json["statistics"]["distinct"], case["distinct"]);
            assert_eq!(json["statistics"]["depth"], case["depth"]);
            assert!(json["statistics"]["generated"].as_u64() < case["generated"].as_u64());
            if holds {
                assert!(json["counterexample"].is_null());
            } else {
                assert_eq!(json["property"], "Fail");
                assert_eq!(json["counterexample"]["validation"], "valid", "{json}");
            }
            let mut explicit = request;
            explicit.temporal_refusal = Some(refused::FINAL_SHORT.into());
            let direct = dive_api::check_file(&explicit)?;
            assert_eq!(direct.verdict(), "unsupported");
            assert_eq!(direct.exit_code(), 3);
        }
    }
    Ok(())
}

#[test]
fn composition_option_alone_keeps_the_result_of_a_spec_without_composition() -> TestResult {
    let source = "---- MODULE CompositionFinal ----\nEXTENDS Naturals\nVARIABLE x\nInit==x=0\nNext==x'=IF x<2 THEN x+1 ELSE x\nHold==[]<>(x<=2)\nFail==<>(x=3)\n====\n";
    for property in ["Hold", "Fail"] {
        let spec = Spec::new(
            source,
            &format!("INIT Init\nNEXT Next\nPROPERTY {property}\n"),
        )?;
        let request = spec.request(4);
        let mut plain = request.clone();
        plain.action_composition = None;
        let expected = observed(&dive_api::check_file(&plain)?);
        assert_eq!(
            expected["verdict"],
            if property == "Hold" {
                "success"
            } else {
                "liveness-violation"
            }
        );
        // Store, polynomial, sequential and deadlock settings keep the same
        // result as the request without a composition option.
        for change in 0..6 {
            let mut admitted = request.clone();
            match change {
                0 => {}
                1 => admitted.fp = Some(1),
                2 => admitted.sequential = true,
                3 => admitted.store = dive_api::Store::Exact,
                4 => admitted.no_deadlock = true,
                _ => admitted.compat_tlc = false,
            }
            let actual = dive_api::check_file(&admitted)?;
            assert_eq!(observed(&actual), expected, "{change}");
        }
    }
    Ok(())
}

#[test]
fn safety_roles_keep_single_startup_and_original_binding_priority() -> TestResult {
    let source = "---- MODULE CompositionFinal ----\nEXTENDS Naturals,TLC\nVARIABLE x\nBoot==Print(\"one-startup\",RandomElement(1..32))\nInit==x=RandomElement(1..32)\nNext==x'=IF x<Boot THEN x+1 ELSE x\nHold==[](x<=32)\n====\n";
    let spec = Spec::new(source, "INIT Init\nNEXT Next\nPROPERTY Hold\n")?;
    for seed in 0..4 {
        let mut request = spec.request(4);
        request.seed = Some(seed);
        let report = dive_api::check_file(&request)?;
        let json = report.to_json();
        assert_eq!(json["schema_version"], 4);
        // The composition option changes nothing here: Core refuses the
        // start-up draw read by Init either way, after one start-up print.
        let mut plain = request.clone();
        plain.action_composition = None;
        let expected = dive_api::check_file(&plain)?.to_json();
        assert_eq!(json["verdict"], expected["verdict"]);
        assert_eq!(json["message"], expected["message"]);
        refused::assert_refused(&json, report.exit_code(), "RandomElement in Init");
        let startups = json["output"]
            .as_array()
            .ok_or("output")?
            .iter()
            .filter(|line| line.to_string().contains("one-startup"))
            .count();
        assert_eq!(startups, 1, "{json}");
    }
    let missing = Spec::new(
        "---- MODULE CompositionFinal ----\nEXTENDS TLC\nCONSTANT C\nBoot==Print(\"must-not-start\",0)\nVARIABLE x\nInit==x=C\nNext==x'=x\nHold==<>(x=1)\n====\n",
        "INIT Init\nNEXT Next\nPROPERTY Hold\n",
    )?;
    let failure = dive_api::check_file(&missing.request(1))?;
    assert_eq!(failure.to_json()["schema_version"], 4);
    assert_eq!(failure.to_json()["output"], serde_json::json!([]));
    assert_ne!(failure.verdict(), "success");
    Ok(())
}

#[test]
fn composed_fairness_is_a_named_refusal() -> TestResult {
    let spec = Spec::new(&SOURCE.replace("WF_x(Fair)", "WF_x(Next)"), HOLD)?;
    let report = assert_canonical(&spec.request(1))?;
    refused::assert_refused(
        &report.to_json(),
        report.exit_code(),
        refused::TEMPORAL_FAILURE_REPORT,
    );
    Ok(())
}

#[test]
fn actual_primary_word_validates_tla_composition_and_refuses_tlc_accounting() -> TestResult {
    let oracle: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/ordinary-cdot/oracle.json"))?;
    let analysis = dive_sema::analyze_source(
        "CompositionFinal.tla",
        SOURCE,
        &dive_sema::Options::default(),
    );
    assert!(analysis.accepted());
    let ir = Arc::new(dive_ir::lower(&analysis)?);
    let cfg = dive_config::parse(FAIL).into_config().ok_or("cfg")?;
    for mode in [ActionComposition::Tlc, ActionComposition::Tla] {
        let mut options = dive_model::BindOptions::tlc();
        options.eval.action_composition = mode;
        let model = dive_model::bind(ir.clone(), &cfg, &options)?;
        let states = oracle["word"]["states"]
            .as_array()
            .ok_or("primary states")?
            .clone();
        assert_eq!(oracle["word"]["ending"], "stuttering");
        let mut document = TraceDoc::behavior(states)?.with_ending(dive_trace::Ending::Stuttering);
        document.properties = vec![
            oracle["word"]["property"]
                .as_str()
                .ok_or("property")?
                .into(),
        ];
        let validation = dive_trace::validate_doc(&model, &document, &[])
            .0
            .validation;
        if mode == ActionComposition::Tla {
            // FALSE -> TRUE follows First then Last; stuttering TRUE
            // satisfies WF_x(Fair) and violates the named []<>~x property.
            assert_eq!(validation, Validation::Valid);
        } else {
            assert_eq!(
                validation,
                Validation::Unsupported(format!(
                    "unsupported temporal validation: {}",
                    dive_trace::COMPOSITION_UNSUPPORTED
                ))
            );
        }
        document.states[1].insert("x".into(), false.into());
        let forged = dive_trace::validate_doc(&model, &document, &[])
            .0
            .validation;
        if mode == ActionComposition::Tla {
            assert!(matches!(forged, Validation::Invalid(_)));
        } else {
            assert_ne!(forged, Validation::Valid);
        }
        assert_eq!(model.evaluator.take_output(), [] as [String; 0]);
    }
    Ok(())
}
