//! An untyped model value cannot be an integer index or field name (D-070).

use std::sync::Arc;

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};
use dive_trace::{Ending, Session, TraceDoc, Validation};
use serde_json::json;

type Checked = Result<(), Box<dyn std::error::Error>>;

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT m1 = m1\n";

#[test]
fn an_untyped_key_misses_a_dense_function_in_the_default_profile() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-model-index-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Index.tla");
    let config = file.with_extension("cfg");
    std::fs::write(&config, CONFIG)?;
    for (base, compat_verdict) in [
        ("<<x, x>>", "evaluation-error"),
        (r"[i \in 1..2 |-> x]", "evaluation-error"),
        // In TLC mode replay cannot confirm Core's error on this interval.
        (r"[i \in 2..3 |-> x]", "unsupported"),
        (r"[i \in {1, 3} |-> x]", "success"),
    ] {
        let source = format!(
            r"---- MODULE Index ----
EXTENDS Naturals
CONSTANT m1
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
F == {base}
Inv == [F EXCEPT ![m1] = 2] = F
====
"
        );
        std::fs::write(&file, &source)?;
        for compat_tlc in [false, true] {
            let request = CheckRequest {
                file: file.clone(),
                config: Some(config.clone()),
                compat_tlc,
                workers: Some(1),
                ..CheckRequest::default()
            };
            let report = check_file_core_opts(&request, "")?;
            let row = report.to_json();
            let expected = if compat_tlc {
                compat_verdict
            } else {
                "success"
            };
            assert_eq!(row["verdict"], expected, "{base}: {row}");
            if expected == "evaluation-error" {
                assert_eq!(report.exit_code_for(ExitConvention::Tlc), 75);
            }
            if expected == "success" {
                assert_eq!(row["statistics"]["distinct"], 2, "{base}: {row}");
            }
        }
        let mutant = source.replace("] = F", "] /= F");
        std::fs::write(&file, &mutant)?;
        let request = CheckRequest {
            file: file.clone(),
            config: Some(config.clone()),
            workers: Some(1),
            ..CheckRequest::default()
        };
        let row = check_file_core_opts(&request, "")?.to_json();
        assert_eq!(row["verdict"], "invariant-violation", "{base}: {row}");
        assert_eq!(row["property"], "Inv");
        let analysis =
            dive_sema::analyze_source("Index.tla", &mutant, &dive_sema::Options::default());
        let ir = Arc::new(dive_ir::lower(&analysis)?);
        let cfg = dive_config::parse(CONFIG).into_config().ok_or("config")?;
        let session = Session::new(
            dive_model::Recipe::new(ir, cfg, dive_eval::Options::dive(), false),
            None,
        );
        let trace =
            TraceDoc::behavior(vec![json!({"x": 0})])?.with_ending(Ending::Invariant("Inv".into()));
        let validation = session.try_read(&trace)?.0.validation;
        assert_eq!(validation, Validation::Valid, "{base}");
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

/// Independent replay must also leave records unchanged, including when
/// evaluating the right-hand side of the missing update would fail.
#[test]
fn replay_skips_a_missing_record_field_but_keeps_the_type_check() -> Checked {
    use dive_api::trace::{SpecModel, TraceOptions};

    let dir = std::env::temp_dir().join(format!("dive-record-key-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("RecordKey.tla");
    let config = file.with_extension("cfg");
    std::fs::write(&config, CONFIG)?;
    for (base, key) in [("[a |-> x]", "![m1]"), ("<<[a |-> x]>>", "![1][m1]")] {
        let source = format!(
            r"---- MODULE RecordKey ----
EXTENDS Naturals
CONSTANT m1
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
F == {base}
Inv == [F EXCEPT {key} = 1 \div (x - x)] # F
====
"
        );
        std::fs::write(&file, &source)?;
        for compat_tlc in [false, true] {
            let request = CheckRequest {
                file: file.clone(),
                config: Some(config.clone()),
                compat_tlc,
                workers: Some(1),
                ..CheckRequest::default()
            };
            let checked = check_file_core_opts(&request, "")?;
            let row = checked.to_json();
            assert_eq!(checked.exit_code_for(ExitConvention::Tlc), 12, "{row}");
            assert_eq!(row["property"], "Inv");
            let trace = TraceDoc::from_json(&row["counterexample"]["trace"])?;
            let options = TraceOptions {
                compat_tlc,
                ..TraceOptions::default()
            };
            let model = SpecModel::from_source("RecordKey.tla", &source, CONFIG, &options)?;
            assert_eq!(model.validate(&trace).validation, Validation::Valid);
            let mutant = TraceDoc::behavior(vec![json!({"x": 2})])?
                .with_ending(Ending::Invariant("Inv".into()));
            assert!(matches!(
                model.validate(&mutant).validation,
                Validation::Invalid(_)
            ));
            let typed = CONFIG.replace("m1 = m1", "m1 = M_x");
            std::fs::write(&config, &typed)?;
            let typed_check = check_file_core_opts(&request, "")?;
            std::fs::write(&config, CONFIG)?;
            let row = typed_check.to_json();
            if compat_tlc {
                assert_eq!(typed_check.exit_code_for(ExitConvention::Tlc), 3, "{row}");
                assert_eq!(row["verdict"], "unsupported");
                assert!(row["message"].as_str().is_some_and(|message| {
                    message.contains("membership test of a typed model value")
                }));
            } else {
                assert_eq!(typed_check.exit_code_for(ExitConvention::Tlc), 75, "{row}");
                assert_eq!(row["verdict"], "evaluation-error");
            }
            let model = SpecModel::from_source("RecordKey.tla", &source, &typed, &options)?;
            let validation = model.validate(&trace).validation;
            assert!(
                matches!(&validation, Validation::Invalid(f) if f.detail.contains("non-string argument")),
                "{validation:?}"
            );
        }
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
