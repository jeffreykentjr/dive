//! An untyped model value cannot be an integer index (D-070).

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
