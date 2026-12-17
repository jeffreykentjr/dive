//! EXCEPT's old value follows its lexical binding through a local operator.

use std::sync::Arc;

use dive_api::{CheckRequest, check_file};
use dive_trace::{Ending, Session, TraceDoc, Validation};
use serde_json::json;

const SOURCE: &str =
    include_str!("../../../conformance/corpus/except-lexical-at/specifications/AtLet/AtLet.tla");
const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT Other\n";

#[test]
fn local_operators_read_their_own_except_update() -> Result<(), Box<dyn std::error::Error>> {
    let lambda = SOURCE.replace(
        "Other == [f EXCEPT ![1] = LET G(n) == @ + n IN [g EXCEPT ![2] = G(@)][2]][1]",
        "Inside(G(_)) == [g EXCEPT ![2] = G(@)][2]\n\
         Other == [f EXCEPT ![1] = Inside(LAMBDA n : @ + n)][1]",
    );
    assert_ne!(SOURCE, lambda);
    let dir = std::env::temp_dir().join(format!("dive-lexical-except-at-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("AtLet.tla");
    let cfg = file.with_extension("cfg");
    std::fs::write(&cfg, CONFIG)?;
    let trace =
        TraceDoc::behavior(vec![json!({"x": 0})])?.with_ending(Ending::Invariant("Other".into()));
    for (kind, source) in [("LET", SOURCE), ("LAMBDA", &lambda)] {
        std::fs::write(&file, source)?;
        let analysis =
            dive_sema::analyze_source("AtLet.tla", source, &dive_sema::Options::default());
        assert!(analysis.accepted(), "{kind}: {:?}", analysis.diagnostics());
        let ir = Arc::new(dive_ir::lower(&analysis)?);
        let config = dive_config::parse(CONFIG).into_config().ok_or("config")?;
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(cfg.clone()),
                workers: Some(1),
                compat_tlc,
                ..CheckRequest::default()
            })?;
            let row = report.to_json();
            let options = if compat_tlc {
                dive_eval::Options::tlc()
            } else {
                dive_eval::Options::dive()
            };
            let session = Session::new(
                dive_model::Recipe::new(Arc::clone(&ir), config.clone(), options, false),
                None,
            );
            let validation = session.try_read(&trace)?.0.validation;
            if compat_tlc {
                assert_eq!(row["verdict"], "invariant-violation", "{kind}: {row}");
                assert_eq!(row["property"], "Other", "{kind}: {row}");
                assert_eq!(row["statistics"]["depth"], 1, "{kind}: {row}");
                assert_eq!(validation, Validation::Valid, "{kind}");
            } else {
                assert_eq!(row["verdict"], "success", "{kind}: {row}");
                assert_eq!(row["statistics"]["distinct"], 3, "{kind}: {row}");
                assert_eq!(row["statistics"]["generated"], 4, "{kind}: {row}");
                assert_eq!(row["statistics"]["depth"], 3, "{kind}: {row}");
                assert!(
                    matches!(validation, Validation::Invalid(_)),
                    "{kind}: {validation:?}"
                );
            }
        }
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}
