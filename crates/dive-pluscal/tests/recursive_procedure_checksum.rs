//! Real generated-body checksum controls; procedure-header alias emulation is retired.
#[path = "support/bundle.rs"]
mod bundle;

use dive_pluscal::{
    Code, FairnessOption, TranslationOptions, algorithm_checksum_at,
    rewrite::{RewriteOptions, select_rewrite, translation_checksum},
    translate_at,
};
use std::path::Path;

#[test]
fn genuine_primary_inputs_keep_generated_body_crc_and_source_failures()
-> Result<(), Box<dyn std::error::Error>> {
    let base =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/recursive-procedure-checksum");
    let manifest: serde_json::Value =
        serde_json::from_str(&bundle::read_to_string(base.join("primary/manifest.json"))?)?;
    let rows = manifest["rows"].as_array().ok_or("rows")?;
    assert_eq!(rows.len(), 162);
    let fixture_root = base.parent().ok_or("fixture root")?;
    let lineage: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(
        fixture_root.join("procedure-input-lineage.json"),
    )?)?;
    let declared = &lineage["families"]["recursive-procedure-checksum"];
    let folders = declared["input_folders"]
        .as_array()
        .ok_or("input folders")?;
    let unavailable = lineage["unavailable_ids"]
        .as_array()
        .ok_or("unavailable ids")?;
    let mut exercised = 0usize;
    let mut unexercised = 0usize;
    let mut historical_successes = 0usize;
    for row in rows {
        let id = row["id"].as_str().ok_or("id")?;
        let candidates = folders
            .iter()
            .map(|folder| {
                folder
                    .as_str()
                    .map(|name| fixture_root.join(name).join(format!("cases/{id}.tla")))
                    .ok_or("invalid fixture folder")
            })
            .collect::<Result<Vec<_>, _>>()?;
        if unavailable
            .iter()
            .any(|missing| missing.as_str() == Some(id))
        {
            assert!(
                candidates
                    .iter()
                    .all(|path| bundle::read_to_string(path).is_err()),
                "{id}: recovered inputs must be exercised"
            );
            unexercised += 1;
            historical_successes +=
                usize::from(row["translated"] == true && row["reference_errors"] == false);
            continue; // Historical primary fact only; no native pass/refusal/coverage.
        }
        let source_path = candidates
            .iter()
            .find(|path| bundle::read_to_string(path).is_ok())
            .ok_or("missing genuine source")?;
        let source = bundle::read_to_string(source_path)?;
        exercised += 1;
        check_primary_generation(row, id, &source)?;
    }
    assert_eq!(
        exercised,
        usize::try_from(declared["available"].as_u64().ok_or("available count")?)?
    );
    assert_eq!(
        unexercised,
        usize::try_from(
            declared["unexercised"]
                .as_u64()
                .ok_or("unexercised count")?
        )?
    );
    assert_eq!(historical_successes, 14);
    Ok(())
}

fn check_primary_generation(
    row: &serde_json::Value,
    id: &str,
    source: &str,
) -> Result<(), Box<dyn std::error::Error>> {
    let selection = select_rewrite(source, &RewriteOptions::default())?;
    let fairness = match row["flags"][0].as_str() {
        Some("-wf") => FairnessOption::Weak,
        Some("-sf") => FairnessOption::Strong,
        Some("-nof") => FairnessOption::None,
        Some("-wfNext") => FairnessOption::Next,
        _ => FairnessOption::Declared,
    };
    if row["flags"][0] == "-fair" {
        // This retained primary is an invalid CLI flag, not a source failure.
        assert_eq!(row["translated"], false);
        assert_eq!(row["reference_errors"], true);
        return Ok(());
    }
    let options = TranslationOptions {
        fairness,
        insert_missing_labels: row["flags"][0] == "-label",
        ..TranslationOptions::default()
    };
    let translated = translate_at(
        source,
        selection.algorithm.start..selection.algorithm.end,
        &options,
    );
    if row["translated"] == true && row["reference_errors"] == false {
        match translated {
            Ok(body) => assert_eq!(
                translation_checksum(&body.tla),
                row["header"][1],
                "{id}: real body CRC remains exact even when primary SANY rejects",
            ),
            Err(error) => {
                assert_ne!(
                    row["sany"]["accepted"], true,
                    "{id}: a valid primary artifact must produce its exact body: {error}"
                );
                assert!(
                    matches!(
                        error.diagnostic.code,
                        Code::Unsupported
                            | Code::Lexical
                            | Code::Syntax
                            | Code::Expression
                            | Code::Label
                    ),
                    "{id}: invalid primary must have a named source refusal, not a bug or quota failure: {error}"
                );
                // Invalid primary module; no native body/AST/artifact agreement credit.
            }
        }
    } else {
        assert!(
            translated.is_err(),
            "{id}: preserve actual primary source failure"
        );
    }
    Ok(())
}

#[test]
fn exact_procedure_crc_is_unavailable_without_guessing() -> Result<(), Box<dyn std::error::Error>> {
    let source = &bundle::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/recursive-procedure-checksum/cases/RecursiveHeader_P_mutual_local.tla"
    ))?;
    let selection = select_rewrite(source, &RewriteOptions::default())?;
    for debug in [false, true] {
        let options = TranslationOptions {
            debug,
            ..TranslationOptions::default()
        };
        let error = algorithm_checksum_at(
            source,
            selection.algorithm.start..selection.algorithm.end,
            &options,
        )
        .err()
        .ok_or("procedure CRC must not be invented")?;
        assert_eq!(error.diagnostic.code, Code::Unsupported);
        assert!(
            error
                .diagnostic
                .message
                .contains("procedure AST checksum is unavailable")
        );
        assert!(
            translate_at(
                source,
                selection.algorithm.start..selection.algorithm.end,
                &options
            )
            .is_ok()
        );
    }
    Ok(())
}

#[test]
fn generation_output_limits_remain_errors_without_partial_body()
-> Result<(), Box<dyn std::error::Error>> {
    let source = &bundle::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/recursive-procedure-checksum/cases/RecursiveHeader_P_mutual_local.tla"
    ))?;
    let selection = select_rewrite(source, &RewriteOptions::default())?;
    let region = selection.algorithm.start..selection.algorithm.end;
    let baseline = translate_at(source, region.clone(), &TranslationOptions::default())?;
    for max_output_bytes in [0, 1, baseline.tla.len() - 1] {
        let options = TranslationOptions {
            max_output_bytes,
            ..TranslationOptions::default()
        };
        assert!(
            translate_at(source, region.clone(), &options)
                .is_err_and(|error| error.diagnostic.code == Code::Resource)
        );
    }
    Ok(())
}
