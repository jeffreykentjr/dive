//! What the tests of valid specifications the symbolic strategies once
//! refused share: `conformance/corpus` models graded against their TLC
//! goldens, and inline models graded against Core.

#![allow(dead_code, reason = "each test binary uses part of this module")]

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

/// A test's result.
pub type Checked = Result<(), Box<dyn std::error::Error>>;
type Run = Result<(Status, Row), Box<dyn std::error::Error>>;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The module and the configuration of a model: `Name` for `Name/Name.cfg`,
/// `Folder/Name` for another configuration of the module `Folder`.
fn parts(name: &str) -> (&str, &str) {
    name.split_once('/').unwrap_or((name, name))
}

pub(crate) fn golden(
    corpus: &str,
    name: &str,
) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let (folder, name) = parts(name);
    let path = repository().join(format!(
        "conformance/golden/tlc-2026.10.06.014338/{corpus}/specifications/{folder}/{name}.cfg.json"
    ));
    let document: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path)?)?;
    Ok(document["result"].clone())
}

pub(crate) fn run(module: PathBuf, config: PathBuf, strategy: Strategy, compat_tlc: bool) -> Run {
    let mut request = CheckRequest::new(module, config, strategy);
    request.proof_key = ProofKey::None;
    request.compat_tlc = compat_tlc;
    answer(&request)
}

/// The last row of `request` and its status.
pub(crate) fn answer(request: &CheckRequest) -> Run {
    let mut rows = Vec::new();
    let outcome = symbolic::check(request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no row: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

pub(crate) fn check(corpus: &str, name: &str, strategy: Strategy, compat_tlc: bool) -> Run {
    let (module, config) = files(corpus, name);
    run(module, config, strategy, compat_tlc)
}

/// The module and the configuration file of a model.
pub(crate) fn files(corpus: &str, name: &str) -> (PathBuf, PathBuf) {
    let (module, name) = parts(name);
    let folder = repository().join(format!(
        "conformance/corpus/{corpus}/specifications/{module}"
    ));
    (
        folder.join(format!("{module}.tla")),
        folder.join(format!("{name}.cfg")),
    )
}

/// The path strategy with a bound past the depth of every model here.
pub(crate) fn paths() -> Strategy {
    Strategy::symbolic_path(vec![6], None, PathReceipt::default())
}

pub(crate) fn number(row: &Row, key: &str) -> Option<u64> {
    match row.get(key) {
        Some(Json::Int(value)) => u64::try_from(value.clone()).ok(),
        _ => None,
    }
}

/// Whether TLC reports a violated invariant or step property.
fn violated(expected: &serde_json::Value) -> bool {
    expected["verdict"] == "safety-violation" || expected["verdict"] == "action-property-violation"
}

/// The exhaustive search gives TLC's verdict, counts and depth in both
/// profiles. A violation is at the depth of TLC's trace.
pub fn search_matches_tlc(corpus: &str, names: &[&str]) -> Checked {
    for name in names {
        let expected = golden(corpus, name)?;
        for compat_tlc in [false, true] {
            let (status, row) = check(corpus, name, Strategy::Symbolic, compat_tlc)?;
            if violated(&expected) {
                assert_eq!(status, Status::Violation, "{name}: {row:?}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                let length = expected["trace"]["length"].as_u64();
                assert!(length.is_some(), "{name}: no trace in the golden");
                assert_eq!(number(&row, "depth"), length, "{name}: {row:?}");
                continue;
            }
            assert_eq!(expected["verdict"], "success", "{name}");
            assert_eq!(status, Status::Success, "{name}: {row:?}");
            for (ours, theirs) in [
                ("distinct", "distinct_states"),
                ("generated", "states_generated"),
                ("depth", "depth"),
            ] {
                assert_eq!(
                    number(&row, ours),
                    expected["counts"][theirs].as_u64(),
                    "{name} {ours}: {row:?}"
                );
            }
        }
    }
    Ok(())
}

/// The path strategy gives TLC's verdict.
pub fn paths_match_tlc(corpus: &str, names: &[&str]) -> Checked {
    for name in names {
        let expected = golden(corpus, name)?;
        let (status, row) = check(corpus, name, paths(), false)?;
        if violated(&expected) {
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            let steps = expected["trace"]["length"]
                .as_u64()
                .map(|states| states - 1);
            assert!(steps.is_some(), "{name}: no trace in the golden");
            assert_eq!(number(&row, "path_depth"), steps, "{name}: {row:?}");
        } else {
            assert_eq!(status, Status::Success, "{name}: {row:?}");
        }
    }
    Ok(())
}

/// An exact evaluation error carries Core's class and physical status.
/// A successor or action failure also carries a replayed word.
#[track_caller]
pub fn evaluation(status: Status, row: &Row, exit: u64, trace: bool) {
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(
        row.get("verdict").and_then(Json::as_str),
        Some("evaluation-error"),
        "{row:?}"
    );
    assert_eq!(number(row, "tlc_exit_status"), Some(exit), "{row:?}");
    assert!(
        row.get("error_class").and_then(Json::as_str).is_some(),
        "{row:?}"
    );
    if trace {
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::Bool(true)),
            "{row:?}"
        );
        assert!(row.get("trace").is_some() || row.get("trace_file").is_some());
    } else {
        assert_eq!(number(row, "depth"), Some(1));
        assert!(row.get("trace").is_none() && row.get("trace_file").is_none());
    }
}

/// Neither strategy reports success where TLC stops with an error.
pub fn errors_are_refused(corpus: &str, names: &[&str]) -> Checked {
    for name in names {
        assert_ne!(golden(corpus, name)?["verdict"], "success", "{name}");
        for strategy in [Strategy::Symbolic, paths()] {
            let (status, row) = check(corpus, name, strategy, false)?;
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        }
    }
    Ok(())
}

/// Core's verdict and the exhaustive search's result on an inline model.
pub fn inline(
    name: &str,
    module: &str,
    config: &str,
) -> Result<(serde_json::Value, Status, Row), Box<dyn std::error::Error>> {
    inline_with(name, &[], module, config)
}

/// [`inline`] beside the named modules that the model instantiates.
pub fn inline_with(
    name: &str,
    others: &[(&str, &str)],
    module: &str,
    config: &str,
) -> Result<(serde_json::Value, Status, Row), Box<dyn std::error::Error>> {
    inline_as(name, others, module, config, false)
}

/// [`inline`] in the profile that `compat_tlc` selects.
pub fn inline_in(
    name: &str,
    module: &str,
    config: &str,
    compat_tlc: bool,
) -> Result<(serde_json::Value, Status, Row), Box<dyn std::error::Error>> {
    inline_as(name, &[], module, config, compat_tlc)
}

fn inline_as(
    name: &str,
    others: &[(&str, &str)],
    module: &str,
    config: &str,
    compat_tlc: bool,
) -> Result<(serde_json::Value, Status, Row), Box<dyn std::error::Error>> {
    let folder = std::env::temp_dir().join(format!("dive-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let file = folder.join("Model.tla");
    let cfg = folder.join("Model.cfg");
    std::fs::write(&file, module)?;
    std::fs::write(&cfg, config)?;
    for (other, text) in others {
        std::fs::write(folder.join(format!("{other}.tla")), text)?;
    }
    let core = dive_api::check_file(&dive_api::CheckRequest {
        file: file.clone(),
        config: Some(cfg.clone()),
        workers: Some(1),
        compat_tlc,
        ..dive_api::CheckRequest::default()
    })?
    .to_json();
    let (status, row) = run(file, cfg, Strategy::Symbolic, compat_tlc)?;
    std::fs::remove_dir_all(&folder)?;
    Ok((core, status, row))
}

/// One strategy's result on an inline model.
pub fn strategy(name: &str, module: &str, config: &str, strategy: Strategy) -> Run {
    let folder = std::env::temp_dir().join(format!("dive-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder)?;
    let file = folder.join("Model.tla");
    let cfg = folder.join("Model.cfg");
    std::fs::write(&file, module)?;
    std::fs::write(&cfg, config)?;
    let answer = run(file, cfg, strategy, false)?;
    std::fs::remove_dir_all(&folder)?;
    Ok(answer)
}

/// An evaluation error with a word, including the layer and search counts
/// of the pinned diagnostic.
pub fn reached_error_matches_tlc(corpus: &str, name: &str) -> Checked {
    profile_error(corpus, name, &[false, true])
}

/// The pinned diagnostic under the default profile. The nominal TLC
/// profile cannot confirm this error and keeps its named refusal.
pub fn default_error_matches_tlc(corpus: &str, name: &str) -> Checked {
    profile_error(corpus, name, &[false])?;
    for strategy in [Strategy::Symbolic, paths(), Strategy::compiled(1)] {
        let (status, row) = check(corpus, name, strategy, true)?;
        assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
    }
    Ok(())
}

fn profile_error(corpus: &str, name: &str, profiles: &[bool]) -> Checked {
    let expected = golden(corpus, name)?;
    assert_eq!(expected["verdict"], "evaluation-error", "{name}");
    for &compat_tlc in profiles {
        for strategy in [Strategy::Symbolic, paths(), Strategy::compiled(1)] {
            let (status, row) = check(corpus, name, strategy, compat_tlc)?;
            evaluation(
                status,
                &row,
                expected["exit_code"].as_u64().ok_or("exit")?,
                true,
            );
            assert_eq!(
                row.get("error_class").and_then(Json::as_str),
                expected["error_class"].as_str(),
                "{name}: {row:?}"
            );
            assert_eq!(number(&row, "tlc_code"), expected["verdict_code"].as_u64());
            for (our, their) in [
                ("generated", "states_generated"),
                ("distinct", "distinct_states"),
                ("depth", "depth"),
            ] {
                assert_eq!(
                    number(&row, our),
                    expected["counts"][their].as_u64(),
                    "{name} {our}: {row:?}"
                );
            }
        }
    }
    Ok(())
}
