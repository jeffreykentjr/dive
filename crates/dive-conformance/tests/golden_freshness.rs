//! Every in-repository corpus has goldens generated from its current files.

use std::path::{Path, PathBuf};

use dive_conformance::config::Config;
use dive_conformance::corpus::tree_digest;
use serde_json::Value;

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// The goldens under `dir` that record a corpus identity other than `digest`,
/// and the number of goldens read.
fn stale(dir: &Path, digest: &str) -> Result<(Vec<PathBuf>, usize), Box<dyn std::error::Error>> {
    let (mut old, mut read) = (Vec::new(), 0);
    let mut todo = vec![dir.to_path_buf()];
    while let Some(dir) = todo.pop() {
        for entry in std::fs::read_dir(dir)? {
            let path = entry?.path();
            if path.is_dir() {
                todo.push(path);
            } else if path.extension().is_some_and(|e| e == "json") {
                let golden: Value = serde_json::from_slice(&std::fs::read(&path)?)?;
                read += 1;
                if golden["provenance"]["corpus_commit"] != digest {
                    old.push(path);
                }
            }
        }
    }
    Ok((old, read))
}

#[test]
fn in_repository_goldens_match_the_corpus_files() -> TestResult {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let config = Config::load(&root)?;
    let oracles = std::fs::read_dir(root.join("conformance/golden"))?
        .map(|entry| entry.map(|e| e.path()))
        .collect::<Result<Vec<_>, _>>()?;
    let mut failures = Vec::new();
    for corpus in &config.corpora.corpus {
        let Some(path) = &corpus.path else { continue };
        let digest = tree_digest(&root.join(path))?;
        let mut found = 0;
        for dir in oracles.iter().map(|o| o.join(&corpus.id)) {
            if !dir.is_dir() {
                continue;
            }
            let (old, read) = stale(&dir, &digest)?;
            found += read;
            if !old.is_empty() {
                failures.push(format!("{}: {} stale goldens", corpus.id, old.len()));
            }
            // The check can fail: no golden records a made-up identity.
            assert_eq!(stale(&dir, "sha256:none")?.0.len(), read);
        }
        if found == 0 {
            failures.push(format!("{}: no goldens", corpus.id));
        }
    }
    assert!(
        failures.is_empty(),
        "regenerate with `dive-conformance golden generate --corpus <id> --tier all \
         --reason <text>`: {failures:#?}"
    );
    Ok(())
}
