//! Recorded output of pinned TLC runs, packed or as one file per stream.
//!
//! `scripts/oracle_runs.py` packs a capture directory's `<run>.stdout`,
//! `.stderr`, `.exit` and `.command` files into `runs.json` or
//! `runs-<group>.json` beside them. Tests name the original path either way.

use std::collections::BTreeMap;
use std::io::{Error, ErrorKind, Result};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

/// Run name, then stream name, to the stream's lines with their newlines.
type Runs = BTreeMap<String, BTreeMap<String, Vec<String>>>;

/// The packed directories this process has read.
static PACKED: Mutex<BTreeMap<PathBuf, Arc<Runs>>> = Mutex::new(BTreeMap::new());

fn invalid(message: String) -> Error {
    Error::new(ErrorKind::InvalidData, message)
}

/// Every packed run of `dir`; empty when the directory is not packed.
fn packed(dir: &Path) -> Result<Arc<Runs>> {
    let mut cache = PACKED.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(runs) = cache.get(dir) {
        return Ok(Arc::clone(runs));
    }
    let mut runs = Runs::new();
    for entry in std::fs::read_dir(dir)? {
        let file = entry?.path();
        let is_packed = file
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(|name| name.strip_suffix(".json"))
            .is_some_and(|stem| stem == "runs" || stem.starts_with("runs-"));
        if !is_packed {
            continue;
        }
        let read: Runs = serde_json::from_str(&std::fs::read_to_string(&file)?)
            .map_err(|error| invalid(format!("{}: {error}", file.display())))?;
        for (name, streams) in read {
            if runs.insert(name.clone(), streams).is_some() {
                return Err(invalid(format!(
                    "{}: {name} is packed twice",
                    dir.display()
                )));
            }
        }
    }
    let runs = Arc::new(runs);
    cache.insert(dir.to_path_buf(), Arc::clone(&runs));
    Ok(runs)
}

/// The recorded stream `<dir>/<run>.<stream>`, byte for byte.
///
/// # Errors
///
/// When the stream was not recorded, or is recorded both packed and loose.
pub fn read_to_string(path: &Path) -> Result<String> {
    let dir = path.parent().unwrap_or(Path::new("."));
    let run = path.file_stem().and_then(|name| name.to_str());
    let stream = path.extension().and_then(|name| name.to_str());
    let (Some(run), Some(stream)) = (run, stream) else {
        return Err(invalid(format!("{}: not a stream", path.display())));
    };
    match packed(dir)?
        .get(run)
        .and_then(|streams| streams.get(stream))
    {
        Some(_) if path.exists() => Err(invalid(format!(
            "{}: recorded both packed and loose",
            path.display()
        ))),
        Some(lines) => Ok(lines.concat()),
        None => std::fs::read_to_string(path)
            .map_err(|error| Error::new(error.kind(), format!("{}: {error}", path.display()))),
    }
}
