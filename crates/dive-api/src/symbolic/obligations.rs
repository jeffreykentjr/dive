//! Source obligations: the proof obligations of a named candidate, checked
//! on the finite relation of the source.
//!
//! [`source_obligations`] is the BDD backend of Sail's fresh-process
//! interface: it hashes the module and the configuration, runs a named
//! induction proof ([`dive_symbolic::named`]) with the bound source
//! re-exported before the result is published, and reports the proof or
//! why it is inconclusive as a `dive-source-obligations-v1` row.
//! [`named_induction`] is the same proof with
//! `check_named_induction.py`'s certificate options, for the
//! `named_induction` example.
//!
//! Ported from `scripts/symbolic/source_obligations.py` (the `bdd`
//! backend) and the `main` of `check_named_induction.py`.

use std::fs::File;
use std::io::{self, Read as _};
use std::path::{Component, Path, PathBuf};

use dive_symbolic::bdd::Manager;
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::named::{self, Cache, Question};
use dive_symbolic::pyjson::{self, Style};
use dive_symbolic::seal::{CacheFile, MAX_CACHE_BYTES};
use dive_symbolic::{Error, Json, Row, formats, predicate, pyrepr};

use super::budget;
use super::files;
use super::keyfile;
use super::request::{ObligationRequest, Status};
use super::{ExportError, InputFormat, Profile, Revision, SymbolicInput, export_revision};

/// The largest named-induction certificate `--verify` reads.
const MAX_CERTIFICATE: usize = 1 << 20;

/// Refusal: the certificate to verify is larger than [`MAX_CERTIFICATE`].
const OVERSIZE: &str = "oversize named induction certificate";
/// Refusal: the certificate was made for other bytes.
const OTHER_INPUT: &str = "certificate belongs to a different source or configuration";
/// Refusal: the certificate does not say what the proof found.
const DIFFERS: &str = "certificate differs from independently checked obligations";
/// Refusal: the bound source or the configuration changed while the proof ran.
const CHANGED_DURING: &str = "bound source closure or CFG changed during induction";
/// Refusal: the module or the configuration changed while the proof ran.
const CHANGED_FILES: &str = "module or configuration changed during the proof";
/// Refusal: the obligation cache is one of the inputs.
const ALIASED: &str = "source obligation receipt aliases an input";
/// Refusal: a BDD proof needs all three names.
const NAMES: &str = "BDD induction requires a layout, candidate and property";
/// The prefix of an exporter refusal.
const FRONTEND: &str = "Dive frontend: ";
/// Refusal: the certificate starts with a UTF-8 byte order mark, which
/// Python's `json.loads` refuses after `read_text()`.
const BOM: &str = "Unexpected UTF-8 BOM (decode using utf-8-sig): line 1 column 1 (char 0)";
/// The prefix the predicate reader gives a document that is not JSON.
const UNREADABLE: &str = "unreadable predicate file: ";

/// A named-induction proof with `check_named_induction.py`'s options: a
/// test seam for the `named_induction` example, not a stable interface.
#[doc(hidden)]
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct NamedInduction {
    /// The module, configuration, names, cache and budget.
    pub request: ObligationRequest,
    /// Where to publish the certificate (`--save`).
    pub save: Option<PathBuf>,
    /// A certificate the proof must reproduce (`--verify`).
    pub verify: Option<PathBuf>,
    /// Whether to export the source again before publishing (`--rebind`;
    /// implied by an obligation cache).
    pub rebind: bool,
}

impl NamedInduction {
    /// The proof of `request`, with no certificate options.
    #[must_use]
    pub fn new(request: ObligationRequest) -> Self {
        Self {
            request,
            save: None,
            verify: None,
            rebind: false,
        }
    }
}

/// Runs `run` and returns its status and the line
/// `check_named_induction.py` prints: `{"result": "proved", <certificate>,
/// "reuse": {...}}` with [`Status::Success`], or `{"result":
/// "inconclusive", "reason": ...}` with [`Status::Unsupported`].
#[doc(hidden)]
#[must_use]
pub fn named_induction(run: &NamedInduction) -> (Status, Row) {
    match on_engine_stack(|| prove(run)).and_then(|proved| proved) {
        Ok(row) => (Status::Success, row),
        Err(error) => {
            let mut row = Row::new();
            row.insert("result", "inconclusive")
                .insert("reason", error.to_string());
            (Status::Unsupported, row)
        }
    }
}

/// The `dive-source-obligations-v1` report of `request`. A refusal or a
/// failure is a report too: `result` is `proved` or `inconclusive`, and
/// `retained` counts the obligations and action groups an authenticated
/// obligation cache answered.
///
/// ```
/// use dive_api::symbolic::{self, ObligationRequest, Revision};
///
/// let request = ObligationRequest::new(Revision::new("Spec.tla", "Spec.cfg"));
/// let report = symbolic::source_obligations(&request);
/// assert_eq!(
///     report.dumps().ok().as_deref(),
///     Some(concat!(
///         r#"{"format": "dive-source-obligations-v1", "backend": "bdd", "result": "inconclusive", "#,
///         r#""retained": 0, "reason": "BDD induction requires a layout, candidate and property"}"#
///     ))
/// );
/// ```
#[must_use]
pub fn source_obligations(request: &ObligationRequest) -> Row {
    let mut row = Row::new();
    row.insert("format", formats::SOURCE_OBLIGATIONS)
        .insert("backend", "bdd");
    match obligations(request, &mut row) {
        Ok(proof) => {
            let mut proof = proof.to_json();
            let reuse = match &mut proof {
                Json::Object(members) => members.remove(&"reuse".to_owned()),
                _ => None,
            }
            .unwrap_or_else(|| Json::object::<&str>([]));
            let count = |name: &str| {
                reuse
                    .get(name)
                    .and_then(Json::as_int)
                    .cloned()
                    .unwrap_or_default()
            };
            let retained = count("retained") + count("retained_groups");
            row.insert("result", "proved")
                .insert("retained", retained)
                .insert("reuse", reuse)
                .insert("proof", proof);
        }
        Err(error) => {
            row.insert("result", "inconclusive")
                .insert("retained", 0_u64)
                .insert("reason", error.to_string());
        }
    }
    row
}

/// `source_obligations.py`'s `main` after the arguments: the hashes, the
/// alias rule, the proof and the check that the files did not change.
fn obligations(request: &ObligationRequest, row: &mut Row) -> Result<Row, Error> {
    if request.layout.is_none() || request.candidate.is_none() || request.property.is_none() {
        return Err(Error::refusal(NAMES));
    }
    let files = [
        absolute(&request.revision.module),
        absolute(&request.revision.config),
    ];
    let hash = |path: &Path| read(path).map(|bytes| formats::digest(&bytes));
    let config = || configuration(&request.revision).map(|bytes| formats::digest(&bytes));
    let before = [hash(&files[0])?, config()?];
    row.insert("module_sha256", before[0].as_str())
        .insert("config_sha256", before[1].as_str());
    if let Some(cache) = &request.obligation_cache {
        let receipt = resolve(cache);
        for input in &files {
            if resolve(input) == receipt {
                return Err(Error::refusal(ALIASED));
            }
        }
    }
    let mut run = NamedInduction::new(request.clone());
    run.request.revision.module.clone_from(&files[0]);
    run.request.revision.config.clone_from(&files[1]);
    run.rebind = true;
    let (status, proof) = named_induction(&run);
    if [hash(&files[0])?, config()?] != before {
        return Err(Error::refusal(CHANGED_FILES));
    }
    if matches!(status, Status::Success) {
        return Ok(proof);
    }
    let reason = proof
        .get("reason")
        .and_then(Json::as_str)
        .unwrap_or("undischarged original source obligation");
    Err(Error::refusal(reason))
}

/// The proof of `run`, on the engine stack.
fn prove(run: &NamedInduction) -> Result<Row, Error> {
    let request = &run.request;
    let (Some(layout), Some(candidate), Some(property)) = (
        request.layout.as_deref(),
        request.candidate.as_deref(),
        request.property.as_deref(),
    ) else {
        return Err(Error::refusal(NAMES));
    };
    let question = Question {
        layout,
        candidate,
        property,
    };
    let watch = budget::limits(&request.budget)?;
    let module = &request.revision.module;
    let input = export(&request.revision, request.profile)?;
    let config_sha256 = formats::digest(&configuration(&request.revision)?);
    let input_sha256 = named::input_sha256(&input)?;
    let old = match &run.verify {
        Some(path) => Some(certificate(path, &input_sha256, &config_sha256)?),
        None => None,
    };
    let key = match &request.obligation_cache {
        Some(_) => keyfile::proof_key(&request.proof_key)?,
        None => None,
    };
    let lineage = module
        .file_stem()
        .map(|stem| stem.to_string_lossy().into_owned())
        .unwrap_or_default();
    let bytes = match (&key, &request.obligation_cache) {
        (Some(_), Some(path)) => Some(read_cache(path)),
        _ => None,
    };
    let file = match &bytes {
        Some(Ok(bytes)) => CacheFile::Bytes(bytes),
        Some(Err(error)) if error.kind() != io::ErrorKind::NotFound => CacheFile::Unreadable,
        _ => CacheFile::Missing,
    };
    let cache = key.as_deref().map(|key| Cache {
        key,
        lineage: &lineage,
        config_sha256: &config_sha256,
        file,
    });
    let proof = Manager::new(watch.limits())
        .and_then(|mut manager| {
            named::prove(
                &mut manager,
                &input,
                &question,
                cache.as_ref(),
                watch.limits(),
            )
        })
        .map_err(|error| watch.reason(error))?;
    // Resolve imports again before publishing any result or receipt. A
    // root file hash alone cannot detect a revision to an EXTENDS
    // dependency.
    if request.obligation_cache.is_some() || run.rebind {
        let same = export(&request.revision, request.profile)
            .and_then(|again| named::input_sha256(&again))
            .is_ok_and(|again| again == input_sha256);
        require(
            same && formats::digest(&configuration(&request.revision)?) == config_sha256,
            CHANGED_DURING,
        )?;
    }
    let mut certificate = proof.certificate;
    certificate.insert("config_sha256", config_sha256.as_str());
    if let Some(old) = old {
        require(
            named::canonical(&old)? == named::canonical(&certificate.to_json())?,
            DIFFERS,
        )?;
    }
    if let Some(path) = &run.save {
        let mut text = pyjson::dumps_with(&certificate.to_json(), Style::SORTED)?;
        text.push('\n');
        files::write_atomic(path, text.as_bytes())
            .map_err(|error| Error::refusal(os_error(&error, path)))?;
    }
    if let (Some(path), Some(bytes)) = (&request.obligation_cache, &proof.cache.file) {
        // The proof stands without the file.
        let _ = files::write_atomic(path, bytes);
    }
    let mut row = Row::new();
    row.insert("result", "proved");
    for (name, value) in certificate.iter() {
        row.insert(name, value.clone());
    }
    row.insert("reuse", proof.cache.reuse.to_json());
    Ok(row)
}

/// The configuration of `revision` as it is bound, which is what its digest
/// covers.
fn configuration(revision: &Revision) -> Result<Vec<u8>, Error> {
    if revision.predicates.is_empty() {
        return read(&revision.config);
    }
    revision
        .config_bytes()
        .map_err(|error| Error::refusal(os_error(&error, &revision.config)))
}

fn require(condition: bool, reason: &str) -> Result<(), Error> {
    if condition {
        Ok(())
    } else {
        Err(Error::refusal(reason))
    }
}

/// The document of the module and configuration, or the exporter's refusal.
fn export(revision: &Revision, profile: Profile) -> Result<SymbolicInput, Error> {
    export_revision(revision, InputFormat::Safety, profile)
        .map_err(|error: ExportError| Error::refusal(format!("{FRONTEND}{}", error.message())))
}

/// The first bytes of the cache file at `path`: all of it, or one more
/// than [`MAX_CACHE_BYTES`], which the cache then calls incompatible.
fn read_cache(path: &Path) -> io::Result<Vec<u8>> {
    let cap = u64::try_from(MAX_CACHE_BYTES)
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    let mut bytes = Vec::new();
    File::open(path)?.take(cap).read_to_end(&mut bytes)?;
    Ok(bytes)
}

/// The bytes of `path`, or Python's `OSError` text.
fn read(path: &Path) -> Result<Vec<u8>, Error> {
    std::fs::read(path).map_err(|error| Error::refusal(os_error(&error, path)))
}

/// The certificate at `path`, when it was made for these bytes.
fn certificate(path: &Path, input_sha256: &str, config_sha256: &str) -> Result<Json, Error> {
    let size = std::fs::metadata(path)
        .map_err(|error| Error::refusal(os_error(&error, path)))?
        .len();
    require(
        usize::try_from(size).is_ok_and(|size| size <= MAX_CERTIFICATE),
        OVERSIZE,
    )?;
    let bytes = files::read_capped(path, MAX_CERTIFICATE)
        .map_err(|error| Error::refusal(os_error(&error, path)))?
        .ok_or_else(|| Error::refusal(OVERSIZE))?;
    require(!bytes.starts_with(b"\xef\xbb\xbf"), BOM)?;
    let old = predicate::read(&bytes).map_err(|error| match error {
        Error::Refusal(text) => Error::refusal(format!(
            "unreadable named induction certificate: {}",
            text.strip_prefix(UNREADABLE).unwrap_or(&text)
        )),
        other => other,
    })?;
    let bound = matches!(old, Json::Object(_))
        && old.get("input_sha256").and_then(Json::as_str) == Some(input_sha256)
        && old.get("config_sha256").and_then(Json::as_str) == Some(config_sha256);
    require(bound, OTHER_INPUT)?;
    Ok(old)
}

/// `Path.absolute()`: the path joined to the working directory, not
/// normalized.
fn absolute(path: &Path) -> PathBuf {
    if path.is_absolute() {
        return path.to_path_buf();
    }
    std::env::current_dir().map_or_else(|_| path.to_path_buf(), |cwd| cwd.join(path))
}

/// `Path.resolve()` for the alias rule (`os.path.realpath`, not strict):
/// each existing prefix is canonicalized, a missing component is kept as
/// written, and `..` drops the component before it, even a missing one.
fn resolve(path: &Path) -> PathBuf {
    let mut resolved = PathBuf::new();
    for component in absolute(path).components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                resolved.pop();
            }
            Component::Normal(name) => {
                let next = resolved.join(name);
                resolved = std::fs::canonicalize(&next).unwrap_or(next);
            }
            Component::RootDir | Component::Prefix(_) => resolved.push(component),
        }
    }
    resolved
}

/// `str(OSError)` for an error on `path`: `[Errno 2] No such file or
/// directory: 'p.json'`. An error without an errno keeps Rust's text.
fn os_error(error: &io::Error, path: &Path) -> String {
    let text = error.to_string();
    let Some(code) = error.raw_os_error() else {
        return text;
    };
    let suffix = format!(" (os error {code})");
    let Some(message) = text.strip_suffix(&suffix) else {
        return text;
    };
    match pyrepr::str_repr(&path.to_string_lossy()) {
        Ok(name) => format!("[Errno {code}] {message}: {name}"),
        Err(_) => text,
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::os_error;

    #[test]
    fn os_errors_read_as_python_words_them() {
        let missing = std::io::Error::from_raw_os_error(2);
        assert_eq!(
            os_error(&missing, Path::new("c.json")),
            "[Errno 2] No such file or directory: 'c.json'"
        );
    }
}
