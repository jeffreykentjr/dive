//! The files of a check: capped reads, atomic publication and the rule
//! that outputs and checked inputs are separate paths.
//!
//! Ported from `scripts/symbolic/induction.py` (`MAX_BYTES`, `write_atomic`,
//! `read`) and the path rule of `check.py`.

use std::collections::HashMap;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use dive_symbolic::Error;

use super::request::{CheckRequest, Strategy, UsageError};

/// The largest predicate, trace or certificate file a check reads or
/// writes: 16 MiB.
pub(super) const MAX_BYTES: usize = 16 << 20;

/// The refusal of a predicate file larger than [`MAX_BYTES`].
pub(super) const TOO_LARGE: &str = "predicate exceeds the file limit";

/// The bytes of `path` when it holds at most `limit` bytes. At most one
/// byte more than `limit` is ever read, so an oversized file is never read
/// whole.
///
/// `Ok(None)` when the file is larger than `limit`; the caller words that.
pub(super) fn read_capped(path: &Path, limit: usize) -> io::Result<Option<Vec<u8>>> {
    let file = File::open(path)?;
    let cap = u64::try_from(limit).unwrap_or(u64::MAX).saturating_add(1);
    let mut bytes = Vec::new();
    file.take(cap).read_to_end(&mut bytes)?;
    Ok((bytes.len() <= limit).then_some(bytes))
}

/// The JSON document in `path`, read as `induction.read` reads a predicate:
/// at most [`MAX_BYTES`], refused by name when larger.
///
/// # Errors
///
/// [`TOO_LARGE`] for an oversized file, [`TOO_DEEP`] for one nested deeper
/// than [`MAX_DEPTH`], and the reason for a file that cannot be read or is
/// not JSON, as a refusal.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the predicate and finite-induction slices read with it"
    )
)]
pub(super) fn read_json(path: &Path) -> Result<serde_json::Value, Error> {
    let bytes = read_capped(path, MAX_BYTES)
        .map_err(|error| Error::refusal(error.to_string()))?
        .ok_or_else(|| Error::refusal(TOO_LARGE))?;
    parse_json(&bytes)
}

/// The deepest nesting of arrays and objects [`parse_json`] reads. Python's
/// `json.loads` stops near its recursion limit, 1000; `serde_json` stops at
/// 128, which a set of sets nested 63 deep already passes.
pub(super) const MAX_DEPTH: usize = 1000;

/// The refusal of a document nested deeper than [`MAX_DEPTH`].
pub(super) const TOO_DEEP: &str = "JSON document nests deeper than 1000 levels";

/// The refusal of an integer token beyond 64 bits, which `serde_json`
/// would read as a float.
pub(super) const WIDE_INTEGER: &str = "JSON integer beyond 64 bits";

/// The UTF-8 byte order mark `json.loads` skips at the start of bytes.
const BOM: char = '\u{feff}';

/// `bytes` as JSON, nested at most [`MAX_DEPTH`] deep. The structure is
/// read here and each string and number by `serde_json`, so only the depth
/// bound differs from `serde_json::from_slice`.
///
/// As `json.loads` reads bytes, a leading UTF-8 byte order mark is skipped
/// and `-0` is the integer 0. UTF-16 and UTF-32 text, `NaN`, `Infinity` and
/// lone surrogates, which `json.loads` also reads, are refused.
///
/// # Errors
///
/// [`TOO_DEEP`] beyond the bound, [`WIDE_INTEGER`] for an integer token
/// beyond 64 bits, and the position of anything that is not JSON, as
/// refusals.
pub(super) fn parse_json(bytes: &[u8]) -> Result<serde_json::Value, Error> {
    let text = std::str::from_utf8(bytes)
        .map_err(|error| Error::refusal(format!("JSON document is not UTF-8: {error}")))?;
    let at = if text.starts_with(BOM) {
        BOM.len_utf8()
    } else {
        0
    };
    let mut reader = JsonReader { text, at };
    let value = reader.document()?;
    reader.space();
    if reader.at == text.len() {
        Ok(value)
    } else {
        Err(reader.invalid())
    }
}

/// A cursor over JSON text.
struct JsonReader<'a> {
    text: &'a str,
    at: usize,
}

impl JsonReader<'_> {
    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    fn space(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.at += 1;
        }
    }

    fn invalid(&self) -> Error {
        Error::refusal(format!("invalid JSON at byte {}", self.at))
    }

    fn expect(&mut self, byte: u8) -> Result<(), Error> {
        self.space();
        if self.peek() == Some(byte) {
            self.at += 1;
            Ok(())
        } else {
            Err(self.invalid())
        }
    }

    /// The scalar token from here to `end`, read by `serde_json`.
    fn token<T: serde::de::DeserializeOwned>(&mut self, end: usize) -> Result<T, Error> {
        let token = self.text.get(self.at..end).ok_or_else(|| self.invalid())?;
        let value = serde_json::from_str(token).map_err(|_| self.invalid())?;
        self.at = end;
        Ok(value)
    }

    fn string(&mut self) -> Result<String, Error> {
        self.space();
        if self.peek() != Some(b'"') {
            return Err(self.invalid());
        }
        let bytes = self.text.as_bytes();
        let mut end = self.at + 1;
        loop {
            match bytes.get(end) {
                None => return Err(self.invalid()),
                Some(b'\\') => end += 2,
                Some(b'"') => break,
                Some(_) => end += 1,
            }
        }
        self.token(end + 1)
    }

    /// One JSON value. Arrays and objects are read with an explicit stack of
    /// the open ones, so the nesting bound, not the thread's stack, limits
    /// the depth.
    fn document(&mut self) -> Result<serde_json::Value, Error> {
        use serde_json::Value;
        let mut open: Vec<Open> = Vec::new();
        loop {
            self.space();
            let mut value = match self.peek() {
                Some(start @ (b'[' | b'{')) => {
                    if open.len() >= MAX_DEPTH {
                        return Err(Error::refusal(TOO_DEEP));
                    }
                    self.at += 1;
                    self.space();
                    if start == b'[' && self.peek() == Some(b']') {
                        self.at += 1;
                        Value::Array(Vec::new())
                    } else if start == b'{' && self.peek() == Some(b'}') {
                        self.at += 1;
                        Value::Object(serde_json::Map::new())
                    } else {
                        open.push(if start == b'[' {
                            Open::Array(Vec::new())
                        } else {
                            Open::Object(serde_json::Map::new(), self.key()?)
                        });
                        continue;
                    }
                }
                Some(b'"') => Value::String(self.string()?),
                Some(_) => self.scalar()?,
                None => return Err(self.invalid()),
            };
            // Place the value in the innermost open array or object, and
            // close each one that ends here.
            loop {
                let Some(mut innermost) = open.pop() else {
                    return Ok(value);
                };
                let close = match &mut innermost {
                    Open::Array(items) => {
                        items.push(value);
                        b']'
                    }
                    Open::Object(members, key) => {
                        members.insert(std::mem::take(key), value);
                        b'}'
                    }
                };
                self.space();
                match self.peek() {
                    Some(b',') => {
                        self.at += 1;
                        if let Open::Object(_, key) = &mut innermost {
                            *key = self.key()?;
                        }
                        open.push(innermost);
                        break;
                    }
                    Some(byte) if byte == close => {
                        self.at += 1;
                        value = match innermost {
                            Open::Array(items) => Value::Array(items),
                            Open::Object(members, _) => Value::Object(members),
                        };
                    }
                    _ => return Err(self.invalid()),
                }
            }
        }
    }

    /// An object member's key and its `:`.
    fn key(&mut self) -> Result<String, Error> {
        let key = self.string()?;
        self.expect(b':')?;
        Ok(key)
    }

    /// A number, `true`, `false` or `null`.
    fn scalar(&mut self) -> Result<serde_json::Value, Error> {
        let rest = &self.text.as_bytes()[self.at..];
        let length = rest
            .iter()
            .position(|byte| b",]}: \t\n\r\"[{".contains(byte))
            .unwrap_or(rest.len());
        let at = self.at;
        let value: serde_json::Value = self.token(at + length)?;
        // `serde_json` reads `-0` and an integer beyond 64 bits as
        // floats. `-0` is the integer 0, as in Python; a wider one is
        // refused, and an exact one is written `{"int": "<digits>"}`.
        let integer = rest[..length]
            .strip_prefix(b"-")
            .unwrap_or(&rest[..length])
            .iter()
            .all(u8::is_ascii_digit);
        if rest[..length] == *b"-0" {
            self.at = at + length;
            return Ok(serde_json::Value::from(0_u8));
        }
        if integer && value.as_i64().is_none() && value.as_u64().is_none() {
            self.at = at;
            return Err(Error::refusal(format!("{WIDE_INTEGER} at byte {at}")));
        }
        Ok(value)
    }
}

/// An array or object [`JsonReader::document`] is inside: its members so
/// far, and for an object the key of the member being read.
enum Open {
    Array(Vec<serde_json::Value>),
    Object(serde_json::Map<String, serde_json::Value>, String),
}

/// A counter that keeps the temporary names of one process apart.
static NEXT: AtomicU64 = AtomicU64::new(0);

/// Publishes `bytes` at `path` in one rename: a reader sees the old file or
/// the whole new one, never a part. The bytes are synced before the rename,
/// and the temporary file is removed whatever happens. On Unix the file is
/// readable and writable by its owner only (mode 0600).
///
/// # Errors
///
/// Why the file could not be created, written, synced or renamed.
pub(super) fn write_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    stage_write(path, bytes)?.commit()
}

/// A synced file waiting for the caller to accept publication.
#[derive(Debug)]
pub(super) struct StagedWrite {
    temporary: PathBuf,
    destination: PathBuf,
    committed: bool,
}

impl StagedWrite {
    /// Replaces the destination atomically.
    pub(super) fn commit(mut self) -> io::Result<()> {
        fs::rename(&self.temporary, &self.destination)?;
        self.committed = true;
        Ok(())
    }
}

impl Drop for StagedWrite {
    fn drop(&mut self) {
        if !self.committed {
            let _ = fs::remove_file(&self.temporary);
        }
    }
}

/// Writes and syncs a temporary file beside the destination without changing it.
pub(super) fn stage_write(path: &Path, bytes: &[u8]) -> io::Result<StagedWrite> {
    let (staged, mut output) = create_stage(path)?;
    output.write_all(bytes)?;
    output.sync_all()?;
    Ok(staged)
}

/// One compiled trace per supervised invocation. Its cleanup guard belongs
/// to both the supervisor and the worker before any bytes are written.
/// Neither holds the mutex across file I/O.
#[derive(Clone, Debug, Default)]
pub(super) struct TraceStage(Arc<Mutex<Publication>>);

#[derive(Debug, Default)]
enum Publication {
    #[default]
    Empty,
    Pending(StagedWrite),
    Closed,
}

impl TraceStage {
    fn close(&self) -> Publication {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        std::mem::replace(&mut *state, Publication::Closed)
    }

    /// Unlink a pending file even if the worker is still inside `sync_all`.
    pub(super) fn discard(&self) {
        drop(self.close());
    }

    /// The supervisor alone accepts the worker's completed result.
    pub(super) fn commit(self) -> io::Result<()> {
        let Publication::Pending(staged) = self.close() else {
            return Err(io::Error::other("compiled trace was not staged"));
        };
        staged.commit()
    }

    pub(super) fn write(&self, path: &Path, bytes: &[u8]) -> io::Result<Self> {
        self.write_with(path, bytes, File::sync_all)
    }

    fn write_with(
        &self,
        path: &Path,
        bytes: &[u8],
        sync: impl FnOnce(&File) -> io::Result<()>,
    ) -> io::Result<Self> {
        let (staged, mut output) = create_stage(path)?;
        {
            let mut state = self
                .0
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if !matches!(*state, Publication::Empty) {
                return Err(io::Error::other("compiled trace stage closed or occupied"));
            }
            *state = Publication::Pending(staged);
        }
        let result = output.write_all(bytes).and_then(|()| sync(&output));
        drop(output);
        if let Err(error) = result {
            self.discard();
            return Err(error);
        }
        Ok(self.clone())
    }
}

fn create_stage(path: &Path) -> io::Result<(StagedWrite, File)> {
    let parent = match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    let stem = path
        .file_name()
        .map_or_else(|| "dive".into(), |name| name.to_string_lossy());
    let (temporary, output) = loop {
        let candidate = parent.join(format!(
            ".{stem}.{}.{}.tmp",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        // Owner-only, as Python's `NamedTemporaryFile` creates it; the
        // rename keeps the mode.
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
        match options.open(&candidate) {
            Ok(file) => break (candidate, file),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    };
    let staged = StagedWrite {
        temporary,
        destination: path.to_owned(),
        committed: false,
    };
    Ok((staged, output))
}

/// A path as `posixpath` builds it while resolving: a root or none, and the
/// names after it. A relative path keeps its leading `..` names.
#[derive(Clone, Debug, Default)]
struct Lexical {
    absolute: bool,
    names: Vec<OsString>,
}

impl Lexical {
    fn path(&self) -> PathBuf {
        let mut path = PathBuf::from(if self.absolute { "/" } else { "" });
        path.extend(&self.names);
        path
    }

    /// `..`: drop the last name, as `os.path.split` does.
    fn parent(&mut self) {
        match self.names.last() {
            Some(last) if last == ".." => self.names.push("..".into()),
            Some(_) => {
                self.names.pop();
            }
            None if !self.absolute => self.names.push("..".into()),
            None => {}
        }
    }
}

/// The names of `text`, with its root.
fn names(text: &Path) -> (bool, Vec<OsString>) {
    let mut absolute = false;
    let mut names = Vec::new();
    for component in text.components() {
        match component {
            Component::RootDir => absolute = true,
            Component::ParentDir => names.push("..".into()),
            Component::Normal(name) => names.push(name.to_owned()),
            Component::CurDir | Component::Prefix(_) => {}
        }
    }
    (absolute, names)
}

/// The most symbolic links resolved inside one another. Python's
/// `realpath` recurses once per nested link and stops near its recursion
/// limit, about 992 links; this bound is above it, so no chain Python
/// resolves is refused.
const MAX_NESTED_LINKS: usize = 1000;

/// One level of `posixpath._joinrealpath`: the names still to resolve, and
/// the link whose target they are.
struct Level {
    names: Vec<OsString>,
    at: usize,
    link: Option<PathBuf>,
}

/// `posixpath._joinrealpath(path, rest, strict=False, seen)`, with its
/// recursion as a stack: `rest` resolved after `path`, and whether no
/// symbolic link loops.
///
/// # Errors
///
/// A link that cannot be read, and links nested deeper than
/// [`MAX_NESTED_LINKS`].
fn join_realpath(mut path: Lexical, rest: &Path) -> io::Result<(Lexical, bool)> {
    let mut seen: HashMap<PathBuf, Option<Lexical>> = HashMap::new();
    let mut levels: Vec<Level> = Vec::new();
    let enter = |path: &mut Lexical, rest: &Path, link: Option<PathBuf>| {
        let (absolute, names) = names(rest);
        if absolute {
            *path = Lexical {
                absolute: true,
                names: Vec::new(),
            };
        }
        Level { names, at: 0, link }
    };
    levels.push(enter(&mut path, rest, None));
    loop {
        let Some(level) = levels.last_mut() else {
            return Ok((path, true));
        };
        let Some(name) = level.names.get(level.at).cloned() else {
            if let Some(link) = levels.pop().and_then(|level| level.link) {
                seen.insert(link, Some(path.clone()));
            }
            continue;
        };
        level.at += 1;
        if name == ".." {
            path.parent();
            continue;
        }
        let mut next = path.clone();
        next.names.push(name);
        let key = next.path();
        let link = fs::symlink_metadata(&key).is_ok_and(|meta| meta.file_type().is_symlink());
        if !link {
            path = next;
            continue;
        }
        match seen.get(&key) {
            Some(Some(known)) => {
                path = known.clone();
                continue;
            }
            Some(None) => {
                // A loop: what is left of every level stays as written.
                for level in levels.iter().rev() {
                    next.names
                        .extend(level.names.iter().skip(level.at).cloned());
                }
                return Ok((next, false));
            }
            None => {}
        }
        if levels.len() > MAX_NESTED_LINKS {
            return Err(io::Error::other(format!(
                "more than {MAX_NESTED_LINKS} nested symbolic links"
            )));
        }
        seen.insert(key.clone(), None);
        let target = fs::read_link(&key)?;
        let level = enter(&mut path, &target, Some(key));
        levels.push(level);
    }
}

/// `path` as Python 3.11's `Path.resolve()` gives it (`strict=False`):
/// every symbolic link followed, a dangling one to its target; a name that
/// cannot be examined kept as written; `..` applied to what is resolved so
/// far; and the result made absolute.
///
/// # Errors
///
/// A symbolic link loop, worded as Python's `RuntimeError`, a link that
/// cannot be read, and links nested deeper than [`MAX_NESTED_LINKS`].
pub(super) fn resolve(path: &Path) -> io::Result<PathBuf> {
    let (resolved, _) = join_realpath(Lexical::default(), path)?;
    // os.path.abspath: join the working directory and normalize.
    let mut absolute = if resolved.absolute {
        Lexical {
            absolute: true,
            names: Vec::new(),
        }
    } else {
        let (_, cwd) = names(&std::env::current_dir()?);
        Lexical {
            absolute: true,
            names: cwd,
        }
    };
    for name in resolved.names {
        if name == ".." {
            absolute.parent();
        } else {
            absolute.names.push(name);
        }
    }
    let absolute = absolute.path();
    match fs::metadata(&absolute) {
        Err(error) if is_loop(&error) => Err(io::Error::other(format!(
            "Symlink loop from '{}'",
            absolute.display()
        ))),
        _ => Ok(absolute),
    }
}

/// Whether `error` is `ELOOP`, too many levels of symbolic links.
fn is_loop(error: &io::Error) -> bool {
    #[cfg(unix)]
    {
        error.raw_os_error() == Some(rustix::io::Errno::LOOP.raw_os_error())
    }
    #[cfg(not(unix))]
    {
        let _ = error;
        false
    }
}

/// The rule of `check.py` that a trace, a predicate output and a path
/// receipt are written to separate paths, none of them a checked module,
/// configuration or verified input.
///
/// # Errors
///
/// The worker's message when two outputs share a path, when an output is
/// an input, or when a path cannot be resolved.
pub(super) fn separate_paths(request: &CheckRequest) -> Result<(), UsageError> {
    let receipt = match &request.strategy {
        Strategy::SymbolicPath { receipt, .. } => Some(receipt),
        _ => None,
    };
    let outputs: Vec<&Path> = [
        request.trace.as_deref(),
        request.example_trace.as_deref(),
        request.write_predicate.as_deref(),
        receipt.and_then(|receipt| receipt.write.as_deref()),
    ]
    .into_iter()
    .flatten()
    .collect();
    if outputs.is_empty() {
        return Ok(());
    }
    let inputs = request
        .revisions
        .iter()
        .flat_map(|revision| [revision.module.as_path(), revision.config.as_path()])
        .chain(request.verify_predicate.as_deref())
        .chain(receipt.and_then(|receipt| receipt.verify.as_deref()));
    let unresolved = |error: io::Error| {
        UsageError::new(format!(
            "cannot resolve symbolic input or output path: {error}"
        ))
    };
    let outputs = outputs
        .into_iter()
        .map(resolve)
        .collect::<io::Result<Vec<_>>>()
        .map_err(unresolved)?;
    if let Some(dir) = &request.run_dir {
        let dir = resolve(dir).map_err(unresolved)?;
        if outputs
            .iter()
            .any(|path| super::run_dir::conflicts(&dir, path))
        {
            return Err(UsageError::new(
                "--run-dir counterexamples and other outputs need separate paths",
            ));
        }
    }
    let inputs = inputs
        .map(resolve)
        .collect::<io::Result<Vec<_>>>()
        .map_err(unresolved)?;
    let mut distinct = outputs.clone();
    distinct.sort();
    distinct.dedup();
    if distinct.len() != outputs.len() || outputs.iter().any(|path| inputs.contains(path)) {
        return Err(UsageError::new(
            "trace, predicate output and checked inputs need separate paths",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::super::request::{CheckRequest, PathReceipt, Strategy};
    use super::{
        MAX_BYTES, MAX_DEPTH, TOO_DEEP, TOO_LARGE, parse_json, read_capped, read_json,
        separate_paths, write_atomic,
    };

    type Checked = Result<(), Box<dyn std::error::Error>>;

    fn scratch(name: &str) -> std::io::Result<PathBuf> {
        let folder =
            std::env::temp_dir().join(format!("dive-symbolic-files-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder)?;
        Ok(folder)
    }

    #[test]
    fn stopped_compiled_sync_reclaims_the_file_before_the_worker_returns() -> Checked {
        use super::super::budget;
        use dive_symbolic::{Error, StopReason};
        use std::sync::{
            Arc,
            atomic::{AtomicBool, Ordering},
            mpsc,
        };
        use std::time::Duration;

        let folder = scratch("trace-sync")?;
        let path = folder.join("word.json");
        for existing in [false, true] {
            if existing {
                std::fs::write(&path, b"previous")?;
            }
            let mut request = CheckRequest::new(
                "M.tla".into(),
                "M.cfg".into(),
                Strategy::Compiled { workers: 1 },
            );
            let cancel = Arc::new(AtomicBool::new(false));
            request.budget.cancel = Some(Arc::clone(&cancel));
            let destination = path.clone();
            let (release, paused) = mpsc::channel();
            let (exited, finished) = mpsc::channel();
            let stopped = budget::supervise(&request, &mut |_| {}, None, move |job, _| {
                let result = job
                    .budget
                    .trace_stage
                    .write_with(&destination, b"private", |file| {
                        assert_eq!(file.metadata()?.len(), 7);
                        cancel.store(true, Ordering::Release);
                        // Remain inside sync until after the caller has inspected
                        // the directory. No timing or scheduler race is involved.
                        paused
                            .recv_timeout(Duration::from_secs(10))
                            .map_err(std::io::Error::other)?;
                        file.sync_all()
                    });
                let _ = exited.send(result.is_ok());
                result.map_err(|e| Error::Bug(e.to_string()))
            });
            assert!(matches!(stopped, Err(Error::Stopped(StopReason::Canceled))));
            assert_eq!(std::fs::read_dir(&folder)?.count(), usize::from(existing));
            if existing {
                assert_eq!(std::fs::read(&path)?, b"previous");
            }
            release.send(())?;
            assert!(finished.recv_timeout(Duration::from_secs(10))?);
            assert_eq!(std::fs::read_dir(&folder)?.count(), usize::from(existing));
        }
        std::fs::remove_dir_all(folder)?;
        Ok(())
    }

    #[test]
    fn canceled_stage_cannot_publish_or_remove_another_invocations_file() -> Checked {
        let folder = scratch("trace-stages")?;
        let path = folder.join("trace.json");
        let first = super::TraceStage::default();
        let second = super::TraceStage::default();
        let rejected = first.write(&path, b"rejected")?;
        let accepted = second.write(&path, b"accepted")?;
        first.discard();
        assert!(rejected.commit().is_err());
        assert!(first.write(&path, b"late").is_err());
        assert_eq!(std::fs::read_dir(&folder)?.count(), 1);
        accepted.commit()?;
        assert_eq!(std::fs::read(&path)?, b"accepted");
        assert_eq!(std::fs::read_dir(&folder)?.count(), 1);
        std::fs::remove_dir_all(folder)?;
        Ok(())
    }
    #[test]
    fn a_write_replaces_the_whole_file_and_leaves_no_temporary() -> Checked {
        let folder = scratch("write")?;
        let path = folder.join("trace.json");
        assert!(write_atomic(&path, b"old\n").is_ok());
        assert!(write_atomic(&path, b"{\"new\": 1}\n").is_ok());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            assert_eq!(
                std::fs::metadata(&path)?.permissions().mode() & 0o777,
                0o600
            );
        }
        assert_eq!(
            std::fs::read(&path).ok().as_deref(),
            Some(&b"{\"new\": 1}\n"[..])
        );
        let names: Vec<_> = std::fs::read_dir(&folder)
            .into_iter()
            .flatten()
            .flatten()
            .map(|entry| entry.file_name())
            .collect();
        assert_eq!(names, ["trace.json"]);
        // A directory in the way: the rename fails and the temporary goes.
        std::fs::create_dir(folder.join("taken")).ok();
        std::fs::write(folder.join("taken/inside"), b"x").ok();
        assert!(write_atomic(&folder.join("taken"), b"x").is_err());
        assert_eq!(std::fs::read_dir(&folder).into_iter().flatten().count(), 2);
        std::fs::remove_dir_all(&folder)?;
        Ok(())
    }

    #[test]
    fn a_read_stops_one_byte_past_the_limit() -> Checked {
        let folder = scratch("read")?;
        let path = folder.join("p.json");
        std::fs::write(&path, b"[1, 2]").ok();
        assert_eq!(
            read_capped(&path, 6).ok().flatten().as_deref(),
            Some(&b"[1, 2]"[..])
        );
        assert_eq!(read_capped(&path, 5).ok(), Some(None));
        assert_eq!(read_json(&path).ok(), Some(serde_json::json!([1, 2])));

        let big = vec![b' '; MAX_BYTES + 1];
        std::fs::write(&path, &big).ok();
        assert_eq!(
            read_json(&path).err().map(|error| error.to_string()),
            Some(TOO_LARGE.to_owned())
        );
        assert!(read_json(&folder.join("missing.json")).is_err());

        // Deeper than serde_json's own limit, and past the bound.
        let nested = |depth: usize| format!("{}1{}", "[".repeat(depth), "]".repeat(depth));
        let deep = serde_json::from_str::<serde_json::Value>(&format!("[{}]", nested(100)))?;
        assert_eq!(
            parse_json(format!("[{}]", nested(100)).as_bytes()).ok(),
            Some(deep)
        );
        let document = r#" {"a": [true, null, -1.5e3, "x\"\\y"], "b": {}, "c": []} "#;
        assert_eq!(
            parse_json(document.as_bytes()).ok(),
            serde_json::from_str(document).ok()
        );
        for broken in ["", "[1,]", "{\"a\" 1}", "[1] x", "\"open", "{1: 2}", "tru"] {
            assert!(parse_json(broken.as_bytes()).is_err(), "{broken}");
        }
        // 64-bit integer tokens are exact; a wider one is refused, never a
        // float.
        assert_eq!(
            parse_json(b"[18446744073709551615, -9223372036854775808]").ok(),
            Some(serde_json::json!([u64::MAX, i64::MIN]))
        );
        for wide in ["[18446744073709551616]", "[-9223372036854775809]"] {
            let refused = parse_json(wide.as_bytes()).err().map(|e| e.to_string());
            assert!(
                refused
                    .as_deref()
                    .is_some_and(|reason| reason.starts_with(super::WIDE_INTEGER)),
                "{wide}: {refused:?}"
            );
        }
        // `-0` is the integer 0, a fraction stays a float, and a leading
        // UTF-8 byte order mark is skipped, as `json.loads` reads bytes.
        let zero = parse_json(b"[-0, 0, -0.0, -0e0, 1.5]").ok();
        assert_eq!(zero, Some(serde_json::json!([0, 0, -0.0, -0.0, 1.5])));
        assert!(zero.is_some_and(|zero| zero[0].as_u64() == Some(0)));
        assert_eq!(
            parse_json(b"\xef\xbb\xbf{\"a\": -0}").ok(),
            Some(serde_json::json!({"a": 0}))
        );
        assert_eq!(
            parse_json(b"\xef\xbb\xbf[1,]").err().map(|e| e.to_string()),
            Some("invalid JSON at byte 6".to_owned())
        );
        // What `json.loads` also reads but the certificate reader refuses.
        for refused in [
            &b"\xef\xbb\xbf\xef\xbb\xbf[]"[..],
            b"\xff\xfe[\x00]\x00",
            b"\x00\x00\x00[",
            b"[NaN]",
            b"[Infinity]",
            b"[-Infinity]",
            br#"["\ud800"]"#,
        ] {
            assert!(parse_json(refused).is_err(), "{refused:?}");
        }
        std::fs::remove_dir_all(&folder)?;
        Ok(())
    }

    /// The depth bound, not the stack, limits nesting: both sides of it read
    /// on a 2 MiB thread, the default test thread's size, which the earlier
    /// recursive reader overflowed in a `debug = 2` build.
    #[test]
    fn the_depth_bound_holds_on_a_small_stack() -> Checked {
        let read = std::thread::Builder::new()
            .stack_size(2 << 20)
            .spawn(|| {
                let nested = |open: &str, close: &str, depth: usize| {
                    format!("{}1{}", open.repeat(depth), close.repeat(depth))
                };
                let at_bound = [
                    nested("[", "]", MAX_DEPTH),
                    format!(
                        "{}[]{}",
                        "[".repeat(MAX_DEPTH - 1),
                        "]".repeat(MAX_DEPTH - 1)
                    ),
                    format!(
                        "{}1{}",
                        r#"{"a": "#.repeat(MAX_DEPTH),
                        "}".repeat(MAX_DEPTH)
                    ),
                ]
                .iter()
                .map(|text| parse_json(text.as_bytes()).is_ok())
                .collect::<Vec<_>>();
                let past_bound = [
                    nested("[", "]", MAX_DEPTH + 1),
                    format!("{}[]{}", "[".repeat(MAX_DEPTH), "]".repeat(MAX_DEPTH)),
                    format!(
                        "{}1{}",
                        r#"{"a": "#.repeat(MAX_DEPTH + 1),
                        "}".repeat(MAX_DEPTH + 1)
                    ),
                    // Refused at the bound even when the rest is not JSON.
                    "[".repeat(MAX_DEPTH + 1),
                ]
                .iter()
                .map(|text| parse_json(text.as_bytes()).err().map(|e| e.to_string()))
                .collect::<Vec<_>>();
                (at_bound, past_bound)
            })?
            .join()
            .map_err(|_| "the reader panicked")?;
        assert_eq!(read.0, [true; 3]);
        assert_eq!(read.1, vec![Some(TOO_DEEP.to_owned()); 4]);
        Ok(())
    }

    /// A document nested 100,000 levels, far past the bound, is refused by
    /// name on a 2 MiB thread: arrays, objects, a mix of both and arrays
    /// left open.
    #[test]
    fn a_very_deep_document_is_refused_on_a_small_stack() -> Checked {
        const DEEP: usize = 100_000;
        let refusals = std::thread::Builder::new()
            .stack_size(2 << 20)
            .spawn(|| {
                [
                    format!("{}{}", "[".repeat(DEEP), "]".repeat(DEEP)),
                    format!("{}1{}", r#"{"a": "#.repeat(DEEP), "}".repeat(DEEP)),
                    format!("{}1{}", r#"[{"a": "#.repeat(DEEP), "}]".repeat(DEEP)),
                    "[".repeat(DEEP),
                ]
                .iter()
                .map(|text| parse_json(text.as_bytes()).err().map(|e| e.to_string()))
                .collect::<Vec<_>>()
            })?
            .join()
            .map_err(|_| "the reader panicked")?;
        assert_eq!(refusals, vec![Some(TOO_DEEP.to_owned()); 4]);
        Ok(())
    }

    #[test]
    fn outputs_and_inputs_need_separate_paths() -> Checked {
        let folder = scratch("paths")?;
        let module = folder.join("M.tla");
        let config = folder.join("M.cfg");
        std::fs::write(&module, b"").ok();
        std::fs::write(&config, b"").ok();
        let refused = Some("trace, predicate output and checked inputs need separate paths");
        let message = |request: &CheckRequest| separate_paths(request).err().map(|e| e.to_string());

        let mut request = CheckRequest::new(module.clone(), config.clone(), Strategy::Symbolic);
        request.trace = Some(folder.join("t.json"));
        assert_eq!(message(&request), None);
        request.write_predicate = Some(folder.join("sub/../t.json"));
        std::fs::create_dir(folder.join("sub")).ok();
        assert_eq!(message(&request).as_deref(), refused);
        request.write_predicate = Some(folder.join("p.json"));
        request.verify_predicate = Some(folder.join("./p.json"));
        assert_eq!(message(&request).as_deref(), refused);
        request.verify_predicate = None;
        request.trace = Some(config.clone());
        assert_eq!(message(&request).as_deref(), refused);

        // A symbolic link to a checked input is that input.
        #[cfg(unix)]
        {
            let link = folder.join("link.tla");
            std::os::unix::fs::symlink(&module, &link).ok();
            request.trace = Some(link);
            assert_eq!(message(&request).as_deref(), refused);
        }

        let mut path = CheckRequest::new(
            module.clone(),
            config.clone(),
            Strategy::symbolic_path(
                vec![1],
                None,
                PathReceipt::new(Some(folder.join("r.json")), Some(folder.join("r.json"))),
            ),
        );
        assert_eq!(message(&path).as_deref(), refused);
        path.strategy = Strategy::symbolic_path(
            vec![1],
            None,
            PathReceipt::new(None, Some(folder.join("r.json"))),
        );
        assert_eq!(message(&path), None);
        std::fs::remove_dir_all(&folder)?;
        Ok(())
    }

    /// The cases where `Path.resolve()` and `fs::canonicalize` part ways,
    /// with what python3.11 gives for each.
    #[cfg(unix)]
    #[test]
    fn paths_resolve_as_pythons_path_resolve() -> Checked {
        use std::os::unix::fs::{PermissionsExt as _, symlink};

        let folder = scratch("resolve")?;
        let folder = super::resolve(&folder)?;
        let module = folder.join("M.tla");
        let config = folder.join("M.cfg");
        std::fs::write(&module, b"")?;
        std::fs::write(&config, b"")?;
        symlink(folder.join("nothere.json"), folder.join("dl"))?;
        symlink(folder.join("b"), folder.join("a"))?;
        symlink(folder.join("a"), folder.join("b"))?;
        symlink("sub/../M.cfg", folder.join("rel"))?;
        std::fs::create_dir(folder.join("closed"))?;
        std::fs::set_permissions(
            folder.join("closed"),
            std::fs::Permissions::from_mode(0o000),
        )?;

        for (given, resolved) in [
            ("missing/../t.json", "t.json"),
            ("M.tla/x", "M.tla/x"),
            ("dl", "nothere.json"),
            ("rel", "M.cfg"),
            ("closed/inner/x.json", "closed/inner/x.json"),
            ("./sub/./../dl", "nothere.json"),
            ("", ""),
        ] {
            let path = if given.is_empty() {
                folder.clone()
            } else {
                folder.join(given)
            };
            let expected = if resolved.is_empty() {
                folder.clone()
            } else {
                folder.join(resolved)
            };
            assert_eq!(super::resolve(&path)?, expected, "{given}");
        }
        assert_eq!(
            super::resolve(&folder.join("a/x"))
                .err()
                .map(|error| error.to_string()),
            Some(format!(
                "Symlink loop from '{}'",
                folder.join("a/x").display()
            ))
        );

        let refused = Some("trace, predicate output and checked inputs need separate paths");
        let message = |request: &CheckRequest| separate_paths(request).err().map(|e| e.to_string());
        let mut request = CheckRequest::new(module, config, Strategy::Symbolic);
        // Two outputs that meet through a dangling link.
        request.trace = Some(folder.join("dl"));
        request.write_predicate = Some(folder.join("nothere.json"));
        assert_eq!(message(&request).as_deref(), refused);
        // An output reached through a relative link to an input.
        request.write_predicate = Some(folder.join("rel"));
        assert_eq!(message(&request).as_deref(), refused);
        // Paths Python accepts though nothing can be written there.
        for given in ["missing/../t.json", "M.tla/x", "closed/inner/x.json"] {
            request.write_predicate = Some(folder.join(given));
            assert_eq!(message(&request), None, "{given}");
        }
        request.write_predicate = Some(folder.join("a/x"));
        assert_eq!(
            message(&request),
            Some(format!(
                "cannot resolve symbolic input or output path: Symlink loop from '{}'",
                folder.join("a/x").display()
            ))
        );

        // A chain of links, each naming the next: resolved below the bound,
        // refused by name above it, never by exhausting the stack.
        let chain = folder.join("chain");
        std::fs::create_dir(&chain)?;
        for link in 0..5000 {
            symlink(format!("l{}", link + 1), chain.join(format!("l{link}")))?;
        }
        assert_eq!(super::resolve(&chain.join("l4100"))?, chain.join("l5000"));
        request.write_predicate = Some(chain.join("l0"));
        assert_eq!(
            message(&request).as_deref(),
            Some(
                "cannot resolve symbolic input or output path: \
                 more than 1000 nested symbolic links"
            )
        );
        std::fs::set_permissions(
            folder.join("closed"),
            std::fs::Permissions::from_mode(0o700),
        )?;
        std::fs::remove_dir_all(&folder)?;
        Ok(())
    }
}
