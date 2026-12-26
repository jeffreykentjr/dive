//! Certification of a finite predicate: `--strategy finite-induction`.
//!
//! Asks [`finite`](super::super::finite) directly, seals and verifies the
//! certificate, and searches for a reachable failure with Core
//! ([`core_search`](super::super::core_search)), whose trace is replayed in
//! the default profile. The TLC profile is refused.
//!
//! The check runs on its own thread with the evaluator's stack. The
//! caller's thread waits for its row and watches the budget: at a deadline
//! or an interrupt it reports the stop at once, as the Python supervisor
//! kills its worker, and the abandoned thread stops at its next stage and
//! never writes a file afterwards.
//!
//! Ported from `scripts/symbolic/finite_certificate.py`.

use std::io;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use serde_json::Value;

use dive_symbolic::{
    CancelHook, Error, Json, Limits, Row, Status, StopReason, formats, pyjson, pyrepr, seal,
};

use super::super::finite::{self, FiniteQuestion};
use super::super::request::{CheckRequest, Outcome, Revision};
use super::super::{ExportError, budget, core_search, files, keyfile};

/// How often the caller's thread looks at the budget while it waits.
const POLL: Duration = Duration::from_millis(5);

/// The refusal in the TLC profile.
pub(in crate::symbolic) const PROFILE: &str =
    "finite induction supports the Dive compatibility profile";
/// The refusal of a stored file that is not a certificate.
const FORMAT: &str = "unexpected portable finite predicate format";
/// The refusal of a certificate without its boundary rule or actions.
const BOUNDARY: &str = "invalid finite predicate boundary or action inventory";
/// The refusal of a certificate without its predicate table.
const TABLE: &str = "missing portable finite predicate";
/// The refusal of a certificate over other variables.
const LAYOUT: &str = "finite predicate variable layout";
/// The refusal of a certificate of the same question with other actions.
const ACTIONS: &str = "missing or altered original action inventory";
/// The stop when a certificate or the table it hands over is too large.
const FILE_LIMIT: &str = "finite predicate file limit";
/// The refusal of a check that failed without a reason.
const NOT_ESTABLISHED: &str = "finite obligation was not established";
/// The only boundary rule certificates use.
const BOUNDARY_RULE: &str = "check-target-before-filter";
/// The members of a predicate table.
const TABLE_KEYS: [&str; 3] = ["boundary", "columns", "inside"];

/// A missing member, as Python's `None`.
static NULL: Value = Value::Null;

/// What the worker thread sends the caller's thread.
enum Message {
    /// A finished row.
    Row(Row),
    /// The end of the check.
    Done(Result<Status, Error>),
}

/// Runs the strategy, delivering its rows.
pub(in crate::symbolic) fn run(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
) -> Result<Outcome, Error> {
    started(request, rows).0
}

/// [`run`], and the gate the check's thread holds until it exits.
fn started(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
) -> (Result<Outcome, Error>, Arc<Gate>) {
    let gate = Arc::new(Gate::default());
    (watched(request, rows, &gate), gate)
}

fn watched(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
    gate: &Arc<Gate>,
) -> Result<Outcome, Error> {
    let watch = budget::limits(&request.budget)?;
    let (sender, receiver) = mpsc::channel();
    let job = request.clone();
    let control = Control {
        limits: watch.limits().clone(),
        gate: Arc::clone(gate),
        deadline: request
            .budget
            .time_limit
            .and_then(|limit| Instant::now().checked_add(limit)),
    };
    std::thread::Builder::new()
        .name("dive-finite-induction".to_owned())
        .stack_size(dive_eval::RECOMMENDED_STACK)
        .spawn(move || {
            let result = certify(&job, &control, &sender);
            let _ = sender.send(Message::Done(result));
        })
        .map_err(|_| {
            Error::Stopped(StopReason::Budget(
                "the system did not start an engine thread".to_owned(),
            ))
        })?;
    loop {
        match receiver.recv_timeout(POLL) {
            Ok(Message::Row(row)) => rows(&row),
            Ok(Message::Done(result)) => {
                return result
                    .map(Outcome::Done)
                    .map_err(|error| watch.reason(error));
            }
            Err(RecvTimeoutError::Timeout) => {
                if let Err(stop) = watch.limits().check() {
                    gate.report();
                    return Err(watch.reason(stop));
                }
            }
            Err(RecvTimeoutError::Disconnected) => {
                return Err(Error::Bug("the engine thread panicked".to_owned()));
            }
        }
    }
}

/// What the caller's thread and the check share: the check publishes no
/// file once the caller has reported a stop. The lock covers each whole
/// publication, so a file is either published before the stop is reported
/// or not at all.
#[derive(Debug, Default)]
struct Gate {
    lock: Mutex<()>,
    reported: Arc<AtomicBool>,
    #[cfg(test)]
    core_observer: Option<Arc<dyn dive_core::debug::Observer>>,
}

impl Gate {
    /// Records that the caller reported a stop, after any publication in
    /// progress.
    fn report(&self) {
        let _held = self.lock.lock().unwrap_or_else(PoisonError::into_inner);
        self.reported.store(true, Ordering::SeqCst);
    }

    fn reported(&self) -> bool {
        self.reported.load(Ordering::SeqCst)
    }

    /// Publishes `bytes` at `path` unless a stop was reported.
    fn publish(&self, path: &Path, bytes: &[u8]) -> Result<(), Error> {
        let _held = self.lock.lock().unwrap_or_else(PoisonError::into_inner);
        if self.reported() {
            return Err(Error::Stopped(StopReason::Canceled));
        }
        files::write_atomic(path, bytes).map_err(|error| Error::refusal(error.to_string()))
    }
}

/// The budget of the check's thread.
struct Control {
    limits: Limits,
    gate: Arc<Gate>,
    deadline: Option<Instant>,
}

impl Control {
    /// Stops at a deadline, an interrupt or a reported stop.
    fn check(&self) -> Result<(), Error> {
        self.limits.check()?;
        if self.gate.reported() {
            return Err(Error::Stopped(StopReason::Canceled));
        }
        Ok(())
    }

    /// The hook the finite question polls while it enumerates.
    fn hook(&self) -> CancelHook {
        let limits = self.limits.clone();
        let gate = Arc::clone(&self.gate);
        Arc::new(move || limits.canceled() || gate.reported())
    }

    /// The time left before the deadline.
    fn remaining(&self) -> Option<Duration> {
        self.deadline
            .map(|deadline| deadline.saturating_duration_since(Instant::now()))
    }
}

/// `finite_certificate.py`'s `main`: the check of `request`, its rows sent
/// to `sender`. A deadline or an interrupt is an error, which the caller
/// reports as Python's supervisor does; every other end is a row.
fn certify(
    request: &CheckRequest,
    control: &Control,
    sender: &mpsc::Sender<Message>,
) -> Result<Status, Error> {
    let revision = request
        .revisions
        .first()
        .ok_or_else(|| Error::Bug("a check without a revision".to_owned()))?;
    let job = Job::new(request, revision, control, sender)?;
    if request.compat_tlc {
        let mut row = job.row();
        row.insert("verdict", "unsupported")
            .insert("reason", PROFILE);
        return job.report(row, Status::Unsupported);
    }
    let result = match &request.verify_predicate {
        Some(path) => match job.verify(path) {
            Err(error) if error.refusal_reason().is_some() => {
                let reason = error.to_string();
                let mut row = job.row();
                row.insert("proof", "inconclusive")
                    .insert("failed_obligation", reason);
                return job.report(row, Status::Unsupported);
            }
            other => other,
        },
        None => job.producer(),
    };
    match result {
        Err(Error::Stopped(StopReason::Budget(reason))) => {
            let mut row = job.row();
            row.insert("verdict", "stopped").insert("reason", reason);
            job.report(row, Status::Stopped)
        }
        Err(error) if error.refusal_reason().is_some() => {
            let reason = error.to_string();
            let mut row = job.row();
            row.insert("verdict", "unsupported")
                .insert("reason", reason);
            job.report(row, Status::Unsupported)
        }
        other => other,
    }
}

/// One check: its request, its row and its key.
struct Job<'a> {
    request: &'a CheckRequest,
    revision: &'a Revision,
    control: &'a Control,
    sender: &'a mpsc::Sender<Message>,
    key: Option<Vec<u8>>,
    module: String,
    config: String,
    started: Instant,
}

impl<'a> Job<'a> {
    fn new(
        request: &'a CheckRequest,
        revision: &'a Revision,
        control: &'a Control,
        sender: &'a mpsc::Sender<Message>,
    ) -> Result<Self, Error> {
        let started = Instant::now();
        let resolved = |path: &Path| {
            files::resolve(path)
                .map(|path| path.to_string_lossy().into_owned())
                .map_err(|error| Error::Bug(error.to_string()))
        };
        Ok(Self {
            request,
            revision,
            control,
            sender,
            key: keyfile::proof_key(&request.proof_key)?,
            module: resolved(&revision.module)?,
            config: resolved(&revision.config)?,
            started,
        })
    }

    /// The fields every row starts with.
    fn row(&self) -> Row {
        let mut row = Row::new();
        row.insert("format", formats::FINITE_INDUCTION_REPORT)
            .insert("module", self.module.as_str())
            .insert("config", self.config.as_str())
            .insert("encoding", "finite-induction");
        row
    }

    /// Sends `row` with its `seconds` and ends with `status`.
    fn report(&self, row: Row, status: Status) -> Result<Status, Error> {
        self.send(row)?;
        Ok(status)
    }

    fn send(&self, mut row: Row) -> Result<(), Error> {
        row.seconds(self.started.elapsed().as_secs_f64());
        self.sender
            .send(Message::Row(row))
            .map_err(|_| Error::Bug("the caller stopped taking rows".to_owned()))
    }

    /// Stops at a deadline, an interrupt or a reported stop.
    fn checkpoint(&self) -> Result<(), Error> {
        self.control.check()
    }

    /// The bound question of the revision.
    fn load(&self) -> Result<FiniteQuestion, ExportError> {
        FiniteQuestion::load_revision(self.revision)
            .map(|question| question.with_cancel(self.control.hook()))
    }

    /// The success row: `proved`.
    fn proved(&self, bound: &Value, reused: bool) -> Result<Status, Error> {
        let actions: Vec<Json> = bound
            .get("actions")
            .and_then(Value::as_array)
            .map(|actions| {
                actions
                    .iter()
                    .map(|action| json(action.get("name").unwrap_or(&NULL)))
                    .collect()
            })
            .unwrap_or_default();
        let count = actions.len();
        let target = Json::from("target-on-prestates-and-boundary");
        let freshly_checked = if reused {
            vec![target]
        } else {
            let mut checked = vec![Json::from("Init"), target];
            checked.extend(actions.iter().cloned());
            checked
        };
        let mut row = self.row();
        row.insert("proof", "inductive-safety")
            .insert("failed_obligation", Json::Null)
            .insert("transition_obligations", count)
            .insert("reused_obligations", if reused { count } else { 0 })
            .insert("action_inventory", Json::Array(actions))
            .insert("freshly_checked", Json::Array(freshly_checked))
            .insert("authorized_closure", reused);
        self.report(row, Status::Success)
    }

    /// The seal of a certificate `body`, under the key: it binds the format
    /// and the implementation.
    fn seal(key: &[u8], body: &Json) -> Result<String, Error> {
        seal::sign(key, &sealed(body))
    }

    /// `verify`: checks the certificate at `path` and reuses its obligations
    /// when its seal is authentic and it certifies this very question.
    fn verify(&self, path: &Path) -> Result<Status, Error> {
        let artifact = read(path)?;
        let Value::Object(mut artifact) = artifact else {
            return Err(Error::refusal(FORMAT));
        };
        if artifact.get("format").and_then(Value::as_str)
            != Some(formats::FINITE_INDUCTION_CERTIFICATE)
        {
            return Err(Error::refusal(FORMAT));
        }
        if artifact.get("boundary").and_then(Value::as_str) != Some(BOUNDARY_RULE)
            || !artifact.get("actions").is_some_and(Value::is_array)
        {
            return Err(Error::refusal(BOUNDARY));
        }
        let table = match artifact.get("predicate") {
            Some(Value::Object(table))
                if table.len() == TABLE_KEYS.len()
                    && TABLE_KEYS.iter().all(|key| table.contains_key(*key)) =>
            {
                Value::Object(table.clone())
            }
            _ => return Err(Error::refusal(TABLE)),
        };
        let signature = artifact.remove("seal");
        let artifact = Value::Object(artifact);
        let signed = match (&self.key, &signature) {
            (Some(key), Some(Value::String(signature))) => {
                seal::verify(key, &sealed(&json(&artifact)), signature)?
            }
            _ => false,
        };
        let oversized = handed_over(&table)?;
        let question = self.load();
        self.checkpoint()?;
        if let Err(ExportError::Failed { message }) = &question
            && let Some(reason) = message.strip_prefix(finite::ASSUMPTION)
        {
            return self.assumption_failed(reason);
        }
        if signed && !oversized && self.request.write_predicate.is_none() {
            // The digest and exact property results come from the same
            // bound model. A changed relation may no longer generate the
            // old boundary row that failed: then the current obligations
            // are established from scratch.
            if let Some(checks) = question
                .as_ref()
                .ok()
                .and_then(|question| question.targets(&table).ok())
            {
                let bound = value(&checks.binding)?;
                let binding = context(&bound)?;
                if artifact.get("binding").and_then(Value::as_str) == Some(binding.as_str())
                    && same(artifact.get("variables"), bound.get("variables"))
                    && same(artifact.get("actions"), bound.get("actions"))
                {
                    self.checkpoint()?;
                    return self.proved(&bound, true);
                }
            }
            self.checkpoint()?;
        }
        let question = question.map_err(|error| refusal(&error))?;
        if oversized {
            // The finite question reads the table it is handed only after
            // it has bound the model.
            return Err(Error::refusal(FILE_LIMIT));
        }
        let result = if self.request.write_predicate.is_some() {
            question.freeze(&table)
        } else {
            question.check(&table)
        };
        self.checkpoint()?;
        let result = match result {
            Err(ExportError::Limit { message }) => {
                return Err(Error::Stopped(StopReason::Budget(message)));
            }
            other => other.map_err(|error| refusal(&error))?,
        };
        let result = value(&result)?;
        let bound = result.get("binding").unwrap_or(&NULL);
        if !same(artifact.get("variables"), bound.get("variables")) {
            return Err(Error::refusal(LAYOUT));
        }
        if artifact.get("binding").and_then(Value::as_str) == Some(context(bound)?.as_str())
            && !same(artifact.get("actions"), bound.get("actions"))
        {
            return Err(Error::refusal(ACTIONS));
        }
        if self.request.write_predicate.is_some() {
            self.save(&result)?;
        }
        self.proved(bound, false)
    }

    /// `save`: publishes the certificate of `result`, a coded table with
    /// its bound question.
    fn save(&self, result: &Value) -> Result<(), Error> {
        let Some(path) = &self.request.write_predicate else {
            return Ok(());
        };
        let field = |value: &Value, name: &str| json(value.get(name).unwrap_or(&NULL));
        let bound = result.get("binding").unwrap_or(&NULL);
        let mut artifact = Json::object([
            ("format", Json::from(formats::FINITE_INDUCTION_CERTIFICATE)),
            ("binding", Json::from(context(bound)?)),
            ("variables", field(bound, "variables")),
            ("actions", field(bound, "actions")),
            ("boundary", field(bound, "boundary")),
            ("predicate", field(result, "table")),
            ("producer_targets", field(result, "producer_targets")),
        ]);
        if let Some(key) = &self.key {
            let signature = Self::seal(key, &artifact)?;
            if let Json::Object(members) = &mut artifact {
                members.insert("seal".to_owned(), Json::from(signature));
            }
        }
        let bytes = certificate_bytes(&artifact)?;
        self.checkpoint()?;
        self.control.gate.publish(path, &bytes)
    }

    /// The certificate of a fresh check, or the reachable failure when a
    /// target is false.
    fn producer(&self) -> Result<Status, Error> {
        let produced = match self.load() {
            Ok(question) => {
                self.checkpoint()?;
                question.produce()
            }
            Err(error) => Err(error),
        };
        self.checkpoint()?;
        let result = match produced {
            Ok(result) => result,
            Err(ExportError::Failed { message }) if message.starts_with(finite::ASSUMPTION) => {
                let reason = message.trim_start_matches(finite::ASSUMPTION);
                return self.assumption_failed(reason);
            }
            Err(ExportError::Failed { message })
                if message.contains("false predicate ") || message.contains(finite::DEADLOCK) =>
            {
                return self.reachable_failure();
            }
            Err(ExportError::Limit { message }) => {
                return Err(Error::Stopped(StopReason::Budget(message)));
            }
            Err(error) => return Err(refusal(&error)),
        };
        let result = value(&result)?;
        if self.request.write_predicate.is_some() {
            self.save(&result)?;
        }
        self.proved(result.get("binding").unwrap_or(&NULL), false)
    }

    /// The row of an `ASSUME` that is not `TRUE`, which ends every check.
    fn assumption_failed(&self, reason: &str) -> Result<Status, Error> {
        let mut row = self.row();
        row.insert("verdict", "assumption-failure")
            .insert("reason", reason);
        self.report(row, Status::Violation)
    }

    /// `reachable_failure`: a candidate failure alone can be a
    /// counterexample to induction, so Core searches the original initial
    /// states, and the word it finds is replayed independently before it is
    /// reported.
    fn reachable_failure(&self) -> Result<Status, Error> {
        let found = core_search::reachable_failure(
            self.revision,
            core_search::SearchLimits {
                time: self.control.remaining(),
                cancel: Some(Arc::clone(&self.control.gate.reported)),
                #[cfg(test)]
                observer: self.control.gate.core_observer.clone(),
            },
            &|| self.checkpoint(),
        );
        self.checkpoint()?;
        let found = found?;
        let trace = json(&found.trace);
        let depth = found
            .trace
            .get("states")
            .and_then(Value::as_array)
            .map_or(0, Vec::len);
        let mut row = self.row();
        row.insert("verdict", found.verdict.as_str())
            .insert("ending", trace.get("ending").cloned().unwrap_or(Json::Null))
            .insert("depth", depth)
            .insert("trace", trace.clone())
            .insert("trace_validated", true);
        // One verdict row: a trace that cannot be written is named on the
        // violation's row and does not replace it.
        if let Some(path) = &self.request.trace {
            let mut bytes = pyjson::pack(&trace)?;
            bytes.push(b'\n');
            match self.control.gate.publish(path, &bytes) {
                Ok(()) => {}
                Err(Error::Refusal(reason)) => {
                    row.insert("trace_error", reason);
                }
                Err(other) => return Err(other),
            }
        }
        self.report(row, Status::Violation)
    }
}

/// What a certificate seal is computed over.
fn sealed(body: &Json) -> Json {
    Json::Array(vec![
        Json::from(formats::FINITE_INDUCTION_CERTIFICATE),
        Json::from(formats::IMPLEMENTATION.as_str()),
        body.clone(),
    ])
}

/// The bytes of a certificate file, or the stop when it is too large.
fn certificate_bytes(artifact: &Json) -> Result<Vec<u8>, Error> {
    let mut bytes = pyjson::pack(artifact)?;
    bytes.push(b'\n');
    if bytes.len() > files::MAX_BYTES {
        return Err(Error::Stopped(StopReason::Budget(FILE_LIMIT.to_owned())));
    }
    Ok(bytes)
}

/// Whether `table` is larger than the finite question reads: the Python
/// engine hands the table over packed, in a file of at most
/// [`files::MAX_BYTES`].
fn handed_over(table: &Value) -> Result<bool, Error> {
    Ok(pyjson::pack(&json(table))?.len() > files::MAX_BYTES)
}

/// `context`: the digest of a bound question.
fn context(bound: &Value) -> Result<String, Error> {
    seal::digest(&json(bound))
}

/// The refusal of a finite question, as the exporter words it.
fn refusal(error: &ExportError) -> Error {
    let reason = error.message();
    Error::refusal(if reason.is_empty() {
        NOT_ESTABLISHED
    } else {
        reason
    })
}

/// `value` as `serde_json` writes it.
fn value<T: serde::Serialize>(value: &T) -> Result<Value, Error> {
    serde_json::to_value(value).map_err(|error| Error::Bug(error.to_string()))
}

/// The certificate at `path`, read as `induction.read` reads it.
fn read(path: &Path) -> Result<Value, Error> {
    let bytes = files::read_capped(path, files::MAX_BYTES)
        .map_err(|error| Error::refusal(os_error(&error, path)))?
        .ok_or_else(|| Error::refusal(files::TOO_LARGE))?;
    files::parse_json(&bytes)
}

/// `json` as the engine's JSON. Object members keep `serde_json`'s order;
/// every use packs with sorted keys or compares by value.
fn json(value: &Value) -> Json {
    dive_symbolic::pyjson::from_serde(value)
}

/// A JSON number or Boolean as Python compares it: `True == 1 == 1.0`.
#[derive(Clone, Copy)]
enum Number {
    Int(i128),
    Float(f64),
}

fn number(value: &Value) -> Option<Number> {
    match value {
        Value::Bool(flag) => Some(Number::Int(i128::from(*flag))),
        Value::Number(number) => Some(
            number
                .as_i64()
                .map(|small| Number::Int(i128::from(small)))
                .or_else(|| number.as_u64().map(|large| Number::Int(i128::from(large))))
                .unwrap_or_else(|| Number::Float(number.as_f64().unwrap_or(f64::NAN))),
        ),
        _ => None,
    }
}

/// Whether two integers or floats are equal in Python: exactly, an
/// integer equal to a float only when the float is that integer.
#[expect(
    clippy::cast_possible_truncation,
    clippy::float_cmp,
    reason = "the conversions are guarded so that they are exact"
)]
fn same_number(left: Number, right: Number) -> bool {
    match (left, right) {
        (Number::Int(left), Number::Int(right)) => left == right,
        (Number::Float(left), Number::Float(right)) => left == right,
        (Number::Int(int), Number::Float(float)) | (Number::Float(float), Number::Int(int)) => {
            float.is_finite()
                && float.fract() == 0.0
                && float.abs() < 2f64.powi(126)
                && float as i128 == int
        }
    }
}

/// Python's `==` on two decoded JSON documents, where a missing one is
/// `None`.
fn same(left: Option<&Value>, right: Option<&Value>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => same_value(left, right),
        (None, None | Some(Value::Null)) | (Some(Value::Null), None) => true,
        _ => false,
    }
}

fn same_value(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Null, Value::Null) => true,
        (Value::String(left), Value::String(right)) => left == right,
        (Value::Array(left), Value::Array(right)) => {
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right)
                    .all(|(left, right)| same_value(left, right))
        }
        (Value::Object(left), Value::Object(right)) => {
            left.len() == right.len()
                && left
                    .iter()
                    .all(|(key, item)| right.get(key).is_some_and(|other| same_value(item, other)))
        }
        _ => match (number(left), number(right)) {
            (Some(left), Some(right)) => same_number(left, right),
            _ => false,
        },
    }
}

/// `str(OSError)` for an error on `path`: `[Errno 2] No such file or
/// directory: 'p.json'`. An error without an errno, or a path Python would
/// quote with characters `pyrepr` does not write, keeps Rust's text.
fn os_error(error: &io::Error, path: &Path) -> String {
    let text = error.to_string();
    let Some(code) = error.raw_os_error() else {
        return text;
    };
    let suffix = format!(" (os error {code})");
    let Some(message) = text.strip_suffix(&suffix) else {
        return text;
    };
    match pyrepr::str_repr(&python_path(path)) {
        Ok(name) => format!("[Errno {code}] {message}: {name}"),
        Err(_) => text,
    }
}

/// `str(Path(path))`: empty and `.` names dropped, separators collapsed, a
/// trailing separator removed, and exactly two leading separators kept.
fn python_path(path: &Path) -> String {
    let text = path.to_string_lossy();
    let root = if text.starts_with("//") && !text.starts_with("///") {
        "//"
    } else if text.starts_with('/') {
        "/"
    } else {
        ""
    };
    let names: Vec<&str> = text
        .split('/')
        .filter(|name| !name.is_empty() && *name != ".")
        .collect();
    let joined = format!("{root}{}", names.join("/"));
    if joined.is_empty() {
        ".".to_owned()
    } else {
        joined
    }
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
    use std::sync::{Arc, OnceLock, PoisonError};
    use std::time::{Duration, Instant};

    use serde_json::Value;

    use super::{
        ACTIONS, BOUNDARY, BOUNDARY_RULE, FILE_LIMIT, FORMAT, Gate, LAYOUT, NOT_ESTABLISHED,
        PROFILE, TABLE, certificate_bytes, files, formats, json, refusal, same,
    };
    use crate::symbolic::{
        CheckRequest, ExportError, Json, Outcome, ProofKey, Status, Strategy, check,
    };

    type Checked = Result<(), Box<dyn std::error::Error>>;

    /// `test_finite_certificate.py`'s model: `x` counts up inside `x < 2`.
    const BOUNDED: &str = "---- MODULE Bounded ----\nEXTENDS Naturals\nVARIABLE x\n\
        Init == x = 0\nNext == x' = x + 1\nStop == x' = 1\nInDomain == x < 2\n\
        Nonnegative == x >= 0\nNoBoundary == x < 2\nSmall == x < 1\n====\n";
    const BASE: &str = "INIT Init\nNEXT Next\nCONSTRAINT InDomain\nCHECK_DEADLOCK FALSE\n";
    const KEY: [u8; 32] = [7; 32];

    /// A fresh folder holding `Bounded.tla` and `Bounded.cfg`.
    struct Folder(PathBuf);

    impl Folder {
        fn new(name: &str, module: &str, config: &str) -> std::io::Result<Self> {
            let path = std::env::temp_dir().join(format!(
                "dive-finite-induction-{name}-{}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&path);
            std::fs::create_dir_all(&path)?;
            let folder = Self(path);
            folder.write("Bounded.tla", module)?;
            folder.write("Bounded.cfg", config)?;
            Ok(folder)
        }

        fn path(&self, name: &str) -> PathBuf {
            self.0.join(name)
        }

        fn write(&self, name: &str, text: &str) -> std::io::Result<()> {
            std::fs::write(self.path(name), text)
        }

        fn request(&self) -> CheckRequest {
            let mut request = CheckRequest::new(
                self.path("Bounded.tla"),
                self.path("Bounded.cfg"),
                Strategy::FiniteInduction,
            );
            request.proof_key = ProofKey::Bytes(KEY);
            request
        }
    }

    impl Drop for Folder {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// The single row of `request` and its status.
    fn one(request: &CheckRequest) -> Result<(Status, Value), Box<dyn std::error::Error>> {
        let mut rows = Vec::new();
        let outcome = check(request, &mut |row| {
            rows.push(row.dumps().unwrap_or_default());
        })?;
        let Outcome::Done(status) = outcome else {
            return Err("no status".into());
        };
        assert_eq!(rows.len(), 1, "{rows:?}");
        Ok((status, serde_json::from_str(&rows[0])?))
    }

    fn written(folder: &Folder) -> CheckRequest {
        let mut request = folder.request();
        request.write_predicate = Some(folder.path("certificate.json"));
        request
    }

    fn verified(folder: &Folder, name: &str) -> CheckRequest {
        let mut request = folder.request();
        request.verify_predicate = Some(folder.path(name));
        request
    }

    fn contains(row: &Value, field: &str, text: &str) -> bool {
        row[field]
            .as_str()
            .is_some_and(|value| value.contains(text))
    }

    #[test]
    fn a_certificate_is_written_identically_and_reused_under_its_seal() -> Checked {
        let folder = Folder::new("reuse", BOUNDED, &format!("{BASE}INVARIANT Nonnegative\n"))?;
        let (status, row) = one(&written(&folder))?;
        assert_eq!(status, Status::Success, "{row}");
        assert_eq!(row["proof"], "inductive-safety");
        assert_eq!(row["format"], "dive-finite-induction-report-v1");
        assert_eq!(row["encoding"], "finite-induction");
        assert_eq!(row["action_inventory"], serde_json::json!(["Next"]));
        assert_eq!(
            row["freshly_checked"],
            serde_json::json!(["Init", "target-on-prestates-and-boundary", "Next"])
        );
        assert!(Path::new(row["module"].as_str().unwrap_or_default()).is_absolute());
        let first = std::fs::read(folder.path("certificate.json"))?;
        one(&written(&folder))?;
        assert_eq!(std::fs::read(folder.path("certificate.json"))?, first);
        let artifact: Value = serde_json::from_slice(&first)?;
        assert_eq!(
            artifact["predicate"]["inside"].as_array().map(Vec::len),
            Some(2)
        );
        assert_eq!(
            artifact["predicate"]["boundary"].as_array().map(Vec::len),
            Some(1)
        );
        assert_eq!(artifact["seal"].as_str().map(str::len), Some(64));

        let (status, row) = one(&verified(&folder, "certificate.json"))?;
        assert_eq!(status, Status::Success, "{row}");
        assert_eq!(row["authorized_closure"], true);
        assert_eq!(row["reused_obligations"], 1);
        assert_eq!(
            row["freshly_checked"],
            serde_json::json!(["target-on-prestates-and-boundary"])
        );

        // Without the key, or under another, the seal authorizes nothing.
        for key in [ProofKey::None, ProofKey::Bytes([8; 32])] {
            let mut request = verified(&folder, "certificate.json");
            request.proof_key = key;
            let (status, row) = one(&request)?;
            assert_eq!(status, Status::Success, "{row}");
            assert_eq!(row["authorized_closure"], false);
            assert_eq!(row["reused_obligations"], 0);
        }

        // A deadline stops the check as the supervisor stops its worker.
        let mut request = verified(&folder, "certificate.json");
        request.budget.time_limit = Some(Duration::from_nanos(1));
        let (status, row) = one(&request)?;
        assert_eq!(status, Status::Stopped);
        assert_eq!(
            row,
            serde_json::json!({"verdict": "stopped", "reason": "time limit", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"})
        );

        // A boundary state that fails a new target fails the certificate,
        // signed or not.
        folder.write(
            "Bounded.cfg",
            &format!("{BASE}INVARIANT Nonnegative NoBoundary\n"),
        )?;
        for key in [ProofKey::Bytes(KEY), ProofKey::None] {
            let mut request = verified(&folder, "certificate.json");
            request.proof_key = key;
            let (status, row) = one(&request)?;
            assert_eq!(status, Status::Unsupported, "{row}");
            assert_eq!(row["proof"], "inconclusive");
            assert!(contains(&row, "failed_obligation", "NoBoundary"), "{row}");
        }

        // Another relation: the reuse is not authorized and the check runs
        // in full.
        folder.write(
            "Bounded.cfg",
            &format!(
                "{}INVARIANT NoBoundary\n",
                BASE.replace("NEXT Next", "NEXT Stop")
            ),
        )?;
        let (status, row) = one(&verified(&folder, "certificate.json"))?;
        assert_eq!(status, Status::Success, "{row}");
        assert_eq!(row["reused_obligations"], 0);
        Ok(())
    }

    #[test]
    fn a_certificate_reads_as_json_loads_reads_bytes() -> Checked {
        let folder = Folder::new("bytes", BOUNDED, &format!("{BASE}INVARIANT Nonnegative\n"))?;
        one(&written(&folder))?;
        let compact =
            serde_json::from_slice::<Value>(&std::fs::read(folder.path("certificate.json"))?)?
                .to_string();
        // Every integer token 0 written as `-0`.
        let mut negated = String::new();
        let mut previous = ' ';
        let mut characters = compact.chars().peekable();
        while let Some(character) = characters.next() {
            let next = characters.peek().copied().unwrap_or(' ');
            if character == '0' && "[,:".contains(previous) && ",]}".contains(next) {
                negated.push('-');
            }
            negated.push(character);
            previous = character;
        }
        assert!(negated.contains("-0"), "{compact}");
        folder.write("negated.json", &negated)?;
        folder.write("marked.json", &format!("\u{feff}{compact}"))?;
        for name in ["negated.json", "marked.json"] {
            let (status, row) = one(&verified(&folder, name))?;
            assert_eq!(status, Status::Success, "{name}: {row}");
            assert_eq!(row["authorized_closure"], true, "{name}");
            assert_eq!(row["reused_obligations"], 1, "{name}");
        }
        Ok(())
    }

    #[test]
    fn the_tlc_profile_is_refused() -> Checked {
        let folder = Folder::new(
            "profile",
            BOUNDED,
            &format!("{BASE}INVARIANT Nonnegative\n"),
        )?;
        for mut request in [written(&folder), verified(&folder, "certificate.json")] {
            request.compat_tlc = true;
            let (status, row) = one(&request)?;
            assert_eq!(status, Status::Unsupported);
            assert_eq!(row["verdict"], "unsupported");
            assert_eq!(row["reason"], PROFILE);
            assert_eq!(row["encoding"], "finite-induction");
        }
        assert!(!folder.path("certificate.json").exists());
        Ok(())
    }

    #[test]
    fn a_reachable_failure_is_found_by_core_and_replayed() -> Checked {
        let folder = Folder::new("reachable", BOUNDED, &format!("{BASE}INVARIANT Small\n"))?;
        let mut request = folder.request();
        request.trace = Some(folder.path("trace.json"));
        let (status, row) = one(&request)?;
        assert_eq!(status, Status::Violation, "{row}");
        assert_eq!(row["verdict"], "invariant-violation");
        assert_eq!(row["trace_validated"], true);
        assert_eq!(row["depth"], 2);
        assert_eq!(row["ending"]["name"], "Small");
        let mut expected = dive_symbolic::pyjson::pack(&json(&row["trace"]))?;
        expected.push(b'\n');
        assert_eq!(std::fs::read(folder.path("trace.json"))?, expected);
        Ok(())
    }

    #[test]
    fn a_reachable_deadlock_is_reported_with_its_trace() -> Checked {
        let module = "---- MODULE Bounded ----\nEXTENDS Naturals\nVARIABLE x\n\
            Init == x = 0\nNext == x < 2 /\\ x' = x + 1\nNonnegative == x >= 0\n====\n";
        let folder = Folder::new(
            "deadlock",
            module,
            "INIT Init\nNEXT Next\nINVARIANT Nonnegative\n",
        )?;
        let mut request = written(&folder);
        request.trace = Some(folder.path("trace.json"));
        let (status, row) = one(&request)?;
        assert_eq!(status, Status::Violation, "{row}");
        assert_eq!(row["verdict"], "deadlock");
        assert_eq!(row["trace_validated"], true);
        assert_eq!(row["depth"], 3);
        assert!(folder.path("trace.json").exists());
        assert!(!folder.path("certificate.json").exists());
        Ok(())
    }

    /// Where one state both fails an invariant and has no successor, Core
    /// checks the invariant first and so does the report.
    #[test]
    fn a_state_that_fails_and_deadlocks_reports_the_invariant() -> Checked {
        let module = "---- MODULE Bounded ----\nEXTENDS Naturals\nVARIABLE x\n\
            Init == x = 0\nNext == x < 2 /\\ x' = x + 1\nSmall == x < 2\n====\n";
        let folder = Folder::new("both", module, "INIT Init\nNEXT Next\nINVARIANT Small\n")?;
        let (status, row) = one(&written(&folder))?;
        assert_eq!(status, Status::Violation, "{row}");
        assert_eq!(row["verdict"], "invariant-violation");
        assert_eq!(row["depth"], 3);
        Ok(())
    }

    #[test]
    fn every_certificate_refusal_has_its_text() -> Checked {
        let folder = Folder::new(
            "refusals",
            BOUNDED,
            &format!("{BASE}INVARIANT Nonnegative\n"),
        )?;
        one(&written(&folder))?;
        let certificate: Value =
            serde_json::from_slice(&std::fs::read(folder.path("certificate.json"))?)?;
        let edited = |name: &str, value: Value| {
            let mut artifact = certificate.as_object().cloned().unwrap_or_default();
            if name == "predicate.extra" {
                if let Some(Value::Object(table)) = artifact.get_mut("predicate") {
                    table.insert("extra".into(), value);
                }
            } else {
                artifact.insert(name.into(), value);
            }
            Value::Object(artifact).to_string()
        };
        let cases = [
            ("list.json", "[]".to_owned(), FORMAT),
            (
                "format.json",
                edited("format", "finite-state-predicate-v1".into()),
                FORMAT,
            ),
            (
                "boundary.json",
                edited("boundary", "check-target-after-filter".into()),
                BOUNDARY,
            ),
            (
                "inventory.json",
                edited("actions", serde_json::json!({})),
                BOUNDARY,
            ),
            ("table.json", edited("predicate.extra", Value::Null), TABLE),
            (
                "layout.json",
                edited("variables", serde_json::json!(["y"])),
                LAYOUT,
            ),
            (
                "actions.json",
                edited("actions", serde_json::json!([])),
                ACTIONS,
            ),
        ];
        for (name, text, reason) in cases {
            folder.write(name, &text)?;
            let (status, row) = one(&verified(&folder, name))?;
            assert_eq!(status, Status::Unsupported, "{name}: {row}");
            assert_eq!(row["proof"], "inconclusive", "{name}");
            assert_eq!(row["failed_obligation"], reason, "{name}");
        }

        let mut request = folder.request();
        request.verify_predicate = Some("./missing.json".into());
        let (_, row) = one(&request)?;
        assert_eq!(
            row["failed_obligation"],
            "[Errno 2] No such file or directory: 'missing.json'"
        );

        let file = std::fs::File::create(folder.path("large.json"))?;
        file.set_len(u64::try_from(files::MAX_BYTES)? + 1)?;
        let (_, row) = one(&verified(&folder, "large.json"))?;
        assert_eq!(row["failed_obligation"], files::TOO_LARGE);
        Ok(())
    }

    #[test]
    fn an_unwritable_trace_keeps_the_violation() -> Checked {
        let folder = Folder::new(
            "unwritable",
            BOUNDED,
            "INIT Init\nNEXT Next\nCONSTRAINT InDomain\nCHECK_DEADLOCK FALSE\nINVARIANT Small\n",
        )?;
        let mut request = folder.request();
        request.trace = Some(folder.path("missing").join("trace.json"));
        let (status, row) = one(&request)?;
        assert_eq!(status, Status::Violation, "{row}");
        assert_eq!(row["verdict"], "invariant-violation");
        assert!(row["trace_error"].is_string(), "{row}");
        Ok(())
    }

    #[test]
    fn a_resource_cap_stops_a_verification() -> Checked {
        let module = "---- MODULE Bounded ----\nEXTENDS Naturals\nVARIABLE x\n\
            Init == x = 0\nNext == x' \\in 1..100001\nInDomain == x < 1\nOk == x >= 0\n====\n";
        let folder = Folder::new(
            "cap",
            module,
            "INIT Init\nNEXT Next\nCONSTRAINT InDomain\nCHECK_DEADLOCK FALSE\nINVARIANT Ok\n",
        )?;
        folder.write(
            "candidate.json",
            &serde_json::json!({
                "format": formats::FINITE_INDUCTION_CERTIFICATE,
                "boundary": BOUNDARY_RULE,
                "variables": ["x"],
                "actions": [],
                "predicate": {"columns": [[0]], "inside": [[0]], "boundary": []},
            })
            .to_string(),
        )?;
        let mut request = verified(&folder, "candidate.json");
        request.write_predicate = Some(folder.path("out.json"));
        let (status, row) = one(&request)?;
        assert_eq!(status, Status::Stopped, "{row}");
        assert_eq!(row["verdict"], "stopped");
        assert!(contains(&row, "reason", "row limit"), "{row}");
        assert!(!folder.path("out.json").exists());
        Ok(())
    }

    #[test]
    fn model_refusals_name_the_feature() -> Checked {
        let module = "---- MODULE Bounded ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
            Init == x = 0\nNext == x' = RandomElement({0, 1})\nNonnegative == x >= 0\n====\n";
        let folder = Folder::new(
            "random",
            module,
            "INIT Init\nNEXT Next\nINVARIANT Nonnegative\n",
        )?;
        let (status, row) = one(&written(&folder))?;
        assert_eq!(status, Status::Unsupported, "{row}");
        assert_eq!(row["verdict"], "unsupported");
        assert!(contains(&row, "reason", "RandomElement"), "{row}");
        assert!(!folder.path("certificate.json").exists());

        folder.write("certificate.json", "{}")?;
        let (_, row) = one(&verified(&folder, "certificate.json"))?;
        assert_eq!(row["failed_obligation"], FORMAT);
        Ok(())
    }

    #[test]
    fn the_messages_no_model_reaches_keep_their_text() {
        assert_eq!(
            refusal(&ExportError::Failed {
                message: String::new()
            }),
            dive_symbolic::Error::refusal(NOT_ESTABLISHED)
        );
        let large = Json::Str("a".repeat(files::MAX_BYTES));
        assert_eq!(
            certificate_bytes(&large),
            Err(dive_symbolic::Error::Stopped(
                dive_symbolic::StopReason::Budget(FILE_LIMIT.to_owned())
            ))
        );
        assert!(certificate_bytes(&Json::Null).is_ok());
    }

    #[test]
    fn documents_compare_as_python_compares_them() {
        let parse = |text: &str| serde_json::from_str::<Value>(text).ok();
        for (left, right, equal) in [
            ("[1, true]", "[1.0, 1]", true),
            ("[2]", "[2.5]", false),
            (r#"{"a": [null]}"#, r#"{"a": [null]}"#, true),
            (r#"{"a": 1}"#, r#"{"a": 1, "b": 2}"#, false),
            ("9007199254740993", "9007199254740992.0", false),
            (r#""x""#, r#"["x"]"#, false),
        ] {
            assert_eq!(
                same(parse(left).as_ref(), parse(right).as_ref()),
                equal,
                "{left} == {right}"
            );
        }
        assert!(!same(None, parse("[]").as_ref()));
    }

    #[test]
    fn nothing_is_published_after_a_stop_is_reported() -> Checked {
        let folder = Folder::new("gate", BOUNDED, BASE)?;
        let gate = Arc::new(Gate::default());
        gate.publish(&folder.path("before.json"), b"{}\n")?;
        assert!(folder.path("before.json").exists());

        // A publication in progress holds the lock: the stop is reported
        // only after it.
        let held = gate.lock.lock().unwrap_or_else(PoisonError::into_inner);
        let reporter = {
            let gate = Arc::clone(&gate);
            std::thread::spawn(move || gate.report())
        };
        std::thread::sleep(Duration::from_millis(50));
        assert!(!gate.reported());
        drop(held);
        reporter.join().map_err(|_| "the reporter panicked")?;
        assert!(gate.reported());

        assert_eq!(
            gate.publish(&folder.path("after.json"), b"{}\n"),
            Err(dive_symbolic::Error::Stopped(
                dive_symbolic::StopReason::Canceled
            ))
        );
        assert!(!folder.path("after.json").exists());
        Ok(())
    }

    #[test]
    fn a_stopped_check_ends_its_thread_promptly() -> Checked {
        // 90000 states to enumerate before Core searches for the failure
        // of `Small`: the deadline lands while the question enumerates.
        let module = "---- MODULE Bounded ----\nEXTENDS Naturals\nVARIABLE x\n\
            Init == x = 0\nNext == x' = x + 1\nInDomain == x < 90000\nSmall == x < 89999\n====\n";
        let folder = Folder::new(
            "prompt",
            module,
            "INIT Init\nNEXT Next\nCONSTRAINT InDomain\nCHECK_DEADLOCK FALSE\nINVARIANT Small\n",
        )?;
        let mut request = folder.request();
        request.trace = Some(folder.path("trace.json"));
        request.budget.time_limit = Some(Duration::from_millis(150));
        let mut rows = Vec::new();
        let (outcome, gate) = super::started(&request, &mut |row| {
            rows.push(row.dumps().unwrap_or_default());
        });
        let returned = std::time::Instant::now();
        assert_eq!(
            outcome,
            Err(dive_symbolic::Error::Stopped(
                dive_symbolic::StopReason::Budget("time limit".to_owned())
            ))
        );
        assert!(rows.is_empty(), "{rows:?}");
        while Arc::strong_count(&gate) > 1 {
            assert!(
                returned.elapsed() < Duration::from_millis(50),
                "the check's thread outlived the stop"
            );
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(!folder.path("trace.json").exists());
        Ok(())
    }

    #[derive(Debug)]
    struct CancelOnCoreNext {
        flag: Arc<AtomicBool>,
        observed_at: Arc<OnceLock<Instant>>,
        /// The largest `x` whose successors Core computed.
        furthest: Arc<AtomicI64>,
    }

    impl dive_core::debug::Observer for CancelOnCoreNext {
        fn prepared(&self, _: &dive_core::debug::SourceMap) -> Result<(), dive_core::Error> {
            Ok(())
        }

        fn enter(
            &self,
            _: dive_core::debug::Instruction,
            _: &dive_core::plan::Code,
            machine: &dive_core::Machine,
        ) -> Result<(), dive_core::Error> {
            let x = machine.s0.first().and_then(|value| value.as_int());
            if let Some(x) = x {
                self.furthest.fetch_max(x, Ordering::Relaxed);
            }
            if x == Some(1) && self.observed_at.set(Instant::now()).is_ok() {
                self.flag.store(true, Ordering::Relaxed);
            }
            Ok(())
        }

        fn returned(
            &self,
            _: dive_core::debug::Instruction,
            _: &dive_core::plan::Code,
            _: &dive_core::Machine,
            _: dive_core::debug::Returned<'_>,
        ) -> Result<(), dive_core::Error> {
            Ok(())
        }

        fn leave(&self) {}
    }

    #[test]
    fn cancellation_during_core_retires_the_finite_induction_worker() -> Checked {
        let module = "---- MODULE Bounded ----\nEXTENDS Naturals\nVARIABLE x\n\
            Init == x = 0\nNext == x' = x + 1\nInDomain == x < 90000\nSmall == x < 89999\n====\n";
        let folder = Folder::new("core-cancel", module, &format!("{BASE}INVARIANT Small\n"))?;
        let flag = Arc::new(AtomicBool::new(false));
        let observed_at = Arc::new(OnceLock::new());
        let furthest = Arc::new(AtomicI64::new(0));
        let gate = Arc::new(Gate {
            core_observer: Some(Arc::new(CancelOnCoreNext {
                flag: Arc::clone(&flag),
                observed_at: Arc::clone(&observed_at),
                furthest: Arc::clone(&furthest),
            })),
            ..Gate::default()
        });
        let mut request = folder.request();
        request.trace = Some(folder.path("trace.json"));
        request.budget.cancel = Some(flag);
        request.budget.time_limit = Some(Duration::from_secs(30));
        let mut rows = Vec::new();
        let outcome = super::watched(&request, &mut |row| rows.push(row.clone()), &gate);
        let returned = Instant::now();

        let observed = observed_at
            .get()
            .ok_or("the worker did not enter Core's Next")?;
        assert_eq!(
            outcome,
            Err(dive_symbolic::Error::Stopped(
                dive_symbolic::StopReason::Canceled
            ))
        );
        assert!(rows.is_empty(), "{rows:?}");
        // The thread must exit, and because Core stopped, not because it
        // finished: the uncanceled search computes the successors of every
        // x up to 89998. The deadline only keeps a hung thread from hanging
        // the test; it is far longer than scheduling delay under load.
        while Arc::strong_count(&gate) > 1 {
            assert!(
                returned.elapsed() < Duration::from_secs(20),
                "the check's thread outlived the stop"
            );
            std::thread::sleep(Duration::from_millis(1));
        }
        let furthest = furthest.load(Ordering::Relaxed);
        assert!(
            furthest < 89_998,
            "Core expanded x = {furthest}: the search ran on after the stop"
        );
        println!(
            "finite-induction worker exited in {:?} after Core cancellation, at x = {furthest}",
            observed.elapsed()
        );
        assert!(!folder.path("trace.json").exists());
        Ok(())
    }

    #[test]
    fn the_replay_after_core_waits_for_the_checkpoint() -> Checked {
        let folder = Folder::new("replay", BOUNDED, &format!("{BASE}INVARIANT Small\n"))?;
        let revision = folder.request().revisions.remove(0);
        let stopped = || -> Result<(), dive_symbolic::Error> {
            Err(dive_symbolic::Error::Stopped(
                dive_symbolic::StopReason::Canceled,
            ))
        };
        assert_eq!(
            super::core_search::reachable_failure(
                &revision,
                super::core_search::SearchLimits::default(),
                &stopped
            ),
            Err(dive_symbolic::Error::Stopped(
                dive_symbolic::StopReason::Canceled
            ))
        );
        Ok(())
    }

    #[test]
    fn an_interrupted_check_writes_no_certificate() -> Checked {
        let folder = Folder::new(
            "interrupted",
            BOUNDED,
            &format!("{BASE}INVARIANT Nonnegative\n"),
        )?;
        let mut request = written(&folder);
        request.budget.cancel = Some(Arc::new(AtomicBool::new(true)));
        let (status, row) = one(&request)?;
        assert_eq!(status, Status::Stopped);
        assert_eq!(
            row,
            serde_json::json!({"verdict": "stopped", "reason": "interrupted", "format": "dive-symbolic-terminal-report-v1", "profile": "dive"})
        );
        // The abandoned check stops at its next stage; give it the time to
        // try to publish.
        std::thread::sleep(Duration::from_millis(500));
        assert!(!folder.path("certificate.json").exists());
        Ok(())
    }

    /// The finite question's hook fires on either stop: the session's cancel
    /// hook or a stop the caller reported. Requiring both would let the
    /// question run on past an interrupt or deadline.
    #[test]
    fn the_question_hook_fires_on_either_stop() {
        let canceled = super::Control {
            limits: dive_symbolic::limits::Limits::default().with_cancel(Arc::new(|| true)),
            gate: Arc::new(Gate::default()),
            deadline: None,
        };
        assert!((canceled.hook())(), "a canceled session stops the question");
        let reported = super::Control {
            limits: dive_symbolic::limits::Limits::default(),
            gate: Arc::new(Gate::default()),
            deadline: None,
        };
        reported.gate.report();
        assert!((reported.hook())(), "a reported stop stops the question");
        let running = super::Control {
            limits: dive_symbolic::limits::Limits::default(),
            gate: Arc::new(Gate::default()),
            deadline: None,
        };
        assert!(!(running.hook())(), "nothing stops a running question");
    }
}
