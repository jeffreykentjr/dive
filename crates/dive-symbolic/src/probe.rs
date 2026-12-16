//! Stage events for the differential ladder.
//!
//! Both engines can print one event per pipeline checkpoint for the same
//! request; a comparator stops at the first event that differs and so names
//! the stage at fault. The protocol is
//! `scripts/symbolic/differential/README.md`: the stages and their fields,
//! the order of a stream, and the control events.
//!
//! The engine reports to a [`Probe`]:
//!
//! - a binder says which model class it binds ([`Probe::begin`]);
//! - a pipeline says which stage is in progress ([`Probe::stage`]), so a
//!   refusal or a missing emitter is located (`at`);
//! - the emitter of a stage, in the `probe/` file of its area, builds the
//!   fields and reports them ([`Probe::event`]);
//! - a binder that gives up says why ([`Probe::failed`]): the next
//!   [`Probe::begin`] becomes a `retry` or `grow` event, or the driver ends
//!   the stream with a `refusal`.
//!
//! The default probe, [`Silent`], ignores all of it, and an emitter asks
//! [`Probe::enabled`] before it spends diagram walks on an event.
//!
//! [`Stream`] is the probe that writes the protocol's JSON lines. It adds
//! the envelope (`seq`, `index`, `entry`, `kind`, `revision`, `attempt`,
//! `trial`) to every event, and the driver of a run reports through it the
//! events no pipeline owns: `input`, `result`, `trace`, the control events
//! and `end`. Every `index` counts from 0 within its segment, and `end` is
//! always the last event, also after a refusal or `unported`. The emitters of
//! each area live in a file of their own under `probe/`, so the slice that
//! ports an area adds its events without touching this file. They build
//! their fields with [`encode`], which holds the one encoding of a Boolean
//! function, an engine value and a bit map.
//!
//! The Rust engine words every refusal itself, so the `class` of a `refusal`
//! or `retry` is always `named`. The Python emitter may write `accidental`
//! for the text of an exception nobody worded; the comparator then compares
//! the two events without `reason` and `class`.

use std::io::Write;

use sha2::{Digest, Sha256};

use crate::bdd::{Bdd, Manager};
use crate::count::Identities;
use crate::error::Error;
use crate::pyjson::Json;
use crate::pyrepr;
use crate::report::{Row, Status};
use crate::witness::Trace;

pub mod bind;
pub mod encode;
pub mod induction;
pub mod path;
pub mod permuted;
pub mod property;
pub mod property_infer;
pub mod recheck;
pub mod refine;
pub mod search;
pub mod whole;

/// Every stage in rank order: the `order` list of
/// `scripts/symbolic/differential/gates/H1.toml`.
pub const ORDER: &[&str] = &[
    "input",
    "constants",
    "assume",
    "spec",
    "layout.types",
    "layout.leaves",
    "whole.alphabets",
    "variables",
    "init",
    "constraint",
    "property",
    "witness",
    "effects",
    "partitions",
    "permutations",
    "whole.checks",
    "support",
    "certify",
    "sweep",
    "layer",
    "closure",
    "induction",
    "result",
    "trace",
    "end",
];

/// The control events. They belong to no segment and carry `at`, the stage
/// in progress.
pub const CONTROL: &[&str] = &["retry", "grow", "refusal", "unported"];

/// The stages written `stage[i]` in the protocol: their events carry
/// `index`.
pub const INDEXED: &[&str] = &[
    "assume",
    "layout.leaves",
    "whole.alphabets",
    "variables",
    "property",
    "witness",
    "effects",
    "partitions",
    "permutations",
    "certify",
    "sweep",
    "layer",
    "induction",
    "trace",
];

/// Receives the checkpoints of a run.
pub trait Probe {
    /// Whether events are wanted. Building one may cost diagram walks.
    fn enabled(&self) -> bool {
        false
    }

    /// A bind of a model of `kind` begins: `source`, `permuted`, `property`,
    /// `induction`, `path` or `whole`. Later events carry that kind, and the
    /// stage in progress is `constants`. The outermost binder calls this
    /// once, before anything that can refuse.
    fn begin(&mut self, kind: &'static str) {
        let _ = kind;
    }

    /// The stage in progress: the one whose event would come next.
    fn stage(&mut self, stage: &'static str) {
        let _ = stage;
    }

    /// One stage event with its fields. The probe adds the envelope and
    /// counts the index of a stage written `stage[i]`.
    fn event(&mut self, stage: &'static str, fields: &Row) {
        let _ = (stage, fields);
    }

    /// The bind in progress gave up with `error` at the stage in progress.
    fn failed(&mut self, error: &Error) {
        let _ = error;
    }

    /// The next inferred-layout trial of a property proof begins, because
    /// assignments left the layout of the last one: `escapes` is the
    /// protocol's `[variable, [keys]]` list. The binder calls this before
    /// [`Probe::begin`]; the first trial of a revision is not announced.
    fn trial(&mut self, escapes: &Json) {
        let _ = escapes;
    }

    /// Refinement request `number` of the revision begins and reads the
    /// document again. The first request, 0, is not announced.
    fn attempt(&mut self, number: usize) {
        let _ = number;
    }

    /// A new manager replaces the one whose diagrams the probe has seen: a
    /// symbolic-path check binds its next layout afresh. The binder calls
    /// this before [`Probe::begin`].
    fn fresh(&mut self) {}

    /// The protocol's encoding of the Boolean function `f` for the event
    /// being built. Emitters call [`encode::function`]. A probe that keeps
    /// the hashes of shared nodes between events, or the diagrams of an
    /// event, does so here.
    ///
    /// # Errors
    ///
    /// A stop, or [`Error::Bug`] for a handle of another manager.
    fn function(&mut self, manager: &mut Manager, f: &Bdd) -> Result<Json, Error> {
        encode::identity(&mut Identities::receipt(), manager, f)
    }
}

/// The text that follows the reason of an inconclusive named induction: the
/// state the BDD package happened to pick. A `refusal` of kind `induction`
/// keeps the reason before it and carries the whole text as its `note`.
pub const VALUATION: &str = "; symbolic source valuation ";

/// The probe that ignores every event.
///
/// ```
/// use dive_symbolic::probe::{Probe, Silent};
///
/// assert!(!Silent.enabled());
/// ```
#[derive(Clone, Copy, Debug, Default)]
pub struct Silent;

impl Probe for Silent {}

/// The lowercase hex SHA-256 of `bytes`: the `sha256` of an `input` event.
///
/// ```
/// use dive_symbolic::probe::digest;
///
/// assert!(digest(b"").starts_with("e3b0c442"));
/// ```
#[must_use]
pub fn digest(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut text = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        text.push(char::from(HEX[usize::from(byte >> 4)]));
        text.push(char::from(HEX[usize::from(byte & 15)]));
    }
    text
}

/// The probe that writes the protocol's stream, one JSON line per event.
///
/// The driver of a run opens each revision ([`Stream::revision`]), hands the
/// stream to the engine as its [`Probe`], reports what the engine returned
/// ([`Stream::row`] or [`Stream::failure`]) and closes with [`Stream::end`].
///
/// ```
/// use dive_symbolic::probe::Stream;
/// use dive_symbolic::{Error, Json};
///
/// let mut stream = Stream::new(Vec::new(), "flag", "source");
/// stream.revision(0, b"{}", &Json::Null);
/// stream.failure(&Error::refusal("values"));
/// let text = String::from_utf8(stream.end(2)?)?;
/// let lines: Vec<&str> = text.lines().collect();
/// assert!(lines[0].starts_with(
///     r#"{"seq": 0, "stage": "input", "entry": "flag", "kind": "source", "revision": 0, "attempt": 0, "trial": 0, "sha256": "44136fa3"#
/// ));
/// assert_eq!(
///     lines[1],
///     r#"{"seq": 1, "stage": "refusal", "entry": "flag", "kind": "source", "revision": 0, "attempt": 0, "trial": 0, "at": "constants", "verdict": "unsupported", "reason": "values", "class": "named"}"#
/// );
/// assert!(lines[2].ends_with(r#""exit": 2}"#));
/// assert_eq!(lines.len(), 3);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct Stream<W: Write> {
    out: W,
    seq: u64,
    entry: String,
    first_kind: &'static str,
    kind: &'static str,
    revision: usize,
    attempt: usize,
    trial: usize,
    stage: &'static str,
    /// The envelope of the segment in progress, and how many events of each
    /// indexed stage it has.
    segment: Option<(&'static str, usize, usize, usize)>,
    counts: Vec<(&'static str, u64)>,
    /// Where a bind gave up, until the next bind or the driver says what
    /// became of it.
    pending: Option<(&'static str, Error)>,
    input: Row,
    broken: Option<String>,
    /// The hashes of the nodes seen in this revision.
    identities: Identities,
    /// The event whose diagrams are kept, and those diagrams as node lists.
    dump: Option<u64>,
    dumped: Vec<Json>,
}

impl<W: Write> Stream<W> {
    /// A stream for corpus entry `entry` whose driver binds a model of
    /// `first_kind` first.
    pub fn new(out: W, entry: &str, first_kind: &'static str) -> Self {
        Self {
            out,
            seq: 0,
            entry: entry.to_owned(),
            first_kind,
            kind: first_kind,
            revision: 0,
            attempt: 0,
            trial: 0,
            stage: "input",
            segment: None,
            counts: Vec::new(),
            pending: None,
            input: Row::new(),
            broken: None,
            identities: Identities::receipt(),
            dump: None,
            dumped: Vec::new(),
        }
    }

    /// Keeps every diagram of event `seq` as a node list, for
    /// [`Stream::dumped`]: the `--dump-seq` of a probe.
    pub fn dump_at(&mut self, seq: u64) {
        self.dump = Some(seq);
    }

    /// The diagrams of the event [`Stream::dump_at`] named, in the order the
    /// event's emitter encoded them: `{"hash", "nodes": [[var, low, high],
    /// ...], "root"}` each. Empty until that event is written.
    #[must_use]
    pub fn dumped(&self) -> &[Json] {
        if self.dump.is_some_and(|seq| seq < self.seq) {
            &self.dumped
        } else {
            &[]
        }
    }

    /// The index of the next event of `stage` in the segment in progress.
    fn index(&mut self, stage: &'static str) -> u64 {
        if let Some((_, count)) = self.counts.iter_mut().find(|(name, _)| *name == stage) {
            *count += 1;
            return *count - 1;
        }
        self.counts.push((stage, 1));
        0
    }

    fn write(&mut self, stage: &str, fields: &Row) {
        let envelope = (self.kind, self.revision, self.attempt, self.trial);
        if CONTROL.contains(&stage) || stage == "end" {
            self.segment = None;
        } else if self.segment != Some(envelope) {
            self.segment = Some(envelope);
            self.counts.clear();
        }
        let mut event = Row::new();
        event.insert("seq", self.seq).insert("stage", stage);
        if let Some(indexed) = INDEXED.iter().find(|name| **name == stage) {
            let index = self.index(indexed);
            event.insert("index", index);
        }
        event
            .insert("entry", self.entry.as_str())
            .insert("kind", self.kind)
            .insert("revision", self.revision)
            .insert("attempt", self.attempt)
            .insert("trial", self.trial);
        for (key, value) in fields.iter() {
            event.insert(key, value.clone());
        }
        self.seq += 1;
        let written = event
            .dumps()
            .map_err(|error| error.to_string())
            .and_then(|line| writeln!(self.out, "{line}").map_err(|error| error.to_string()));
        if let Err(error) = written {
            self.broken.get_or_insert(error);
        }
    }

    /// Says what became of a bind that gave up, in the envelope of the bind
    /// of `kind` that follows it.
    fn announce(&mut self, kind: &'static str) {
        self.kind = kind;
        let Some((at, error)) = self.pending.take() else {
            return;
        };
        if let Error::Grow(coords) = &error {
            // The members are the Python reprs of `(path, member)` pairs.
            let members: Result<Vec<String>, Error> = coords
                .iter()
                .map(|coord| pyrepr::coord_repr(&coord.path, &coord.key))
                .collect();
            match members {
                Ok(mut members) => {
                    members.sort();
                    let mut fields = Row::new();
                    fields.insert("at", at).insert("members", members);
                    self.write("grow", &fields);
                }
                Err(unwritable) => {
                    self.broken.get_or_insert(unwritable.to_string());
                }
            }
            return;
        }
        let (cause, reason) = match &error {
            Error::NeedsValuePermutation(reason) => ("value-permutation", reason.clone()),
            // Python's ChangedRelation carries no text.
            Error::ChangedRelation => ("changed-relation", String::new()),
            other if kind == "whole" => ("whole-values", other.to_string()),
            other if kind == "path" => ("layout-choice", other.to_string()),
            other => ("restart", other.to_string()),
        };
        let mut fields = Row::new();
        fields
            .insert("cause", cause)
            .insert("at", at)
            .insert("reason", reason)
            .insert("class", "named");
        self.write("retry", &fields);
    }

    fn open(&mut self) {
        self.announce(self.first_kind);
        let input = self.input.clone();
        self.write("input", &input);
        self.stage = "constants";
    }

    /// Revision `index` begins: the driver read `document`, the exporter's
    /// bytes, under the request's `options`.
    pub fn revision(&mut self, index: usize, document: &[u8], options: &Json) {
        self.revision = index;
        self.attempt = 0;
        self.trial = 0;
        let mut input = Row::new();
        input
            .insert("sha256", digest(document))
            .insert("bytes", document.len())
            .insert("options", options.clone());
        self.input = input;
        // A revision may begin with a new manager; its nodes are not these.
        self.identities.clear();
        self.open();
    }

    /// Writes `refusal`. The class is `named`: the Rust engine words every
    /// reason itself.
    fn refusal(&mut self, verdict: &str, reason: Json, extra: Option<Json>) {
        let at = self.pending.take().map_or(self.stage, |(at, _)| at);
        let mut note = None;
        let mut reason = reason;
        if self.kind == "induction"
            && let Some((worded, _)) = reason.as_str().and_then(|text| text.split_once(VALUATION))
        {
            let worded = Json::from(worded);
            note = Some(Json::object([("reason", reason)]));
            reason = worded;
        }
        let mut fields = Row::new();
        fields
            .insert("at", at)
            .insert("verdict", verdict)
            .insert("reason", reason)
            .insert("class", "named");
        if let Some(extra) = extra {
            fields.insert("row", extra);
        }
        if let Some(note) = note {
            fields.insert("note", note);
        }
        self.write("refusal", &fields);
    }

    /// The driver has a row for the revision and, with a counterexample, its
    /// trace. A row without a result (`unsupported`, `stopped`, `error`) is
    /// the `refusal` event with the row's other fields; any other row is
    /// `result`, followed by one `trace[i]` per state.
    pub fn row(&mut self, row: &Row, trace: Option<&Trace>) {
        let verdict = row.get("verdict").and_then(Json::as_str);
        if let Some(verdict @ ("unsupported" | "stopped" | "error")) = verdict {
            let verdict = verdict.to_owned();
            let mut extra = row.clone();
            extra.remove("verdict");
            let reason = extra.remove("reason").unwrap_or_else(|| Json::from(""));
            let extra = extra.iter().next().is_some().then(|| extra.to_json());
            self.refusal(&verdict, reason, extra);
            return;
        }
        self.pending = None;
        self.stage = "result";
        let mut reported = row.clone();
        reported.remove("trace");
        let mut fields = Row::new();
        fields.insert("row", reported.to_json());
        self.write("result", &fields);
        for state in trace.map_or(&[][..], |trace| trace.states.as_slice()) {
            let mut fields = Row::new();
            fields.insert("values", Json::Object(state.clone()));
            self.write("trace", &fields);
        }
    }

    /// Reports a refusal at the stage in progress.
    pub fn refuse(&mut self, verdict: &str, error: &Error) {
        self.refusal(verdict, Json::from(error.to_string()), None);
    }

    /// [`Stream::refuse`] with the verdict of the error's status, as the
    /// driver of a session reports it.
    pub fn failure(&mut self, error: &Error) {
        let verdict = match error.status() {
            Status::Stopped => "stopped",
            Status::Unsupported => "unsupported",
            Status::Success | Status::Violation | Status::Error => "error",
        };
        self.refuse(verdict, error);
    }

    /// Writes `end` with the driver's exit status and returns the writer.
    ///
    /// # Errors
    ///
    /// The first failure to encode or write an event, as text.
    pub fn end(mut self, exit: u8) -> Result<W, String> {
        let mut fields = Row::new();
        fields.insert("exit", u64::from(exit));
        self.write("end", &fields);
        if let Err(error) = self.out.flush() {
            self.broken.get_or_insert(error.to_string());
        }
        match self.broken {
            Some(error) => Err(error),
            None => Ok(self.out),
        }
    }
}

impl<W: Write> Probe for Stream<W> {
    fn enabled(&self) -> bool {
        true
    }

    fn begin(&mut self, kind: &'static str) {
        self.announce(kind);
        self.stage = "constants";
    }

    fn stage(&mut self, stage: &'static str) {
        self.stage = stage;
    }

    fn event(&mut self, stage: &'static str, fields: &Row) {
        self.write(stage, fields);
    }

    fn failed(&mut self, error: &Error) {
        // The innermost binder reports first; its callers pass the same
        // error on.
        if self.pending.is_none() {
            self.pending = Some((self.stage, error.clone()));
        }
    }

    fn trial(&mut self, escapes: &Json) {
        self.trial += 1;
        if self.pending.is_none() {
            let mut fields = Row::new();
            fields
                .insert("cause", "layout-growth")
                .insert("at", self.stage)
                .insert("escapes", escapes.clone());
            self.write("retry", &fields);
        }
    }

    fn attempt(&mut self, number: usize) {
        self.attempt = number;
        self.trial = 0;
        self.open();
    }

    fn fresh(&mut self) {
        // The handles of the new manager are not those remembered.
        self.identities.clear();
    }

    fn function(&mut self, manager: &mut Manager, f: &Bdd) -> Result<Json, Error> {
        // The event being built is the next one written.
        if self.dump == Some(self.seq) && !manager.is_true(f) && !manager.is_false(f) {
            let nodes = encode::nodes(&mut self.identities, manager, f)?;
            self.dumped.push(nodes);
        }
        encode::identity(&mut self.identities, manager, f)
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::{CONTROL, INDEXED, ORDER, Probe, Stream, encode};
    use crate::bdd::{Bit, Manager};
    use crate::error::{Coord, Error};
    use crate::limits::Limits;
    use crate::pyjson::{self, Json};
    use crate::pyrepr::Key;
    use crate::report::Row;
    use crate::value::{Atom, Enumeration, Members, Value};

    #[test]
    fn stage_order_covers_the_stream() {
        assert_eq!(ORDER.first(), Some(&"input"));
        assert_eq!(ORDER.last(), Some(&"end"));
        assert!(CONTROL.iter().all(|stage| !ORDER.contains(stage)));
        assert!(INDEXED.iter().all(|stage| ORDER.contains(stage)));
    }

    fn lines(stream: Stream<Vec<u8>>, exit: u8) -> Result<Vec<String>, String> {
        let text = String::from_utf8(stream.end(exit)?).map_err(|error| error.to_string())?;
        Ok(text.lines().map(str::to_owned).collect())
    }

    /// The fields of an event line, after the envelope.
    fn fields(line: &str) -> &str {
        line.split_once(r#""trial": 0, "#)
            .map_or(line, |(_, fields)| fields)
    }

    #[test]
    fn an_index_counts_from_zero_in_each_segment() -> Result<(), String> {
        let mut stream = Stream::new(Vec::new(), "e", "source");
        stream.revision(0, b"x", &Json::Null);
        stream.begin("source");
        let none = Row::new();
        stream.event("assume", &none);
        stream.event("spec", &none);
        stream.event("assume", &none);
        // A retry with another model class ends the segment.
        stream.stage("layout.types");
        stream.failed(&Error::NeedsValuePermutation("records".to_owned()));
        stream.begin("permuted");
        stream.event("assume", &none);
        let lines = lines(stream, 0)?;
        let heads: Vec<&str> = lines
            .iter()
            .map(|line| line.split_once(r#", "entry""#).map_or("", |(head, _)| head))
            .collect();
        assert_eq!(
            heads,
            [
                r#"{"seq": 0, "stage": "input""#,
                r#"{"seq": 1, "stage": "assume", "index": 0"#,
                r#"{"seq": 2, "stage": "spec""#,
                r#"{"seq": 3, "stage": "assume", "index": 1"#,
                r#"{"seq": 4, "stage": "retry""#,
                r#"{"seq": 5, "stage": "assume", "index": 0"#,
                r#"{"seq": 6, "stage": "end""#,
            ]
        );
        assert!(lines[4].contains(r#""kind": "permuted""#), "{}", lines[4]);
        assert_eq!(
            fields(&lines[4]),
            r#""cause": "value-permutation", "at": "layout.types", "reason": "records", "class": "named"}"#
        );
        Ok(())
    }

    #[test]
    fn a_refusal_is_located_where_the_bind_gave_up() -> Result<(), String> {
        let mut stream = Stream::new(Vec::new(), "e", "source");
        stream.revision(0, b"x", &Json::Null);
        stream.begin("source");
        stream.stage("init");
        let error = Error::refusal("empty Init");
        stream.failed(&error);
        stream.stage("layer");
        stream.failure(&error);
        let lines = lines(stream, 2)?;
        assert_eq!(
            fields(&lines[1]),
            r#""at": "init", "verdict": "unsupported", "reason": "empty Init", "class": "named"}"#
        );
        assert_eq!(fields(&lines[2]), r#""exit": 2}"#);
        Ok(())
    }

    #[test]
    fn a_refinement_attempt_reads_the_document_again() -> Result<(), String> {
        let mut stream = Stream::new(Vec::new(), "e", "source");
        stream.revision(1, b"x", &Json::Null);
        stream.begin("source");
        stream.stage("layer");
        stream.failed(&Error::ChangedRelation);
        stream.attempt(1);
        let lines = lines(stream, 0)?;
        assert!(
            lines[1].contains(r#""stage": "retry""#) && lines[1].contains(r#""attempt": 1"#),
            "{}",
            lines[1]
        );
        assert!(
            lines[1].ends_with(
                r#""cause": "changed-relation", "at": "layer", "reason": "", "class": "named"}"#
            ),
            "{}",
            lines[1]
        );
        assert!(
            lines[2].contains(r#""stage": "input""#) && lines[2].contains(r#""revision": 1"#),
            "{}",
            lines[2]
        );
        Ok(())
    }

    #[test]
    fn a_row_without_a_result_is_a_refusal_with_its_other_fields() -> Result<(), String> {
        let mut stream = Stream::new(Vec::new(), "e", "source");
        stream.revision(0, b"x", &Json::Null);
        stream.stage("layer");
        let mut row = Row::terminal(&Error::refusal("outside finite layout"));
        row.insert("refinement_rounds", 2_u64);
        stream.row(&row, None);
        let mut result = Row::new();
        result
            .insert("verdict", "success")
            .insert("trace", Json::Null);
        stream.row(&result, None);
        let lines = lines(stream, 0)?;
        assert_eq!(
            fields(&lines[1]),
            r#""at": "layer", "verdict": "unsupported", "reason": "outside finite layout", "class": "named", "row": {"refinement_rounds": 2}}"#
        );
        assert_eq!(fields(&lines[2]), r#""row": {"verdict": "success"}}"#);
        Ok(())
    }

    #[test]
    fn an_inconclusive_induction_keeps_the_picked_state_in_its_note() -> Result<(), String> {
        let text = "undischarged initiation; symbolic source valuation {'x': 1}";
        let mut stream = Stream::new(Vec::new(), "e", "induction");
        stream.revision(0, b"x", &Json::Null);
        stream.stage("result");
        stream.refuse("inconclusive", &Error::refusal(text));
        let induction = lines(stream, 2)?;
        assert_eq!(
            fields(&induction[1]),
            r#""at": "result", "verdict": "inconclusive", "reason": "undischarged initiation", "class": "named", "note": {"reason": "undischarged initiation; symbolic source valuation {'x': 1}"}}"#
        );
        // Only a named induction words its reason that way.
        let mut stream = Stream::new(Vec::new(), "e", "source");
        stream.revision(0, b"x", &Json::Null);
        stream.refuse("unsupported", &Error::refusal(text));
        assert!(!lines(stream, 2)?[1].contains("note"));
        Ok(())
    }

    #[test]
    fn a_grow_lists_its_members_by_repr() -> Result<(), String> {
        let coord = |key| Coord {
            path: vec![Key::Model("x".to_owned())],
            key,
        };
        let mut stream = Stream::new(Vec::new(), "e", "source");
        stream.revision(0, b"x", &Json::Null);
        stream.begin("source");
        stream.stage("layer");
        stream.failed(&Error::Grow(vec![coord(Key::Int(2)), coord(Key::Int(10))]));
        stream.attempt(1);
        let lines = lines(stream, 0)?;
        assert!(lines[1].contains(r#""stage": "grow""#), "{}", lines[1]);
        assert!(
            lines[1].ends_with(
                r#""at": "layer", "members": ["(('x',), ('int', 10))", "(('x',), ('int', 2))"]}"#
            ),
            "{}",
            lines[1]
        );
        Ok(())
    }

    /// The oracle's encodings of two functions, from `probe.py`'s `Stream.bdd`
    /// and `Stream.nodes` on CUDD with the same variable order.
    #[test]
    fn functions_values_and_dumps_are_the_oracles() -> Result<(), Error> {
        let mut m = Manager::new(&Limits::default())?;
        let (b0, b1, b2) = (m.current(Bit(0))?, m.current(Bit(1))?, m.current(Bit(2))?);
        let b0_next = m.next(Bit(0))?;
        let not_b1 = m.not(&b1)?;
        let left = m.and(&b0, &not_b1)?;
        let f = m.or(&left, &b0_next)?;
        let both = m.and(&b0, &b2)?;
        let g = m.not(&both)?;

        let mut stream = Stream::new(Vec::new(), "e", "source");
        stream.revision(0, b"x", &Json::Null);
        // Event 1 is the one whose diagrams are kept.
        stream.dump_at(1);
        let encoded = encode::function(&mut m, &mut stream, &f)?;
        assert_eq!(
            pyjson::dumps(&encoded)?,
            r#"{"hash": "fea18ec7783a6cb71ea58ce79c77df000136c1f89b61ffdd59d1a4989c7060a6", "nodes": 5, "support": ["b0", "b0_next", "b1"]}"#
        );
        let truth = m.constant(true);
        let value = Value::Members(Rc::new(Members {
            items: [
                (Key::Int(1), g.clone()),
                (Key::Model("a".to_owned()), truth.clone()),
            ]
            .into_iter()
            .collect(),
            enumeration: Enumeration::Reducible,
        }));
        assert_eq!(
            pyjson::dumps(&encode::value(&mut m, &mut stream, &value)?)?,
            r#"{"members": [["('int', 1)", {"hash": "a79689841ca3e101ffead399af6c386ce09cea84ada28571eeb280ee674934e4", "nodes": 3, "support": ["b0", "b2"]}], ["'a'", "T"]], "enumeration": "REDUCIBLE"}"#
        );
        assert_eq!(stream.dumped().len(), 0);
        stream.event("constants", &Row::new());
        let dumped: Vec<String> = stream
            .dumped()
            .iter()
            .map(pyjson::dumps)
            .collect::<Result<_, _>>()?;
        assert_eq!(
            dumped,
            [
                r#"{"hash": "fea18ec7783a6cb71ea58ce79c77df000136c1f89b61ffdd59d1a4989c7060a6", "nodes": [["b0_next", -1, 1], ["b1", -1, 1], ["b0_next", -3, 1], ["b0", 2, 4]], "root": 5}"#,
                r#"{"hash": "a79689841ca3e101ffead399af6c386ce09cea84ada28571eeb280ee674934e4", "nodes": [["b2", -1, 1], ["b0", -1, 2]], "root": -3}"#,
            ]
        );
        // Diagrams of later events are not kept.
        encode::function(&mut m, &mut stream, &f)?;
        assert_eq!(stream.dumped().len(), 2);

        let atom = Value::Atom(Rc::new(Atom(
            [(Key::Bool(true), b0.clone())].into_iter().collect(),
        )));
        assert!(
            pyjson::dumps(&encode::value(&mut m, &mut stream, &atom)?)?
                .starts_with(r#"{"atom": [["('boolean', True)", {"hash": ""#)
        );
        // Bit names sort as strings: b10 before b2.
        let b10 = m.current(Bit(10))?;
        let map = encode::bits(
            &mut m,
            &mut stream,
            [
                (Bit(2).current(), &b2),
                (Bit(10).current(), &b10),
                (Bit(0).next(), &truth),
            ],
        )?;
        let Json::Array(pairs) = map else {
            return Err(Error::Bug("a bit map is a list".to_owned()));
        };
        let names: Vec<String> = pairs
            .iter()
            .map(|pair| {
                pyjson::dumps(pair).map(|text| text[..text.find(',').unwrap_or(0)].to_owned())
            })
            .collect::<Result<_, _>>()?;
        assert_eq!(names, [r#"["b0_next""#, r#"["b10""#, r#"["b2""#]);
        Ok(())
    }
}
