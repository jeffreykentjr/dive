//! Frozen probe digests: the Rust engine against what the Python engine
//! printed when each slice merged, without running Python.
//!
//! `fixtures/probes/<slice>.json` holds, for every corpus entry a slice's
//! gates moved, the digests of the oracle's probe stream through that gate:
//! one record per group of events (a run of one stage in one segment; each
//! control event and `end` alone), with a rolling SHA-256 over the canonical
//! events. `scripts/symbolic/differential/digest.py` writes the files and
//! documents the digest; a slice regenerates its own file when it merges
//! (`digest.py write --slice NAME`), and nobody edits one by hand.
//!
//! - `digest_files_are_well_formed` and `digests_match_the_python_vectors`
//!   need no inputs: the second recomputes `fixtures/probes/vectors.json`, so
//!   the digest here cannot drift from `digest.py`'s.
//! - `frozen_digests_hold` runs the `probe` example on every frozen entry at
//!   one and at four image threads (`--image-threads`), and names the first
//!   group whose digest differs. An entry whose stream still matches but
//!   whose exported document no longer has its recorded digest is reported
//!   apart, as documents-only drift, with the `digest.py refresh` command
//!   that rewrites only those digests. It needs the exported documents, which
//!   `digest.py documents` writes without running an engine:
//!
//! ```sh
//! scripts/symbolic/differential/digest.py documents --out target/probe-documents
//! cargo build -p dive-symbolic --example probe
//! DIVE_PROBE_DOCUMENTS=$PWD/target/probe-documents cargo test -p dive-symbolic --test probes
//! ```
//!
//! `DIVE_PROBE_WIDTHS` (default `1,4`) lists the image-thread counts to run;
//! the pull-request gate runs `1` and the nightly suite `4`. At the first
//! count each entry also runs with `--initial-predicate-above 0`, which
//! builds every product `Init` as a predicate instead of enumerating it; the
//! stream must not change.
//!
//! Without `DIVE_PROBE_DOCUMENTS` it says so and checks nothing. The probe is
//! `DIVE_PROBE`, or the `probe` example of this test's own profile
//! (`cargo test -p dive-symbolic` builds it with the other targets).

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "test code: a failed expectation is a test failure"
)]

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use dive_symbolic::pyjson::{self, Json};
use num_bigint::BigInt;
use serde_json::Value;
use sha2::{Digest as _, Sha256};

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/probes");
const FORMAT: &str = "dive-probe-digests-v1";
const VECTORS_FORMAT: &str = "dive-probe-digest-vectors-v1";
const LIMIT: u64 = 100 * 1024;
const CONTROL: &[&str] = &["retry", "grow", "refusal", "unported"];
const SEGMENT: &[&str] = &["kind", "revision", "attempt", "trial"];

/// A parsed event: JSON with numbers kept as their text, so integers of any
/// size survive, and objects in their order.
#[derive(Clone, Debug)]
enum Node {
    Null,
    Bool(bool),
    Number(String),
    Text(String),
    List(Vec<Node>),
    Object(Vec<(String, Node)>),
}

impl Node {
    fn get(&self, key: &str) -> Option<&Node> {
        match self {
            Self::Object(members) => members
                .iter()
                .find(|(name, _)| name == key)
                .map(|(_, value)| value),
            _ => None,
        }
    }

    fn text(&self, key: &str) -> Option<&str> {
        match self.get(key) {
            Some(Self::Text(text)) => Some(text),
            _ => None,
        }
    }

    fn remove(&mut self, key: &str) {
        if let Self::Object(members) = self {
            members.retain(|(name, _)| name != key);
        }
    }

    /// The value Python's `json.loads` reads: an integer exactly, any other
    /// number as a float.
    fn json(&self) -> Json {
        match self {
            Self::Null => Json::Null,
            Self::Bool(flag) => Json::Bool(*flag),
            Self::Number(text) => text.parse::<BigInt>().map_or_else(
                |_| Json::Float(text.parse().expect("a JSON number")),
                Json::Int,
            ),
            Self::Text(text) => Json::from(text.as_str()),
            Self::List(items) => Json::Array(items.iter().map(Self::json).collect()),
            Self::Object(members) => Json::object(
                members
                    .iter()
                    .map(|(name, value)| (name.clone(), value.json())),
            ),
        }
    }
}

/// A JSON reader for one line of a probe stream.
struct Reader<'a> {
    text: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn parse(line: &str) -> Result<Node, String> {
        let mut reader = Reader {
            text: line.as_bytes(),
            at: 0,
        };
        let node = reader.value()?;
        reader.space();
        if reader.at == reader.text.len() {
            Ok(node)
        } else {
            Err(format!("trailing text at byte {}", reader.at))
        }
    }

    fn space(&mut self) {
        while self.text.get(self.at).is_some_and(u8::is_ascii_whitespace) {
            self.at += 1;
        }
    }

    fn eat(&mut self, byte: u8) -> bool {
        self.space();
        if self.text.get(self.at) == Some(&byte) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn word(&mut self, word: &str, node: Node) -> Result<Node, String> {
        if self.text[self.at..].starts_with(word.as_bytes()) {
            self.at += word.len();
            Ok(node)
        } else {
            Err(format!("unexpected text at byte {}", self.at))
        }
    }

    fn value(&mut self) -> Result<Node, String> {
        self.space();
        match self.text.get(self.at) {
            Some(b'{') => {
                self.at += 1;
                let mut members = Vec::new();
                if !self.eat(b'}') {
                    loop {
                        self.space();
                        let name = self.string()?;
                        if !self.eat(b':') {
                            return Err(format!("expected ':' at byte {}", self.at));
                        }
                        members.push((name, self.value()?));
                        if self.eat(b'}') {
                            break;
                        }
                        if !self.eat(b',') {
                            return Err(format!("expected ',' at byte {}", self.at));
                        }
                    }
                }
                Ok(Node::Object(members))
            }
            Some(b'[') => {
                self.at += 1;
                let mut items = Vec::new();
                if !self.eat(b']') {
                    loop {
                        items.push(self.value()?);
                        if self.eat(b']') {
                            break;
                        }
                        if !self.eat(b',') {
                            return Err(format!("expected ',' at byte {}", self.at));
                        }
                    }
                }
                Ok(Node::List(items))
            }
            Some(b'"') => self.string().map(Node::Text),
            Some(b't') => self.word("true", Node::Bool(true)),
            Some(b'f') => self.word("false", Node::Bool(false)),
            Some(b'n') => self.word("null", Node::Null),
            Some(b'-' | b'0'..=b'9') => {
                let start = self.at;
                while self.text.get(self.at).is_some_and(|byte| {
                    matches!(byte, b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
                }) {
                    self.at += 1;
                }
                let number = String::from_utf8_lossy(&self.text[start..self.at]).into_owned();
                Ok(Node::Number(number))
            }
            _ => Err(format!("unexpected text at byte {}", self.at)),
        }
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let digits = self
            .text
            .get(self.at..self.at + 4)
            .ok_or("a short \\u escape")?;
        self.at += 4;
        u32::from_str_radix(&String::from_utf8_lossy(digits), 16).map_err(|error| error.to_string())
    }

    fn string(&mut self) -> Result<String, String> {
        if self.text.get(self.at) != Some(&b'"') {
            return Err(format!("expected a string at byte {}", self.at));
        }
        self.at += 1;
        let mut bytes = Vec::new();
        loop {
            let byte = *self.text.get(self.at).ok_or("an unterminated string")?;
            self.at += 1;
            match byte {
                b'"' => break,
                b'\\' => {
                    let escape = *self.text.get(self.at).ok_or("an unterminated escape")?;
                    self.at += 1;
                    let character = match escape {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let high = self.hex4()?;
                            let code = if (0xd800..0xdc00).contains(&high)
                                && self.text[self.at..].starts_with(b"\\u")
                            {
                                self.at += 2;
                                let low = self.hex4()?;
                                0x10000 + ((high - 0xd800) << 10) + (low - 0xdc00)
                            } else {
                                high
                            };
                            char::from_u32(code).ok_or("a lone surrogate")?
                        }
                        _ => return Err(format!("a bad escape at byte {}", self.at)),
                    };
                    let mut buffer = [0; 4];
                    bytes.extend_from_slice(character.encode_utf8(&mut buffer).as_bytes());
                }
                _ => bytes.push(byte),
            }
        }
        String::from_utf8(bytes).map_err(|error| error.to_string())
    }
}

/// `fnmatch.fnmatchcase` for the patterns a drop list uses: `*` and `?`.
fn matches(pattern: &[u8], text: &[u8]) -> bool {
    match pattern.split_first() {
        None => text.is_empty(),
        Some((b'*', rest)) => (0..=text.len()).any(|skip| matches(rest, &text[skip..])),
        Some((b'?', rest)) => !text.is_empty() && matches(rest, &text[1..]),
        Some((byte, rest)) => text.first() == Some(byte) && matches(rest, &text[1..]),
    }
}

/// A `stage.field.key` drop: the key pattern directly inside the named
/// fields of that stage's events (`compare.scrub`).
struct Drop {
    stage: String,
    names: Vec<String>,
    pattern: String,
}

fn drops(list: &Value) -> Vec<Drop> {
    list.as_array()
        .expect("drop is a list")
        .iter()
        .map(|item| {
            let item = item.as_str().expect("a drop is a string");
            let mut parts: Vec<String> = item.split('.').map(str::to_owned).collect();
            assert!(parts.len() >= 2, "a drop names a stage and a key: {item}");
            assert!(
                !item.contains('['),
                "a drop pattern uses only * and ?: {item}"
            );
            let pattern = parts.pop().expect("a key pattern");
            let stage = parts.remove(0);
            Drop {
                stage,
                names: parts,
                pattern,
            }
        })
        .collect()
}

/// The drops of one frozen record: the file's, and the keys the record's
/// own `drop` masks for its entry (`digest.py`, normalize `[[mask]]`).
fn record_drops(file: &Value, record: &Value) -> Vec<Drop> {
    let mut all = drops(file);
    if !record["drop"].is_null() {
        all.extend(drops(&record["drop"]));
    }
    all
}

fn scrub(mut event: Node, drops: &[Drop], accidental: bool) -> Node {
    event.remove("seq");
    event.remove("note");
    let stage = event.text("stage").map(str::to_owned);
    for drop in drops {
        if stage.as_deref() != Some(drop.stage.as_str()) {
            continue;
        }
        let mut node = Some(&mut event);
        for name in &drop.names {
            node = node.and_then(|node| match node {
                Node::Object(members) => members
                    .iter_mut()
                    .find(|(key, _)| key == name)
                    .map(|(_, value)| value),
                _ => None,
            });
        }
        if let Some(Node::Object(members)) = node {
            members.retain(|(key, _)| !matches(drop.pattern.as_bytes(), key.as_bytes()));
        }
    }
    if accidental && matches!(stage.as_deref(), Some("refusal" | "retry")) {
        event.remove("reason");
        event.remove("class");
    }
    event
}

/// One group's record as the files write it, without the accidental flag.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Group {
    stage: String,
    envelope: Vec<String>,
    events: u64,
    hash: String,
}

impl Group {
    fn label(&self) -> String {
        format!(
            "{} (kind {}, revision {}, attempt {}, trial {}; {} events)",
            self.stage,
            self.envelope[0],
            self.envelope[1],
            self.envelope[2],
            self.envelope[3],
            self.events
        )
    }
}

fn field(event: &Node, key: &str) -> String {
    match event.get(key) {
        Some(Node::Text(text)) => text.clone(),
        Some(Node::Number(number)) => number.clone(),
        Some(other) => format!("{other:?}"),
        None => "null".to_owned(),
    }
}

/// The groups of a stream as (first, last + 1) positions.
fn boundaries(events: &[Node]) -> Vec<(usize, usize)> {
    let alone = |event: &Node| {
        event
            .text("stage")
            .is_some_and(|stage| stage == "end" || CONTROL.contains(&stage))
    };
    let mut spans = Vec::new();
    let mut start = 0;
    for position in 1..=events.len() {
        let here = &events[position - 1];
        let split = position == events.len()
            || alone(here)
            || alone(&events[position])
            || ["stage"]
                .iter()
                .chain(SEGMENT)
                .any(|key| field(here, key) != field(&events[position], key));
        if split {
            spans.push((start, position));
            start = position;
        }
    }
    spans
}

/// The digests of a stream's groups. `flags[i]` says whether group `i`
/// leaves out an accidental refusal text; without flags the stream is the
/// oracle's and its own `class` fields decide.
fn digests(events: &[Node], drops: &[Drop], flags: Option<&[bool]>) -> Vec<(Group, bool)> {
    let mut state: Vec<u8> = Vec::new();
    let mut groups = Vec::new();
    for (number, (start, stop)) in boundaries(events).into_iter().enumerate() {
        let group = &events[start..stop];
        let accidental = flags.map_or_else(
            || {
                group
                    .iter()
                    .any(|event| event.text("class") == Some("accidental"))
            },
            |flags| flags.get(number).copied().unwrap_or(false),
        );
        for event in group {
            let canonical = pyjson::pack(&scrub(event.clone(), drops, accidental).json())
                .expect("an event packs");
            let mut hasher = Sha256::new();
            hasher.update(&state);
            hasher.update(&canonical);
            state = hasher.finalize().to_vec();
        }
        let mut hash = String::new();
        for byte in &state[..8] {
            write!(hash, "{byte:02x}").expect("a string takes text");
        }
        let first = &group[0];
        groups.push((
            Group {
                stage: field(first, "stage"),
                envelope: SEGMENT.iter().map(|key| field(first, key)).collect(),
                events: u64::try_from(group.len()).expect("a small group"),
                hash,
            },
            accidental,
        ));
    }
    groups
}

fn frozen_group(record: &Value) -> (Group, bool) {
    let items = record.as_array().expect("a group is a list");
    assert!(
        items.len() == 7 || (items.len() == 8 && items[7] == "accidental"),
        "a group is [stage, kind, revision, attempt, trial, events, hash] with an optional \"accidental\": {record}"
    );
    let text = |value: &Value| {
        value
            .as_str()
            .map_or_else(|| value.to_string(), str::to_owned)
    };
    (
        Group {
            stage: text(&items[0]),
            envelope: items[1..5].iter().map(text).collect(),
            events: items[5].as_u64().expect("a count of events"),
            hash: text(&items[6]),
        },
        items.len() == 8,
    )
}

fn parse_stream(text: &str) -> Vec<Node> {
    text.lines()
        .enumerate()
        .map(|(number, line)| {
            Reader::parse(line)
                .unwrap_or_else(|error| panic!("line {}: {error}: {line}", number + 1))
        })
        .collect()
}

/// The digest files, as (slice, content).
fn digest_files() -> Vec<(String, Value)> {
    let mut files = Vec::new();
    for item in std::fs::read_dir(FIXTURES).expect("the probe fixtures directory") {
        let path = item.expect("a directory entry").path();
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .expect("a UTF-8 file name")
            .to_owned();
        if name == "vectors.json" {
            continue;
        }
        let slice = name
            .strip_suffix(".json")
            .unwrap_or_else(|| panic!("{name}: only <slice>.json files belong here"))
            .to_owned();
        let text = std::fs::read_to_string(&path).expect("a readable digest file");
        files.push((
            slice,
            serde_json::from_str(&text).unwrap_or_else(|error| panic!("{name}: {error}")),
        ));
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    files
}

#[test]
fn digest_files_are_well_formed() {
    let files = digest_files();
    assert!(!files.is_empty(), "no digest file in {FIXTURES}");
    for item in std::fs::read_dir(FIXTURES).expect("the probe fixtures directory") {
        let path = item.expect("a directory entry").path();
        let size = std::fs::metadata(&path).expect("metadata").len();
        assert!(
            size <= LIMIT,
            "{}: {size} bytes; the evidence policy allows {LIMIT}",
            path.display()
        );
    }
    for (slice, file) in &files {
        assert_eq!(file["format"], FORMAT, "{slice}.json: format");
        assert_eq!(file["slice"], slice.as_str(), "{slice}.json: slice");
        drops(&file["drop"]);
        let entries = file["entries"].as_array().expect("entries");
        assert!(!entries.is_empty(), "{slice}.json has no entry");
        let mut names: Vec<&str> = Vec::new();
        for record in entries {
            let name = record["entry"].as_str().expect("an entry id");
            assert!(!names.contains(&name), "{slice}.json: {name} twice");
            names.push(name);
            if !record["drop"].is_null() {
                let masked = drops(&record["drop"]);
                assert!(!masked.is_empty(), "{slice}.json: {name}: an empty drop");
                assert!(
                    masked
                        .iter()
                        .all(|drop| !drop.names.is_empty() && !drop.pattern.contains(['*', '?'])),
                    "{slice}.json: {name}: a record's drop names exact keys inside a field"
                );
            }
            let groups: Vec<(Group, bool)> = record["groups"]
                .as_array()
                .expect("groups")
                .iter()
                .map(frozen_group)
                .collect();
            assert!(!groups.is_empty(), "{slice}.json: {name} has no group");
            let events: u64 = groups.iter().map(|(group, _)| group.events).sum();
            assert_eq!(record["events"], events, "{slice}.json: {name}: events");
            for (group, _) in &groups {
                assert!(
                    group.hash.len() == 16 && group.hash.bytes().all(|b| b.is_ascii_hexdigit()),
                    "{slice}.json: {name}: hash {}",
                    group.hash
                );
                assert!(
                    group.events == 1 || !CONTROL.contains(&group.stage.as_str()),
                    "{slice}.json: {name}: a control group of {} events",
                    group.events
                );
            }
            let revisions = record["revisions"].as_array().expect("revisions");
            assert!(!revisions.is_empty(), "{slice}.json: {name}: no revision");
            assert_eq!(
                record["documents"].as_array().map(Vec::len),
                Some(revisions.len()),
                "{slice}.json: {name}: one document digest per revision"
            );
        }
    }
}

#[test]
fn digests_match_the_python_vectors() {
    let text = std::fs::read_to_string(Path::new(FIXTURES).join("vectors.json"))
        .expect("fixtures/probes/vectors.json");
    let vectors: Value = serde_json::from_str(&text).expect("vectors.json is JSON");
    assert_eq!(vectors["format"], VECTORS_FORMAT);
    let drops = drops(&vectors["drop"]);
    let streams = vectors["streams"].as_array().expect("streams");
    assert_ne!(streams.len(), 0, "vectors.json has no stream");
    for (number, stream) in streams.iter().enumerate() {
        let lines: Vec<&str> = stream["events"]
            .as_array()
            .expect("events")
            .iter()
            .map(|line| line.as_str().expect("an event line"))
            .collect();
        let events = parse_stream(&lines.join("\n"));
        // A stream cut at a gate position inside a group, as digest.py freezes one.
        let limit = stream.get("limit").map_or(events.len(), |limit| {
            usize::try_from(limit.as_u64().expect("a limit")).expect("a small limit")
        });
        let expected: Vec<(Group, bool)> = stream["groups"]
            .as_array()
            .expect("groups")
            .iter()
            .map(frozen_group)
            .collect();
        assert_eq!(
            digests(&events[..limit], &drops, None),
            expected,
            "stream {number}"
        );
    }
}

#[test]
fn reader_keeps_integers_and_escapes() {
    // U+00E9 and U+1F600 as JSON escapes; '\x5c' is the backslash.
    let escapes = format!("{0}u00e9{0}ud83d{0}ude00{0}n", '\x5c');
    let line = format!(
        r#"{{"b": 1267650600228229401496703205376, "a": "{escapes}", "c": [1.5, -2, true, null]}}"#
    );
    let node = Reader::parse(&line).expect("a JSON line");
    assert_eq!(node.text("a"), Some("\u{e9}\u{1f600}\n"));
    assert_eq!(
        String::from_utf8(pyjson::pack(&node.json()).expect("packs")).expect("ASCII"),
        format!(
            r#"{{"a":"{escapes}","b":1267650600228229401496703205376,"c":[1.5,-2,true,null]}}"#
        )
    );
    assert!(Reader::parse(r#"{"a": 1} x"#).is_err());
    assert!(Reader::parse(r#"{"a" 1}"#).is_err());
}

fn probe_command() -> PathBuf {
    if let Some(path) = std::env::var_os("DIVE_PROBE") {
        return PathBuf::from(path);
    }
    // target/<profile>/deps/probes-<hash> -> target/<profile>/examples/probe
    let exe = std::env::current_exe().expect("the test's own path");
    let profile = exe
        .parent()
        .and_then(Path::parent)
        .expect("a target directory");
    profile
        .join("examples")
        .join(format!("probe{}", std::env::consts::EXE_SUFFIX))
}

/// The first difference between an entry's frozen groups and the Rust
/// probe's stream, or None when every frozen group is reproduced.
fn first_difference(record: &Value, drops: &[Drop], stream: &str) -> Option<String> {
    let frozen: Vec<(Group, bool)> = record["groups"]
        .as_array()
        .expect("groups")
        .iter()
        .map(frozen_group)
        .collect();
    let events = parse_stream(stream);
    if events.last().and_then(|event| event.text("stage")) != Some("end") {
        return Some(format!(
            "the Rust probe's stream of {} events does not finish with end",
            events.len()
        ));
    }
    let stop = events
        .iter()
        .position(|event| event.text("stage") == Some("unported"));
    let unported = stop.map(|at| field(&events[at], "at"));
    let flags: Vec<bool> = frozen.iter().map(|(_, flag)| *flag).collect();
    // The frozen groups cover the first `events` events of the oracle's
    // stream, possibly part of a group, so the Rust stream is cut there too.
    let covered = usize::try_from(record["events"].as_u64().expect("a count of events"))
        .expect("a small count");
    let cut = stop.unwrap_or(events.len()).min(covered);
    let actual = digests(&events[..cut], drops, Some(&flags));
    for (number, (want, _)) in frozen.iter().enumerate() {
        match actual.get(number) {
            Some((got, _)) if got == want => {}
            Some((got, _)) => {
                return Some(format!(
                    "group {number}: frozen {} {}, the Rust probe {} {}",
                    want.label(),
                    want.hash,
                    got.label(),
                    got.hash
                ));
            }
            None => {
                return Some(format!(
                    "group {number}: frozen {}, but the Rust probe stops{}",
                    want.label(),
                    unported.map_or_else(String::new, |at| format!(" (unported at {at})"))
                ));
            }
        }
    }
    None
}

/// The request for a frozen entry, its documents in `folder`.
fn request(record: &Value, folder: &Path) -> String {
    let revisions: Vec<Value> = record["revisions"]
        .as_array()
        .expect("revisions")
        .iter()
        .enumerate()
        .map(|(number, revision)| {
            serde_json::json!({
                "module": revision["module"],
                "config": revision["config"],
                "document": folder.join(format!("revision-{number}.json")),
            })
        })
        .collect();
    serde_json::json!({
        "entry": record["entry"],
        "kind": record["kind"],
        "options": record["options"],
        "revisions": revisions,
    })
    .to_string()
}

/// The image-thread counts of `DIVE_PROBE_WIDTHS`, by default 1 and 4.
fn widths() -> Vec<usize> {
    std::env::var("DIVE_PROBE_WIDTHS")
        .unwrap_or_else(|_| "1,4".to_owned())
        .split(',')
        .map(|width| {
            width
                .trim()
                .parse()
                .ok()
                .filter(|width| (1..=8).contains(width))
                .expect("DIVE_PROBE_WIDTHS lists image-thread counts from 1 to 8")
        })
        .collect()
}

/// Runs the probe on one frozen entry at `width` image threads: the reason
/// its stream cannot be trusted or differs, or None when it holds.
fn check_frozen(
    probe: &Path,
    path: &Path,
    folder: &Path,
    width: usize,
    options: &[&str],
    record: &Value,
    drops: &[Drop],
) -> Option<String> {
    let output = Command::new(probe)
        .arg("--image-threads")
        .arg(width.to_string())
        .args(options)
        .arg(path)
        .current_dir(folder)
        .output()
        .expect("the probe runs");
    // The probe exits 0 also when the engine refuses; anything else
    // means the stream cannot be trusted.
    if !output.status.success() {
        let errors = String::from_utf8_lossy(&output.stderr);
        let tail: String = errors
            .chars()
            .rev()
            .take(2000)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect();
        return Some(format!(
            "the probe exited with {}: {}",
            output.status,
            tail.trim()
        ));
    }
    let Ok(stream) = String::from_utf8(output.stdout) else {
        return Some("the stream is not UTF-8".to_owned());
    };
    first_difference(record, drops, &stream)
}

/// The revisions of a frozen entry whose exported document in `folder` no
/// longer has the digest recorded when the slice was frozen.
fn document_drift(record: &Value, folder: &Path) -> Vec<String> {
    record["documents"]
        .as_array()
        .expect("documents")
        .iter()
        .enumerate()
        .filter_map(|(number, frozen)| {
            let bytes = std::fs::read(folder.join(format!("revision-{number}.json"))).ok()?;
            let now = Sha256::digest(&bytes)
                .iter()
                .fold(String::new(), |mut text, byte| {
                    let _ = write!(text, "{byte:02x}");
                    text
                });
            (frozen.as_str() != Some(now.as_str()))
                .then(|| format!("revision {number}'s document changed since freezing"))
        })
        .collect()
}

#[test]
fn frozen_digests_hold() {
    let Some(documents) = std::env::var_os("DIVE_PROBE_DOCUMENTS") else {
        eprintln!(
            "frozen_digests_hold: DIVE_PROBE_DOCUMENTS is not set, so no probe ran \
             (scripts/symbolic/differential/digest.py documents --out DIR writes them)"
        );
        return;
    };
    let documents = PathBuf::from(documents);
    let probe = probe_command();
    let widths = widths();
    assert!(
        probe.is_file(),
        "no probe at {} (cargo build -p dive-symbolic --example probe, or set DIVE_PROBE)",
        probe.display()
    );
    let mut failures = Vec::new();
    let mut documents_only = Vec::new();
    let mut stale: Vec<String> = Vec::new();
    let mut checked = 0;
    for (slice, file) in digest_files() {
        for record in file["entries"].as_array().expect("entries") {
            let drops = record_drops(&file["drop"], record);
            let name = record["entry"].as_str().expect("an entry id");
            let folder = documents.join(name);
            assert!(
                folder.is_dir(),
                "{} has no documents for {name}; rerun digest.py documents",
                documents.display()
            );
            let drift = document_drift(record, &folder);
            let failed = failures.len();
            let path = folder.join(format!("digest-request-{slice}.json"));
            std::fs::write(&path, request(record, &folder)).expect("the request is written");
            let predicate: &[&str] = &["--initial-predicate-above", "0"];
            let runs = widths
                .iter()
                .map(|&width| (width, &[][..]))
                .chain(widths.first().map(|&width| (width, predicate)));
            for (width, options) in runs {
                checked += 1;
                let failure = check_frozen(&probe, &path, &folder, width, options, record, &drops);
                if let Some(failure) = failure {
                    let initial = if options.is_empty() {
                        ""
                    } else {
                        ", Init as a predicate"
                    };
                    let documents = if drift.is_empty() {
                        String::new()
                    } else {
                        format!(" ({})", drift.join("; "))
                    };
                    failures.push(format!(
                        "{slice}.json: {name} at {width} image threads{initial}: {failure}{documents}"
                    ));
                }
            }
            if failures.len() == failed && !drift.is_empty() {
                documents_only.push(format!("{slice}.json: {name}: {}", drift.join("; ")));
                if !stale.contains(&slice) {
                    stale.push(slice.clone());
                }
            }
        }
    }
    assert!(checked > 0, "no frozen entry");
    assert!(
        failures.is_empty(),
        "{} of {checked} frozen entries drifted:\n{}",
        failures.len(),
        failures.join("\n")
    );
    // The streams still match: only the exported input moved, so this is
    // not a behavior change, but the frozen record is stale.
    assert!(
        documents_only.is_empty(),
        "documents-only drift in {} frozen entries: their streams still match the frozen \
         digests, but the exported documents changed since freezing. This is not a \
         behaviour change. Refresh their documents digests, which runs no engine and \
         moves nothing else:\n  scripts/symbolic/differential/digest.py refresh {}\n{}",
        documents_only.len(),
        stale
            .iter()
            .map(|slice| format!("--slice {slice}"))
            .collect::<Vec<_>>()
            .join(" "),
        documents_only.join("\n")
    );
}
