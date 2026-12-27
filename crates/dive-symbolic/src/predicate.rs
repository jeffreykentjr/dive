//! Predicate files.
//!
//! A closed set of states travels as a node list
//! ([`formats::PREDICATE`], `finite-state-predicate-v1`): every decision node
//! as `[bit, low, high]`, children before parents, and a root reference. A
//! reference is 1 for true, `i + 2` for node `i`, and negative for the
//! complement. The receiver never trusts the file: it checks the predicate
//! for induction against its own relation ([`step`]). The engine works on
//! bytes; `dive-api` reads at most [`MAX_BYTES`] + 1 bytes of the file and
//! publishes the bytes [`store`] and [`file`](fn@file) return.
//!
//! | Python (`induction.py`) | here |
//! | --- | --- |
//! | `encode(model, states, max_nodes)` | [`encode`] |
//! | `store(path, model, states, receipt)` | [`store`], [`file`](fn@file) |
//! | `read(path)` | [`read`] |
//! | `decode(doc, model, max_nodes=, format_name=)` | [`decode`] |
//! | `load(path, model, include_receipt=)` | [`load`], [`load_signed`] |
//!
//! [`read`] accepts what `json.loads` accepts on the bytes of a file (UTF-8,
//! UTF-16 or UTF-32, as Python detects them), and [`decode`] applies
//! Python's checks to whatever the document holds, in Python's order, so
//! every file either engine accepts reads to the same function and every
//! refusal Python words on purpose has its text. Where Python fails by
//! accident (a `KeyError`, a `TypeError`, a JSON syntax error) the refusal is
//! named here instead; `docs/developer/symbolic-port-differences.md` (E5a)
//! lists those texts and the two corners where the readers differ.
//!
//! Ported from `scripts/symbolic/induction.py` (`encode`, `store`, `read`,
//! `decode`, `load`) and the bit-level predicate branch of `engine.py`'s
//! `check_revisions` ([`step`]).

use std::borrow::Cow;

use dive_bdd::{BddManager as _, PredicateNode, PredicateNodes, Var};
use num_bigint::BigInt;

use crate::bdd::{Bdd, Bit, Manager};
use crate::error::Error;
use crate::formats;
use crate::induction;
use crate::model::Cx;
use crate::ordered::OrderedMap;
use crate::pyjson::{self, Json, Style};

/// The largest predicate file, in bytes.
pub const MAX_BYTES: usize = 16 << 20;

/// The most nodes a predicate may have.
pub const MAX_NODES: usize = 100_000;

/// The deepest nesting of arrays and objects [`read`] accepts. Python's
/// reader stops at its recursion limit, which is lower.
pub const MAX_DEPTH: usize = 1000;

/// The most digits an integer in a predicate file may have: the limit
/// `CPython` puts on converting decimal text to an integer.
pub const MAX_INT_DIGITS: usize = 4300;

/// The member of a predicate file that holds its closure receipt.
pub const RECEIPT: &str = "closure_receipt";

/// Refusal: the closed set has more than [`MAX_NODES`] nodes.
pub const NODE_LIMIT: &str = "predicate exceeds the node limit";
/// Refusal: the file has more than [`MAX_BYTES`] bytes.
pub const FILE_LIMIT: &str = "predicate exceeds the file limit";
/// Refusal: another format, or more nodes than the reader allows.
pub const UNSUPPORTED: &str = "unsupported predicate format or size";
/// Refusal: a reference that is not an earlier node, true or a complement.
pub const INVALID_EDGE: &str = "invalid predicate edge";
/// Refusal: a node decides a bit the model does not have.
pub const UNKNOWN_BIT: &str = "unknown predicate bit";

/// The current-state variables of bits `0..width`: the model's `variables`.
fn variables(width: u32) -> Vec<Var> {
    (0..width).map(|bit| Bit(bit).current()).collect()
}

/// `induction.encode`: the document of `states` over the bits `0..width`,
/// `{"format", "nodes", "root"}` in that order.
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::{Limits, predicate, pyjson};
///
/// let mut m = Manager::new(&Limits::default())?;
/// let x = m.current(Bit(0))?;
/// let doc = predicate::encode(&m, 1, &x, predicate::MAX_NODES)?;
/// assert_eq!(
///     pyjson::dumps(&doc)?,
///     r#"{"format": "finite-state-predicate-v1", "nodes": [[0, -1, 1]], "root": 2}"#
/// );
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// [`NODE_LIMIT`] when `states` has more than `max_nodes` decision nodes;
/// [`Error::Bug`] when it depends on a bit outside `0..width` or on a
/// next-state bit.
pub fn encode(
    manager: &Manager,
    width: u32,
    states: &Bdd,
    max_nodes: usize,
) -> Result<Json, Error> {
    if manager.dag_size(states)?.saturating_sub(1) > max_nodes {
        return Err(Error::refusal(NODE_LIMIT));
    }
    let exported = manager
        .native()
        .export_nodes(&variables(width), &[states])?;
    let [root] = exported.roots.as_slice() else {
        return Err(Error::Bug(
            "an export of one root has another number".to_owned(),
        ));
    };
    let nodes = exported
        .nodes
        .iter()
        .map(|node| {
            Json::Array(vec![
                Json::from(u64::from(node.bit)),
                Json::from(node.low),
                Json::from(node.high),
            ])
        })
        .collect();
    Ok(Json::object([
        ("format", Json::from(formats::PREDICATE)),
        ("nodes", Json::Array(nodes)),
        ("root", Json::from(*root)),
    ]))
}

/// The bytes of the predicate file for the closed set `states` of the
/// model in `cx`: [`file`](fn@file) without a receipt.
///
/// # Errors
///
/// As [`file`](fn@file).
pub fn store(cx: &mut Cx<'_>, states: &Bdd) -> Result<Vec<u8>, Error> {
    file(cx.manager, cx.model.width, states, None)
}

/// `induction.store`: the bytes of the predicate file for `states` over the
/// bits `0..width`, compact JSON and a newline. With a `receipt` the file
/// carries it as [`RECEIPT`], unless that makes the file longer than
/// [`MAX_BYTES`]; then the file is written without it, and the next run
/// discharges every obligation again.
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::{Json, Limits, predicate};
///
/// let mut m = Manager::new(&Limits::default())?;
/// let x = m.current(Bit(1))?;
/// let none = m.not(&x)?;
/// assert_eq!(
///     predicate::file(&m, 2, &none, None)?,
///     b"{\"format\":\"finite-state-predicate-v1\",\"nodes\":[[1,-1,1]],\"root\":-2}\n"
/// );
/// let signed = predicate::file(&m, 2, &none, Some(&Json::object([("mac", Json::from("0"))])))?;
/// assert!(signed.ends_with(b",\"closure_receipt\":{\"mac\":\"0\"}}\n"));
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// [`NODE_LIMIT`] past [`MAX_NODES`] nodes, [`FILE_LIMIT`] past
/// [`MAX_BYTES`] bytes without the receipt, or [`Error::Bug`] as
/// [`encode`].
pub fn file(
    manager: &Manager,
    width: u32,
    states: &Bdd,
    receipt: Option<&Json>,
) -> Result<Vec<u8>, Error> {
    file_within(manager, width, states, receipt, MAX_BYTES)
}

fn file_within(
    manager: &Manager,
    width: u32,
    states: &Bdd,
    receipt: Option<&Json>,
    limit: usize,
) -> Result<Vec<u8>, Error> {
    let doc = encode(manager, width, states, MAX_NODES)?;
    if let Some(receipt) = receipt {
        let mut signed = doc.clone();
        if let Json::Object(members) = &mut signed {
            members.insert(RECEIPT.to_owned(), receipt.clone());
        }
        let data = line(&signed)?;
        if data.len() <= limit {
            return Ok(data);
        }
    }
    let data = line(&doc)?;
    if data.len() > limit {
        return Err(Error::refusal(FILE_LIMIT));
    }
    Ok(data)
}

/// `json.dumps(doc, separators=(",", ":")).encode("ascii") + b"\n"`.
fn line(doc: &Json) -> Result<Vec<u8>, Error> {
    let mut data = pyjson::dumps_with(doc, Style::COMPACT)?.into_bytes();
    data.push(b'\n');
    Ok(data)
}

/// `induction.read`: the JSON document in the bytes of a predicate file.
/// The caller reads at most [`MAX_BYTES`] + 1 bytes, so an oversized file is
/// refused by name.
///
/// A string that holds a lone surrogate, which a Rust [`String`] cannot,
/// reads with U+FFFD in its place.
///
/// ```
/// use dive_symbolic::{Json, predicate};
///
/// let doc = predicate::read(b"{\"root\": -1, \"extra\": NaN}")?;
/// assert_eq!(doc.get("root"), Some(&Json::from(-1_i64)));
/// assert_eq!(
///     predicate::read(&vec![b' '; predicate::MAX_BYTES + 1]),
///     Err(dive_symbolic::Error::refusal(predicate::FILE_LIMIT))
/// );
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// [`FILE_LIMIT`], or a refusal that starts `unreadable predicate file: `
/// for bytes `json.loads` rejects (or nesting deeper than [`MAX_DEPTH`]).
pub fn read(bytes: &[u8]) -> Result<Json, Error> {
    if bytes.len() > MAX_BYTES {
        return Err(Error::refusal(FILE_LIMIT));
    }
    let text = text(bytes)?;
    Reader {
        text: text.as_bytes(),
        source: &text,
    }
    .document()
}

/// `induction.decode`: the function of the node list `doc` over the bits
/// `0..width`. The list need not be reduced or ordered; it is rebuilt with
/// `ite` node by node, as Python does. A whole-values predicate passes its
/// own `format` and `max_nodes`.
///
/// The checks are Python's, on whatever JSON `doc` is: `nodes` may be any
/// value with a length (an object's keys and a string's characters are its
/// items), each item must unpack into three, a bit must be an integer below
/// `width`, and a reference an integer naming true, an earlier node, or the
/// complement of either.
///
/// ```
/// use dive_symbolic::bdd::{Bit, Manager};
/// use dive_symbolic::{Error, Limits, formats, predicate};
///
/// let mut m = Manager::new(&Limits::default())?;
/// let doc = predicate::read(br#"{"format":"finite-state-predicate-v1","nodes":[[0,1,-1]],"root":2}"#)?;
/// let states = predicate::decode(&mut m, 1, &doc, predicate::MAX_NODES, formats::PREDICATE)?;
/// let x = m.current(Bit(0))?;
/// assert_eq!(states, m.not(&x)?);
/// assert_eq!(
///     predicate::decode(&mut m, 0, &doc, predicate::MAX_NODES, formats::PREDICATE),
///     Err(Error::refusal(predicate::UNKNOWN_BIT))
/// );
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// [`UNSUPPORTED`], [`UNKNOWN_BIT`] or [`INVALID_EDGE`] as Python words
/// them; a refusal that starts `malformed predicate file: ` where Python
/// raises a `KeyError`, `TypeError` or unpacking `ValueError`; a stop from
/// the node budget or the cancel hook.
pub fn decode(
    manager: &mut Manager,
    width: u32,
    doc: &Json,
    max_nodes: usize,
    format: &str,
) -> Result<Bdd, Error> {
    if member(doc, "format")?.as_str() != Some(format) {
        return Err(Error::refusal(UNSUPPORTED));
    }
    let listed = member(doc, "nodes")?;
    let count = length(listed).ok_or_else(|| malformed("\"nodes\" has no length"))?;
    if count > max_nodes {
        return Err(Error::refusal(UNSUPPORTED));
    }
    let mut nodes = Vec::with_capacity(count);
    for item in items(listed) {
        // Measured first, so that a long item is not split up to find out.
        if length(&item) != Some(3) {
            return Err(malformed("a node is not three entries"));
        }
        let Ok([bit, low, high]) = <[_; 3]>::try_from(items(&item).collect::<Vec<_>>()) else {
            return Err(Error::Bug(
                "an item of length 3 has another number".to_owned(),
            ));
        };
        let bit = bit
            .as_int()
            .and_then(|bit| u32::try_from(bit).ok())
            .filter(|&bit| bit < width)
            .ok_or_else(|| Error::refusal(UNKNOWN_BIT))?;
        // References below `nodes.len() + 2`: true and the nodes so far.
        let known = nodes.len() + 2;
        let high = edge(&high, known)?;
        let low = edge(&low, known)?;
        nodes.push(PredicateNode { bit, low, high });
    }
    let root = edge(member(doc, "root")?, nodes.len() + 2)?;
    manager.check()?;
    let built = manager.native_mut().import_nodes(
        &variables(width),
        &PredicateNodes {
            nodes,
            roots: vec![root],
        },
    )?;
    built
        .into_iter()
        .next()
        .ok_or_else(|| Error::Bug("an import of one root returned none".to_owned()))
}

/// A reference below `known` in absolute value and not zero.
fn edge(reference: &Json, known: usize) -> Result<i64, Error> {
    reference
        .as_int()
        .and_then(|reference| i64::try_from(reference).ok())
        .filter(|reference| {
            usize::try_from(reference.unsigned_abs()).is_ok_and(|size| 0 < size && size < known)
        })
        .ok_or_else(|| Error::refusal(INVALID_EDGE))
}

/// `doc[name]` on a document that must be an object holding `name`.
fn member<'a>(doc: &'a Json, name: &str) -> Result<&'a Json, Error> {
    let Json::Object(members) = doc else {
        return Err(malformed("not an object"));
    };
    members
        .get(&name.to_owned())
        .ok_or_else(|| malformed(&format!("no \"{name}\"")))
}

/// What Python's `len(value)` is: an array's items, an object's members, a
/// string's characters. Other values have no length.
fn length(value: &Json) -> Option<usize> {
    match value {
        Json::Array(items) => Some(items.len()),
        Json::Object(members) => Some(members.len()),
        Json::Str(text) => Some(text.chars().count()),
        Json::Null | Json::Bool(_) | Json::Int(_) | Json::Float(_) => None,
    }
}

/// What Python's `for x in value` yields, for a value with a [`length`]:
/// an array's items, an object's keys, a string's characters.
fn items(value: &Json) -> Box<dyn Iterator<Item = Cow<'_, Json>> + '_> {
    match value {
        Json::Array(items) => Box::new(items.iter().map(Cow::Borrowed)),
        Json::Object(members) => Box::new(
            members
                .keys()
                .map(|key| Cow::Owned(Json::from(key.as_str()))),
        ),
        Json::Str(text) => Box::new(
            text.chars()
                .map(|character| Cow::Owned(Json::Str(character.to_string()))),
        ),
        Json::Null | Json::Bool(_) | Json::Int(_) | Json::Float(_) => Box::new(std::iter::empty()),
    }
}

fn malformed(what: &str) -> Error {
    Error::refusal(format!("malformed predicate file: {what}"))
}

fn unreadable(what: &str) -> Error {
    Error::refusal(format!("unreadable predicate file: {what}"))
}

/// `induction.load`: the predicate in the bytes of a predicate file, over
/// the bits of the model in `cx`.
///
/// # Errors
///
/// As [`read`] and [`decode`].
pub fn load(cx: &mut Cx<'_>, bytes: &[u8]) -> Result<Bdd, Error> {
    load_signed(cx.manager, cx.model.width, bytes).map(|(states, _)| states)
}

/// `induction.load(..., include_receipt=True)`: the predicate over the bits
/// `0..width` and the file's [`RECEIPT`], if it has one that is not `null`.
/// The receipt is not checked here; `seal::Receipt::checked` decides what
/// it authorizes.
///
/// ```
/// use dive_symbolic::bdd::Manager;
/// use dive_symbolic::{Json, Limits, predicate};
///
/// let mut m = Manager::new(&Limits::default())?;
/// let raw = br#"{"format":"finite-state-predicate-v1","nodes":[],"root":1,"closure_receipt":{"mac":"0"}}"#;
/// let (states, receipt) = predicate::load_signed(&mut m, 0, raw)?;
/// assert!(m.is_true(&states));
/// assert_eq!(receipt, Some(Json::object([("mac", Json::from("0"))])));
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// As [`read`] and [`decode`]. Every refusal is one the Python engine meets
/// as a `ValueError`, `KeyError` or `TypeError`, which a property proof that
/// also writes a predicate treats as a candidate that failed.
pub fn load_signed(
    manager: &mut Manager,
    width: u32,
    bytes: &[u8],
) -> Result<(Bdd, Option<Json>), Error> {
    let doc = read(bytes)?;
    let states = decode(manager, width, &doc, MAX_NODES, formats::PREDICATE)?;
    let receipt = doc
        .get(RECEIPT)
        .filter(|receipt| **receipt != Json::Null)
        .cloned();
    Ok((states, receipt))
}

/// The predicate branch of `engine.py`'s `check_revisions` for a bit-level
/// model: checks a predicate for induction ([`induction::verify`]) and
/// returns the obligation that failed. The predicate is the file in
/// `verify` (`--verify-predicate`), read over the model's bits; with none
/// it is the conjunction of the configured invariants
/// (`--prove-inductive`).
///
/// # Errors
///
/// As [`load`] for the file, and as [`induction::verify`].
pub fn step(cx: &mut Cx<'_>, verify: Option<&[u8]>) -> Result<Option<String>, Error> {
    let Some(bytes) = verify else {
        return Ok(inductive(cx)?.map(|failure| failure.obligation));
    };
    let states = load(cx, bytes)?;
    induction::verify(cx, &states)
}

/// `--prove-inductive`: checks the conjunction of the configured invariants
/// for induction and returns what fails, with a state or step that shows it.
///
/// # Errors
///
/// As [`induction::verify`].
pub fn inductive(cx: &mut Cx<'_>) -> Result<Option<induction::Failure>, Error> {
    let states = cx
        .manager
        .conjunction(cx.model.properties.iter().map(|(_, property)| property))?;
    induction::diagnose(cx, &states)
}

/// The text of a file as `json.loads` decodes bytes:
/// `bytes.decode(json.detect_encoding(bytes), "surrogatepass")`, with
/// U+FFFD for each lone surrogate.
fn text(bytes: &[u8]) -> Result<String, Error> {
    let zero = |index: usize| bytes.get(index) == Some(&0);
    let wide = |start: usize, width: usize, little: bool| match width {
        4 => utf32(&bytes[start..], little),
        _ => utf16(&bytes[start..], little),
    };
    if bytes.starts_with(&[0, 0, 0xfe, 0xff]) {
        return wide(4, 4, false);
    }
    if bytes.starts_with(&[0xff, 0xfe, 0, 0]) {
        return wide(4, 4, true);
    }
    if bytes.starts_with(&[0xfe, 0xff]) {
        return wide(2, 2, false);
    }
    if bytes.starts_with(&[0xff, 0xfe]) {
        return wide(2, 2, true);
    }
    if let Some(rest) = bytes.strip_prefix(&[0xef, 0xbb, 0xbf]) {
        return utf8(rest);
    }
    if bytes.len() >= 4 {
        if zero(0) {
            // 00 00 -- -- is UTF-32 and 00 XX -- -- UTF-16, big end first.
            return wide(0, if zero(1) { 4 } else { 2 }, false);
        }
        if zero(1) {
            // XX 00 00 00 is UTF-32; XX 00 00 XX and XX 00 XX -- are UTF-16.
            return wide(0, if zero(2) && zero(3) { 4 } else { 2 }, true);
        }
    } else if bytes.len() == 2 {
        if zero(0) {
            return wide(0, 2, false);
        }
        if zero(1) {
            return wide(0, 2, true);
        }
    }
    utf8(bytes)
}

/// UTF-8 with `surrogatepass`: an encoded surrogate (`ED A0..BF 80..BF`)
/// passes.
fn utf8(mut bytes: &[u8]) -> Result<String, Error> {
    let mut out = String::with_capacity(bytes.len());
    loop {
        match std::str::from_utf8(bytes) {
            Ok(rest) => {
                out.push_str(rest);
                return Ok(out);
            }
            Err(error) => {
                let (valid, rest) = bytes.split_at(error.valid_up_to());
                out.push_str(std::str::from_utf8(valid).map_err(|_| {
                    Error::Bug("the valid prefix of UTF-8 is not UTF-8".to_owned())
                })?);
                let [0xed, 0xa0..=0xbf, 0x80..=0xbf, ..] = rest else {
                    return Err(unreadable("not UTF-8, UTF-16 or UTF-32 text"));
                };
                out.push(char::REPLACEMENT_CHARACTER);
                bytes = &rest[3..];
            }
        }
    }
}

fn utf16(bytes: &[u8], little: bool) -> Result<String, Error> {
    let (pairs, rest) = bytes.as_chunks::<2>();
    if !rest.is_empty() {
        return Err(unreadable("not UTF-8, UTF-16 or UTF-32 text"));
    }
    let units = pairs.iter().map(|&pair| {
        if little {
            u16::from_le_bytes(pair)
        } else {
            u16::from_be_bytes(pair)
        }
    });
    Ok(char::decode_utf16(units)
        .map(|unit| unit.unwrap_or(char::REPLACEMENT_CHARACTER))
        .collect())
}

fn utf32(bytes: &[u8], little: bool) -> Result<String, Error> {
    let (quads, rest) = bytes.as_chunks::<4>();
    if !rest.is_empty() {
        return Err(unreadable("not UTF-8, UTF-16 or UTF-32 text"));
    }
    quads
        .iter()
        .map(|&quad| {
            let unit = if little {
                u32::from_le_bytes(quad)
            } else {
                u32::from_be_bytes(quad)
            };
            if (0xd800..0xe000).contains(&unit) {
                Ok(char::REPLACEMENT_CHARACTER)
            } else {
                char::from_u32(unit).ok_or_else(|| unreadable("not UTF-8, UTF-16 or UTF-32 text"))
            }
        })
        .collect()
}

/// `json.loads` on decoded text: `CPython`'s scanner, accepting what it
/// accepts (`NaN`, `Infinity`, `-Infinity`, exact integers, repeated
/// members keeping their first position and last value).
struct Reader<'a> {
    text: &'a [u8],
    source: &'a str,
}

impl Reader<'_> {
    fn peek(&self, at: usize) -> Option<u8> {
        self.text.get(at).copied()
    }

    fn space(&self, mut at: usize) -> usize {
        while matches!(self.peek(at), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            at += 1;
        }
        at
    }

    fn word(&self, at: usize, word: &str) -> bool {
        self.text
            .get(at..)
            .is_some_and(|rest| rest.starts_with(word.as_bytes()))
    }

    fn digits(&self, mut at: usize) -> usize {
        while self.peek(at).is_some_and(|byte| byte.is_ascii_digit()) {
            at += 1;
        }
        at
    }

    /// A syntax error at byte `at`, reported as a character position.
    fn invalid(&self, what: &str, at: usize) -> Error {
        let position = self
            .source
            .get(..at)
            .map_or(at, |before| before.chars().count());
        unreadable(&format!("{what} at character {position}"))
    }

    /// The one value of the text. Arrays and objects are read with a stack
    /// of the open ones, not by recursion, so the depth costs no call stack.
    fn document(&self) -> Result<Json, Error> {
        let mut open: Vec<Open> = Vec::new();
        let mut at = self.space(0);
        loop {
            let (mut value, mut next) = match self.peek(at) {
                Some(bracket @ (b'{' | b'[')) => {
                    if open.len() >= MAX_DEPTH {
                        return Err(unreadable(&format!(
                            "nesting deeper than {MAX_DEPTH} levels"
                        )));
                    }
                    let inner = self.space(at + 1);
                    if bracket == b'[' {
                        if self.peek(inner) == Some(b']') {
                            (Json::Array(Vec::new()), inner + 1)
                        } else {
                            open.push(Open::Array(Vec::new()));
                            at = inner;
                            continue;
                        }
                    } else if self.peek(inner) == Some(b'}') {
                        (Json::Object(OrderedMap::new()), inner + 1)
                    } else {
                        let (name, value) = self.name(inner)?;
                        open.push(Open::Object(OrderedMap::new(), name));
                        at = value;
                        continue;
                    }
                }
                _ => self.scalar(at)?,
            };
            // Hand the value to the innermost open container, closing each
            // one that ends with it.
            loop {
                let Some(container) = open.last_mut() else {
                    let end = self.space(next);
                    if end != self.text.len() {
                        return Err(self.invalid("extra data", end));
                    }
                    return Ok(value);
                };
                at = self.space(next);
                let (close, more) = match container {
                    Open::Array(items) => {
                        items.push(value);
                        (b']', None)
                    }
                    Open::Object(members, name) => {
                        // A repeated name keeps its first position and its
                        // last value, as a Python dict does.
                        members.insert(std::mem::take(name), value);
                        (b'}', Some(name))
                    }
                };
                match self.peek(at) {
                    Some(b',') => {
                        let item = self.space(at + 1);
                        at = match more {
                            Some(name) => {
                                let (read, value) = self.name(item)?;
                                *name = read;
                                value
                            }
                            None => item,
                        };
                        break;
                    }
                    Some(byte) if byte == close => {
                        value = match open.pop() {
                            Some(Open::Array(items)) => Json::Array(items),
                            Some(Open::Object(members, _)) => Json::Object(members),
                            None => return Err(Error::Bug("no open container".to_owned())),
                        };
                        next = at + 1;
                    }
                    _ => return Err(self.invalid("expecting ','", at)),
                }
            }
        }
    }

    /// A member name at `at` and its `:`; returns the name and where its
    /// value starts.
    fn name(&self, at: usize) -> Result<(String, usize), Error> {
        if self.peek(at) != Some(b'"') {
            return Err(self.invalid("expecting a member name in double quotes", at));
        }
        let (name, next) = self.string(at + 1)?;
        let colon = self.space(next);
        if self.peek(colon) != Some(b':') {
            return Err(self.invalid("expecting ':'", colon));
        }
        Ok((name, self.space(colon + 1)))
    }

    /// A string, a number or a constant at `at`.
    fn scalar(&self, at: usize) -> Result<(Json, usize), Error> {
        match self.peek(at) {
            Some(b'"') => {
                let (text, end) = self.string(at + 1)?;
                Ok((Json::Str(text), end))
            }
            Some(b'n') if self.word(at, "null") => Ok((Json::Null, at + 4)),
            Some(b't') if self.word(at, "true") => Ok((Json::Bool(true), at + 4)),
            Some(b'f') if self.word(at, "false") => Ok((Json::Bool(false), at + 5)),
            Some(b'N') if self.word(at, "NaN") => Ok((Json::Float(f64::NAN), at + 3)),
            Some(b'I') if self.word(at, "Infinity") => Ok((Json::Float(f64::INFINITY), at + 8)),
            Some(b'-') if self.word(at, "-Infinity") => {
                Ok((Json::Float(f64::NEG_INFINITY), at + 9))
            }
            _ => self.number(at),
        }
    }

    /// `-?(?:0|[1-9]\d*)(\.\d+)?([eE][-+]?\d+)?`, each optional part taken
    /// only when it is complete.
    fn number(&self, start: usize) -> Result<(Json, usize), Error> {
        let mut at = start;
        if self.peek(at) == Some(b'-') {
            at += 1;
        }
        let whole = at;
        match self.peek(at) {
            Some(b'0') => at += 1,
            Some(b'1'..=b'9') => at = self.digits(at),
            _ => return Err(self.invalid("expecting a value", start)),
        }
        let whole_digits = at - whole;
        let mut float = false;
        if self.peek(at) == Some(b'.') && self.peek(at + 1).is_some_and(|b| b.is_ascii_digit()) {
            at = self.digits(at + 1);
            float = true;
        }
        if matches!(self.peek(at), Some(b'e' | b'E')) {
            let sign = usize::from(matches!(self.peek(at + 1), Some(b'+' | b'-')));
            let end = self.digits(at + 1 + sign);
            if end > at + 1 + sign {
                at = end;
                float = true;
            }
        }
        let number = std::str::from_utf8(&self.text[start..at])
            .map_err(|_| Error::Bug("a JSON number is not ASCII".to_owned()))?;
        if float {
            let value = number
                .parse()
                .map_err(|_| Error::Bug(format!("{number} is not a float")))?;
            return Ok((Json::Float(value), at));
        }
        if whole_digits > MAX_INT_DIGITS {
            return Err(unreadable(&format!(
                "an integer of more than {MAX_INT_DIGITS} digits"
            )));
        }
        let value: BigInt = number
            .parse()
            .map_err(|_| Error::Bug(format!("{number} is not an integer")))?;
        Ok((Json::Int(value), at))
    }

    fn hex(&self, at: usize) -> Option<u32> {
        let digits = self.text.get(at..at + 4)?;
        digits.iter().try_fold(0, |value, &digit| {
            char::from(digit)
                .to_digit(16)
                .map(|digit| value << 4 | digit)
        })
    }

    /// The string whose opening quote is just before `at`.
    fn string(&self, mut at: usize) -> Result<(String, usize), Error> {
        let begin = at - 1;
        let mut out = String::new();
        loop {
            let run = at;
            while let Some(byte) = self.peek(at) {
                if byte == b'"' || byte == b'\\' || byte < 0x20 {
                    break;
                }
                at += 1;
            }
            out.push_str(
                self.source
                    .get(run..at)
                    .ok_or_else(|| Error::Bug("a JSON string run splits a character".to_owned()))?,
            );
            match self.peek(at) {
                None => return Err(self.invalid("unterminated string starting", begin)),
                Some(b'"') => return Ok((out, at + 1)),
                Some(b'\\') => {}
                Some(_) => return Err(self.invalid("invalid control character", at)),
            }
            let escape = self
                .peek(at + 1)
                .ok_or_else(|| self.invalid("unterminated string starting", begin))?;
            at += 2;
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
                    let escaped = at - 1;
                    let invalid = || self.invalid("invalid \\uXXXX escape", escaped);
                    let mut unit = self.hex(at).ok_or_else(invalid)?;
                    at += 4;
                    if (0xd800..0xdc00).contains(&unit) && self.word(at, "\\u") {
                        let low = self.hex(at + 2).ok_or_else(invalid)?;
                        if (0xdc00..0xe000).contains(&low) {
                            unit = 0x1_0000 + ((unit - 0xd800) << 10) + (low - 0xdc00);
                            at += 6;
                        }
                    }
                    char::from_u32(unit).unwrap_or(char::REPLACEMENT_CHARACTER)
                }
                _ => return Err(self.invalid("invalid \\escape", at - 2)),
            };
            out.push(character);
        }
    }
}

/// An array or object being read, with what it holds so far; an object
/// also holds the name whose value comes next.
enum Open {
    Array(Vec<Json>),
    Object(OrderedMap<String, Json>, String),
}

#[cfg(test)]
mod tests {
    use super::{FILE_LIMIT, file_within, line};
    use crate::bdd::{Bit, Manager};
    use crate::error::Error;
    use crate::limits::Limits;
    use crate::pyjson::Json;

    #[test]
    fn the_receipt_falls_back_and_the_file_limit_refuses() -> Result<(), Error> {
        let mut m = Manager::new(&Limits::default())?;
        let x = m.current(Bit(0))?;
        let receipt = Json::object([("mac", Json::from("00"))]);
        let plain = file_within(&m, 1, &x, None, usize::MAX)?;
        let signed = file_within(&m, 1, &x, Some(&receipt), usize::MAX)?;
        assert!(signed.len() > plain.len());
        // The signed file up to the limit; past it the plain file, until
        // that too is past it.
        for (limit, expected) in [
            (signed.len() + 1, Ok(signed.clone())),
            (signed.len(), Ok(signed.clone())),
            (signed.len() - 1, Ok(plain.clone())),
            (plain.len(), Ok(plain.clone())),
            (plain.len() - 1, Err(Error::refusal(FILE_LIMIT))),
        ] {
            assert_eq!(
                file_within(&m, 1, &x, Some(&receipt), limit),
                expected,
                "{limit}"
            );
        }
        assert_eq!(
            file_within(&m, 1, &x, None, plain.len() - 1),
            Err(Error::refusal(FILE_LIMIT))
        );
        assert_eq!(plain.last(), Some(&b'\n'));
        assert_eq!(line(&Json::Null)?, b"null\n");
        Ok(())
    }
}
