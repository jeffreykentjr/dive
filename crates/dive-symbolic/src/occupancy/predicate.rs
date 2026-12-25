//! Occupancy support predicates.
//!
//! The support of a population is the set of statuses some owner holds,
//! written as a mask: bit `i` is set when status `i` is occupied. A set of
//! supports that contains the initial ones, is closed under every move and
//! meets no violation proves the configured invariants for the bound owner
//! set, whatever its size. [`closure`] computes the least such set,
//! [`verify`] checks a candidate, and [`store`] and [`load`] are the codec
//! of the file a candidate travels in.
//!
//! The codec works on bytes: the caller reads and publishes the file.
//! [`load`] accepts what Python's `json.loads` accepts and words every
//! rejection as it does.
//!
//! Ported from `scripts/symbolic/occupancy_predicate.py`.

use std::collections::BTreeSet;

use num_bigint::BigInt;

use super::source::{Move, Source};
use crate::error::{Error, StopReason};
use crate::formats;
use crate::pyjson::{self, Json, Style};

/// The largest support file, in bytes.
pub const MAX_BYTES: usize = 1 << 20;

/// The deepest nesting of arrays [`load`] follows; an object may be nested
/// one level less. The Python worker stops at the same depths, where its
/// interpreter's recursion limit ends.
pub const NESTING_LIMIT: usize = 991;

/// The decimal digits of the longest integer [`load`] reads: the limit the
/// Python worker sets for its interpreter.
pub const INTEGER_DIGITS: usize = 8000;

/// Support masks: bit `i` is set when status `i` is occupied. Functions
/// here return them in ascending order without repeats.
pub type Masks = Vec<u128>;

fn bit(status: usize) -> u128 {
    u32::try_from(status)
        .ok()
        .and_then(|shift| 1_u128.checked_shl(shift))
        .unwrap_or(0)
}

/// The supports of the initial states.
fn initial(source: &Source) -> BTreeSet<u128> {
    source
        .initial()
        .iter()
        .map(|status| {
            if source.owners().is_empty() {
                0
            } else {
                bit(*status)
            }
        })
        .collect()
}

/// Whether `owners` owners can have the support `mask`.
fn feasible(mask: u128, owners: usize) -> bool {
    mask.count_ones() as usize <= owners && (mask != 0) == (owners != 0)
}

/// Every support that a population of `owners` owners with support `mask`
/// can reach by one of `moves`, whatever its counts are.
///
/// A move out of a status empties it when the owner was alone there and
/// leaves it occupied otherwise; which of the two can happen follows from
/// how many owners there are beyond one per occupied status.
///
/// ```
/// use dive_symbolic::occupancy::predicate::successors;
/// use dive_symbolic::occupancy::source::Move;
///
/// let step = [Move { source: Some(0), target: Some(1), count: 1 }];
/// // One owner: the status it leaves is empty afterwards.
/// assert_eq!(successors(1, 0b01, &step).into_iter().collect::<Vec<_>>(), [0b10]);
/// // Three owners, all in status 0: two stay behind.
/// assert_eq!(successors(3, 0b01, &step).into_iter().collect::<Vec<_>>(), [0b11]);
/// // Three owners over two statuses: either can happen.
/// assert_eq!(successors(3, 0b11, &step).into_iter().collect::<Vec<_>>(), [0b10, 0b11]);
/// ```
#[must_use]
pub fn successors(owners: usize, mask: u128, moves: &[Move]) -> BTreeSet<u128> {
    let present = mask.count_ones() as usize;
    let mut result = BTreeSet::new();
    for step in moves {
        let (Some(source), Some(target)) = (step.source, step.target) else {
            result.insert(mask);
            continue;
        };
        if source == target {
            result.insert(mask);
            continue;
        }
        let after = mask | bit(target);
        // With two classes any excess can be assigned to the other class.
        // In a singleton support the departing class contains all owners.
        if present > 1 || owners == present {
            result.insert(after & !bit(source));
        }
        if owners > present {
            result.insert(after);
        }
    }
    result
}

/// The moves of the support `mask`.
fn moves(source: &Source, mask: u128) -> Result<&[Move], Error> {
    usize::try_from(mask)
        .ok()
        .filter(|mask| *mask < source.supports())
        .map(|mask| source.moves(mask))
        .ok_or_else(|| Error::Bug("support mask outside the status domain".to_owned()))
}

/// The support closure of the initial states: the least set of supports
/// that contains every initial one and all their successors.
///
/// ```
/// use dive_symbolic::occupancy::{predicate, source::Source};
///
/// fn inductive(model: &Source) -> Result<bool, dive_symbolic::Error> {
///     let masks = predicate::closure(model)?;
///     Ok(predicate::verify(model, &masks)?.is_none())
/// }
/// ```
///
/// # Errors
///
/// [`Error::Bug`] when a move table leaves the status domain.
pub fn closure(source: &Source) -> Result<Masks, Error> {
    let owners = source.owners().len();
    let mut seen = initial(source);
    let mut pending: Vec<u128> = seen.iter().copied().collect();
    while let Some(mask) = pending.pop() {
        for after in successors(owners, mask, moves(source, mask)?) {
            if seen.insert(after) {
                pending.push(after);
            }
        }
    }
    Ok(seen.into_iter().collect())
}

/// The obligation `masks` fails, if any: `Init inclusion`, the name of a
/// violated invariant, `deadlock`, or `Next closure`. Supports that the
/// bound owner set cannot have are skipped.
///
/// ```
/// use dive_symbolic::occupancy::{predicate, source::Source};
///
/// fn row(model: &Source, masks: &[u128]) -> Result<&'static str, dive_symbolic::Error> {
///     Ok(match predicate::verify(model, masks)? {
///         None => "inductive-safety",
///         Some(_) => "inconclusive",
///     })
/// }
/// ```
///
/// # Errors
///
/// [`Error::Bug`] for a feasible mask outside the status domain; masks
/// from [`load`] and [`closure`] are inside it.
pub fn verify(source: &Source, masks: &[u128]) -> Result<Option<String>, Error> {
    let owners = source.owners().len();
    let masks: BTreeSet<u128> = masks.iter().copied().collect();
    if !initial(source).is_subset(&masks) {
        return Ok(Some("Init inclusion".to_owned()));
    }
    for mask in &masks {
        if !feasible(*mask, owners) {
            continue;
        }
        let table = moves(source, *mask)?;
        let ending = usize::try_from(*mask)
            .ok()
            .and_then(|mask| source.violation(mask));
        if let Some(ending) = ending {
            return Ok(Some(match ending {
                crate::report::Ending::Invariant { name }
                | crate::report::Ending::Property { name }
                | crate::report::Ending::Initial { name } => name.clone(),
                crate::report::Ending::Deadlock => "deadlock".to_owned(),
                _ => "temporal".to_owned(),
            }));
        }
        if !successors(owners, *mask, table).is_subset(&masks) {
            return Ok(Some("Next closure".to_owned()));
        }
    }
    Ok(None)
}

/// The bytes of the support file for `masks`: one line of compact JSON in
/// UTF-8 with the format, the status labels and the masks in ascending
/// order.
///
/// ```
/// use dive_symbolic::occupancy::{predicate, source::Source};
///
/// fn round_trip(model: &Source) -> Result<bool, dive_symbolic::Error> {
///     let masks = predicate::closure(model)?;
///     let bytes = predicate::store(model, &masks)?;
///     Ok(predicate::load(model, &bytes)? == masks)
/// }
/// ```
///
/// # Errors
///
/// [`Error::Stopped`] with `support predicate exceeds the file limit` for
/// more than [`MAX_BYTES`].
pub fn store(source: &Source, masks: &[u128]) -> Result<Vec<u8>, Error> {
    let masks: BTreeSet<u128> = masks.iter().copied().collect();
    let doc = Json::object([
        ("format", Json::from(formats::OCCUPANCY_SUPPORT)),
        (
            "statuses",
            Json::Array(
                source
                    .statuses()
                    .iter()
                    .map(|status| Json::from(status.as_str()))
                    .collect(),
            ),
        ),
        (
            "masks",
            Json::Array(
                masks
                    .into_iter()
                    .map(|mask| Json::Int(BigInt::from(mask)))
                    .collect(),
            ),
        ),
    ]);
    let mut raw = pyjson::dumps_with(&doc, Style::UTF8)?.into_bytes();
    raw.push(b'\n');
    if raw.len() > MAX_BYTES {
        return Err(Error::Stopped(StopReason::Budget(
            "support predicate exceeds the file limit".to_owned(),
        )));
    }
    Ok(raw)
}

/// The masks in the bytes of a support file, as masks over the statuses of
/// `source`. The file may list the same labels in another order.
///
/// The caller hands over at most [`MAX_BYTES`] + 1 bytes of a regular file
/// and reports a refusal as `invalid support predicate: <reason>`.
///
/// ```
/// use dive_symbolic::occupancy::{predicate, source::Source};
///
/// fn failed(model: &Source, bytes: &[u8]) -> Option<String> {
///     match predicate::load(model, bytes).and_then(|masks| predicate::verify(model, &masks)) {
///         Ok(failed) => failed,
///         Err(error) => Some(format!("invalid support predicate: {error}")),
///     }
/// }
/// ```
///
/// # Errors
///
/// [`Error::Refusal`] with the text of the Python worker's `ValueError` or
/// `UnicodeError`: the file limit, a decoding or JSON syntax error, the
/// nesting limit, a duplicate field, an unsupported format, differing
/// status labels, or an invalid or duplicate mask.
pub fn load(source: &Source, bytes: &[u8]) -> Result<Masks, Error> {
    read(source.statuses(), bytes).map_err(Error::Refusal)
}

fn read(model: &[String], bytes: &[u8]) -> Result<Masks, String> {
    if bytes.len() > MAX_BYTES {
        return Err("support predicate exceeds the file limit".to_owned());
    }
    let text = decode(bytes)?;
    let doc = Parser {
        text: &text,
        depth: 0,
    }
    .document()?;
    let unsupported = || "unsupported support predicate format".to_owned();
    let Value::Object(fields) = doc else {
        return Err(unsupported());
    };
    let field = |name: &str| {
        let name: Vec<u32> = name.chars().map(u32::from).collect();
        fields
            .iter()
            .find(|(key, _)| *key == name)
            .map(|(_, value)| value)
    };
    let (3, Some(format), Some(statuses), Some(masks)) = (
        fields.len(),
        field("format"),
        field("statuses"),
        field("masks"),
    ) else {
        return Err(unsupported());
    };
    if !matches!(format, Value::Str(text) if same(text, formats::OCCUPANCY_SUPPORT)) {
        return Err(unsupported());
    }
    let labels = || "support predicate status labels differ".to_owned();
    let Value::Array(statuses) = statuses else {
        return Err(labels());
    };
    if statuses.len() != model.len() {
        return Err(labels());
    }
    // A type expression can list the same literal labels in a different
    // order.
    let mut bits = Vec::new();
    for status in statuses {
        let Value::Str(status) = status else {
            return Err(labels());
        };
        bits.push(model.iter().position(|label| same(status, label)));
    }
    let mut named: Vec<usize> = bits.iter().flatten().copied().collect();
    named.sort_unstable();
    named.dedup();
    if named.len() != model.len() {
        return Err(labels());
    }
    let invalid = || "invalid or duplicate support mask".to_owned();
    let limit = 1_u64 << statuses.len();
    let Value::Array(masks) = masks else {
        return Err(invalid());
    };
    if u64::try_from(masks.len()).map_or(true, |count| count > limit) {
        return Err(invalid());
    }
    let mut found = BTreeSet::new();
    let mut result = BTreeSet::new();
    for mask in masks {
        let Value::Int(Some(mask)) = mask else {
            return Err(invalid());
        };
        if *mask >= limit || !found.insert(*mask) {
            return Err(invalid());
        }
        let mapped = bits
            .iter()
            .enumerate()
            .filter(|(position, _)| mask & (1 << position) != 0)
            .filter_map(|(_, status)| *status)
            .fold(0_u128, |sum, status| sum | bit(status));
        result.insert(mapped);
    }
    Ok(result.into_iter().collect())
}

/// Whether the decoded string is `label`.
fn same(text: &[u32], label: &str) -> bool {
    text.iter().copied().eq(label.chars().map(u32::from))
}

/// A decoded JSON value, with as much of it as the checks read. A string is
/// its code points, because Python's can hold a lone surrogate.
enum Value {
    /// `null`, `true`, `false` or a float.
    Other,
    /// An integer; `None` when it is negative or beyond every mask.
    Int(Option<u64>),
    Str(Vec<u32>),
    Array(Vec<Value>),
    Object(Vec<(Vec<u32>, Value)>),
}

/// `json.loads` on the code points of the file: `CPython`'s scanner, with
/// its messages and its positions.
struct Parser<'a> {
    text: &'a [u32],
    depth: usize,
}

const QUOTE: u32 = '"' as u32;
const BACKSLASH: u32 = '\\' as u32;

fn is_digit(unit: u32) -> bool {
    (u32::from(b'0')..=u32::from(b'9')).contains(&unit)
}

impl Parser<'_> {
    fn at(&self, index: usize) -> Option<u32> {
        self.text.get(index).copied()
    }

    fn is(&self, index: usize, character: char) -> bool {
        self.at(index) == Some(u32::from(character))
    }

    /// `JSONDecodeError`'s text for `message` at the code point `position`.
    fn error(&self, message: &str, position: usize) -> String {
        let before = &self.text[..position.min(self.text.len())];
        let newline = u32::from(b'\n');
        let line = before.iter().filter(|unit| **unit == newline).count() + 1;
        let column = before
            .iter()
            .rposition(|unit| *unit == newline)
            .map_or(position + 1, |last| position - last);
        format!("{message}: line {line} column {column} (char {position})")
    }

    fn skip_space(&self, mut index: usize) -> usize {
        while matches!(self.at(index), Some(0x20 | 0x09 | 0x0a | 0x0d)) {
            index += 1;
        }
        index
    }

    fn document(mut self) -> Result<Value, String> {
        let start = self.skip_space(0);
        let (value, end) = self.value(start)?;
        let end = self.skip_space(end);
        if end != self.text.len() {
            return Err(self.error("Extra data", end));
        }
        Ok(value)
    }

    fn word(&self, index: usize, rest: &str) -> bool {
        rest.chars()
            .enumerate()
            .all(|(offset, character)| self.is(index + 1 + offset, character))
    }

    fn value(&mut self, index: usize) -> Result<(Value, usize), String> {
        let Some(first) = self.at(index) else {
            return Err(self.error("Expecting value", index));
        };
        match char::from_u32(first) {
            Some('"') => {
                let (text, end) = self.string(index + 1)?;
                return Ok((Value::Str(text), end));
            }
            Some('{') => return self.nested(index, true),
            Some('[') => return self.nested(index, false),
            Some('n') if self.word(index, "ull") => return Ok((Value::Other, index + 4)),
            Some('t') if self.word(index, "rue") => return Ok((Value::Other, index + 4)),
            Some('f') if self.word(index, "alse") => return Ok((Value::Other, index + 5)),
            Some('N') if self.word(index, "aN") => return Ok((Value::Other, index + 3)),
            Some('I') if self.word(index, "nfinity") => return Ok((Value::Other, index + 8)),
            Some('-') if self.word(index, "Infinity") => return Ok((Value::Other, index + 9)),
            _ => {}
        }
        self.number(index)
    }

    fn nested(&mut self, index: usize, object: bool) -> Result<(Value, usize), String> {
        if self.depth == NESTING_LIMIT {
            return Err("support predicate nesting limit".to_owned());
        }
        self.depth += 1;
        let found = if object {
            self.object(index + 1)
        } else {
            self.array(index + 1)
        };
        self.depth -= 1;
        found
    }

    fn number(&self, start: usize) -> Result<(Value, usize), String> {
        let expecting = || self.error("Expecting value", start);
        let mut index = start;
        let negative = self.is(index, '-');
        if negative {
            index += 1;
        }
        let digits = index;
        match self.at(index) {
            Some(unit) if unit == u32::from(b'0') => index += 1,
            Some(unit) if is_digit(unit) => {
                while self.at(index).is_some_and(is_digit) {
                    index += 1;
                }
            }
            _ => return Err(expecting()),
        }
        let integer = index;
        let mut float = false;
        if self.is(index, '.') && self.at(index + 1).is_some_and(is_digit) {
            float = true;
            index += 2;
            while self.at(index).is_some_and(is_digit) {
                index += 1;
            }
        }
        // An exponent needs a character after it, as in CPython's scanner.
        if (self.is(index, 'e') || self.is(index, 'E')) && index + 1 < self.text.len() {
            let mark = index;
            index += 1;
            if (self.is(index, '-') || self.is(index, '+')) && index + 1 < self.text.len() {
                index += 1;
            }
            while self.at(index).is_some_and(is_digit) {
                index += 1;
            }
            if self.at(index - 1).is_some_and(is_digit) {
                float = true;
            } else {
                index = mark;
            }
        }
        if float {
            return Ok((Value::Other, index));
        }
        let count = integer - digits;
        if count > INTEGER_DIGITS {
            return Err(format!(
                "Exceeds the limit ({INTEGER_DIGITS} digits) for integer string conversion: \
                 value has {count} digits; use sys.set_int_max_str_digits() to increase the limit"
            ));
        }
        let mut magnitude = Some(0_u64);
        for unit in &self.text[digits..integer] {
            magnitude = magnitude
                .and_then(|value| value.checked_mul(10))
                .and_then(|value| value.checked_add(u64::from(unit - u32::from(b'0'))));
        }
        if negative && magnitude != Some(0) {
            magnitude = None;
        }
        Ok((Value::Int(magnitude), index))
    }

    fn hex(&self, start: usize, end: usize) -> Result<u32, String> {
        let mut value = 0;
        for index in start..end {
            let digit = self
                .at(index)
                .and_then(char::from_u32)
                .and_then(|character| character.to_digit(16))
                .ok_or_else(|| self.error("Invalid \\uXXXX escape", end - 5))?;
            value = value << 4 | digit;
        }
        Ok(value)
    }

    /// The string whose opening quote is just before `end`.
    fn string(&self, mut end: usize) -> Result<(Vec<u32>, usize), String> {
        let begin = end - 1;
        let length = self.text.len();
        let unterminated = || self.error("Unterminated string starting at", begin);
        let mut out = Vec::new();
        loop {
            let mut next = end;
            let stop = loop {
                let Some(unit) = self.at(next) else {
                    return Err(unterminated());
                };
                if unit == QUOTE || unit == BACKSLASH {
                    break unit;
                }
                if unit <= 0x1f {
                    return Err(self.error("Invalid control character at", next));
                }
                next += 1;
            };
            out.extend_from_slice(&self.text[end..next]);
            next += 1;
            if stop == QUOTE {
                return Ok((out, next));
            }
            let Some(escape) = self.at(next) else {
                return Err(unterminated());
            };
            if escape == u32::from(b'u') {
                next += 1;
                end = next + 4;
                if end >= length {
                    return Err(self.error("Invalid \\uXXXX escape", next - 1));
                }
                let mut unit = self.hex(next, end)?;
                if (0xd800..0xdc00).contains(&unit)
                    && end + 6 < length
                    && self.is(end, '\\')
                    && self.is(end + 1, 'u')
                {
                    let low = self.hex(end + 2, end + 6)?;
                    if (0xdc00..0xe000).contains(&low) {
                        unit = 0x10000 + ((unit - 0xd800) << 10) + (low - 0xdc00);
                        end += 6;
                    }
                }
                out.push(unit);
            } else {
                end = next + 1;
                out.push(match char::from_u32(escape) {
                    Some('"' | '\\' | '/') => escape,
                    Some('b') => 0x08,
                    Some('f') => 0x0c,
                    Some('n') => 0x0a,
                    Some('r') => 0x0d,
                    Some('t') => 0x09,
                    _ => return Err(self.error("Invalid \\escape", end - 2)),
                });
            }
        }
    }

    /// The object whose opening brace is just before `index`.
    fn object(&mut self, mut index: usize) -> Result<(Value, usize), String> {
        let mut pairs: Vec<(Vec<u32>, Value)> = Vec::new();
        index = self.skip_space(index);
        if !self.is(index, '}') {
            loop {
                if !self.is(index, '"') {
                    return Err(
                        self.error("Expecting property name enclosed in double quotes", index)
                    );
                }
                let (key, next) = self.string(index + 1)?;
                index = self.skip_space(next);
                if !self.is(index, ':') {
                    return Err(self.error("Expecting ':' delimiter", index));
                }
                index = self.skip_space(index + 1);
                let (value, next) = self.value(index)?;
                pairs.push((key, value));
                index = self.skip_space(next);
                if self.is(index, '}') {
                    break;
                }
                if !self.is(index, ',') {
                    return Err(self.error("Expecting ',' delimiter", index));
                }
                index = self.skip_space(index + 1);
            }
        }
        // Python checks the fields in a call of its own, one level further
        // down than the object.
        if self.depth == NESTING_LIMIT {
            return Err("support predicate nesting limit".to_owned());
        }
        let names: BTreeSet<&[u32]> = pairs.iter().map(|(key, _)| key.as_slice()).collect();
        if names.len() != pairs.len() {
            return Err("duplicate support predicate field".to_owned());
        }
        Ok((Value::Object(pairs), index + 1))
    }

    /// The array whose opening bracket is just before `index`.
    fn array(&mut self, mut index: usize) -> Result<(Value, usize), String> {
        let mut items = Vec::new();
        index = self.skip_space(index);
        if !self.is(index, ']') {
            loop {
                let (value, next) = self.value(index)?;
                items.push(value);
                index = self.skip_space(next);
                if self.is(index, ']') {
                    break;
                }
                if !self.is(index, ',') {
                    return Err(self.error("Expecting ',' delimiter", index));
                }
                index = self.skip_space(index + 1);
            }
        }
        Ok((Value::Array(items), index + 1))
    }
}

/// The text of the file as code points: `bytes.decode(detect_encoding(bytes),
/// "surrogatepass")`, as `json.loads` reads bytes.
fn decode(bytes: &[u8]) -> Result<Vec<u32>, String> {
    let zero = |index: usize| bytes.get(index) == Some(&0);
    if bytes.starts_with(&[0, 0, 0xfe, 0xff]) {
        return utf32(bytes, 4, false);
    }
    if bytes.starts_with(&[0xff, 0xfe, 0, 0]) {
        return utf32(bytes, 4, true);
    }
    if bytes.starts_with(&[0xfe, 0xff]) {
        return utf16(bytes, 2, false);
    }
    if bytes.starts_with(&[0xff, 0xfe]) {
        return utf16(bytes, 2, true);
    }
    if let Some(rest) = bytes.strip_prefix(&[0xef, 0xbb, 0xbf]) {
        return utf8(rest);
    }
    if bytes.len() >= 4 {
        if zero(0) {
            // 00 00 -- -- is UTF-32 and 00 XX -- -- is UTF-16, big end first.
            return if zero(1) {
                utf32(bytes, 0, false)
            } else {
                utf16(bytes, 0, false)
            };
        }
        if zero(1) {
            // XX 00 00 00 is UTF-32; XX 00 00 XX and XX 00 XX -- are UTF-16.
            return if zero(2) && zero(3) {
                utf32(bytes, 0, true)
            } else {
                utf16(bytes, 0, true)
            };
        }
    } else if bytes.len() == 2 {
        if zero(0) {
            return utf16(bytes, 0, false);
        }
        if zero(1) {
            return utf16(bytes, 0, true);
        }
    }
    utf8(bytes)
}

/// `UnicodeDecodeError`'s text for the bytes `start..end`.
fn undecodable(codec: &str, bytes: &[u8], start: usize, end: usize, reason: &str) -> String {
    if end == start + 1 {
        let byte = bytes.get(start).copied().unwrap_or(0);
        format!("'{codec}' codec can't decode byte 0x{byte:02x} in position {start}: {reason}")
    } else {
        let last = end.saturating_sub(1);
        format!("'{codec}' codec can't decode bytes in position {start}-{last}: {reason}")
    }
}

fn utf8(bytes: &[u8]) -> Result<Vec<u32>, String> {
    let continuation = |byte: u8| byte & 0xc0 == 0x80;
    let mut out = Vec::with_capacity(bytes.len());
    let mut index = 0;
    while let Some(&lead) = bytes.get(index) {
        let rest = &bytes[index..];
        // How many bytes are in error and why, or the character and its
        // length.
        let step: Result<(u32, usize), (usize, &str)> = match lead {
            0x00..=0x7f => Ok((u32::from(lead), 1)),
            0x80..=0xc1 | 0xf5..=0xff => Err((1, "invalid start byte")),
            0xc2..=0xdf => match rest {
                [_, second, ..] if continuation(*second) => {
                    Ok(((u32::from(lead) & 0x1f) << 6 | u32::from(second & 0x3f), 2))
                }
                [_, _, ..] => Err((1, "invalid continuation byte")),
                _ => Err((rest.len(), "unexpected end of data")),
            },
            0xe0..=0xef => {
                let bad_second = |second: u8| {
                    !continuation(second)
                        || (lead == 0xe0 && second < 0xa0)
                        || (lead == 0xed && second >= 0xa0)
                };
                match rest {
                    [_, second, ..] if bad_second(*second) => Err((1, "invalid continuation byte")),
                    [_, second, third, ..] if continuation(*third) => Ok((
                        (u32::from(lead) & 0x0f) << 12
                            | u32::from(second & 0x3f) << 6
                            | u32::from(third & 0x3f),
                        3,
                    )),
                    [_, _, _, ..] => Err((2, "invalid continuation byte")),
                    _ => Err((rest.len(), "unexpected end of data")),
                }
            }
            0xf0..=0xf4 => {
                let bad_second = |second: u8| {
                    !continuation(second)
                        || (lead == 0xf0 && second < 0x90)
                        || (lead == 0xf4 && second >= 0x90)
                };
                match rest {
                    [_, second, ..] if bad_second(*second) => Err((1, "invalid continuation byte")),
                    [_, _, third, ..] if !continuation(*third) => {
                        Err((2, "invalid continuation byte"))
                    }
                    [_, second, third, fourth, ..] if continuation(*fourth) => Ok((
                        (u32::from(lead) & 0x07) << 18
                            | u32::from(second & 0x3f) << 12
                            | u32::from(third & 0x3f) << 6
                            | u32::from(fourth & 0x3f),
                        4,
                    )),
                    [_, _, _, _, ..] => Err((3, "invalid continuation byte")),
                    _ => Err((rest.len(), "unexpected end of data")),
                }
            }
        };
        match step {
            Ok((character, length)) => {
                out.push(character);
                index += length;
            }
            Err((length, reason)) => {
                // surrogatepass: an encoded surrogate is let through.
                let surrogate = match rest {
                    [first, second, third, ..]
                        if first & 0xf0 == 0xe0
                            && continuation(*second)
                            && continuation(*third) =>
                    {
                        Some(
                            (u32::from(*first) & 0x0f) << 12
                                | u32::from(second & 0x3f) << 6
                                | u32::from(third & 0x3f),
                        )
                    }
                    _ => None,
                };
                match surrogate {
                    Some(unit) if (0xd800..0xe000).contains(&unit) => {
                        out.push(unit);
                        index += 3;
                    }
                    _ => return Err(undecodable("utf-8", bytes, index, index + length, reason)),
                }
            }
        }
    }
    Ok(out)
}

fn utf16(bytes: &[u8], start: usize, little: bool) -> Result<Vec<u32>, String> {
    let codec = if little { "utf-16-le" } else { "utf-16-be" };
    let unit = |index: usize| match (bytes.get(index), bytes.get(index + 1)) {
        (Some(&first), Some(&second)) => Some(u32::from(if little {
            u16::from_le_bytes([first, second])
        } else {
            u16::from_be_bytes([first, second])
        })),
        _ => None,
    };
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut index = start;
    while index < bytes.len() {
        let Some(first) = unit(index) else {
            return Err(undecodable(
                codec,
                bytes,
                index,
                bytes.len(),
                "truncated data",
            ));
        };
        index += 2;
        // surrogatepass: a surrogate without its partner is let through.
        match unit(index) {
            Some(second)
                if (0xd800..0xdc00).contains(&first) && (0xdc00..0xe000).contains(&second) =>
            {
                out.push(0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00));
                index += 2;
            }
            _ => out.push(first),
        }
    }
    Ok(out)
}

fn utf32(bytes: &[u8], start: usize, little: bool) -> Result<Vec<u32>, String> {
    let codec = if little { "utf-32-le" } else { "utf-32-be" };
    let mut out = Vec::with_capacity(bytes.len() / 4);
    let mut index = start;
    while index < bytes.len() {
        let Some(&[first, second, third, fourth]) = bytes.get(index..index + 4) else {
            return Err(undecodable(
                codec,
                bytes,
                index,
                bytes.len(),
                "truncated data",
            ));
        };
        let quad = [first, second, third, fourth];
        let unit = if little {
            u32::from_le_bytes(quad)
        } else {
            u32::from_be_bytes(quad)
        };
        // surrogatepass: a surrogate code point is let through.
        if unit > 0x0010_ffff {
            return Err(undecodable(
                codec,
                bytes,
                index,
                index + 4,
                "code point not in range(0x110000)",
            ));
        }
        out.push(unit);
        index += 4;
    }
    Ok(out)
}
