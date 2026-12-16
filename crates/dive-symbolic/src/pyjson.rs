//! JSON values and the text Python's `json` module writes for them.
//!
//! Rows, traces, predicates and receipts are compared byte for byte with the
//! Python engine, and receipts are signed over the text. So the engine writes
//! JSON itself instead of going through `serde_json`: objects keep insertion
//! order, integers are exact at any size, and the separators and escapes are
//! Python's.
//!
//! [`Style`] names every way the engine calls `json.dumps`; [`dumps`] and
//! [`pack`] are the two most used. The vectors of
//! `tests/fixtures/python-text.json` are `CPython`'s own output.
//!
//! Two things Python can do have no counterpart here. A Python `str` can
//! hold a lone surrogate and a Rust [`String`] cannot. `CPython` refuses to
//! print an integer of more than 4300 digits and this module prints it.

use std::fmt::Write as _;

use num_bigint::BigInt;
use num_traits::One as _;

use crate::error::Error;
use crate::ordered::OrderedMap;

/// A JSON value with ordered objects and exact integers.
///
/// ```
/// use dive_symbolic::pyjson::{self, Json};
///
/// let row = Json::object([
///     ("verdict", Json::from("success")),
///     ("distinct", Json::from(3_u64)),
///     ("invariants", Json::Array(vec![Json::from("TypeOK")])),
/// ]);
/// assert_eq!(
///     pyjson::dumps(&row)?,
///     r#"{"verdict": "success", "distinct": 3, "invariants": ["TypeOK"]}"#
/// );
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    /// `null` (Python `None`).
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// An integer of any size.
    Int(BigInt),
    /// A float.
    Float(f64),
    /// A string.
    Str(String),
    /// An array.
    Array(Vec<Json>),
    /// An object, in insertion order.
    Object(OrderedMap<String, Json>),
}

impl Json {
    /// An object with these pairs, in this order.
    pub fn object<K: Into<String>>(pairs: impl IntoIterator<Item = (K, Json)>) -> Self {
        Self::Object(
            pairs
                .into_iter()
                .map(|(key, value)| (key.into(), value))
                .collect(),
        )
    }

    /// The string, when this is one.
    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(text) => Some(text),
            _ => None,
        }
    }

    /// The integer, when this is one.
    #[must_use]
    pub fn as_int(&self) -> Option<&BigInt> {
        match self {
            Self::Int(number) => Some(number),
            _ => None,
        }
    }

    /// The Boolean, when this is one.
    #[must_use]
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(flag) => Some(*flag),
            _ => None,
        }
    }

    /// The member `key`, when this is an object that has it.
    #[must_use]
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Self::Object(members) => members.get(&key.to_owned()),
            _ => None,
        }
    }
}

impl From<bool> for Json {
    fn from(flag: bool) -> Self {
        Self::Bool(flag)
    }
}

impl From<&str> for Json {
    fn from(text: &str) -> Self {
        Self::Str(text.to_owned())
    }
}

impl From<String> for Json {
    fn from(text: String) -> Self {
        Self::Str(text)
    }
}

impl From<BigInt> for Json {
    fn from(number: BigInt) -> Self {
        Self::Int(number)
    }
}

impl From<num_bigint::BigUint> for Json {
    fn from(number: num_bigint::BigUint) -> Self {
        Self::Int(number.into())
    }
}

impl From<u64> for Json {
    fn from(number: u64) -> Self {
        Self::Int(number.into())
    }
}

impl From<i64> for Json {
    fn from(number: i64) -> Self {
        Self::Int(number.into())
    }
}

impl From<usize> for Json {
    fn from(number: usize) -> Self {
        Self::Int(number.into())
    }
}

impl<T: Into<Json>> From<Option<T>> for Json {
    fn from(value: Option<T>) -> Self {
        value.map_or(Self::Null, Into::into)
    }
}

impl From<&serde_json::Value> for Json {
    /// [`from_serde`].
    fn from(value: &serde_json::Value) -> Self {
        from_serde(value)
    }
}

/// The largest magnitude a value integer is written as a JSON number, 2^53,
/// as `dive_trace::value_json` writes it: every JSON reader holds the
/// integers up to it exactly.
pub const EXACT_INTEGER: u64 = 1 << 53;

/// An integer of a TLA+ value in the trace value form: a number up to
/// [`EXACT_INTEGER`] in magnitude, `{"int": "<digits>"}` beyond.
///
/// ```
/// use dive_symbolic::pyjson::{self, Json};
/// use num_bigint::BigInt;
///
/// assert_eq!(pyjson::integer(&BigInt::from(-7)), Json::from(-7_i64));
/// let big = pyjson::integer(&(BigInt::from(1_u64 << 53) + 1));
/// assert_eq!(pyjson::dumps(&big)?, r#"{"int": "9007199254740993"}"#);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
#[must_use]
pub fn integer(value: &BigInt) -> Json {
    if value.magnitude() <= &num_bigint::BigUint::from(EXACT_INTEGER) {
        Json::Int(value.clone())
    } else {
        Json::object([("int", Json::Str(value.to_string()))])
    }
}

/// The integer a trace value form holds: a bare JSON integer, which
/// `serde_json` parses exactly in 64 bits, or `{"int": "<digits>"}` of any
/// size; `None` for anything else. A float is not an integer.
///
/// # Errors
///
/// A refusal of an `int` object whose text is not a decimal integer.
pub fn read_integer(value: &serde_json::Value) -> Result<Option<BigInt>, Error> {
    use serde_json::Value as J;
    Ok(match value {
        J::Number(number) => number
            .as_i64()
            .map(BigInt::from)
            .or_else(|| number.as_u64().map(BigInt::from)),
        J::Object(fields) if fields.len() == 1 => match fields.get("int") {
            Some(J::String(text)) => Some(decimal(text)?),
            Some(_) => return Err(Error::refusal(MALFORMED_INTEGER)),
            None => None,
        },
        _ => None,
    })
}

/// The refusal for an `int` object whose text is not a decimal integer.
pub const MALFORMED_INTEGER: &str = "malformed exact integer";

/// `text` as a canonical decimal integer, `-?[0-9]+` without a leading zero
/// and other than `-0`, which `dive_trace::value_json` reads too.
fn decimal(text: &str) -> Result<BigInt, Error> {
    let digits = text.strip_prefix('-').unwrap_or(text);
    if digits.is_empty()
        || !digits.bytes().all(|byte| byte.is_ascii_digit())
        || (digits.starts_with('0') && digits != "0")
        || text == "-0"
    {
        return Err(Error::refusal(MALFORMED_INTEGER));
    }
    text.parse().map_err(|_| Error::refusal(MALFORMED_INTEGER))
}

/// `serde_json`'s value as a [`Json`], members in `serde_json`'s order. An
/// integer is exact; another number is a float. The readers of JSON text
/// refuse an integer token beyond 64 bits, so no integer arrives here as a
/// float.
#[must_use]
pub fn from_serde(value: &serde_json::Value) -> Json {
    use serde_json::Value as J;
    match value {
        J::Null => Json::Null,
        J::Bool(flag) => Json::Bool(*flag),
        J::Number(number) => number
            .as_i64()
            .map(Json::from)
            .or_else(|| number.as_u64().map(Json::from))
            .unwrap_or_else(|| Json::Float(number.as_f64().unwrap_or(f64::NAN))),
        J::String(text) => Json::Str(text.clone()),
        J::Array(items) => Json::Array(items.iter().map(from_serde).collect()),
        J::Object(members) => Json::object(
            members
                .iter()
                .map(|(key, item)| (key.clone(), from_serde(item))),
        ),
    }
}

impl<T: Into<Json>> From<Vec<T>> for Json {
    fn from(items: Vec<T>) -> Self {
        Self::Array(items.into_iter().map(Into::into).collect())
    }
}

/// How `json.dumps` is called: one field per keyword argument the engine
/// sets somewhere. The constants name the combinations it uses.
///
/// ```
/// use dive_symbolic::pyjson::{self, Json, Style};
///
/// let value = Json::object([("b", Json::from("é")), ("a", Json::from(1_u64))]);
/// assert_eq!(pyjson::dumps_with(&value, Style::ROW)?, r#"{"b": "\u00e9", "a": 1}"#);
/// assert_eq!(pyjson::dumps_with(&value, Style::SORTED)?, r#"{"a": 1, "b": "\u00e9"}"#);
/// assert_eq!(pyjson::dumps_with(&value, Style::COMPACT)?, r#"{"b":"\u00e9","a":1}"#);
/// assert_eq!(pyjson::dumps_with(&value, Style::PACK)?, r#"{"a":1,"b":"\u00e9"}"#);
/// assert_eq!(pyjson::dumps_with(&value, Style::UTF8)?, r#"{"b":"é","a":1}"#);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "one flag per json.dumps keyword argument"
)]
pub struct Style {
    /// `separators=(",", ":")` instead of the default `", "` and `": "`.
    pub compact: bool,
    /// `sort_keys=True`: members in code point order of their names instead
    /// of insertion order.
    pub sort_keys: bool,
    /// `ensure_ascii=True`, Python's default: everything outside printable
    /// ASCII is a `\uXXXX` escape. When false, only `"`, `\` and the
    /// characters below U+0020 are escaped.
    pub ensure_ascii: bool,
    /// `allow_nan=True`, Python's default: `NaN`, `Infinity` and `-Infinity`
    /// are written. When false they are an error.
    pub allow_nan: bool,
}

impl Style {
    /// `json.dumps(value)`: rows, traces and the refinement worker's lines.
    pub const ROW: Self = Self {
        compact: false,
        sort_keys: false,
        ensure_ascii: true,
        allow_nan: true,
    };
    /// `json.dumps(value, sort_keys=True)`: the path receipt and the saved
    /// named-induction certificate.
    pub const SORTED: Self = Self {
        sort_keys: true,
        ..Self::ROW
    };
    /// `json.dumps(value, separators=(",", ":"))`: predicate files.
    pub const COMPACT: Self = Self {
        compact: true,
        ..Self::ROW
    };
    /// `obligation_receipt.pack`: compact, sorted, ASCII. See [`pack`].
    pub const PACK: Self = Self {
        compact: true,
        sort_keys: true,
        ..Self::ROW
    };
    /// `check_named_induction.canonical`: [`Style::PACK`] with
    /// `allow_nan=False`.
    pub const CANONICAL: Self = Self {
        allow_nan: false,
        ..Self::PACK
    };
    /// `json.dumps(value, ensure_ascii=False, separators=(",", ":"))`: the
    /// occupancy support file, which is then written as UTF-8.
    pub const UTF8: Self = Self {
        compact: true,
        ensure_ascii: false,
        ..Self::ROW
    };
}

/// The text of `json.dumps(value)` with Python's defaults: `", "` and `": "`
/// separators, insertion order, ASCII-only strings.
///
/// ```
/// use dive_symbolic::pyjson::{self, Json};
///
/// let row = Json::object([("seconds", Json::Float(0.001234)), ("states", Json::from(3_u64))]);
/// assert_eq!(pyjson::dumps(&row)?, r#"{"seconds": 0.001234, "states": 3}"#);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// None in this style; see [`dumps_with`].
pub fn dumps(value: &Json) -> Result<String, Error> {
    dumps_with(value, Style::ROW)
}

/// The text of `json.dumps` called as `style` says.
///
/// # Errors
///
/// [`Error::Refusal`] for a float that is not finite when the style does not
/// allow one: Python's `ValueError`.
pub fn dumps_with(value: &Json, style: Style) -> Result<String, Error> {
    let mut out = String::new();
    write(&mut out, value, style)?;
    Ok(out)
}

/// The bytes of `json.dumps(value, ensure_ascii=True, separators=(",", ":"),
/// sort_keys=True)`: the canonical form receipts are signed over.
///
/// ```
/// use dive_symbolic::pyjson::{self, Json};
///
/// let value = Json::object([("b", Json::Array(vec![Json::Null])), ("a", Json::from("é"))]);
/// assert_eq!(pyjson::pack(&value)?, br#"{"a":"\u00e9","b":[null]}"#);
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// None in this style; see [`dumps_with`].
pub fn pack(value: &Json) -> Result<Vec<u8>, Error> {
    dumps_with(value, Style::PACK).map(String::into_bytes)
}

/// The JSON string literal Python writes for `text` by default: what
/// `json.dumps(text)` returns.
///
/// ```
/// use dive_symbolic::pyjson;
///
/// assert_eq!(pyjson::string("a\"\u{1f600}"), r#""a\"\ud83d\ude00""#);
/// ```
#[must_use]
pub fn string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    write_string(&mut out, text, true);
    out
}

/// Python's `repr` of a float: the shortest digits that read back as the
/// same value, in exponent form below `1e-4` and from `1e16`. `json.dumps`
/// writes a finite float this way.
///
/// ```
/// use dive_symbolic::pyjson::float_repr;
///
/// assert_eq!(float_repr(1.0), "1.0");
/// assert_eq!(float_repr(-0.0), "-0.0");
/// assert_eq!(float_repr(0.1 + 0.2), "0.30000000000000004");
/// assert_eq!(float_repr(1e16), "1e+16");
/// assert_eq!(float_repr(0.000_015), "1.5e-05");
/// assert_eq!(float_repr(1_472_997_966_481_725.25), "1472997966481725.2");
/// assert_eq!(float_repr(f64::NEG_INFINITY), "-inf");
/// ```
#[must_use]
pub fn float_repr(value: f64) -> String {
    if value.is_nan() {
        return "nan".to_owned();
    }
    let sign = if value.is_sign_negative() { "-" } else { "" };
    if value.is_infinite() {
        return format!("{sign}inf");
    }
    let (digits, exponent) = shortest_digits(value.abs());
    let zeros = |count: i32| "0".repeat(usize::try_from(count).unwrap_or(0));
    // The digits before the decimal point, when positive.
    let whole = exponent + 1;
    let whole_len = usize::try_from(whole).unwrap_or(0);
    if !(-4..16).contains(&exponent) {
        let (first, rest) = digits.split_at(1.min(digits.len()));
        let point = if rest.is_empty() { "" } else { "." };
        let direction = if exponent < 0 { '-' } else { '+' };
        let size = exponent.unsigned_abs();
        format!("{sign}{first}{point}{rest}e{direction}{size:02}")
    } else if whole <= 0 {
        format!("{sign}0.{}{digits}", zeros(-whole))
    } else if whole_len >= digits.len() {
        let padding = "0".repeat(whole_len - digits.len());
        format!("{sign}{digits}{padding}.0")
    } else {
        let (before, after) = digits.split_at(whole_len);
        format!("{sign}{before}.{after}")
    }
}

/// The digits and decimal exponent of `repr` for a finite float that is not
/// negative: `d.ddd` times ten to the exponent, without the point.
///
/// Rust's exponent form already has the fewest digits that read back as the
/// same value, and the nearest such digits. The two differ only when the
/// value lies exactly midway between two candidates: Rust rounds the last
/// digit up and `CPython` rounds it to even.
fn shortest_digits(value: f64) -> (String, i32) {
    let scientific = format!("{value:e}");
    let (mantissa, exponent) = scientific
        .split_once('e')
        .unwrap_or((scientific.as_str(), "0"));
    let exponent: i32 = exponent.parse().unwrap_or(0);
    let digits: String = mantissa.chars().filter(char::is_ascii_digit).collect();
    even_neighbor(value, &digits, exponent).unwrap_or((digits, exponent))
}

/// The other candidate, when `value` is exactly midway between `digits` and a
/// neighbor whose last digit is even and which reads back as `value`.
fn even_neighbor(value: f64, digits: &str, exponent: i32) -> Option<(String, i32)> {
    if !digits.ends_with(['1', '3', '5', '7', '9']) {
        return None;
    }
    let shown: BigInt = digits.parse().ok()?;
    // The decimal exponent of the last digit.
    let last = exponent - i32::try_from(digits.len()).ok()? + 1;
    // The value is mantissa * 2^binary exactly.
    let bits = value.to_bits();
    let biased = i32::try_from((bits >> 52) & 0x7ff).ok()?;
    let fraction = bits & ((1 << 52) - 1);
    let (mantissa, binary) = if biased == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), biased - 1075)
    };
    // Twice the value and ten to `last`, each as a fraction.
    let power_of_two = |power: i32| BigInt::one() << power.unsigned_abs();
    let (twice, twice_under) = if binary + 1 >= 0 {
        (
            BigInt::from(mantissa) * power_of_two(binary + 1),
            BigInt::one(),
        )
    } else {
        (BigInt::from(mantissa), power_of_two(binary + 1))
    };
    let ten = BigInt::from(10_u8).pow(last.unsigned_abs());
    let (scale, scale_under) = if last >= 0 {
        (ten, BigInt::one())
    } else {
        (BigInt::one(), ten)
    };
    let midway = |towards: &BigInt| {
        // value == (shown + towards) / 2 * 10^last
        &twice * &scale_under == (&shown + towards) * &scale * &twice_under
    };
    let neighbor = [&shown - 1_u8, &shown + 1_u8]
        .into_iter()
        .find(|neighbor| midway(neighbor))?;
    let read: f64 = format!("{neighbor}e{last}").parse().ok()?;
    if read.to_bits() != value.to_bits() {
        return None;
    }
    let text = neighbor.to_string();
    let kept = text.trim_end_matches('0');
    let kept = if kept.is_empty() { "0" } else { kept };
    let dropped = i32::try_from(text.len() - kept.len()).ok()?;
    let exponent = last + dropped + i32::try_from(kept.len()).ok()? - 1;
    Some((kept.to_owned(), exponent))
}

fn write(out: &mut String, value: &Json, style: Style) -> Result<(), Error> {
    let (between_items, after_key) = if style.compact {
        (",", ":")
    } else {
        (", ", ": ")
    };
    match value {
        Json::Null => out.push_str("null"),
        Json::Bool(true) => out.push_str("true"),
        Json::Bool(false) => out.push_str("false"),
        Json::Int(number) => out.push_str(&number.to_string()),
        Json::Float(number) if number.is_finite() => out.push_str(&float_repr(*number)),
        Json::Float(number) => {
            if !style.allow_nan {
                return Err(Error::refusal(
                    "Out of range float values are not JSON compliant",
                ));
            }
            out.push_str(if number.is_nan() {
                "NaN"
            } else if number.is_sign_negative() {
                "-Infinity"
            } else {
                "Infinity"
            });
        }
        Json::Str(text) => write_string(out, text, style.ensure_ascii),
        Json::Array(items) => {
            out.push('[');
            for (position, item) in items.iter().enumerate() {
                if position > 0 {
                    out.push_str(between_items);
                }
                write(out, item, style)?;
            }
            out.push(']');
        }
        Json::Object(members) => {
            let mut members: Vec<(&String, &Json)> = members.iter().collect();
            if style.sort_keys {
                // Python compares names by code point, which is the order of
                // their UTF-8 bytes.
                members.sort_by(|left, right| left.0.cmp(right.0));
            }
            out.push('{');
            for (position, (key, member)) in members.into_iter().enumerate() {
                if position > 0 {
                    out.push_str(between_items);
                }
                write_string(out, key, style.ensure_ascii);
                out.push_str(after_key);
                write(out, member, style)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

/// `CPython`'s `py_encode_basestring_ascii` and `py_encode_basestring`: the
/// short escapes are used where JSON has them. With `ensure_ascii`,
/// printable ASCII stays and everything else is `\uXXXX` in lower-case hex,
/// with a surrogate pair above the basic plane. Without it, only the
/// characters below U+0020 are escaped that way.
fn write_string(out: &mut String, text: &str, ensure_ascii: bool) {
    out.push('"');
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(character),
            _ if !ensure_ascii && character >= '\u{7f}' => out.push(character),
            _ => {
                let mut units = [0_u16; 2];
                for unit in character.encode_utf16(&mut units) {
                    // Writing to a String cannot fail.
                    let _ = write!(out, "\\u{unit:04x}");
                }
            }
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::{Json, Style, dumps, dumps_with, even_neighbor, float_repr};
    use crate::error::Error;

    fn text(value: &Json) -> String {
        dumps(value).unwrap_or_else(|error| error.to_string())
    }

    /// The trace value form of an integer round-trips exactly at the
    /// boundaries: bare up to 2^53, tagged beyond, and read back through
    /// `serde_json` as the readers of documents read it.
    #[test]
    fn integers_round_trip_in_the_trace_value_form() -> Result<(), Error> {
        use num_bigint::BigInt;
        let edge = BigInt::from(1_u64 << 53);
        let cases = [
            (edge.clone(), "9007199254740992"),
            (-edge.clone(), "-9007199254740992"),
            (&edge + 1_u8, r#"{"int": "9007199254740993"}"#),
            (-(&edge + 1_u8), r#"{"int": "-9007199254740993"}"#),
            (BigInt::from(i64::MAX), r#"{"int": "9223372036854775807"}"#),
            (BigInt::from(i64::MIN), r#"{"int": "-9223372036854775808"}"#),
            (
                BigInt::from(10).pow(30),
                r#"{"int": "1000000000000000000000000000000"}"#,
            ),
        ];
        for (value, written) in cases {
            let json = super::integer(&value);
            assert_eq!(text(&json), written);
            let read: serde_json::Value =
                serde_json::from_str(written).map_err(|error| Error::Bug(error.to_string()))?;
            assert_eq!(
                super::read_integer(&read)?,
                Some(value.clone()),
                "{written}"
            );
            assert_eq!(super::from_serde(&read), json, "{written}");
        }
        // dive 0.2's bare 64-bit integers read exactly; a float is not one.
        for (text, value) in [
            ("9007199254740993", BigInt::from(9_007_199_254_740_993_u64)),
            ("-9223372036854775808", BigInt::from(i64::MIN)),
            ("18446744073709551615", BigInt::from(u64::MAX)),
        ] {
            let read: serde_json::Value =
                serde_json::from_str(text).map_err(|error| Error::Bug(error.to_string()))?;
            assert_eq!(super::read_integer(&read)?, Some(value), "{text}");
        }
        for other in ["1.5", "3.0", "true", "\"7\"", r#"{"int": "7", "x": 1}"#] {
            let read: serde_json::Value =
                serde_json::from_str(other).map_err(|error| Error::Bug(error.to_string()))?;
            assert_eq!(super::read_integer(&read)?, None, "{other}");
        }
        for malformed in [
            r#"{"int": 7}"#,
            r#"{"int": "+7"}"#,
            r#"{"int": "-"}"#,
            r#"{"int": "1e3"}"#,
            r#"{"int": "07"}"#,
            r#"{"int": "-0"}"#,
            r#"{"int": "-007"}"#,
        ] {
            let read: serde_json::Value =
                serde_json::from_str(malformed).map_err(|error| Error::Bug(error.to_string()))?;
            assert_eq!(
                super::read_integer(&read),
                Err(Error::refusal(super::MALFORMED_INTEGER)),
                "{malformed}"
            );
        }
        Ok(())
    }

    // Each expectation is the output of CPython 3.11's json.dumps.
    #[test]
    fn strings_use_python_escapes() {
        assert_eq!(text(&Json::from("a\"b\\c")), r#""a\"b\\c""#);
        assert_eq!(text(&Json::from("\n\r\t\u{8}\u{c}")), r#""\n\r\t\b\f""#);
        assert_eq!(text(&Json::from("\u{1}\u{7f}")), r#""\u0001\u007f""#);
        assert_eq!(text(&Json::from("é\u{1f600}")), r#""\u00e9\ud83d\ude00""#);
        assert_eq!(text(&Json::from("~ /")), r#""~ /""#);
    }

    #[test]
    fn containers_use_python_separators() {
        assert_eq!(text(&Json::Array(Vec::new())), "[]");
        assert_eq!(text(&Json::object::<String>([])), "{}");
        let nested = Json::object([
            ("b", Json::from(vec![1_u64, 2])),
            ("a", Json::Null),
            ("c", Json::from(true)),
        ]);
        assert_eq!(text(&nested), r#"{"b": [1, 2], "a": null, "c": true}"#);
        assert_eq!(nested.get("c").and_then(Json::as_bool), Some(true));
    }

    #[test]
    fn integers_are_exact() {
        let big = "13385471536000000000000000000000000000001";
        let number: num_bigint::BigInt = big.parse().unwrap_or_default();
        assert_eq!(text(&Json::Int(number)), big);
        assert_eq!(text(&Json::from(-7_i64)), "-7");
    }

    #[test]
    fn floats_use_python_repr() {
        assert_eq!(text(&Json::Float(0.5)), "0.5");
        assert_eq!(text(&Json::Float(1e15)), "1000000000000000.0");
        assert_eq!(text(&Json::Float(1e-4)), "0.0001");
        assert_eq!(text(&Json::Float(1e-5)), "1e-05");
        assert_eq!(float_repr(f64::MIN_POSITIVE), "2.2250738585072014e-308");
        assert_eq!(float_repr(f64::NAN), "nan");
        assert_eq!(text(&Json::Float(f64::NAN)), "NaN");
        assert_eq!(text(&Json::Float(f64::NEG_INFINITY)), "-Infinity");
    }

    /// A value exactly midway between two shortest candidates takes the one
    /// whose last digit is even, as `CPython`'s repr does, whichever of the two
    /// the formatter printed; a value that is not midway keeps its digits.
    #[test]
    fn a_midway_value_takes_its_even_neighbor() {
        let midway = f64::from_bits(0x4314_eebc_4230_24f5);
        assert_eq!(
            even_neighbor(midway, "14729979664817253", 15),
            Some(("14729979664817252".to_owned(), 15))
        );
        assert_eq!(even_neighbor(midway, "14729979664817252", 15), None);
        assert_eq!(even_neighbor(0.5, "5", -1), None);
        // Midway up: 1472997966481725.75 takes ...258, not ...257.
        let up = f64::from_bits(0x4314_eebc_4230_24f7);
        assert_eq!(
            even_neighbor(up, "14729979664817257", 15),
            Some(("14729979664817258".to_owned(), 15))
        );
    }

    #[test]
    fn canonical_refuses_floats_outside_json() {
        let refusal = Error::refusal("Out of range float values are not JSON compliant");
        let value = Json::Array(vec![Json::Float(f64::INFINITY)]);
        assert_eq!(dumps_with(&value, Style::CANONICAL), Err(refusal));
        assert_eq!(dumps_with(&value, Style::PACK), Ok("[Infinity]".to_owned()));
    }
}
