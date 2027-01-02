//! dive's JSON values (trace format version 1).
//!
//! TLC's `-dumpTrace json` form ([`dive_value::json`]) cannot be read back
//! exactly: a set and a sequence are both arrays, a string and a model value
//! are both strings. This form distinguishes them. It is a value
//! transport, not a stored-representation transport: it does not record how
//! TLC happened to store a value (a tuple or a function with domain `1..n`,
//! for instance). Scalars remain plain JSON:
//!
//! | Value | JSON |
//! |---|---|
//! | `TRUE`, `FALSE` | `true`, `false` |
//! | an integer from -2^53 to 2^53 | a number: `3`, `-7` |
//! | any other integer | `{"int": "123456789012345678901234567890"}` |
//! | a string `"a"` | `"a"` |
//! | a model value `m1` | `{"model": "m1"}` |
//! | a set `{1, 2}` | `{"set": [1, 2]}` |
//! | a tuple or sequence `<<1, "a">>` | `{"seq": [1, "a"]}` |
//! | a record `[a \|-> 1]` | `{"record": {"a": 1}}` |
//! | any other function `(1 :> "a" @@ 3 :> "b")` | `{"fcn": [[1, "a"], [3, "b"]]}` |
//!
//! A function whose domain is `1..n` is a `seq`; one whose domain is a
//! non-empty set of strings is a `record`. Reading normalizes, so a `fcn`
//! with domain `{1, 2}` reads as the sequence it equals. Sets are written
//! in the run's normalized order. Reading reconstructs mathematical sets, so
//! mixed structured values round-trip independently of input order. Literal/function and Raw/normalized
//! representation flags are not preserved. Infinite sets (`Nat`) have no form.
//!
//! Integers are written as numbers only up to 2^53 in magnitude, which every
//! JSON reader holds exactly. Reading accepts `{"int": "..."}` for any
//! integer, and a bare number when it is an integer token in `i64` range,
//! which is parsed exactly: dive 0.2 wrote every `i64` integer that way.
//! A float token, or an integer token beyond `i64`, is refused.

use dive_value::{Ctx, Int, Interner, Value};
use serde_json::{Map, Value as J, json};

/// The largest magnitude written as a JSON number, 2^53: every JSON reader
/// holds the integers up to it exactly, including those that read numbers
/// as IEEE doubles.
pub const EXACT_JSON_INTEGER: u64 = 1 << 53;

/// Writes `v` in dive's JSON form.
///
/// # Errors
/// For an infinite set, a lazy set that cannot be enumerated, or a value whose
/// JSON takes more memory than there is.
pub fn to_json(v: &Value, ctx: Ctx) -> Result<J, String> {
    // A node and its entry in the one that holds it.
    const NODE: u64 = 128;
    dive_value::written_room(v, NODE).map_err(|e| e.message().to_owned())?;
    written(v, ctx)
}

fn written(v: &Value, ctx: Ctx) -> Result<J, String> {
    dive_value::stop::tick();
    Ok(match v {
        Value::Bool(b) => J::Bool(*b),
        Value::Int(i) if i.unsigned_abs() <= EXACT_JSON_INTEGER => J::from(*i),
        Value::Int(i) => json!({ "int": i.to_string() }),
        Value::BigInt(b) => json!({ "int": b.to_string() }),
        Value::Str(a) => J::String(a.as_str().to_owned()),
        Value::Model(a) => json!({ "model": a.as_str() }),
        Value::Set(s) => {
            if s.is_infinite() {
                return Err("an infinite set has no JSON form".to_owned());
            }
            let elems = s.elements(ctx).map_err(|e| e.message().to_owned())?;
            let items = elems
                .iter()
                .map(|e| written(e, ctx))
                .collect::<Result<Vec<_>, _>>()?;
            json!({ "set": items })
        }
        Value::Fcn(f) => {
            if let Some(t) = f.as_tuple() {
                let items = t
                    .iter()
                    .map(|e| written(e, ctx))
                    .collect::<Result<Vec<_>, _>>()?;
                json!({ "seq": items })
            } else if let Some(r) = f.as_record() {
                let mut m = Map::new();
                for (k, x) in r {
                    m.insert(k.as_str().to_owned(), written(x, ctx)?);
                }
                json!({ "record": m })
            } else {
                let items = f
                    .iter()
                    .map(|(d, x)| Ok(J::Array(vec![written(&d, ctx)?, written(x, ctx)?])))
                    .collect::<Result<Vec<_>, String>>()?;
                json!({ "fcn": items })
            }
        }
    })
}

/// The `i64` an integer in dive's JSON form holds: a bare integer token or
/// a canonical `{"int": "..."}`. `None` for anything else, including an
/// integer outside `i64`.
///
/// ```
/// use dive_trace::value_json::int64;
/// use serde_json::json;
///
/// assert_eq!(int64(&json!(-7)), Some(-7));
/// assert_eq!(int64(&json!({"int": "1152921504606846976"})), Some(1 << 60));
/// assert_eq!(int64(&json!({"int": "18446744073709551616"})), None);
/// assert_eq!(int64(&json!({"int": "07"})), None);
/// assert_eq!(int64(&json!(7.0)), None);
/// ```
#[must_use]
pub fn int64(j: &J) -> Option<i64> {
    match j {
        J::Number(n) => n.as_i64(),
        J::Object(m) if m.len() == 1 => match m.get("int") {
            Some(J::String(s)) if canonical(s) => s.parse().ok(),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `s` is a canonical decimal integer: an optional `-`, then digits
/// without a leading zero, and not `-0`.
fn canonical(s: &str) -> bool {
    let digits = s.strip_prefix('-').unwrap_or(s);
    !digits.is_empty()
        && digits.bytes().all(|b| b.is_ascii_digit())
        && (digits == "0" || !digits.starts_with('0'))
        && s != "-0"
}

/// Reads a value in dive's JSON form, interning names in `names`.
///
/// # Errors
/// A message naming what is malformed.
pub fn from_json(j: &J, names: &Interner, ctx: Ctx) -> Result<Value, String> {
    match j {
        J::Bool(b) => Ok(Value::Bool(*b)),
        J::Number(n) => n.as_i64().map(Value::Int).ok_or_else(|| {
            format!("`{n}` is not an integer in i64 range (write {{\"int\": \"...\"}})")
        }),
        J::String(s) => Ok(Value::string(names, s)),
        J::Null => Err("null is not a value".to_owned()),
        J::Array(_) => {
            Err("a bare array is ambiguous: write {\"set\": [...]} or {\"seq\": [...]}".to_owned())
        }
        J::Object(m) => {
            let mut it = m.iter();
            let (Some((tag, body)), None) = (it.next(), it.next()) else {
                return Err(format!(
                    "a value object has exactly one key (set, seq, record, fcn, model or int), got {}",
                    m.len()
                ));
            };
            match (tag.as_str(), body) {
                ("model", J::String(s)) => Ok(Value::model(names, s)),
                ("int", J::String(s)) => parse_int(s, ctx),
                ("set", J::Array(a)) => {
                    let elems = a
                        .iter()
                        .map(|e| from_json(e, names, ctx))
                        .collect::<Result<Vec<_>, _>>()?;
                    Value::set_canonical(elems, ctx).map_err(|error| error.message().to_owned())
                }
                ("seq", J::Array(a)) => Ok(Value::tuple(
                    a.iter()
                        .map(|e| from_json(e, names, ctx))
                        .collect::<Result<Vec<_>, _>>()?,
                )),
                ("record", J::Object(fields)) => {
                    let fields = fields
                        .iter()
                        .map(|(k, x)| Ok((names.intern(k), from_json(x, names, ctx)?)))
                        .collect::<Result<Vec<_>, String>>()?;
                    Value::record(fields, ctx).map_err(|e| e.message().to_owned())
                }
                ("fcn", J::Array(pairs)) => {
                    let pairs = pairs
                        .iter()
                        .map(|p| match p.as_array().map(Vec::as_slice) {
                            Some([d, x]) => {
                                Ok((from_json(d, names, ctx)?, from_json(x, names, ctx)?))
                            }
                            _ => Err("a fcn entry is a [argument, value] pair".to_owned()),
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    // As for a set, the kinds of the arguments may differ: a
                    // state can hold `SetToBag({<<1, 2>>, <<"a", 3>>})`.
                    Value::fcn_canonical(pairs, ctx).map_err(|e| e.message().to_owned())
                }
                (tag, _) => Err(format!(
                    "`{tag}` is not a value tag, or its body has the wrong type"
                )),
            }
        }
    }
}

/// An integer written as a decimal string, in the run's integer mode.
pub(crate) fn parse_int(s: &str, ctx: Ctx) -> Result<Value, String> {
    let (neg, digits) = match s.strip_prefix('-') {
        Some(d) => (true, d),
        None => (false, s),
    };
    if !canonical(s) {
        return Err(format!("`{s}` is not a canonical decimal integer"));
    }
    let i = Int::from_literal(digits, ctx.int_mode).map_err(|e| e.message().to_owned())?;
    let i = if neg {
        i.neg(ctx.int_mode).map_err(|e| e.message().to_owned())?
    } else {
        i
    };
    Ok(Value::int(i))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// 2^60 values, in 60 parts: refused before it is written.
    #[test]
    fn a_value_with_too_many_paths_is_refused() {
        let value = (0..60).fold(Value::Int(1), |v, _| Value::tuple(vec![v.clone(), v]));
        assert!(to_json(&value, Ctx::dive()).is_err());
    }

    #[test]
    fn round_trips_every_kind() -> Result<(), String> {
        let ctx = Ctx::dive();
        let names = Interner::new();
        let text = r#"{"record":{"a":{"set":[1,2]},"b":{"seq":["x",{"model":"m1"}]},
            "c":{"fcn":[[{"model":"m1"},true],[{"model":"m2"},false]]},
            "d":{"int":"123456789012345678901234567890"},"e":{"seq":[]},
            "f":{"fcn":[[{"seq":[1,2]},1],[{"seq":["a",3]},2]]}}}"#;
        let j: J = serde_json::from_str(text).map_err(|e| e.to_string())?;
        let v = from_json(&j, &names, ctx)?;
        let back = to_json(&v, ctx)?;
        assert_eq!(back, j);
        assert_eq!(from_json(&back, &names, ctx)?, v);
        Ok(())
    }

    /// Integers beyond 2^53 are tagged; every one reads back as itself.
    #[test]
    fn integers_round_trip_exactly_at_the_boundaries() -> Result<(), String> {
        let ctx = Ctx::dive();
        let names = Interner::new();
        let edge = 1_i64 << 53;
        let cases: [(&str, &str); 8] = [
            ("9007199254740992", "9007199254740992"),
            ("-9007199254740992", "-9007199254740992"),
            ("9007199254740993", r#"{"int":"9007199254740993"}"#),
            ("-9007199254740993", r#"{"int":"-9007199254740993"}"#),
            ("9223372036854775807", r#"{"int":"9223372036854775807"}"#),
            ("-9223372036854775808", r#"{"int":"-9223372036854775808"}"#),
            ("18446744073709551616", r#"{"int":"18446744073709551616"}"#),
            (
                "-1000000000000000000000000000000",
                r#"{"int":"-1000000000000000000000000000000"}"#,
            ),
        ];
        for (digits, written) in cases {
            let tagged: J = json!({ "int": digits });
            let value = from_json(&tagged, &names, ctx)?;
            let back = to_json(&value, ctx)?;
            assert_eq!(back.to_string(), written, "{digits}");
            assert_eq!(from_json(&back, &names, ctx)?, value, "{digits}");
        }
        assert_eq!(to_json(&Value::Int(edge), ctx)?, J::from(edge));
        assert_eq!(to_json(&Value::Int(-edge), ctx)?, J::from(-edge));
        Ok(())
    }

    /// dive 0.2 wrote every `i64` integer as a bare number; those still
    /// read exactly. A bare token beyond `i64` or a float is refused.
    #[test]
    fn bare_integer_tokens_read_only_where_exact() -> Result<(), String> {
        let ctx = Ctx::dive();
        let names = Interner::new();
        for (text, value) in [
            ("9007199254740993", 9_007_199_254_740_993_i64),
            ("9223372036854775807", i64::MAX),
            ("-9223372036854775808", i64::MIN),
        ] {
            let j: J = serde_json::from_str(text).map_err(|e| e.to_string())?;
            assert_eq!(from_json(&j, &names, ctx)?, Value::Int(value), "{text}");
        }
        for text in ["18446744073709551616", "9223372036854775808", "1e3", "3.0"] {
            let j: J = serde_json::from_str(text).map_err(|e| e.to_string())?;
            assert!(from_json(&j, &names, ctx).is_err(), "{text}");
        }
        Ok(())
    }

    #[test]
    fn rejects_ambiguous_and_malformed_input() {
        let ctx = Ctx::dive();
        let names = Interner::new();
        for bad in [
            "[1, 2]",
            "null",
            "1.5",
            r#"{"set": [1], "seq": []}"#,
            r#"{"bag": []}"#,
            r#"{"int": "12x"}"#,
            r#"{"int": "007"}"#,
            r#"{"int": "-0"}"#,
        ] {
            let j: J = serde_json::from_str(bad).unwrap_or(J::Null);
            assert!(from_json(&j, &names, ctx).is_err(), "{bad}");
        }
    }

    #[test]
    fn a_fcn_over_one_to_n_reads_as_the_sequence() -> Result<(), String> {
        let ctx = Ctx::tlc();
        let names = Interner::new();
        let j: J =
            serde_json::from_str(r#"{"fcn": [[2, "b"], [1, "a"]]}"#).map_err(|e| e.to_string())?;
        let v = from_json(&j, &names, ctx)?;
        assert_eq!(
            v,
            Value::tuple(vec![Value::string(&names, "a"), Value::string(&names, "b")])
        );
        Ok(())
    }
}
