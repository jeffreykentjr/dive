//! Big-integer differential: the finite symbolic strategies against Core on
//! generated integer-heavy models, in both profiles.
//!
//! Each model is checked by Core and by the `symbolic`, `compiled` and
//! `auto` strategies, once in the default profile and once under
//! `--compat=tlc`. The rules:
//!
//! - an `error` row or an internal error is a finding in either engine;
//! - a refusal must name its reason, and must not be the engine's own
//!   replay rejecting what it computed;
//! - a verdict must be Core's in the same profile: the verdict, the
//!   distinct and generated counts of a success, and the violated name and
//!   depth of a counterexample;
//! - where Core gives no verdict, a symbolic counterexample is checked by
//!   replay alone, and a symbolic success is a finding under compat (TLC
//!   reports an error there) and unchecked by default;
//! - every counterexample, Core's or a strategy's, replays in its profile
//!   with `validate_trace`, also after a round trip through JSON text.
//!
//! The values sit at and around 2^31, 2^53, 2^63 and beyond, positive and
//! negative (`0 - k`), with `+ - * % \div` that overflow partway through a
//! run, intervals with big ends, `Cardinality`, and configured constants
//! given as numerals or as `C <- D` substitutions, plus fixed models at
//! the edges of 64 bits and an interval beyond ±2^60. The fast test runs a
//! fixed handful of seeds; `cargo test -- --ignored` sweeps many more.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, Replay, Revision, Status, Strategy};
use serde_json::Value;

type Checked<T> = Result<T, Box<dyn std::error::Error>>;

/// The values the models are built from, as TLA+ expressions.
const VALUES: &[&str] = &[
    "2147483647",
    "2147483648",
    "1073741824",
    "9007199254740992",
    "9007199254740993",
    "4611686018427387904",
    "9223372036854775807",
    "9223372036854775808",
    "18446744073709551616",
    "1000000000000000000000000000000",
    "3",
    "7",
];

/// Splitmix64: a fixed sequence for each seed.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    }

    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }

    /// A value, negated as `(0 - k)` a third of the time.
    fn value(&mut self) -> String {
        let value = self.pick(VALUES);
        if self.below(3) == 0 {
            format!("(0 - {value})")
        } else {
            value.to_owned()
        }
    }
}

/// One generated model: a module, its configuration and what it exercises.
struct Model {
    name: String,
    module: String,
    config: String,
    shape: &'static str,
    /// What each strategy must do, in the default and in the TLC profile.
    want: [Want; 2],
}

/// What a model requires of the strategies beyond agreeing with Core.
#[derive(Clone, Copy, Debug)]
enum Want {
    /// Nothing more: a refusal is tallied.
    Any,
    /// A verdict, which must be Core's.
    Answer,
    /// A refusal with this reason, where Core gives a verdict.
    Refuse(&'static str),
    /// A refusal with this reason, where Core stops with an error.
    Error(&'static str),
}

/// A model of `seed`.
#[allow(clippy::too_many_lines, reason = "one arm per generated shape")]
fn generate(seed: u64) -> Model {
    let mut random = Random(seed);
    let name = format!("Big{seed}");
    let invariant = |random: &mut Random, x: &str| {
        let comparison = random.pick(&["<", "<=", "/=", ">=", ">"]);
        format!("Inv == {x} {comparison} {}", random.value())
    };
    let (shape, body, constants) = match random.below(5) {
        // An interval with big ends, walked one step at a time.
        0 => {
            let start = random.value();
            let hit = random.below(5);
            (
                "interval",
                format!(
                    "VARIABLE x\n\
                     TypeInvariant == x \\in ({start})..(({start}) + 3)\n\
                     Init == x = {start}\n\
                     Next == x' = IF x < ({start}) + 3 THEN x + 1 ELSE x\n\
                     Inv == x /= ({start}) + {hit}\n"
                ),
                String::new(),
            )
        }
        // Three steps of one operator: the run can overflow partway.
        1 | 2 => {
            let operator = random.pick(&["+", "-", "*", "%", "%", "\\div"]);
            let (start, operand) = if matches!(operator, "%" | "\\div") {
                // Mostly negative dividends and small divisors, where floor
                // and truncating division differ.
                let start = random.value();
                let start = if start.starts_with('(') || random.below(4) == 0 {
                    start
                } else {
                    format!("(0 - {start})")
                };
                let divisor =
                    random.pick(&["3", "7", "3", "7", "2147483648", "9223372036854775808"]);
                (start, divisor.to_owned())
            } else {
                (random.value(), random.value())
            };
            let mut values = vec![start.clone()];
            for step in 0..3 {
                let next = format!("(({}) {operator} {operand})", values[step]);
                values.push(next);
            }
            (
                "steps",
                format!(
                    "VARIABLES x, n\n\
                     TypeInvariant == n \\in 0..3 /\\ x \\in {{{}}}\n\
                     Init == x = {start} /\\ n = 0\n\
                     Next == /\\ x' = IF n < 3 THEN x {operator} {operand} ELSE x\n\
                     \x20       /\\ n' = IF n < 3 THEN n + 1 ELSE n\n\
                     {}\n",
                    values.join(", "),
                    // Half the time the invariant pins the last value, so a
                    // wrong step is a wrong counterexample, not just a count.
                    if random.below(2) == 0 {
                        format!("Inv == n = 3 => x /= {}", values[3])
                    } else {
                        invariant(&mut random, "x")
                    },
                ),
                String::new(),
            )
        }
        // A configured constant: a numeral, or a substitution by a
        // definition of the module.
        3 => {
            let value = random.value();
            let by_definition = random.below(2) == 0 || value.starts_with('(');
            let constants = if by_definition {
                "CONSTANT C <- D\n".to_owned()
            } else {
                format!("CONSTANT C = {value}\n")
            };
            (
                if by_definition {
                    "constant <-"
                } else {
                    "constant ="
                },
                format!(
                    "CONSTANT C\n\
                     D == {value}\n\
                     VARIABLE x\n\
                     TypeInvariant == x \\in {{C, C + 1, C - 1}}\n\
                     Init == x = C\n\
                     Next == x' \\in {{C, C + 1, C - 1}}\n\
                     {}\n",
                    invariant(&mut random, "x"),
                ),
                constants,
            )
        }
        // Cardinality against a big bound, scaled by a big factor.
        _ => {
            let factor = random.value();
            let bound = random.value();
            (
                "cardinality",
                format!(
                    "VARIABLE s\n\
                     TypeInvariant == s \\subseteq {{1, 2, 3}}\n\
                     Init == s = {{}}\n\
                     Next == \\/ \\E i \\in {{1, 2, 3}} : s' = s \\cup {{i}}\n\
                     \x20       \\/ UNCHANGED s\n\
                     Inv == Cardinality(s) * {factor} <= {bound}\n"
                ),
                String::new(),
            )
        }
    };
    Model {
        module: format!("---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\n{body}====\n"),
        config: format!(
            "{constants}INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Inv\n"
        ),
        name,
        shape,
        want: [Want::Any; 2],
    }
}

/// Values between 2^61 and 2^63, and just past 64 bits, each kept as a
/// constant state: the edges of a 64-bit symbolic engine.
const WIDE: &[&str] = &[
    "4611686018427387904",
    "4611686018427387905",
    "9223372036854775807",
    "(0 - 9223372036854775807) - 1",
    "3037000499 * 3037000499",
    "(0 - 9223372036854775807) % 1000",
    "9223372036854775807 + 1",
    "3037000500 * 3037000500",
];

/// The fixed models: each wide value with an invariant that holds and one
/// that fails, and an interval whose ends are outside ±2^60.
fn fixed() -> Vec<Model> {
    let mut models = Vec::new();
    let mut push = |shape: &'static str, body: String| {
        let name = format!("Wide{}", models.len());
        models.push(Model {
            module: format!("---- MODULE {name} ----\nEXTENDS Integers\n{body}====\n"),
            config: "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Inv\n".to_owned(),
            name,
            shape,
            want: [Want::Any; 2],
        });
    };
    for value in WIDE {
        for relation in ["=", "/="] {
            push(
                "wide",
                format!(
                    "VARIABLE x\n\
                     TypeInvariant == x \\in {{{value}}}\n\
                     Init == x = {value}\n\
                     Next == x' = x\n\
                     Inv == x {relation} {value}\n"
                ),
            );
        }
    }
    for hit in ["1152921504606846977", "1152921504606846978"] {
        push(
            "wide interval",
            format!(
                "VARIABLE x\n\
                 TypeInvariant == x \\in 1152921504606846976..1152921504606846977\n\
                 Init == x \\in 1152921504606846976..1152921504606846977\n\
                 Next == x' = x\n\
                 Inv == x /= {hit}\n"
            ),
        );
    }
    for (numeral, value) in CFG_NUMERALS {
        for relation in ["=", "/="] {
            let name = format!("Wide{}", models.len());
            models.push(Model {
                module: format!(
                    "---- MODULE {name} ----\nEXTENDS Integers\nCONSTANT C\nVARIABLE x\n\
                     TypeInvariant == x \\in {{{value}}}\n\
                     Init == x = C\n\
                     Next == x' = x\n\
                     Inv == x {relation} {value}\n====\n"
                ),
                config: format!(
                    "CONSTANT C = {numeral}\nINIT Init\nNEXT Next\n\
                     INVARIANT TypeInvariant\nINVARIANT Inv\n"
                ),
                name,
                shape: "cfg numeral",
                want: [Want::Any; 2],
            });
        }
    }
    models.extend(negation_and_division());
    models
}

/// The largest magnitude the symbolic engine holds, `2^4096 - 1`.
fn engine_bound() -> String {
    let mut digits = vec![1_u32];
    for _ in 0..4096 {
        let mut carry = 0;
        for digit in &mut digits {
            let doubled = *digit * 2 + carry;
            *digit = doubled % 10;
            carry = doubled / 10;
        }
        if carry > 0 {
            digits.push(carry);
        }
    }
    // 2^4096 ends in 6, so subtracting one borrows nothing.
    if let Some(last) = digits.first_mut() {
        *last -= 1;
    }
    digits
        .iter()
        .rev()
        .map(|digit| char::from(b'0' + u8::try_from(*digit).unwrap_or(0)))
        .collect()
}

/// Unary minus and `\div` at the edges of 32 and 64 bits, of the engine's
/// range, and of Core's errors, and the Disruptor's `-1` initial values.
/// Each value is checked against the literal it must equal, with an
/// invariant that holds and one that fails.
#[allow(clippy::too_many_lines, reason = "one table of cases")]
fn negation_and_division() -> Vec<Model> {
    use Want::{Answer, Any, Error, Refuse};
    let bound = engine_bound();
    let tlc_range = "integer outside the nominal TLC range";
    let engine_range = "integer outside the symbolic engine's range";
    let zero = "division by zero";
    let cases: Vec<(&str, String, String, [Want; 2])> = vec![
        // Past 64 bits: the default profile only.
        (
            "Integers",
            "-((0 - 9223372036854775807) - 1)".into(),
            "9223372036854775808".into(),
            [Answer, Any],
        ),
        (
            "Integers",
            "-(9223372036854775807) - 1".into(),
            "(0 - 9223372036854775807) - 1".into(),
            [Answer, Any],
        ),
        (
            "Integers",
            "-(18446744073709551616)".into(),
            "0 - 18446744073709551616".into(),
            [Answer, Any],
        ),
        (
            "Integers",
            "-(-(18446744073709551616))".into(),
            "18446744073709551616".into(),
            [Answer, Any],
        ),
        (
            "Integers",
            "((0 - 9223372036854775807) - 1) \\div (0 - 1)".into(),
            "9223372036854775808".into(),
            [Answer, Any],
        ),
        (
            "Integers",
            "(0 - 18446744073709551616) \\div 7".into(),
            "0 - 2635249153387078803".into(),
            [Answer, Any],
        ),
        (
            "Integers",
            "18446744073709551616 \\div (0 - 3)".into(),
            "0 - 6148914691236517206".into(),
            [Answer, Any],
        ),
        (
            "Integers",
            "(0 - 18446744073709551617) \\div 18446744073709551616".into(),
            "0 - 2".into(),
            [Answer, Any],
        ),
        (
            "Integers",
            "(0 - 1) \\div 18446744073709551616".into(),
            "0 - 1".into(),
            [Answer, Any],
        ),
        (
            "Integers",
            "(0 - 18446744073709551616) \\div (0 - 18446744073709551616)".into(),
            "1".into(),
            [Answer, Any],
        ),
        // The engine's bound, negated: inside, and one past it.
        (
            "Integers",
            format!("-({bound})"),
            format!("0 - {bound}"),
            [Answer, Any],
        ),
        (
            "Integers",
            format!("-(0 - {bound})"),
            bound.clone(),
            [Answer, Any],
        ),
        (
            "Integers",
            format!("-({bound}) - 1"),
            format!("(0 - {bound}) - 1"),
            [Refuse(engine_range), Any],
        ),
        // Inside 32 bits: both profiles, floor division by either sign.
        (
            "Integers",
            "(0 - 7) \\div 2".into(),
            "0 - 4".into(),
            [Answer, Answer],
        ),
        (
            "Integers",
            "7 \\div (0 - 2)".into(),
            "0 - 4".into(),
            [Answer, Answer],
        ),
        (
            "Integers",
            "(0 - 7) \\div (0 - 2)".into(),
            "3".into(),
            [Answer, Answer],
        ),
        (
            "Integers",
            "(0 - 1) \\div 2".into(),
            "0 - 1".into(),
            [Answer, Answer],
        ),
        (
            "Integers",
            "-(2147483647)".into(),
            "0 - 2147483647".into(),
            [Answer, Answer],
        ),
        (
            "Integers",
            "-(0 - 2147483647)".into(),
            "2147483647".into(),
            [Answer, Answer],
        ),
        // TLC's 32 bits overflow: Core stops, the engine refuses.
        (
            "Integers",
            "-((0 - 2147483647) - 1)".into(),
            "2147483647 + 1".into(),
            [Answer, Error(tlc_range)],
        ),
        (
            "Integers",
            "((0 - 2147483647) - 1) \\div (0 - 1)".into(),
            "2147483647 + 1".into(),
            [Answer, Error(tlc_range)],
        ),
        // Naturals.Divide in the TLC profile: a negative quotient that
        // truncates to 0 stays 0, and -2^31 \div -1 wraps. The default
        // profile floors, so one of each pair of invariants fails there.
        (
            "Naturals",
            "(0 - 1) \\div 2".into(),
            "0".into(),
            [Answer, Answer],
        ),
        (
            "Naturals",
            "1 \\div (0 - 2)".into(),
            "0".into(),
            [Answer, Answer],
        ),
        (
            "Naturals",
            "(0 - 7) \\div 2".into(),
            "0 - 4".into(),
            [Answer, Answer],
        ),
        (
            "Naturals",
            "((0 - 2147483647) - 1) \\div (0 - 1)".into(),
            "(0 - 2147483647) - 1".into(),
            [Answer, Answer],
        ),
        // A zero divisor is Core's error; the engine never answers.
        (
            "Integers",
            "7 \\div 0".into(),
            "0".into(),
            [Error(zero), Error(zero)],
        ),
        (
            "Naturals",
            "7 \\div (3 - 3)".into(),
            "0".into(),
            [Error(zero), Error(zero)],
        ),
    ];
    let mut models = Vec::new();
    let mut push = |extends: &str, shape: &'static str, body: String, want: [Want; 2]| {
        let name = format!("NegDiv{}", models.len());
        models.push(Model {
            module: format!("---- MODULE {name} ----\nEXTENDS {extends}\n{body}====\n"),
            config: "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Inv\n".to_owned(),
            name,
            shape,
            want,
        });
    };
    for (extends, value, equal, want) in cases {
        for relation in ["=", "/="] {
            push(
                extends,
                "negation and division",
                format!(
                    "VARIABLE x\n\
                     TypeInvariant == x \\in {{{value}}}\n\
                     Init == x = {value}\n\
                     Next == x' = x\n\
                     Inv == x {relation} {equal}\n"
                ),
                want,
            );
        }
    }
    // A divisor that reaches zero in a reachable state.
    push(
        "Integers",
        "reachable zero divisor",
        "VARIABLE x\n\
         TypeInvariant == x \\in 0..2\n\
         Init == x = 2\n\
         Next == x' = IF x > 0 THEN x - 1 ELSE x\n\
         Inv == 10 \\div x > 0\n"
            .to_owned(),
        [Error(zero), Error(zero)],
    );
    // The Disruptor's shapes: `published = -1` and `[r \in Readers |-> -1]`.
    // Every step stays inside the layout: the engine refuses an update whose
    // value can leave it, even under a guard that excludes those states.
    for invariant in [
        "published = -1 => \\A r \\in Readers : read[r] = -1",
        "read[\"a\"] # 2",
    ] {
        push(
            "Integers",
            "disruptor negatives",
            format!(
                "VARIABLES published, read\n\
                 Readers == {{\"a\", \"b\"}}\n\
                 TypeInvariant == published \\in -1..2 /\\ read \\in [Readers -> -1..2]\n\
                 Init == published = -1 /\\ read = [r \\in Readers |-> -1]\n\
                 Next == \\/ published' = (published + 1) % 3 /\\ UNCHANGED read\n\
                 \x20       \\/ \\E r \\in Readers : read[r] # published\n\
                 \x20             /\\ read' = [read EXCEPT ![r] = published] /\\ UNCHANGED published\n\
                 Inv == {invariant}\n"
            ),
            [Answer, Answer],
        );
    }
    models
}

/// Cfg numerals outside 32 bits (D-052), each with its value as module text.
/// TLC's reader rejects them all; the default profile reads them exactly.
const CFG_NUMERALS: &[(&str, &str)] = &[
    ("2147483648", "2147483648"),
    ("9007199254740993", "9007199254740993"),
    ("9223372036854775807", "9223372036854775807"),
    ("9223372036854775808", "9223372036854775807 + 1"),
    ("18446744073709551616", "18446744073709551616"),
    ("-2147483649", "0 - 2147483649"),
    ("-9223372036854775808", "(0 - 9223372036854775807) - 1"),
    ("-9223372036854775809", "(0 - 9223372036854775807) - 2"),
    (
        "1000000000000000000000000000000",
        "1000000000000000000000000000000",
    ),
];

/// One engine's answer, reduced to what the profiles compare.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Answer {
    Success {
        distinct: String,
        generated: String,
    },
    Violation {
        name: String,
        depth: usize,
    },
    /// A refusal, an evaluation error or a stop: no verdict.
    NoVerdict {
        kind: String,
        reason: String,
    },
    /// An internal error: always a finding.
    Broken(String),
}

/// A string for any JSON number, so that counts above 2^53 compare exactly.
fn count(value: &Value) -> String {
    value.to_string()
}

/// Core's answer and its counterexample.
fn core(revision: &Revision, compat_tlc: bool) -> (Answer, Option<Value>) {
    let request = dive_api::CheckRequest {
        file: revision.module.clone(),
        config: Some(revision.config.clone()),
        compat_tlc,
        seed: Some(0),
        fp: Some(0),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    let report = match dive_api::check_file(&request) {
        Ok(report) => report.to_json(),
        Err(error) => {
            return (
                Answer::NoVerdict {
                    kind: "rejected".to_owned(),
                    reason: error.to_string(),
                },
                None,
            );
        }
    };
    let verdict = report["verdict"].as_str().unwrap_or("").to_owned();
    let trace = report["counterexample"]["trace"].clone();
    let answer = match verdict.as_str() {
        "success" => Answer::Success {
            distinct: count(&report["statistics"]["distinct"]),
            generated: count(&report["statistics"]["generated"]),
        },
        "invariant-violation" => Answer::Violation {
            name: report["property"].as_str().unwrap_or("").to_owned(),
            depth: trace["states"].as_array().map_or(0, Vec::len),
        },
        "internal-error" => Answer::Broken(report["message"].to_string()),
        other => Answer::NoVerdict {
            kind: other.to_owned(),
            reason: report["message"].as_str().unwrap_or("").to_owned(),
        },
    };
    (answer, (!trace.is_null()).then_some(trace))
}

/// A strategy's answer and its counterexample, or `None` when `auto` hands
/// the model to Core.
fn strategy(
    revision: &Revision,
    strategy: Strategy,
    compat_tlc: bool,
) -> Checked<Option<(Answer, Option<Json>)>> {
    let mut request = CheckRequest::new(revision.module.clone(), revision.config.clone(), strategy);
    request.compat_tlc = compat_tlc;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let status = match outcome {
        Outcome::UseCore { .. } => return Ok(None),
        Outcome::Done(status) => status,
        _ => return Err("an outcome this test does not know".into()),
    };
    let [row] = rows.as_slice() else {
        return Err(format!("{} rows", rows.len()).into());
    };
    let parsed: Value = serde_json::from_str(&row.dumps()?)?;
    let text = |key: &str| parsed[key].as_str().unwrap_or("").to_owned();
    let answer = match status {
        Status::Success => Answer::Success {
            distinct: count(&parsed["distinct"]),
            generated: count(&parsed["generated"]),
        },
        Status::Violation if text("verdict") == "invariant-violation" => Answer::Violation {
            name: parsed["ending"]["name"].as_str().unwrap_or("").to_owned(),
            depth: usize::try_from(parsed["depth"].as_u64().unwrap_or(0)).unwrap_or(0),
        },
        Status::Violation if text("verdict") == "evaluation-error" => {
            crate::symbolic_golden::evaluation(status, row, 76, true);
            Answer::NoVerdict {
                kind: text("verdict"),
                reason: text("reason"),
            }
        }
        Status::Unsupported | Status::Stopped => Answer::NoVerdict {
            kind: text("verdict"),
            reason: text("reason"),
        },
        _ => Answer::Broken(row.dumps()?),
    };
    Ok(Some((answer, row.get("trace").cloned())))
}

/// `value` as the symbolic engine's JSON. A number serde holds only as a
/// float stays a float, so that a lossy trace fails its replay.
fn json(value: &Value) -> Json {
    match value {
        Value::Null => Json::Null,
        Value::Bool(flag) => Json::Bool(*flag),
        Value::Number(number) => number.as_i64().map_or_else(
            || {
                number
                    .as_u64()
                    .map_or_else(|| Json::Float(number.as_f64().unwrap_or(0.0)), Json::from)
            },
            Json::from,
        ),
        Value::String(text) => Json::Str(text.clone()),
        Value::Array(items) => Json::Array(items.iter().map(json).collect()),
        Value::Object(members) => Json::object(
            members
                .iter()
                .map(|(key, value)| (key.clone(), json(value))),
        ),
    }
}

/// Replays `trace` in the profile, directly and after a round trip through
/// JSON text. Returns why it failed.
fn replay(revision: &Revision, trace: &Json, compat_tlc: bool) -> Option<String> {
    let profile = if compat_tlc {
        Replay::Tlc
    } else {
        Replay::Default
    };
    if let Err(reason) = symbolic::validate_trace(revision, trace, profile) {
        return Some(format!("replay: {reason}"));
    }
    let text = match dive_symbolic::pyjson::dumps(trace) {
        Ok(text) => text,
        Err(error) => return Some(format!("trace does not serialize: {error:?}")),
    };
    match serde_json::from_str::<Value>(&text) {
        Ok(parsed) => symbolic::validate_trace(revision, &json(&parsed), profile)
            .err()
            .map(|reason| format!("replay after a JSON round trip: {reason}")),
        Err(error) => Some(format!("trace JSON does not parse: {error}")),
    }
}

/// What one model's checks found: wrong answers, and a tally line.
#[derive(Default)]
struct Tally {
    findings: Vec<String>,
    agreed: usize,
    refused: usize,
    unchecked: usize,
    replayed: usize,
    /// Refusals by strategy, profile and reason.
    reasons: std::collections::BTreeMap<String, (usize, String)>,
}

/// What is wrong with a strategy's `answer` for what the model wants.
fn unwanted(want: Want, label: &str, answer: &Answer) -> Option<String> {
    match (want, answer) {
        (Want::Answer, Answer::NoVerdict { .. }) => {
            Some(format!("{label} {answer:?} where it must answer"))
        }
        (Want::Refuse(wanted) | Want::Error(wanted), Answer::NoVerdict { reason, .. })
            if reason.contains(wanted) =>
        {
            None
        }
        (Want::Refuse(wanted) | Want::Error(wanted), _) => {
            Some(format!("{label} {answer:?} where it must refuse: {wanted}"))
        }
        _ => None,
    }
}

/// Check the Core result and flag a rejection by the configuration reader.
fn core_rejected(
    model: &Model,
    expected: &Answer,
    compat_tlc: bool,
    want: Want,
    finding: &mut impl FnMut(String),
) -> bool {
    if let Answer::Broken(message) = expected {
        finding(format!("Core internal error: {message}"));
    }
    // D-052: TLC's reader rejects every wide numeral; the default reads it.
    let rejected = matches!(expected, Answer::NoVerdict { kind, .. } if kind == "rejected");
    if model.shape == "cfg numeral" && rejected != compat_tlc {
        finding(format!("Core {expected:?}"));
    }

    let core_answers = matches!(expected, Answer::Success { .. } | Answer::Violation { .. });
    match want {
        Want::Error(_) if core_answers => {
            finding(format!("Core {expected:?} where it stops with an error"));
        }
        Want::Answer | Want::Refuse(_) if !core_answers => {
            finding(format!("Core {expected:?} where it gives a verdict"));
        }
        _ => {}
    }
    rejected
}

fn compare(model: &Model, folder: &Path, tally: &mut Tally) -> Checked<()> {
    let module = folder.join(format!("{}.tla", model.name));
    let config = folder.join(format!("{}.cfg", model.name));
    std::fs::write(&module, &model.module)?;
    std::fs::write(&config, &model.config)?;
    let revision = Revision::new(module, config);
    for compat_tlc in [false, true] {
        let profile = if compat_tlc { "tlc" } else { "default" };
        let mut finding = |text: String| {
            tally.findings.push(format!(
                "{} ({}, {profile} profile): {text}\n{}{}",
                model.name, model.shape, model.module, model.config
            ));
        };
        let (expected, core_trace) = core(&revision, compat_tlc);
        let want = model.want[usize::from(compat_tlc)];
        let rejected = core_rejected(model, &expected, compat_tlc, want, &mut finding);
        if let Some(trace) = &core_trace {
            if let Some(reason) = replay(&revision, &json(trace), compat_tlc) {
                finding(format!("Core's counterexample: {reason}"));
            } else {
                tally.replayed += 1;
            }
        }
        for (label, which) in [
            ("symbolic", Strategy::Symbolic),
            ("compiled", Strategy::compiled(1)),
            ("auto", Strategy::auto(1)),
        ] {
            let Some((answer, trace)) = strategy(&revision, which, compat_tlc)? else {
                continue;
            };
            if let Some(trace) = &trace {
                if let Some(reason) = replay(&revision, trace, compat_tlc) {
                    finding(format!("{label} counterexample: {reason}"));
                } else {
                    tally.replayed += 1;
                }
            }
            if let Some(text) = unwanted(want, label, &answer) {
                finding(text);
            }
            match (&answer, &expected) {
                (Answer::Broken(row), _) => finding(format!("{label} error row: {row}")),
                // A cfg file Core rejects has no model to check.
                (Answer::Success { .. } | Answer::Violation { .. }, _) if rejected => {
                    finding(format!("{label} {answer:?}, Core rejected the cfg file"));
                }
                (Answer::NoVerdict { kind, .. }, _) if kind == "evaluation-error" => {
                    if matches!(&expected, Answer::NoVerdict { kind, .. } if kind == "evaluation-error")
                    {
                        tally.agreed += 1;
                    } else {
                        finding(format!(
                            "{label} reported an evaluation error, Core {expected:?}"
                        ));
                    }
                }
                (Answer::NoVerdict { reason, kind }, _) => {
                    // The rejection names the reader's error.
                    if rejected && !reason.contains("invalid configuration: ") {
                        finding(format!(
                            "{label} {kind} without the reader's error: {reason}"
                        ));
                    }
                    if reason.is_empty() {
                        finding(format!("{label} {kind} without a reason"));
                    }
                    // The engine's own replay rejected what it computed.
                    if reason.contains("trace validation failed") {
                        finding(format!("{label} {kind}: {reason}"));
                    }
                    tally.refused += 1;
                    let short: String = reason.chars().take(160).collect();
                    tally
                        .reasons
                        .entry(format!("{label} {profile} {kind}: {short}"))
                        .or_insert_with(|| (0, model.name.clone()))
                        .0 += 1;
                }
                (_, Answer::Success { .. } | Answer::Violation { .. }) => {
                    if answer == expected {
                        tally.agreed += 1;
                    } else {
                        finding(format!("{label} {answer:?}, Core {expected:?}"));
                    }
                }
                (Answer::Success { .. }, _) if compat_tlc => {
                    finding(format!("{label} {answer:?}, Core {expected:?}"));
                }
                (Answer::Success { .. } | Answer::Violation { .. }, _) => tally.unchecked += 1,
            }
        }
    }
    Ok(())
}

/// A scratch folder, removed when dropped.
struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn sweep(seeds: std::ops::Range<u64>, label: &str) -> Checked<()> {
    let folder = std::env::temp_dir().join(format!(
        "dive-symbolic-bigint-{label}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder)?;
    let folder = Directory(folder);
    let mut tally = Tally::default();
    if label == "fast" {
        for model in fixed() {
            compare(&model, &folder.0, &mut tally)?;
        }
    }
    for seed in seeds {
        compare(&generate(seed), &folder.0, &mut tally)?;
    }
    let mut report = String::new();
    writeln!(
        report,
        "agreed {}, refused {}, unchecked {}, replayed {}, findings {}",
        tally.agreed,
        tally.refused,
        tally.unchecked,
        tally.replayed,
        tally.findings.len()
    )?;
    for (reason, (times, first)) in &tally.reasons {
        writeln!(report, "{times:5} {reason} (first: {first})")?;
    }
    for finding in &tally.findings {
        writeln!(report, "\n{finding}")?;
    }
    eprintln!("{report}");
    if tally.findings.is_empty() {
        Ok(())
    } else {
        Err(report.into())
    }
}

/// Every shape is generated: the fast seeds below cover them all.
#[test]
fn the_generator_covers_every_shape() {
    let shapes: std::collections::BTreeSet<&str> =
        (0..FAST).map(|seed| generate(seed).shape).collect();
    assert_eq!(
        shapes.into_iter().collect::<Vec<_>>(),
        [
            "cardinality",
            "constant <-",
            "constant =",
            "interval",
            "steps"
        ]
    );
}

/// Seeds of the fast test.
const FAST: u64 = 64;

#[test]
fn symbolic_strategies_agree_with_core_on_big_integers() -> Checked<()> {
    sweep(0..FAST, "fast")
}

#[test]
#[ignore = "a wide seed sweep; run with --ignored"]
fn symbolic_strategies_agree_with_core_on_many_big_integer_models() -> Checked<()> {
    sweep(FAST..FAST + 600, "wide")
}

/// Prints the models of the seeds in `BIGINT_SEEDS` (comma-separated), to
/// reproduce a finding by hand.
#[test]
#[ignore = "a debugging aid; run with --ignored --nocapture"]
fn print_generated_models() {
    let seeds = std::env::var("BIGINT_SEEDS").unwrap_or_default();
    for seed in seeds.split(',').filter_map(|seed| seed.trim().parse().ok()) {
        let model = generate(seed);
        eprintln!(
            "== {} ({})\n{}{}",
            model.name, model.shape, model.module, model.config
        );
    }
}
