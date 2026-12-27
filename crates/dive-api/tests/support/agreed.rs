//! Results Core and the retired reference engine agreed on (#791).
//!
//! A test that compared Core with the Reference engine now compares Core with
//! the result both engines produced when they still ran side by side. Each
//! comparison site has a key made of the running test's name and the site; a
//! site reached more than once gets one entry per pass, in order. A record is
//! the compared value's `Debug` rendering with the workspace root and
//! per-run temporary directories replaced by placeholders; a rendering longer
//! than [`LITERAL_LIMIT`] bytes is recorded as its length and 64-bit FNV-1a
//! digest. The records live in `tests/fixtures/agreed/<test file>.json`,
//! grouped by test.

#![allow(dead_code, reason = "each test program uses a subset")]

use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt::Debug;

/// Longest rendering recorded literally.
pub const LITERAL_LIMIT: usize = 256;

thread_local! {
    static PASSES: RefCell<HashMap<String, usize>> = RefCell::new(HashMap::new());
}

/// The running test's file module and its name within that file. A test
/// thread is named `<file module>::<test>`; records are keyed by the latter.
fn running_test() -> (String, String) {
    let thread = std::thread::current();
    let name = thread.name().unwrap_or("main");
    let (file, test) = name.split_once("::").unwrap_or(("main", name));
    (file.to_owned(), test.to_owned())
}

fn next_key(site: &str) -> String {
    let (_, test) = running_test();
    PASSES.with(|passes| {
        let mut passes = passes.borrow_mut();
        let site = format!("{test}::{site}");
        let pass = passes.entry(site.clone()).or_insert(0);
        let key = format!("{site}#{pass}");
        *pass += 1;
        key
    })
}

/// Replaces every occurrence of `prefix` followed by one path component.
fn replace_component(text: &str, prefix: &str, placeholder: &str) -> String {
    if prefix.len() < 2 {
        return text.to_owned();
    }
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(prefix) {
        out.push_str(&rest[..at]);
        out.push_str(placeholder);
        let after = &rest[at + prefix.len()..];
        let end = after
            .find(|c: char| c == '/' || c == '"' || c == '\\' || c.is_whitespace())
            .unwrap_or(after.len());
        rest = &after[end..];
    }
    out.push_str(rest);
    out
}

/// Replaces the default memory budget, half of this machine's physical
/// memory, with a placeholder. An explicitly requested budget stays.
fn replace_default_memory(text: &str) -> String {
    const FIELD: &str = "\"max_memory_bytes\": Number(";
    const DEFAULT: &str = "), \"max_memory_requested_source\": String(\"default\")";
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(FIELD) {
        let after = &rest[at + FIELD.len()..];
        let digits = after.len() - after.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        out.push_str(&rest[..at]);
        if digits > 0 && after[digits..].starts_with(DEFAULT) {
            out.push_str("\"max_memory_bytes\": String(\"<default>\"");
            rest = &after[digits..];
        } else {
            out.push_str(FIELD);
            rest = after;
        }
    }
    out.push_str(rest);
    out
}

/// The records were agreed under report schema 3. Schema 4 differs only by
/// removed always-zero storage metrics, and schema 5 by the `canceled`
/// spelling, so a current report's version and spelling are rendered as the
/// agreed ones; the report-schema tests pin the version itself.
fn replace_report_version(text: &str) -> String {
    text.replace(
        "\"schema_version\": Number(5)",
        "\"schema_version\": Number(3)",
    )
    .replace("String(\"canceled\")", "String(\"cancelled\")")
    .replace("\"canceled\": Number(", "\"cancelled\": Number(")
}

/// The records were agreed before reports named the run's `JavaTime`
/// (D-054). A spec that never reads it reports a null value from the clock,
/// so those two option fields are left out of the rendering; the
/// `java_time` tests pin them.
fn remove_unread_java_time(text: &str) -> String {
    text.replace(
        "\"java_time\": Null, \"java_time_source\": String(\"clock\"), ",
        "",
    )
}

/// The compared results whose counterexample the independent validator cannot
/// decide: the test file, the record's key, and words of the reason. A result
/// that is not listed must be `valid`, and a listed one must not be.
const UNDECIDED: &[(&str, &str, &str)] = &[(
    "core_rules",
    "library_fixtures_match_the_reference_and_tlc::check_dir/1#33",
    "a random draw",
)];

const FINITE: &str = "{\"ending\": String(\"finite\")";
const NOTE: &str = "String(\"The counterexample was not independently validated: ";

/// The length of the `Null` or `String("...")` that `text` starts with.
fn value_len(text: &str) -> usize {
    let Some(body) = text.strip_prefix("String(\"") else {
        return text.find([',', '}', ']']).unwrap_or(text.len());
    };
    let mut escaped = false;
    let end = body.find(|c: char| {
        let end = c == '"' && !escaped;
        escaped = c == '\\' && !escaped;
        end
    });
    end.map_or(text.len(), |end| text.len() - body.len() + end + 2)
}

/// The records were agreed before a finite counterexample said whether
/// independent validation accepts it (#2522). Leaves out its field where the
/// value is `valid`. With `undecided`, which gets the reasons, it also leaves
/// out the fields of an `undecided` one and the note, which a rendering of
/// less than the whole report can hold alone. Any other value stays, so the
/// comparison with the record fails on it.
fn remove_replay(text: &str, mut undecided: Option<&mut Vec<String>>) -> String {
    const VALIDATION: &str = ", \"validation\": ";
    const REASON: &str = ", \"validation_reason\": ";
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(FINITE) {
        let (head, tail) = rest.split_at(at + FINITE.len());
        out.push_str(head);
        rest = tail;
        let next = rest.find(FINITE).unwrap_or(rest.len());
        let Some(at) = rest[..next].find(VALIDATION) else {
            continue;
        };
        let after = &rest[at + VALIDATION.len()..];
        let (value, after) = after.split_at(value_len(after));
        let (reason, after) = match after.strip_prefix(REASON) {
            Some(reason) => {
                let (reason, after) = reason.split_at(value_len(reason));
                (Some(reason), after)
            }
            None => (None, after),
        };
        match (value, reason, &mut undecided) {
            ("String(\"valid\")" | "Null", None, _) => {}
            ("String(\"undecided\")", Some(reason), Some(undecided)) => {
                undecided.push(reason.to_owned());
            }
            _ => continue,
        }
        out.push_str(&rest[..at]);
        rest = after;
    }
    out.push_str(rest);
    let Some(undecided) = undecided else {
        return out;
    };
    while let Some(at) = out.find(NOTE) {
        let end = at + value_len(&out[at..]);
        let start = if out[..at].ends_with(", ") {
            at - 2
        } else {
            at
        };
        undecided.push(out[at..end].to_owned());
        out.replace_range(start..end, "");
    }
    out
}

/// `rendering` without what the replay of its counterexamples adds, once
/// those the validator cannot decide are the ones listed for `key`.
fn settle_replay(key: &str, rendering: &str) -> String {
    let file = running_test().0;
    let mut undecided = Vec::new();
    let text = remove_replay(rendering, Some(&mut undecided));
    let listed = UNDECIDED
        .iter()
        .find(|(at, record, _)| (*at, *record) == (file.as_str(), key));
    assert!(
        undecided.is_empty() == listed.is_none()
            && listed.is_none_or(|(_, _, why)| undecided.iter().all(|reason| reason.contains(why))),
        "UNDECIDED {file} {key}: listed {listed:?}, reported {undecided:?}"
    );
    text
}

/// The TLC profile's former symmetry-liveness default, `tlc`, in place of
/// its current default, `unreduced` (D-005), so records agreed before the
/// change still apply. Only a TLC-profile report's default moves.
fn restore_tlc_symmetry_default(text: &str) -> String {
    const CURRENT: &str = "\"symmetry_liveness\": String(\"unreduced\"), \"symmetry_liveness_source\": String(\"profile-default\")";
    const FORMER: &str = "\"symmetry_liveness\": String(\"tlc\"), \"symmetry_liveness_source\": String(\"profile-default\")";
    const SUMMARY: &str = "\"effective\": String(\"not-applicable\"), \"genuine_temporal\": Bool(";
    if text.contains("\"profile\": String(\"tlc") && text.contains(CURRENT) {
        let text = text.replace(CURRENT, FORMER);
        // The bound summary repeats the requested mode where it did not apply.
        let mut out = String::with_capacity(text.len());
        let mut rest = text.as_str();
        while let Some(at) = rest.find(SUMMARY) {
            let (head, tail) = rest.split_at(at + SUMMARY.len());
            out.push_str(head);
            let close = tail.find(')').map_or(tail.len(), |i| i + 1);
            out.push_str(&tail[..close]);
            rest = tail[close..]
                .strip_prefix(", \"requested\": String(\"unreduced\")")
                .map_or(&tail[close..], |after| {
                    out.push_str(", \"requested\": String(\"tlc\")");
                    after
                });
        }
        out.push_str(rest);
        out
    } else {
        text.to_owned()
    }
}

/// A rendering without machine-specific paths, the machine's default memory
/// budget, the current report schema version, an unread `JavaTime`, the
/// accepted replay of a finite counterexample or the TLC profile's current symmetry-liveness default.
#[must_use]
pub fn normalize(rendering: &str) -> String {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .map(|root| root.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut text = if root.len() > 1 {
        rendering.replace(&root, "<root>")
    } else {
        rendering.to_owned()
    };
    let temp = std::env::temp_dir();
    for temp in [
        temp.to_string_lossy().into_owned(),
        temp.canonicalize()
            .map(|t| t.to_string_lossy().into_owned())
            .unwrap_or_default(),
    ] {
        let temp = temp.trim_end_matches('/');
        if temp.len() > 1 {
            text = replace_component(&text, &format!("{temp}/"), "<tmp>");
        }
    }
    remove_replay(
        &restore_tlc_symmetry_default(&remove_unread_java_time(&replace_report_version(
            &replace_default_memory(&text),
        ))),
        None,
    )
}

/// The recorded form of a rendering: itself when short, else its digest.
#[must_use]
pub fn record(rendering: &str) -> String {
    let rendering = normalize(rendering);
    if rendering.len() <= LITERAL_LIMIT {
        return rendering;
    }
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in rendering.bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a64:{hash:016x}:{}", rendering.len())
}

/// Consumes this pass of `site` without checking it: the pass's record
/// holds a result the default profile no longer gives, which the caller
/// asserts directly.
pub fn skip(site: &str) {
    let _ = next_key(site);
}

/// Asserts that `actual` renders as the agreed record for this pass of
/// `site` in `records` (the test file's agreed JSON).
///
/// # Panics
///
/// Panics when the record is missing or differs.
#[allow(
    clippy::panic,
    clippy::expect_used,
    reason = "a test assertion reports a differing record by panicking"
)]
pub fn check<T: Debug + ?Sized>(records: &str, site: &str, actual: &T) {
    let key = next_key(site);
    let records: HashMap<String, HashMap<String, String>> =
        serde_json::from_str(records).expect("agreed records map each test to its records");
    let rendering = format!("{actual:?}");
    let (test, pass) = key.rsplit_once("::").unwrap_or(("main", &key));
    let Some(agreed) = records.get(test).and_then(|test| test.get(pass)) else {
        panic!("no agreed record for {key}: {rendering}");
    };
    let settled = settle_replay(&key, &rendering);
    assert_eq!(&record(&settled), agreed, "{key}: {rendering}");
}

/// Asserts that `actual` equals `other` and renders as the agreed record.
///
/// `other` is the value the test compared with when the Reference engine
/// still ran. It is now computed by Core, or derived from the same run, so
/// the equality keeps any relation within Core while the record keeps the
/// agreed result.
///
/// # Panics
///
/// Panics when the values differ or the record is missing or differs.
pub fn check_eq<A: Debug + PartialEq<B> + ?Sized, B: Debug + ?Sized>(
    records: &str,
    site: &str,
    actual: &A,
    other: &B,
) {
    assert_eq!(actual, other, "{site}");
    check(records, site, actual);
}

/// Asserts that `actual` renders as Core's own record for this pass of
/// `site` in `records` (the test file's `tests/fixtures/core/<test file>.json`).
///
/// These records come from Core alone. They pin cases where Core's result is
/// its own contract rather than the result both engines agreed on, such as a
/// documented compatibility gap. With `DIVE_CORE_RECORD_DIR` set, the record
/// is written to `<dir>/<test file>/<key>` instead of compared.
///
/// # Panics
///
/// Panics when the record is missing or differs, or cannot be written.
#[allow(
    clippy::panic,
    clippy::expect_used,
    reason = "a test assertion reports a differing record by panicking"
)]
pub fn check_core<T: Debug + ?Sized>(records: &str, site: &str, actual: &T) {
    let rendering = format!("{actual:?}");
    if let Some(dir) = std::env::var_os("DIVE_CORE_RECORD_DIR") {
        let key = next_key(site);
        let dir = std::path::Path::new(&dir).join(running_test().0);
        std::fs::create_dir_all(&dir).expect("record directory");
        let settled = settle_replay(&key, &rendering);
        std::fs::write(dir.join(key.replace('/', "%")), record(&settled)).expect("record");
        return;
    }
    check(records, site, actual);
}
