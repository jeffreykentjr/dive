//! dive's limits are never a TLA+ verdict (#1684): wherever a model reaches
//! one (an ASSUME, a quantifier domain, Init or Next), both profiles refuse by
//! name with exit 3.
#![allow(clippy::expect_used, clippy::panic, reason = "test fixtures")]

use std::path::{Path, PathBuf};

use dive_api::{BudgetSetting, CheckRequest, check_file};
use serde_json::Value;

/// A set of 121^5 functions, more than dive enumerates, filtered so that it
/// cannot be sized without enumerating it.
const BREAK: &str = "Break == {B \\in [1..5 -> 1..121] : B[1] = 1}\n";

fn spec(name: &str, body: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dive-enumeration-cap-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join(format!("{name}.tla"));
    std::fs::write(
        &file,
        format!("---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n{BREAK}{body}====\n"),
    )
    .expect("write spec");
    let invariant = if body.contains("Inv ==") {
        "INVARIANT Inv\n"
    } else {
        ""
    };
    std::fs::write(
        file.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{invariant}"),
    )
    .expect("write cfg");
    file
}

fn run(file: &Path, compat_tlc: bool) -> (Value, u8) {
    let report = check_file(&CheckRequest {
        config: Some(file.with_extension("cfg")),
        file: file.to_path_buf(),
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        compat_tlc,
        // The refusal comes after a search for an element that decides.
        search_limit: Some(1 << 12),
        ..CheckRequest::default()
    })
    .expect("check runs");
    (report.to_json(), report.exit_code())
}

/// Checks `body` in both profiles: each must refuse (exit 3) with a message
/// containing the profile's `(default, compat)` words.
fn refuses_by_name(name: &str, body: &str, words: (&str, &str)) {
    let file = spec(name, body);
    for (compat_tlc, words) in [(false, words.0), (true, words.1)] {
        let (json, exit) = run(&file, compat_tlc);
        let message = json["message"].as_str().unwrap_or_default();
        assert_eq!(
            (json["verdict"].as_str(), exit),
            (Some("unsupported"), 3),
            "{name} (compat_tlc {compat_tlc}): {json:#}"
        );
        assert!(
            message.contains(words),
            "{name} (compat_tlc {compat_tlc}) does not name the limit: {message}"
        );
    }
}

/// The default profile's words for dive's enumeration cap.
const CAP: &str = "dive's enumeration limit of 2147483647 elements";
/// The TLC profile's refusal of a set it cannot size without enumerating.
const UNSIZED: &str = "a set too large to size";

#[test]
fn the_cap_in_an_assumption_is_a_refusal() {
    refuses_by_name(
        "CapAssume",
        "ASSUME {B \\in Break : FALSE} = {}\nInit == x = 0\nNext == UNCHANGED x\n",
        (CAP, UNSIZED),
    );
}

#[test]
fn the_cap_in_a_quantifier_domain_is_a_refusal() {
    refuses_by_name(
        "CapQuantifier",
        "ASSUME \\A B \\in {C \\in Break : FALSE} : B[1] = 1\nInit == x = 0\nNext == UNCHANGED x\n",
        (CAP, UNSIZED),
    );
}

/// Init and Next run on Core's own evaluator, whose materialization limits
/// refuse by name too.
#[test]
fn a_limit_in_init_is_a_refusal() {
    let words = "materializing a set of more than 2^24 elements";
    refuses_by_name(
        "CapInit",
        "Init == x = [1..5 -> 1..121]\nNext == UNCHANGED x\n",
        (words, words),
    );
}

#[test]
fn a_limit_in_next_is_a_refusal() {
    let words = "enumerating SUBSET of a set of more than 24 elements";
    refuses_by_name(
        "CapNext",
        "Init == x = 0\nNext == x' = SUBSET (1..40)\n",
        (words, words),
    );
}

/// A constant invariant that reaches the cap at start-up is evaluated again
/// on the checking path, which streams the set as TLC does: the cap is not a
/// verdict there either. (It runs for a long time, so only the start-up
/// outcome is checked: the check is canceled, not refused.)
#[test]
fn the_cap_at_start_up_is_not_final() {
    let file = spec(
        "CapStartUp",
        "Init == x = 0\nNext == UNCHANGED x\nInv == \\A B \\in {C \\in Break : FALSE} : B[1] = 1\n",
    );
    let report = check_file(&CheckRequest {
        config: Some(file.with_extension("cfg")),
        file,
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        time_limit: BudgetSetting::Explicit(std::time::Duration::from_secs(5)),
        ..CheckRequest::default()
    })
    .expect("check runs");
    let json = report.to_json();
    assert_eq!(json["verdict"], "stopped", "{json:#}");
}
