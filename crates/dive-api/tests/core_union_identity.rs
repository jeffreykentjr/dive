//! The union check keeps a summary of each stored set it has unioned
//! (ADR 0172 rule 8, `compare::union_settled`). A union whose summary does
//! not apply must still check identity in full: a set rebuilt from a stored
//! one, an operand built by `EXCEPT` or a filter, and a stored set read back
//! in a later state each refuse an open pair with `unspecified-value`, and
//! agree with Core's counts where no pair is open.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::{CheckRequest, check_file_core_opts};

/// The verdict class and distinct count of `next` from `v = {[a |-> 1]}`,
/// with a step counter `n` bounded by 3.
fn run(dir: &std::path::Path, i: usize, next: &str) -> (String, u64) {
    let file = dir.join(format!("Union{i}.tla"));
    let module = format!(
        "---- MODULE Union{i} ----\nEXTENDS Integers\nVARIABLES v, n\n\
         Init == v = {{[a |-> 1]}} /\\ n = 0\n\
         Next == n < 3 /\\ n' = n + 1 /\\ ({next})\n====\n"
    );
    std::fs::write(&file, module).expect("spec");
    std::fs::write(
        file.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("config");
    let req = CheckRequest {
        config: Some(file.with_extension("cfg")),
        file,
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    };
    let doc = check_file_core_opts(&req, "")
        .expect("core invocation")
        .to_json();
    let message = doc["message"].as_str().unwrap_or_default();
    let verdict = doc["verdict"].as_str().unwrap_or_default();
    let class = if message.contains("unspecified-value: ") {
        "unspecified-value".to_owned()
    } else {
        verdict.to_owned()
    };
    (
        class,
        doc["statistics"]["distinct"].as_u64().unwrap_or(u64::MAX),
    )
}

#[test]
fn a_union_the_kept_summary_does_not_cover_checks_identity_in_full() {
    let suffix = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("dive-union-{}-{suffix}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary spec directory");
    // `v` is stored with integer fields and unioned at every step, so its
    // summary is kept; the late element `[a |-> "x"]` equals `[a |-> 1]`
    // only if `"x" = 1`, which TLA+ leaves open.
    let late = "IF n = 2 THEN \"x\" ELSE n + 2";
    let cases = [
        // A stored set read back in a later state.
        (
            format!("v' = v \\cup {{[a |-> {late}]}}"),
            "unspecified-value",
            0,
        ),
        // A set rebuilt from the stored one.
        (
            format!("v' = {{r \\in v : TRUE}} \\cup {{[a |-> {late}]}}"),
            "unspecified-value",
            0,
        ),
        // An operand built by EXCEPT.
        (
            format!("v' = v \\cup {{[r EXCEPT !.a = {late}] : r \\in v}}"),
            "unspecified-value",
            0,
        ),
        // An operand built by a filter.
        (
            format!("v' = {{r \\in v : r.a = 1}} \\cup {{[a |-> {late}]}}"),
            "unspecified-value",
            0,
        ),
        // The same unions where every pair is decided.
        ("v' = v \\cup {[a |-> n + 2]}".to_owned(), "success", 4),
        (
            "v' = {r \\in v : TRUE} \\cup {[a |-> n + 2]}".to_owned(),
            "success",
            4,
        ),
        (
            "v' = v \\cup {[r EXCEPT !.a = n + 2] : r \\in v}".to_owned(),
            "success",
            4,
        ),
    ];
    let mut failures = Vec::new();
    for (i, (next, class, distinct)) in cases.iter().enumerate() {
        let (got, states) = run(&dir, i, next);
        if got != *class || (*distinct > 0 && states != *distinct) {
            failures.push(format!(
                "{next}: want {class} ({distinct} states), got {got} ({states} states)"
            ));
        }
    }
    std::fs::remove_dir_all(dir).expect("remove temporary inputs");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
