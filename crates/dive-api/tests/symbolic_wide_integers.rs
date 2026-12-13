//! Default-profile integers past Core's 61-bit inline range and past 64
//! bits, within the 2^4096 the symbolic engine holds.
//!
//! Core computes such values exactly (its heap keeps them as big integers)
//! and so does the evaluator `dive-trace` replays with, so a symbolic
//! verdict on them is checked twice: Core gives the same verdict and
//! counts, and every counterexample validates independently. Core refuses
//! an interval end outside its inline range, and the symbolic engine
//! refuses it too, by name.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Outcome, Profile, ProofKey, Replay, Revision, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn folder(name: &str) -> std::io::Result<Directory> {
    let path =
        std::env::temp_dir().join(format!("dive-symbolic-wide-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

/// A walk through values between 2^60 and 2^63: a sum past 2^62, the
/// largest and smallest 64-bit integers, a product just below 2^63 and the
/// floor modulo of a wide negative dividend (193).
const WIDE: &str = "---- MODULE Wide ----
EXTENDS Integers
VARIABLE x
A == 4611686018427387904
Big == 9223372036854775807
Low == (0 - Big) - 1
Square == 3037000499 * 3037000499
Rest == (0 - Big) % 1000
TypeOK == x \\in {A, A + 1, Big, Low, Square, Rest}
Init == x = A
Next == \\/ x = A /\\ x' = A + 1
        \\/ x = A + 1 /\\ x' = Big
        \\/ x = Big /\\ x' = Low
        \\/ x = Low /\\ x' = Square
        \\/ x = Square /\\ x' = Rest
        \\/ x = Rest /\\ x' = x
Reached == x # 193
Wrapped == x # 0
====
";

/// An interval with an end past Core's inline range.
const RANGE: &str = "---- MODULE Range ----
EXTENDS Integers
VARIABLE x
TypeOK == x \\in {1152921504606846976, 1152921504606846977}
Init == x \\in 1152921504606846976..1152921504606846977
Next == x' = x
====
";

fn config(invariant: &str) -> String {
    format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT {invariant}\n")
}

/// Core's report at one worker, in the default profile.
fn core(module: &Path, config: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: module.to_path_buf(),
        config: Some(config.to_path_buf()),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

/// The symbolic route's status and row, in the default profile.
fn symbolic(module: &Path, config: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        module.to_path_buf(),
        config.to_path_buf(),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    let row = rows.pop().ok_or("no row")?;
    Ok((status, row))
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

#[test]
fn values_past_core_inline_range_agree_with_core_and_replay() -> Checked {
    let folder = folder("walk")?;
    let module = folder.0.join("Wide.tla");
    std::fs::write(&module, WIDE)?;
    for invariant in ["Reached", "Wrapped"] {
        std::fs::write(folder.0.join(format!("{invariant}.cfg")), config(invariant))?;
    }

    // Every value is reached and none is 0: six distinct states, as in Core.
    let held = folder.0.join("Wrapped.cfg");
    let core_held = core(&module, &held)?;
    assert_eq!(core_held["verdict"], "success", "{core_held}");
    let (status, row) = symbolic(&module, &held)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for count in ["distinct", "generated"] {
        let expected = core_held["statistics"][count].as_u64().ok_or(count)?;
        assert_eq!(
            field(&row, count)?,
            &Json::from(expected),
            "{count}: {core_held}"
        );
    }
    assert_eq!(core_held["statistics"]["distinct"], 6, "{core_held}");

    // (0 - Big) % 1000 is 193 in Core, here and in the replay.
    let violated = folder.0.join("Reached.cfg");
    let core_violated = core(&module, &violated)?;
    assert_eq!(
        core_violated["verdict"], "invariant-violation",
        "{core_violated}"
    );
    let (status, row) = symbolic(&module, &violated)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    let depth = core_violated["statistics"]["depth"]
        .as_u64()
        .ok_or("depth")?;
    assert_eq!(depth, 6, "{core_violated}");
    assert_eq!(field(&row, "depth")?, &Json::from(depth));
    let trace = field(&row, "trace")?.clone();
    let revision = Revision::new(module.clone(), violated.clone());
    assert_eq!(
        symbolic::validate_trace(&revision, &trace, Replay::of(Profile::Default)),
        Ok(())
    );
    // The trace holds the walk's values exactly, tagged past 2^53.
    let Some(Json::Array(walk)) = trace.get("states") else {
        return Err(format!("no states in {trace:?}").into());
    };
    let values: Vec<Option<&Json>> = walk
        .iter()
        .map(|state| state.get("values").and_then(|values| values.get("x")))
        .collect();
    let expected: Vec<Json> = [
        serde_json::json!({"int": "4611686018427387904"}),
        serde_json::json!({"int": "4611686018427387905"}),
        serde_json::json!({"int": "9223372036854775807"}),
        serde_json::json!({"int": "-9223372036854775808"}),
        serde_json::json!({"int": "9223372030926249001"}),
        serde_json::json!(193),
    ]
    .iter()
    .map(Json::from)
    .collect();
    assert_eq!(values, expected.iter().map(Some).collect::<Vec<_>>());
    Ok(())
}

/// Core checks an interval whose ends lie past its inline range (#1761); the
/// symbolic engine still refuses it by name.
#[test]
fn a_big_interval_is_checked_by_core_and_refused_symbolically() -> Checked {
    let folder = folder("range")?;
    let module = folder.0.join("Range.tla");
    let config = folder.0.join("Range.cfg");
    std::fs::write(&module, RANGE)?;
    std::fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?;
    let core = core(&module, &config)?;
    assert_eq!(core["verdict"], "success", "{core}");
    assert_eq!(core["statistics"]["distinct"], 2, "{core}");
    let (status, row) = symbolic(&module, &config)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        field(&row, "reason")?,
        &Json::from("integer interval bound outside the core's 61-bit range")
    );
    Ok(())
}

/// A walk through values past 64 bits: 2^64 + 1, 2^128, 7 - 2^128, the
/// floor modulo of -2^128 by a prime, then 1. Truncated to 64 bits, 2^64 + 1
/// would be 1 and 2^128 would be 0: a wrap anywhere in the encoding would
/// merge states (and change the counts Core gives) or violate `Wrapped`.
const HUGE: &str = "---- MODULE Huge ----
EXTENDS Integers
VARIABLE x
A == 18446744073709551616
B == A * A
C == (0 - B) + 7
D == (0 - B) % 1000003
TypeOK == x \\in {A + 1, B, C, D, 1}
Init == x = A + 1
Next == \\/ x = A + 1 /\\ x' = B
        \\/ x = B /\\ x' = C
        \\/ x = C /\\ x' = D
        \\/ x = D /\\ x' = 1
        \\/ x = 1 /\\ x' = x
Reached == x # 1
Wrapped == x # 0
====
";

#[test]
fn values_past_64_bits_agree_with_core_and_replay() -> Checked {
    let folder = folder("huge")?;
    let module = folder.0.join("Huge.tla");
    std::fs::write(&module, HUGE)?;
    for invariant in ["Reached", "Wrapped"] {
        std::fs::write(folder.0.join(format!("{invariant}.cfg")), config(invariant))?;
    }

    let held = folder.0.join("Wrapped.cfg");
    let core_held = core(&module, &held)?;
    assert_eq!(core_held["verdict"], "success", "{core_held}");
    assert_eq!(core_held["statistics"]["distinct"], 5, "{core_held}");
    let (status, row) = symbolic(&module, &held)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for count in ["distinct", "generated"] {
        let expected = core_held["statistics"][count].as_u64().ok_or(count)?;
        assert_eq!(
            field(&row, count)?,
            &Json::from(expected),
            "{count}: {core_held}"
        );
    }

    let violated = folder.0.join("Reached.cfg");
    let core_violated = core(&module, &violated)?;
    assert_eq!(
        core_violated["verdict"], "invariant-violation",
        "{core_violated}"
    );
    let (status, row) = symbolic(&module, &violated)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(
        field(&row, "depth")?,
        &Json::from(
            core_violated["statistics"]["depth"]
                .as_u64()
                .ok_or("depth")?
        )
    );
    let trace = field(&row, "trace")?.clone();
    let revision = Revision::new(module.clone(), violated.clone());
    assert_eq!(
        symbolic::validate_trace(&revision, &trace, Replay::of(Profile::Default)),
        Ok(())
    );
    // The values are Core's own, in the same exact form.
    let Some(Json::Array(walk)) = trace.get("states") else {
        return Err(format!("no states in {trace:?}").into());
    };
    let values: Vec<Option<&Json>> = walk
        .iter()
        .map(|state| state.get("values").and_then(|values| values.get("x")))
        .collect();
    let expected: Vec<Json> = core_violated["counterexample"]["states"]
        .as_array()
        .ok_or("no Core counterexample")?
        .iter()
        .map(|state| Json::from(&state["values"]["x"]))
        .collect();
    assert_eq!(expected.len(), 5, "{core_violated}");
    assert_eq!(values, expected.iter().map(Some).collect::<Vec<_>>());
    Ok(())
}
