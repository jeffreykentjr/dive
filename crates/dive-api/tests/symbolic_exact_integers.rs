//! Exact integers in the symbolic documents and witnesses: a JSON number up
//! to 2^53 in magnitude, `{"int": "<digits>"}` beyond, as
//! `dive_trace::value_json` writes and reads them.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckOptions, CheckRequest, Constant, InputFormat, Json, Outcome, Profile, Row, Status,
    Strategy,
};
use serde_json::{Value, json};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// A directory of its own for one test, removed afterwards.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!("dive-exact-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        Ok(Self(path))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn reason(row: &Row) -> &str {
    row.get("reason").and_then(Json::as_str).unwrap_or_default()
}

/// A configured constant reads from either form, and only an exact integer
/// is one.
#[test]
fn a_tagged_constant_reads_as_its_integer() -> Checked {
    let analysis = dive_api::dive_sema::analyze_source(
        "Wide.tla",
        "---- MODULE Wide ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\n\
         TypeOK == x \\in 0..3\nInit == x = 0\n\
         Next == x' = IF x < N THEN x + 1 ELSE x\n====\n",
        &dive_api::dive_sema::Options::default(),
    );
    let input = symbolic::export(
        &analysis,
        "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        InputFormat::Safety,
        Profile::Default,
    )?;
    assert_eq!(input.constants, [Constant::Value(json!(3))]);
    let mut options = CheckOptions::default();
    options.type_invariant = Some("TypeOK".to_owned());
    let (status, bare) = symbolic::check_input(&input, &options);
    assert_eq!(status, Status::Success, "{bare:?}");
    let with = |constant: Value| {
        let mut input = input.clone();
        input.constants = vec![Constant::Value(constant)];
        symbolic::check_input(&input, &options)
    };
    let (status, tagged) = with(json!({"int": "3"}));
    assert_eq!(status, Status::Success, "{tagged:?}");
    assert_eq!(tagged.get("distinct"), bare.get("distinct"));
    for (constant, refusal) in [
        (
            // 10^1300, past the engine's 2^4096.
            json!({"int": format!("1{}", "0".repeat(1300))}),
            "integer outside the symbolic engine's range",
        ),
        (json!({"int": "3x"}), "malformed exact integer"),
        (json!({"int": 3}), "malformed exact integer"),
        (json!(3.0), "unsupported configuration value"),
    ] {
        let (status, row) = with(constant.clone());
        assert_eq!(status, Status::Unsupported, "{constant}: {row:?}");
        assert_eq!(reason(&row), refusal, "{constant}");
    }
    Ok(())
}

/// A whole-values witness past 2^53 writes the tagged form, and the
/// independent validator reads it back exactly.
#[test]
fn a_witness_beyond_2_53_is_tagged_and_validates() -> Checked {
    let scratch = Scratch::new("witness")?;
    let module = scratch.0.join("Wide.tla");
    let config = scratch.0.join("Wide.cfg");
    std::fs::write(
        &module,
        "---- MODULE Wide ----\nVARIABLES r,x\n\
         TypeInvariant == r \\in [i : {0, 1}] /\\ x \\in {0, 9007199254740992, \
         9007199254740993, 18446744073709551616}\n\
         Init == x = 0 /\\ r = [i |-> 0] /\\ TypeInvariant\n\
         Next == /\\ \\/ x = 0 /\\ x' = 9007199254740993\n\
         \x20          \\/ x = 9007199254740993 /\\ x' = 18446744073709551616\n\
         \x20          \\/ x = 18446744073709551616 /\\ x' = 9007199254740992\n\
         \x20       /\\ UNCHANGED <<r>>\n\
         Bad == x # 18446744073709551616\n====\n",
    )?;
    std::fs::write(
        &config,
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Bad\n",
    )?;
    let trace = scratch.0.join("witness.json");
    let mut request = CheckRequest::new(module, config, Strategy::Symbolic);
    request.trace = Some(trace.clone());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let [row] = rows.as_slice() else {
        return Err(format!("{rows:?}").into());
    };
    assert_eq!(outcome, Outcome::Done(Status::Violation), "{row:?}");
    assert_eq!(
        row.get("trace_validated"),
        Some(&Json::Bool(true)),
        "{row:?}"
    );
    let written: Value = serde_json::from_slice(&std::fs::read(&trace)?)?;
    let values: Vec<&Value> = written["states"]
        .as_array()
        .ok_or("states")?
        .iter()
        .map(|state| &state["values"]["x"])
        .collect();
    assert_eq!(
        values,
        [
            &json!(0),
            &json!({"int": "9007199254740993"}),
            &json!({"int": "18446744073709551616"}),
        ]
    );
    Ok(())
}
