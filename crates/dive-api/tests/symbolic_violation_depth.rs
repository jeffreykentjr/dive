//! The `depth` of a symbolic violation row is the length of its
//! counterexample. TLC and Core count only states inside `CONSTRAINT` in
//! their depth, so when the violating state lies outside it they report one
//! less (D-030, #1617).

use std::path::PathBuf;

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, ProofKey, Status, Strategy};

type Checked = Result<(), Box<dyn std::error::Error>>;

const MODULE: &str = r"---- MODULE Out ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..5
Init == x = 0
Next == x' = (x + 1) % 6
C == x < 3
Inv == x # 3
====
";

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn a_violation_outside_the_constraint_has_the_counterexample_length() -> Checked {
    let folder =
        Folder(std::env::temp_dir().join(format!("dive-violation-depth-{}", std::process::id())));
    std::fs::create_dir_all(&folder.0)?;
    let module = folder.0.join("Out.tla");
    std::fs::write(&module, MODULE)?;
    for (cfg, core_depth) in [("CONSTRAINT C\n", 3), ("", 4)] {
        let config = folder.0.join("Out.cfg");
        std::fs::write(
            &config,
            format!("INIT Init\nNEXT Next\n{cfg}INVARIANT TypeInvariant\nINVARIANT Inv\n"),
        )?;
        for compat_tlc in [false, true] {
            let core = dive_api::check_file(&dive_api::CheckRequest {
                file: module.clone(),
                compat_tlc,
                seed: Some(0),
                fp: Some(0),
                workers: Some(1),
                ..dive_api::CheckRequest::default()
            })?
            .to_json();
            assert_eq!(core["verdict"], "invariant-violation", "{core}");
            assert_eq!(core["statistics"]["depth"], core_depth, "{cfg:?}: {core}");
            assert_eq!(core["counterexample"]["length"], 4, "{core}");
        }
        let mut request = CheckRequest::new(module.clone(), config, Strategy::Symbolic);
        request.proof_key = ProofKey::None;
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        assert_eq!(outcome, Outcome::Done(Status::Violation));
        let row = rows.pop().ok_or("no row")?;
        assert_eq!(row.get("depth"), Some(&Json::from(4_u64)), "{cfg:?}");
        let states = match row.get("trace").and_then(|trace| trace.get("states")) {
            Some(Json::Array(states)) => states.len(),
            _ => 0,
        };
        assert_eq!(states, 4, "{cfg:?}");
    }
    Ok(())
}

/// An empty axis contributes no witness to Init, but SUBSET of its empty
/// product contributes exactly the empty set. In each case the remaining
/// initial state violates its invariant.
#[test]
fn empty_literal_axes_preserve_the_initial_word() -> Checked {
    use crate::symbolic_golden::{check, golden, paths};
    for (corpus, name, invariant) in [
        (
            "compound-domain-emptiness",
            "EmptyProductSkipsMixedInit",
            "Bad",
        ),
        (
            "compound-domain-emptiness",
            "EmptyRecordSkipsMixedInit",
            "Bad",
        ),
        ("empty-subset-base-primary", "EmptyBase", "Inv"),
    ] {
        let expected = golden(corpus, name)?;
        assert_eq!(expected["verdict"], "safety-violation");
        assert_eq!(expected["exit_code"], 12);
        for strategy in [Strategy::Symbolic, Strategy::compiled(1), paths()] {
            // The layout with only the empty set has no state bits.
            let zero_width = name == "EmptyBase" && matches!(strategy, Strategy::Compiled { .. });
            let (status, row) = check(corpus, name, strategy, false)?;
            if zero_width {
                assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
                continue;
            }
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            let trace = row.get("trace").ok_or("missing initial word")?;
            assert_eq!(
                trace
                    .get("ending")
                    .and_then(|e| e.get("name"))
                    .and_then(Json::as_str),
                Some(invariant),
            );
            let Some(Json::Array(word)) = trace.get("states") else {
                return Err("missing initial state".into());
            };
            assert_eq!(word.len(), 1);
        }
        let (status, _) = check(corpus, name, Strategy::Symbolic, true)?;
        assert_eq!(status, Status::Unsupported, "{name}");
    }
    Ok(())
}

#[test]
fn an_empty_axis_does_not_hide_a_failing_member() -> Checked {
    let (_, status, row) = crate::symbolic_golden::inline(
        "bad-empty-axis",
        r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == (x \in ({} \X {1, TRUE, 1 \div 0})) \/ x = 0
Next == UNCHANGED x
Inv == x = 0
====",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}
