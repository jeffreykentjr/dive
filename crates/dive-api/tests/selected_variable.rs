//! D-089: a variable named through a subexpression selector.
//!
//! With `P == <<x, 1>>`, pinned TLC does not assign `x` in `UNCHANGED P!1` or
//! `P!1' = x` and stops with exit 75. Core reads the selector as the
//! expression it names. The symbolic strategies agree with Core or refuse the
//! model by name.

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, Profile, ProofKey, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// A step that names `x` through a selector, and the states it reaches. TLC
/// stops at each step.
const STEPS: [(&str, u64); 7] = [
    ("UNCHANGED P!1", 1),
    ("UNCHANGED <<P!1>>", 1),
    ("UNCHANGED Q", 1),
    ("P!1' = x", 1),
    ("(P!1)' = P!1", 1),
    ("UNCHANGED Pair!it", 1),
    ("x < 2 /\\ P!1' = x + 1", 3),
];

#[test]
fn a_selected_variable_is_assigned_or_refused_by_name() -> Checked {
    let dir = std::env::temp_dir().join(format!("dive-selected-variable-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let (file, config) = (dir.join("Selected.tla"), dir.join("Selected.cfg"));
    std::fs::write(
        &config,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )?;
    let mut wrong = Vec::new();
    for (step, states) in STEPS {
        std::fs::write(
            &file,
            format!(
                "---- MODULE Selected ----\nEXTENDS Naturals\nVARIABLE x\nP == <<x, 1>>\n\
                 Q == P!1\nPair == <<it :: x, 1>>\nTypeOK == x \\in 0..2\nInit == x = 0\n\
                 Next == {step}\n====\n"
            ),
        )?;
        for profile in [Profile::Default, Profile::Tlc] {
            let core = dive_api::check_file(&dive_api::CheckRequest {
                file: file.clone(),
                config: Some(config.clone()),
                compat_tlc: profile == Profile::Tlc,
                workers: Some(1),
                ..dive_api::CheckRequest::default()
            })?
            .to_json();
            if core["verdict"] != "success" || core["statistics"]["distinct"] != states {
                wrong.push(format!("core {profile:?} {step}: {core}"));
            }
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
            ] {
                let named = format!("{strategy:?} {profile:?} {step}");
                let mut request = CheckRequest::new(file.clone(), config.clone(), strategy);
                request.compat_tlc = profile == Profile::Tlc;
                request.proof_key = ProofKey::None;
                request.type_invariant = Some("TypeOK".to_owned());
                let mut rows = Vec::new();
                let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                let row = rows.pop().ok_or("no row")?;
                let agrees = match outcome {
                    Outcome::Done(Status::Success) => row
                        .get("distinct")
                        .is_none_or(|n| *n == dive_symbolic::Json::from(states)),
                    Outcome::Done(Status::Unsupported) => row.get("reason").is_some(),
                    _ => false,
                };
                if !agrees {
                    wrong.push(format!("{named}: {row:?}"));
                }
            }
        }
    }
    std::fs::remove_dir_all(&dir)?;
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}
