//! Configuration values for definitions TLC implements in Java (#1707):
//! `CONSTANT Nat = {0, 1}` replaces `Nat` wherever it is used, as the
//! definition's tool object does in TLC, in both profiles. The expected
//! results are the pinned TLC's (`conformance/corpus/std-definition-override`).

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};

type TestResult = Result<(), Box<dyn std::error::Error>>;

#[test]
fn configured_values_replace_java_implemented_definitions() -> TestResult {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/std-definition-override/specifications/StdOverride");
    // (model, verdict, generated, distinct)
    let cases = [
        ("StdOverrideNat", "invariant-violation", 3, 3),
        ("StdOverrideInt", "invariant-violation", 3, 3),
        ("StdOverrideInst", "invariant-violation", 3, 3),
        ("StdOverrideNatInit", "invariant-violation", 2, 2),
        // TLC binds BOOLEAN itself, before the configuration's values.
        ("StdOverrideBool", "success", 5, 4),
    ];
    for compat_tlc in [false, true] {
        for (name, verdict, generated, distinct) in cases {
            let file = dir.join(format!("{name}.tla"));
            let json = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(file.with_extension("cfg")),
                compat_tlc,
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                ..CheckRequest::default()
            })?
            .to_json();
            let context = format!("{name} (compat_tlc {compat_tlc}): {json}");
            assert_eq!(json["verdict"], verdict, "{context}");
            assert_eq!(json["statistics"]["generated"], generated, "{context}");
            assert_eq!(json["statistics"]["distinct"], distinct, "{context}");
        }
    }
    Ok(())
}

/// `Nat = n`, a model value: TLC reports `x \in n` as an evaluation error
/// (exit 75) on the initial state, and so does dive.
#[test]
fn a_model_value_for_nat_is_an_evaluation_error() -> TestResult {
    let dir = std::env::temp_dir().join(format!("dive-std-override-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("NatModel.tla");
    std::fs::write(
        &file,
        "---- MODULE NatModel ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % 4\nInv == x \\in Nat\n====\n",
    )?;
    std::fs::write(
        file.with_extension("cfg"),
        "CONSTANT Nat = n\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    )?;
    for compat_tlc in [false, true] {
        let json = check_file(&CheckRequest {
            file: file.clone(),
            config: Some(file.with_extension("cfg")),
            compat_tlc,
            workers: Some(1),
            seed: Some(0),
            fp: Some(0),
            ..CheckRequest::default()
        })?
        .to_json();
        assert_eq!(json["verdict"], "evaluation-error", "{json}");
        assert!(
            json["message"]
                .as_str()
                .is_some_and(|m| m.contains("is an element of the model value n")),
            "{json}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

/// A configured value next to a configured redirect, as pinned TLC treats
/// them: with `Nat = {0, 1}` and `Nat <- MyNat` (in either order) the
/// redirect wins; a value for `Int` leaves a redirect of `Nat` alone; and
/// `Nat <- Nat` is TLC's configuration error (exit 151).
#[test]
fn configured_values_and_redirects_combine_as_in_tlc() -> TestResult {
    let dir = std::env::temp_dir().join(format!("dive-std-redirect-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    // (name, EXTENDS, extra definitions, Inv, cfg, verdict, distinct)
    let cases = [
        (
            "BothNat",
            "Naturals",
            "MyNat == {0, 1, 2}",
            "x \\in Nat",
            "CONSTANT Nat = {0, 1}\nCONSTANT Nat <- MyNat\n",
            "invariant-violation",
            Some(4),
        ),
        (
            "BothNatReversed",
            "Naturals",
            "MyNat == {0, 1, 2}",
            "x \\in Nat",
            "CONSTANT Nat <- MyNat\nCONSTANT Nat = {0, 1}\n",
            "invariant-violation",
            Some(4),
        ),
        (
            "IntValueNatRedirect",
            "Integers",
            "MyNat == {0, 1, 2}",
            "x \\in Nat /\\ x \\in Int",
            "CONSTANT Int = {0, 1}\nCONSTANT Nat <- MyNat\n",
            "invariant-violation",
            Some(3),
        ),
        (
            "ValueAndSelfRedirect",
            "Naturals",
            "",
            "x \\in Nat",
            "CONSTANT Nat = {0, 1}\nCONSTANT Nat <- Nat\n",
            "model-error",
            None,
        ),
    ];
    for (name, extends, extra, inv, cfg, verdict, distinct) in cases {
        let file = dir.join(format!("{name}.tla"));
        std::fs::write(
            &file,
            format!(
                "---- MODULE {name} ----\nEXTENDS {extends}\nVARIABLE x\nInit == x = 0\n\
                 Next == x' = (x + 1) % 4\n{extra}\nInv == {inv}\n====\n"
            ),
        )?;
        std::fs::write(
            file.with_extension("cfg"),
            format!("{cfg}INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        )?;
        for compat_tlc in [false, true] {
            let json = check_file(&CheckRequest {
                file: file.clone(),
                config: Some(file.with_extension("cfg")),
                compat_tlc,
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                ..CheckRequest::default()
            })?
            .to_json();
            let context = format!("{name} (compat_tlc {compat_tlc}): {json}");
            assert_eq!(json["verdict"], verdict, "{context}");
            if let Some(distinct) = distinct {
                assert_eq!(json["statistics"]["distinct"], distinct, "{context}");
            } else {
                assert!(
                    json["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("the identifier Nat appears")),
                    "{context}"
                );
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}
