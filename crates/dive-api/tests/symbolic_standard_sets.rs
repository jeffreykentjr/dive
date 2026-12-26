//! A configured value for `Nat` or `Int` is the set the symbolic
//! strategies read. TLC's counts are pinned in the corpus goldens.

use std::path::PathBuf;

use dive_api::symbolic::{self, InputFormat, Profile, Status};
use dive_smt::Question;

use crate::symbolic_golden::{self, Checked};

#[test]
fn the_empty_set_has_one_ordering_and_gives_the_empty_bag() -> Checked {
    use dive_api::symbolic::{PathReceipt, Strategy};
    for name in ["EmptyProjectionOrderings", "OtherConvertedConsumers"] {
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
            Strategy::compiled(1),
        ] {
            for compat in [false, true] {
                let (status, row) = symbolic_golden::check(
                    "set-conversion-demand",
                    name,
                    strategy.clone(),
                    compat,
                )?;
                let expected = if compat {
                    Status::Unsupported
                } else {
                    Status::Success
                };
                assert_eq!(status, expected, "{name}: {row:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn empty_conversions_require_defined_operands_and_proved_emptiness() -> Checked {
    use dive_api::symbolic::Json;
    for (name, predicate, expected) in [
        ("dynamic", "SetToSeqs(1..x) = {<<>>}", Status::Unsupported),
        ("nonempty", "SetToBag({x}) = <<>>", Status::Unsupported),
        (
            "union",
            r"x=0 \/ BagUnion({} \X {x}) # <<>>",
            Status::Violation,
        ),
        (
            "strict",
            r"SetToSeqs({} \X {1 \div (1-x)}) = {<<>>}",
            Status::Violation,
        ),
        (
            "skipped",
            r"x=1 \/ SetToBag({} \X {1 \div (1-x)}) = <<>>",
            Status::Success,
        ),
    ] {
        let (_, status, row) = symbolic_golden::inline(
            &format!("empty-conversion-{name}"),
            &format!(
                r"---- MODULE Model ----
EXTENDS Integers, FiniteSets, Sequences, SequencesExt, TLC, Bags
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == {predicate}
====
"
            ),
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
        )?;
        assert_eq!(status, expected, "{name}: {row:?}");
        if name == "strict" {
            symbolic_golden::evaluation(status, &row, 76, true);
        } else if name == "union" {
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        }
    }
    Ok(())
}

#[test]
fn a_configured_standard_set_is_read() -> Checked {
    for (name, holds) in [
        ("ConfiguredNat", true),
        ("ConfiguredNatChoice", false),
        ("ConfiguredInt", true),
        ("CopyKeepsNat", false),
        ("CopyKeepsInt", false),
        ("CopyBesideRoot", true),
        ("CopyBesideSubstitution", false),
    ] {
        let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/corpus/symbolic-standard-sets/specifications")
            .join(name);
        let module = std::fs::read_to_string(folder.join(format!("{name}.tla")))?;
        let config = std::fs::read_to_string(folder.join(format!("{name}.cfg")))?;
        let module = module.replace(&format!("MODULE {name}"), "MODULE Model");
        let (core, status, row) = symbolic_golden::inline(name, &module, &config)?;
        let (verdict, expected) = if holds {
            ("success", Status::Success)
        } else {
            ("invariant-violation", Status::Violation)
        };
        assert_eq!(core["verdict"], verdict, "{name}: {core}");
        assert_eq!(status, expected, "{name}: {row:?}");
    }
    Ok(())
}

/// `K <- Nat` names the set of naturals even where the configuration values
/// `Nat`, as in TLC. The configured value must not be read for it.
#[test]
fn a_substitution_of_nat_is_not_the_configured_value() -> Checked {
    let module = "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLE x\nK == {7}\n\
                  TypeOK == x \\in 0..5\nInit == x = 0\n\
                  Next == x' = IF x \\in K /\\ x < 4 THEN x + 1 ELSE 0\nInv == x < 4\n====\n";
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n\
                  CONSTANT Nat = {0, 1}\nCONSTANT K <- Nat\n";
    let (core, status, row) = symbolic_golden::inline("nat-substitution", module, config)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}

/// The lowering behind `--strategy smt` keeps the copy apart too: `3 \in
/// I!Nat` holds, so whether `Inv` is violated is asked of the solver rather
/// than settled by the configured value.
#[test]
fn lowering_keeps_a_copy_of_nat_apart_from_the_configured_value() -> Checked {
    let module = "---- MODULE Model ----\nEXTENDS Naturals\nI == INSTANCE Naturals\n\
                  VARIABLE x\nInit == x = 3\nNext == x' = x\nInv == x \\notin I!Nat\n====\n";
    let analysis = dive_api::dive_sema::analyze_source(
        "Model.tla",
        module,
        &dive_api::dive_sema::Options::default(),
    );
    let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nat = {0, 1}\n";
    let input = symbolic::export(&analysis, config, InputFormat::Safety, Profile::Default)
        .map_err(|error| error.message().to_owned())?;
    let system = dive_symbolic::lower::lower(&input).map_err(|refused| refused.detail)?;
    let checks = dive_smt::bounded(&system, 0)?.checks;
    assert!(
        checks
            .iter()
            .any(|check| check.question == Question::Violation("Inv".to_owned()))
    );
    Ok(())
}
