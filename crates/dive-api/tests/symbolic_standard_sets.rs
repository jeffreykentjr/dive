//! A configured value for `Nat` or `Int` is the set the symbolic
//! strategies read. TLC's counts are pinned in the corpus goldens.

use std::path::PathBuf;

use dive_api::symbolic::Status;

use crate::symbolic_golden::{self, Checked};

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
