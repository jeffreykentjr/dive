//! `\\subseteq` and `\\X` over `Nat` and `Int` in the symbolic strategies. TLC's
//! counts are pinned in the corpus goldens.

use std::path::PathBuf;

use dive_api::symbolic::Status;

use crate::symbolic_golden::{self, Checked};

#[test]
fn inclusion_and_products_over_nat_agree_with_core() -> Checked {
    for (name, holds) in [
        ("SubsetOfNat", true),
        ("SubsetOfNatFails", false),
        ("ProductWithNat", true),
        ("ProductWithNatFails", false),
    ] {
        let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/corpus/symbolic-nat-subsets/specifications")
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
