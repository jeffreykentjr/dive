//! A configured value for `Nat` or `Int` is the set the symbolic
//! strategies read. TLC's counts are pinned in the corpus goldens.

use std::path::PathBuf;

use dive_api::symbolic::Status;

use crate::symbolic_golden::{self, Checked};

#[test]
fn a_configured_standard_set_is_read() -> Checked {
    for name in [
        "ConfiguredNat",
        "ConfiguredNatChoice",
        "ConfiguredInt",
    ] {
        let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/corpus/symbolic-standard-sets/specifications")
            .join(name);
        let module = std::fs::read_to_string(folder.join(format!("{name}.tla")))?;
        let config = std::fs::read_to_string(folder.join(format!("{name}.cfg")))?;
        let module = module.replace(&format!("MODULE {name}"), "MODULE Model");
        let (core, status, row) = symbolic_golden::inline(name, &module, &config)?;
        if name == "ConfiguredNatChoice" {
            assert_eq!(core["verdict"], "invariant-violation", "{name}: {core}");
            assert_eq!(status, Status::Violation, "{name}: {row:?}");
        } else {
            assert_eq!(core["verdict"], "success", "{name}: {core}");
            assert_eq!(status, Status::Success, "{name}: {row:?}");
        }
    }
    Ok(())
}
