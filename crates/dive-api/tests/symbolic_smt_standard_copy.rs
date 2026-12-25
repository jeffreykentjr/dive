//! The lowering behind `--strategy smt` keeps an `INSTANCE` copy of `Nat` or
//! `Int` apart from the configured value. TLC's verdicts are pinned in the
//! corpus goldens.

use std::path::PathBuf;

use dive_api::symbolic::{self, InputFormat, Profile};
use dive_smt::Question;

#[test]
fn a_copy_keeps_the_standard_set() -> Result<(), Box<dyn std::error::Error>> {
    for name in ["SmtCopyOfNat", "SmtCopyOfInt"] {
        let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/corpus/smt-standard-copy/specifications")
            .join(name);
        let analysis = dive_api::dive_sema::analyze_source(
            &format!("{name}.tla"),
            &std::fs::read_to_string(folder.join(format!("{name}.tla")))?,
            &dive_api::dive_sema::Options::default(),
        );
        let config = std::fs::read_to_string(folder.join(format!("{name}.cfg")))?;
        let input = symbolic::export(&analysis, &config, InputFormat::Safety, Profile::Default)
            .map_err(|error| error.message().to_owned())?;
        let system = dive_symbolic::lower::lower(&input).map_err(|refused| refused.detail)?;
        // `3` is in the copy, so whether `Inv` is violated goes to the solver.
        // Read through the configured value it would be settled, as holding.
        let checks = dive_smt::bounded(&system, 0)?.checks;
        assert!(
            checks
                .iter()
                .any(|check| check.question == Question::Violation("Inv".to_owned())),
            "{name}"
        );
    }
    Ok(())
}
