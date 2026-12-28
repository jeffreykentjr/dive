//! `Op!1` and `Op!label` name a part of a definition. The symbolic strategies
//! read it where the definition stands, against the pinned TLC's goldens.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    reason = "test setup and assertions"
)]

use std::path::Path;

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Outcome, PathReceipt, ProofKey, Strategy,
};

#[test]
fn a_selected_part_is_read_as_its_expression() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    for (model, config) in [
        ("SelectedAction", "ByLabel"),
        ("SelectedAction", "ByNumber"),
        ("SelectedAction", "Mutant"),
        ("SelectedGuard", "Implied"),
        ("SelectedGuard", "Either"),
        ("SelectedGuard", "Mutant"),
        ("SelectedInvariant", "Holds"),
        ("SelectedInvariant", "Broken"),
    ] {
        let case = format!("symbolic-selectors/specifications/{model}/{config}.cfg");
        let file = root.join(format!("golden/tlc-2026.10.06.014338/{case}.json"));
        let golden: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
        let golden = &golden["result"];
        let config = root.join("corpus").join(&case);
        let module = config.with_file_name(format!("{model}.tla"));
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![12], None, PathReceipt::default()),
        ] {
            let counted = !matches!(strategy, Strategy::SymbolicPath { .. });
            let at = format!("{case} {}", strategy.name());
            let mut request = CheckRequest::new(module.clone(), config.clone(), strategy);
            request.proof_key = ProofKey::None;
            let mut exit = ExitStatus::default();
            let mut last = None;
            let outcome = symbolic::check(&request, &mut |row| {
                exit.observe(row);
                last = Some(row.clone());
            })
            .unwrap();
            let row: serde_json::Value =
                serde_json::from_str(&last.expect("a row").dumps().unwrap()).unwrap();
            let Outcome::Done(status) = outcome else {
                panic!("{at}: {outcome:?} {row}");
            };
            let code = u64::from(exit.code(status, ExitConvention::Tlc));
            assert_eq!(Some(code), golden["exit_code"].as_u64(), "{at}: {row}");
            if code != 0 {
                assert_eq!(row["trace_validated"], true, "{at}: {row}");
                assert_eq!(row["ending"]["name"], golden["violated_property"], "{at}");
            } else if counted {
                let counts = &golden["counts"];
                assert_eq!(row["distinct"], counts["distinct_states"], "{at}: {row}");
                assert_eq!(row["generated"], counts["states_generated"], "{at}: {row}");
            }
        }
    }
}
