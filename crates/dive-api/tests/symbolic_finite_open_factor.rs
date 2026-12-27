//! `IsFiniteSet` of a set built from a literal whose elements TLA+ does not
//! compare, such as `{0, TRUE}`: every finding replays (#2494).

use dive_api::symbolic::{Json, Status, Strategy};

use crate::symbolic_golden::{self, Checked};

const CORPUS: &str = "finite-open-factor";

#[test]
fn every_strategy_matches_tlc() -> Checked {
    for name in [
        "OpenFactorFinite",
        "OpenFactorFiniteHolds",
        "OpenFactorUnion",
        "OpenFactorUnionHolds",
        "OpenFactorDifference",
        "OpenFactorDifferenceHolds",
    ] {
        let holds = symbolic_golden::golden(CORPUS, name)?["verdict"] == "success";
        for strategy in [
            Strategy::auto(1),
            Strategy::Symbolic,
            Strategy::compiled(1),
            symbolic_golden::paths(),
        ] {
            let (status, row) = symbolic_golden::check(CORPUS, name, strategy, false)?;
            if holds {
                assert_eq!(status, Status::Success, "{name}: {row:?}");
            } else {
                assert_eq!(status, Status::Violation, "{name}: {row:?}");
                assert_eq!(
                    row.get("trace_validated"),
                    Some(&Json::Bool(true)),
                    "{name}: {row:?}"
                );
            }
        }
    }
    Ok(())
}

/// Core decides this one; the symbolic search has no layout for `Nat`.
#[test]
fn an_infinite_factor_keeps_the_product_infinite() -> Checked {
    let golden = symbolic_golden::golden(CORPUS, "OpenFactorInfinite")?;
    assert_eq!(golden["verdict"], "success");
    let module = include_str!(
        "../../../conformance/corpus/finite-open-factor/specifications/OpenFactorInfinite/OpenFactorInfinite.tla"
    )
    .replace("OpenFactorInfinite", "Model");
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    let (core, status, row) = symbolic_golden::inline("open-infinite", &module, config)?;
    assert_eq!(core["verdict"], "success", "{core}");
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}
