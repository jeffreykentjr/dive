//! `EXCEPT` on an empty function leaves it unchanged at a key of any kind,
//! in every strategy and in the replay of its violations (#2411, #2509).

use dive_api::symbolic::{Json, Status, Strategy};

use crate::symbolic_golden::{self, Checked};

const CORPUS: &str = "except-empty-function";
const NAMES: &[&str] = &["EmptyFunctionKey", "EmptyFunctionKeyHolds"];

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, NAMES)
}

#[test]
fn searches_match_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, NAMES)?;
    for name in NAMES {
        let holds = symbolic_golden::golden(CORPUS, name)?["verdict"] == "success";
        for tlc in [false, true] {
            let (status, row) = symbolic_golden::check(CORPUS, name, Strategy::compiled(1), tlc)?;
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

/// Core grades the model that uses every kind of key: the symbolic search
/// has no typed model value in this position, and refuses it by name.
#[test]
fn a_key_of_every_kind_is_never_success_where_tlc_finds_a_violation() -> Checked {
    let golden = symbolic_golden::golden(CORPUS, "EmptyFunctionKeyKinds")?;
    assert_eq!(golden["verdict"], "safety-violation");
    for strategy in [Strategy::Symbolic, symbolic_golden::paths()] {
        let (status, row) =
            symbolic_golden::check(CORPUS, "EmptyFunctionKeyKinds", strategy, false)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
    }
    Ok(())
}

/// TLC stops on `<<>>` and on an empty interval with exit 75, which the
/// harness does not classify, so they have no golden (D-078). Core leaves
/// both unchanged.
#[test]
fn an_empty_tuple_is_unchanged_where_tlc_stops() -> Checked {
    for (name, empty) in [("tuple", "<<>>"), ("interval", r"[i \in 1..0 |-> 0]")] {
        for (invariant, holds) in [("n # 2", false), ("r = <<>>", true)] {
            let module = format!(
                "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLES r, n\n\
                 TypeOK == n \\in 0..2\nInit == r = {empty} /\\ n = 0\n\
                 Next == n < 2 /\\ n' = n + 1 /\\ r' = [r EXCEPT !.zz = 5]\n\
                 Inv == {invariant}\n====\n"
            );
            let config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n\
                          CHECK_DEADLOCK FALSE\n";
            let label = format!("empty-{name}-{holds}");
            let (core, status, row) = symbolic_golden::inline(&label, &module, config)?;
            let (verdict, decided) = if holds {
                ("success", Status::Success)
            } else {
                ("invariant-violation", Status::Violation)
            };
            assert_eq!(core["verdict"], verdict, "{label}: {core}");
            // The symbolic search reads `<<>>` as a sequence, which has no
            // string index, and refuses by name.
            let expected = if name == "tuple" {
                Status::Unsupported
            } else {
                decided
            };
            assert_eq!(status, expected, "{label}: {row:?}");
        }
    }
    Ok(())
}
