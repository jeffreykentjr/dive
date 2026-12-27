//! Invariant checks that need no edge comparison (#2073).

use super::symbolic_golden::{Checked, check, evaluation, golden, inline, number, paths};
use dive_api::symbolic::{Json, Status, Strategy};

#[test]
fn empty_graph_and_trivial_paths_match_tlc() -> Checked {
    for (corpus, cases) in [
        (
            "graph-demand",
            &[
                "AbsentDemand",
                "EmptyDemand",
                "EmptyViolation",
                "SelfDemand",
                "SelfViolation",
                "UndirectedSelf",
            ][..],
        ),
        (
            "graph-empty-product",
            &[
                "LazyEmptyProduct",
                "LazyEmptyProductViolation",
                "LazyNestedEmptyProduct",
                "LazyReverseEmptyProduct",
            ],
        ),
    ] {
        for name in cases {
            let expected = golden(corpus, name)?;
            let violation = expected["verdict"] == "safety-violation";
            if !violation {
                assert_eq!(expected["verdict"], "success");
            }
            let searches = [Strategy::Symbolic, Strategy::compiled(1), paths()]
                .into_iter()
                .map(|strategy| (strategy, false))
                .chain((corpus == "graph-empty-product").then_some((Strategy::Symbolic, true)));
            for (strategy, compat) in searches {
                let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
                let (status, row) = check(corpus, name, strategy, compat)?;
                if violation {
                    assert_eq!(status, Status::Violation, "{name}: {row:?}");
                    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                } else {
                    assert_eq!(status, Status::Success, "{name}: {row:?}");
                }
                if bounded {
                    if violation {
                        assert_eq!(number(&row, "path_depth"), Some(2));
                    } else {
                        assert_eq!(
                            row.get("verdict").and_then(Json::as_str),
                            Some("executions-too-short")
                        );
                    }
                } else if violation {
                    // D-030 gives a shortest word without explicit prefix counts.
                    assert_eq!(number(&row, "depth"), expected["counts"]["depth"].as_u64());
                    let Some(Json::Array(word)) =
                        row.get("trace").and_then(|trace| trace.get("states"))
                    else {
                        return Err(format!("missing word for {name}").into());
                    };
                    assert_eq!(word.len(), 3);
                    for (x, state) in word.iter().enumerate() {
                        assert_eq!(
                            state.get("values").and_then(|v| v.get("x")),
                            Some(&Json::Int(x.into()))
                        );
                    }
                } else {
                    for (ours, theirs) in [
                        ("generated", "states_generated"),
                        ("distinct", "distinct_states"),
                        ("depth", "depth"),
                    ] {
                        assert_eq!(
                            number(&row, ours),
                            expected["counts"][theirs].as_u64(),
                            "{name}: {row:?}"
                        );
                    }
                }
            }
            if corpus == "graph-demand" {
                let (status, _) = check(corpus, name, Strategy::Symbolic, true)?;
                assert_eq!(status, Status::Unsupported, "{name}");
            }
        }
    }
    Ok(())
}

#[test]
fn later_edge_error_is_still_reached() -> Checked {
    let (_, status, row) = inline(
        "graph-late-edge",
        r"---- MODULE Model ----
EXTENDS Naturals
G == INSTANCE Graphs
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == G!IsStronglyConnected([node |-> {}, edge |-> {} \X {x, TRUE, 1 \div (1-x)}])
====",
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
    )?;
    evaluation(status, &row, 76, true);
    Ok(())
}
