//! Tuple comparisons by length and by unequal first components.

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-tuple-equality";
const BOUNDED: &[&str] = &["UnequalTuples"];

#[test]
fn exhaustive_search_matches_tlc() -> Checked {
    symbolic_golden::search_matches_tlc(CORPUS, BOUNDED)
}

#[test]
fn bounded_paths_match_tlc() -> Checked {
    symbolic_golden::paths_match_tlc(CORPUS, BOUNDED)
}

/// `"" = <<>>` (ADR 0172). TLC stops with an error on this comparison, so
/// there is no golden: Core, which answers it by the same ruling, is the
/// comparison.
#[test]
fn a_string_equals_the_tuple_of_its_characters() -> Checked {
    let (core, status, row) = symbolic_golden::inline(
        "empty-string",
        r#"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, s
TypeOK == x \in 0..1 /\ s \in {"", "a"}
Init == x = 0 /\ s = ""
Next == x' = 1 - x /\ UNCHANGED s
Inv == /\ x \in 0..1
       /\ s = <<>>
       /\ <<>> = s
       /\ s # <<x, x>>
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
    )?;
    assert_eq!(core["verdict"], "success", "{core}");
    assert_eq!(status, dive_api::symbolic::Status::Success, "{row:?}");
    Ok(())
}

/// An unequal integer prefix decides the comparison in either order.
/// A shared prefix still requires comparable second fields.
#[test]
fn pair_comparisons_use_the_first_field_when_it_decides_inequality() -> Checked {
    const SETS: &str = "literal-set-history-primary";
    const PAIRS: &[&str] = &[
        "AliasDemand",
        "IndependentDemand",
        "SharedAliasDemand",
        "TupleFirstFieldDemand",
        "TuplePermutationForward",
        "TuplePermutationReverse",
        "UncoveredUnionProducer",
    ];
    symbolic_golden::search_matches_tlc(SETS, PAIRS)?;
    symbolic_golden::paths_match_tlc(SETS, PAIRS)?;
    symbolic_golden::default_error_matches_tlc(SETS, "TupleLaterFieldError")?;
    symbolic_golden::default_error_matches_tlc(SETS, "LiteralNormalizationError")
}

#[test]
fn the_candidate_and_all_its_alternatives_must_be_comparable() -> Checked {
    use dive_api::symbolic::Status;
    for (name, first, expected) in [
        ("different", "x+3", Status::Success),
        ("overlap", "x", Status::Unsupported),
    ] {
        let (_, status, row) = symbolic_golden::inline(
            &format!("pair-{name}"),
            &format!(
                r#"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == <<{first}, TRUE>> \notin {{<<1, 7>>, <<2, "s">>}}
====
"#
            ),
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
        )?;
        assert_eq!(status, expected, "{name}: {row:?}");
    }
    Ok(())
}

#[test]
fn only_counting_an_overlapping_prefix_reaches_the_error() -> Checked {
    for (name, guard, fails) in [
        ("cardinality-overlap", "FALSE", true),
        ("cardinality-skipped", "x=1", false),
    ] {
        let (core, status, row) = symbolic_golden::inline(
            name,
            &format!(
                r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == {guard} \/ Cardinality({{<<x, TRUE>>, <<1, 3>>}}) = 2
===="
            ),
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
        )?;
        if fails {
            assert_eq!(core["verdict"], "evaluation-error", "{core}");
            symbolic_golden::evaluation(status, &row, 76, true);
        } else {
            assert_eq!(core["verdict"], "success", "{core}");
            assert_eq!(status, dive_api::symbolic::Status::Success, "{row:?}");
        }
    }
    Ok(())
}
