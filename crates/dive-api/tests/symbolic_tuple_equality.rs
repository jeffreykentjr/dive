//! Tuple comparisons by length and by unequal first components.

use crate::symbolic_golden;

use symbolic_golden::Checked;

const CORPUS: &str = "symbolic-tuple-equality";
const BOUNDED: &[&str] = &[
    "UnequalTuples",
    "FunctionTupleLiteral",
    "FunctionTupleLiteralBroken",
    "FunctionTupleElementBroken",
    "FunctionTupleNestedBroken",
    "FunctionTupleEmpty",
];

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

/// D-009. Comparing the field names with the tuple indices is unnecessary
/// when the number of arguments already distinguishes the functions.
#[test]
fn the_count_distinguishes_functions_by_domain_size() -> Checked {
    use dive_api::symbolic::{PathReceipt, Status, Strategy};
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
    ] {
        for compat in [false, true] {
            let (status, row) = symbolic_golden::check(
                "literal-set-history-primary",
                "UncoveredRecordProducer",
                strategy.clone(),
                compat,
            )?;
            if compat {
                assert_eq!(status, Status::Unsupported, "{row:?}");
            } else {
                assert_eq!(status, Status::Success, "{row:?}");
                if !matches!(strategy, Strategy::SymbolicPath { .. }) {
                    for key in ["generated", "distinct", "depth"] {
                        assert_eq!(
                            row.get(key),
                            Some(&dive_api::symbolic::Json::from(3_u64)),
                            "{row:?}"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_size_difference_does_not_skip_a_record_field() -> Checked {
    use dive_api::symbolic::Status;
    for (name, terms, expected) in [
        ("reverse", "<<1,x>>, [a |-> x]", Status::Success),
        ("empty", "[a |-> x], <<>>", Status::Success),
        ("equal", "[a |-> 0], <<x>>", Status::Unsupported),
        ("partial", r"[a |-> 1 \div (1-x)], <<>>", Status::Violation),
    ] {
        let (_, status, row) = symbolic_golden::inline(
            &format!("domain-size-{name}"),
            &format!(
                r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == Cardinality({{{terms}}})=2
====
"
            ),
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
        )?;
        assert_eq!(status, expected, "{name}: {row:?}");
        if name == "partial" {
            symbolic_golden::evaluation(status, &row, 76, true);
        }
    }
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

/// D-062. In either order, the element itself belongs to the literal.
/// A TLC run can fail on the comparison preceding the matching element.
#[test]
fn literal_membership_by_reflexivity_in_the_default_profile() -> Checked {
    use dive_api::symbolic::{PathReceipt, Status, Strategy};
    for name in [
        "RawScalarEarlyHit",
        "RawScalarPrefixError",
        "RawTupleEarlyHit",
        "RawTuplePrefixError",
    ] {
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
            Strategy::compiled(1),
        ] {
            for compat_tlc in [false, true] {
                let (status, row) = symbolic_golden::check(
                    "literal-set-history-primary",
                    name,
                    strategy.clone(),
                    compat_tlc,
                )?;
                let expected = if compat_tlc {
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
fn literal_membership_needs_a_witness_and_defined_elements() -> Checked {
    use dive_api::symbolic::Status;
    for (name, predicate, expected) in [
        ("covered", r"x \in {1, TRUE, 0}", Status::Success),
        ("missing", r"x \in {1, TRUE}", Status::Unsupported),
        ("negation", r"x \notin {0, FALSE, 1}", Status::Violation),
        (
            "partial",
            r"TRUE \in {TRUE, 1, 1 \div (1-x)}",
            Status::Violation,
        ),
    ] {
        let (_, status, row) = symbolic_golden::inline(
            &format!("literal-{name}"),
            &format!(
                r"---- MODULE Model ----
EXTENDS Naturals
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
        if name == "partial" {
            symbolic_golden::evaluation(status, &row, 76, true);
        }
    }
    Ok(())
}

#[test]
fn empty_products_do_not_force_comparison_in_a_local_literal() -> Checked {
    use dive_api::symbolic::{PathReceipt, Status, Strategy};
    const PROJECTIONS: &str = "set-conversion-demand";
    for (corpus, name) in [
        (PROJECTIONS, "NestedIntervalProjection"),
        (PROJECTIONS, "NormalizedProjectionSkipRaw"),
        (PROJECTIONS, "ReversedRawProjection"),
        // D-062. TLC tries to compare an integer with a tuple even
        // though the product has no members.
        (PROJECTIONS, "ReceiverAfterProjection"),
        ("reference-finiteness-demand", "RawAxesStayRaw"),
    ] {
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
            Strategy::compiled(1),
        ] {
            let (status, row) = symbolic_golden::check(corpus, name, strategy.clone(), false)?;
            assert_eq!(status, Status::Success, "{name}: {row:?}");
            let (status, row) = symbolic_golden::check(corpus, name, strategy, true)?;
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        }
    }
    Ok(())
}

#[test]
fn a_local_literal_still_needs_a_witness_and_defined_factors() -> Checked {
    use dive_api::symbolic::Status;
    for (name, predicate, expected) in [
        ("nonempty", r"Cardinality(s \X {0})=2", Status::Unsupported),
        ("uncovered", r"2 \in s", Status::Unsupported),
        ("mutant", r"x=0 \/ x \notin s", Status::Violation),
        (
            "strict",
            r"Cardinality(s \X {1 \div (1-x)} \X {})=0",
            Status::Violation,
        ),
        (
            "skipped",
            r"x=1 \/ Cardinality(s \X {1 \div (1-x)} \X {})=0",
            Status::Success,
        ),
    ] {
        let (_, status, row) = symbolic_golden::inline(
            &format!("local-{name}"),
            &format!(
                r"---- MODULE Model ----
EXTENDS Integers, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == LET s == {{x,TRUE}} IN {predicate}
====
"
            ),
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
        )?;
        assert_eq!(status, expected, "{name}: {row:?}");
        if name == "strict" {
            symbolic_golden::evaluation(status, &row, 76, true);
        }
    }
    Ok(())
}

#[test]
fn product_finiteness_can_be_known_without_a_literal_size() -> Checked {
    use dive_api::symbolic::{Json, PathReceipt, Status, Strategy};
    for name in [
        "FiniteRawAxisHistory",
        "FiniteFunctionDomainHistory",
        "EmptyFunctionRangeHistory",
        "SingletonFunctionDomainHistory",
    ] {
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
            Strategy::compiled(1),
        ] {
            let (status, row) =
                symbolic_golden::check("product-operations", name, strategy.clone(), false)?;
            assert_eq!(status, Status::Success, "{name}: {row:?}");
            if matches!(strategy, Strategy::Symbolic) {
                for field in ["generated", "distinct", "depth"] {
                    assert_eq!(
                        row.get(field),
                        Some(&Json::Int(3.into())),
                        "{name} {field}: {row:?}"
                    );
                }
            }
            let (status, row) = symbolic_golden::check("product-operations", name, strategy, true)?;
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        }
    }
    Ok(())
}

#[test]
fn only_a_proved_product_size_can_decide_a_count() -> Checked {
    use dive_api::symbolic::{Json, Status};
    for (name, factor, test, expected) in [
        ("empty", "[s -> {}]", "Cardinality(p)=0", Status::Success),
        (
            "one",
            "[s -> {x}]",
            "x=0 \\/ Cardinality(p)<=0",
            Status::Violation,
        ),
        ("both", "[s -> s]", "IsFiniteSet(p)", Status::Success),
        ("raw", "s", "Cardinality(p)=2", Status::Unsupported),
        (
            "mixed",
            "[{x} -> s]",
            "Cardinality(p)=2",
            Status::Unsupported,
        ),
        ("invalid", "[s -> x]", "IsFiniteSet(p)", Status::Unsupported),
        (
            "partial",
            r"[s -> {1 \div (1-x)}]",
            "IsFiniteSet(p)",
            Status::Unsupported,
        ),
    ] {
        let (_, status, row) = symbolic_golden::inline(
            &format!("product-literal-{name}"),
            &format!(
                r"---- MODULE Model ----
EXTENDS Integers, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == LET s == {{x,TRUE}} p == {factor} \X {{x}} IN {test}
====
"
            ),
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
        )?;
        assert_eq!(status, expected, "{name}: {row:?}");
        if expected == Status::Violation {
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        }
    }
    Ok(())
}
