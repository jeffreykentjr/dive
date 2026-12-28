//! `IsFiniteSet` and `Cardinality` of a set built from other sets, decided
//! from its operands, and a product with an empty factor before one that is
//! not a set.

use dive_api::symbolic::{Json, Status};

use crate::symbolic_golden::{self, Checked};

const EMPTY_FIRST: [&str; 3] = [
    "EmptyBeforeScalar",
    "EmptyFunctionAndSequence",
    "NestedProductEmpty",
];

#[test]
fn an_empty_factor_decides_a_product_as_in_tlc() -> Checked {
    symbolic_golden::paths_match_tlc("reference-finiteness-demand", &EMPTY_FIRST)?;
    symbolic_golden::paths_match_tlc("compound-domain-emptiness", &["EmptyProductBeforeNonSet"])?;
    symbolic_golden::paths_match_tlc("product-operations", &["ConcreteFactorTree"])
}

/// TLC stops because `x` is not a tuple. No value is in an empty product, so
/// the default profile answers (D-062).
#[test]
fn no_value_is_in_a_product_with_an_empty_factor() -> Checked {
    for (corpus, name) in [
        ("product-receivers", "RecordMemberAfter"),
        ("product-receivers", "RecordMemberBefore"),
        ("product-receivers", "TupleMemberAfter"),
        ("product-receivers", "TupleMemberBefore"),
        ("reference-finiteness-demand", "ReceiverAfterFiniteness"),
    ] {
        assert_eq!(
            symbolic_golden::golden(corpus, name)?["verdict"],
            "evaluation-error"
        );
        let (status, row) = symbolic_golden::check(corpus, name, symbolic_golden::paths(), false)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        let (status, row) = symbolic_golden::check(corpus, name, symbolic_golden::paths(), true)?;
        assert_ne!(status, Status::Success, "{name}: {row:?}");
    }
    Ok(())
}

fn model(invariant: &str) -> String {
    format!(
        "---- MODULE Model ----\nEXTENDS Integers, FiniteSets, Sequences\nVARIABLE x\n\
         TypeInvariant == x \\in 0..2\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n\
         Inv == {invariant}\n====\n"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\nCHECK_DEADLOCK FALSE\n";

/// Each holds in all three states, and TLC says so too.
const HOLDS: [&str; 17] = [
    r"~IsFiniteSet(Nat \X {1})",
    r"IsFiniteSet(Nat \X {})",
    r"IsFiniteSet(Nat \X (1..x)) <=> x = 0",
    r"IsFiniteSet([Nat -> {x}])",
    r"IsFiniteSet([Nat -> 0..x]) <=> x = 0",
    r"IsFiniteSet([Nat -> 1..x]) <=> x < 2",
    r"IsFiniteSet([1..x -> Nat]) <=> x = 0",
    r"~IsFiniteSet(SUBSET Nat) /\ IsFiniteSet(SUBSET (0..x))",
    r"IsFiniteSet(Seq(1..x)) <=> x = 0",
    r"~IsFiniteSet([a : Nat, b : {x}]) /\ IsFiniteSet([a : Nat, b : {}])",
    r"LET p == Nat \X {} q == p IN IsFiniteSet(q)",
    r"Cardinality(SUBSET (1..x)) = 2^x",
    r"Cardinality([1..x -> 0..x]) = (x + 1)^x",
    r"Cardinality([1..2 -> 1..x]) = x * x",
    r"Cardinality([1..x -> 1..x]) = IF x = 0 THEN 1 ELSE x^x",
    r"Cardinality((SUBSET (1..x)) \X (0..x)) = 2^x * (x + 1)",
    r"Cardinality([a : SUBSET (1..x), b : 0..x]) <= 12",
];

#[test]
fn a_built_set_is_judged_by_its_operands() -> Checked {
    for invariant in HOLDS {
        let (core, status, row) =
            symbolic_golden::inline("set-shape-holds", &model(invariant), CONFIG)?;
        assert_eq!(core["verdict"], "success", "{invariant}: {core}");
        assert_eq!(status, Status::Success, "{invariant}: {row:?}");
        assert_eq!(row.get("distinct"), Some(&Json::from(3_u64)), "{row:?}");
        let negated = format!("x < 2 \\/ ~({invariant})");
        let (core, status, row) =
            symbolic_golden::inline("set-shape-fails", &model(&negated), CONFIG)?;
        assert_eq!(core["verdict"], "invariant-violation", "{negated}: {core}");
        assert_eq!(status, Status::Violation, "{negated}: {row:?}");
        assert_eq!(row.get("trace_validated"), Some(&Json::from(true)));
    }
    Ok(())
}

/// A factor that is not a set is refused where no earlier factor is empty.
#[test]
fn a_reached_factor_that_is_not_a_set_is_refused() -> Checked {
    for invariant in [
        r"IsFiniteSet(x \X {})",
        r"IsFiniteSet((1..x) \X x)",
        r"IsFiniteSet(Nat \X x)",
        r"IsFiniteSet([(1..x) -> x])",
        r"IsFiniteSet([a : {}, b : x])",
        r"IsFiniteSet({} \X {1 \div x})",
        r"{} = (1..x) \X x",
        r"x \notin (x \X {})",
        r"Cardinality(SUBSET x) = 1",
        r"Cardinality([Nat -> {x}]) = 1",
        r"Cardinality(SUBSET Nat) > 0",
    ] {
        let (_, status, row) = symbolic_golden::inline("set-shape-bad", &model(invariant), CONFIG)?;
        assert_ne!(status, Status::Success, "{invariant}: {row:?}");
    }
    let guarded = r"x > 0 \/ (IsFiniteSet((1..x) \X x) /\ {} = (1..x) \X x)";
    let (_, status, row) = symbolic_golden::inline("set-shape-open", &model(guarded), CONFIG)?;
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}

/// A set held in a set is tested against a powerset by its members, whatever
/// the size of the powerset.
#[test]
fn a_set_of_sets_is_tested_against_a_nested_powerset() -> Checked {
    const SETS: &str = r"{s \in SUBSET (0..2) : Cardinality(s) = x}";
    // Core refuses the last one, where TLC reports the same violation.
    for (space, expected, by_core) in [
        (r"\in SUBSET SUBSET (0..2)", Status::Success, "success"),
        (r"\subseteq SUBSET (0..19)", Status::Success, "success"),
        (r"\in SUBSET SUBSET (0..19)", Status::Success, "success"),
        (r"\in SUBSET SUBSET Nat", Status::Success, "success"),
        (
            r"\in SUBSET SUBSET (0..1)",
            Status::Violation,
            "invariant-violation",
        ),
        (
            r"\subseteq SUBSET (0..1)",
            Status::Violation,
            "invariant-violation",
        ),
        (
            r"\in SUBSET SUBSET (Nat \ {2})",
            Status::Violation,
            "unsupported",
        ),
    ] {
        let invariant = format!("{SETS} {space}");
        let (core, status, row) =
            symbolic_golden::inline("nested-powerset", &model(&invariant), CONFIG)?;
        assert_eq!(status, expected, "{invariant}: {row:?}");
        assert_eq!(core["verdict"], by_core, "{invariant}: {core}");
        if status == Status::Violation {
            assert_eq!(row.get("depth"), Some(&Json::from(2_u64)), "{row:?}");
        }
    }
    for (space, expected) in [
        ("Nat", Status::Success),
        (r"(Nat \ {2})", Status::Violation),
    ] {
        for chosen in [
            r"[i \in 0..2 |-> 0..i][x]",
            r"(CHOOSE s \in {{0}, {1}, {0, 1, 2}} : IF x = 2 THEN 2 \in s ELSE 2 \notin s)",
        ] {
            let invariant = format!(r"{chosen} \in SUBSET {space}");
            let (_, status, row) =
                symbolic_golden::inline("chosen-set", &model(&invariant), CONFIG)?;
            assert_eq!(status, expected, "{invariant}: {row:?}");
        }
    }
    let number = r"{x} \in SUBSET SUBSET (0..2)";
    let (_, status, row) = symbolic_golden::inline("nested-number", &model(number), CONFIG)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    Ok(())
}
