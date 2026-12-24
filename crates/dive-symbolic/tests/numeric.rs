//! Arithmetic, comparison, intervals and `Cardinality`.
//!
//! The differential ladder compares the constant cases with the Python
//! engine through `assume[i]` and `spec`
//! (`fixtures/probe-corpus/E1.toml`). These tests pin every
//! refusal of the ported range, the evaluation order, and what an ASSUME
//! cannot reach: alternatives under state-dependent guards, spare bit
//! patterns, the empty scalar an interval returns when no operand pair is
//! live, and shapes no exporter writes.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_ir::{Arg, ExprId, Ir, Level, OpRef, Pass, StdOp};
use dive_symbolic::bdd::{Bdd, Bit, Manager};
use dive_symbolic::dialect::Base;
use dive_symbolic::eval::{self, numeric};
use dive_symbolic::input::{InputFormat, Profile, SymbolicInput};
use dive_symbolic::model::{Assigned, Cx, Env, Model};
use dive_symbolic::ops;
use dive_symbolic::probe::Silent;
use dive_symbolic::pyrepr::Key;
use dive_symbolic::value::{Atom, Enumeration, Members, Value};
use dive_symbolic::{Error, Limits};
use num_bigint::BigInt;

type Outcome<T> = Result<T, String>;

#[allow(clippy::needless_pass_by_value, reason = "the argument of map_err")]
fn text(error: Error) -> String {
    format!("{error:?}")
}

fn module(extends: &str, defs: &str) -> String {
    format!(
        "---- MODULE Numeric ----\n\
         EXTENDS {extends}\n\
         VARIABLE x\n\
         {defs}\n\
         Init == x = 0\n\
         Next == x' = x\n\
         ====\n"
    )
}

fn lower(source: &str) -> Outcome<Arc<Ir>> {
    let analysis = dive_sema::analyze_source("Numeric.tla", source, &dive_sema::Options::default());
    Ok(Arc::new(
        dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?,
    ))
}

fn body(ir: &Ir, name: &str) -> Outcome<ExprId> {
    ir.root_def(name)
        .map(|def| ir.def(def).body)
        .ok_or_else(|| format!("no {name}"))
}

/// Runs `test` over a module extending `extends` with `defs`, with a
/// manager of two state bits, in the TLC profile.
fn with_defs<T>(
    extends: &str,
    defs: &str,
    test: impl FnOnce(&mut Cx<'_>) -> Outcome<T>,
) -> Outcome<T> {
    with_defs_in(Profile::Tlc, extends, defs, test)
}

/// [`with_defs`] in `profile`.
fn with_defs_in<T>(
    profile: Profile,
    extends: &str,
    defs: &str,
    test: impl FnOnce(&mut Cx<'_>) -> Outcome<T>,
) -> Outcome<T> {
    let ir = lower(&module(extends, defs))?;
    let doc = SymbolicInput {
        assumptions: Vec::new(),
        check_deadlock: true,
        constants: Vec::new(),
        action_constraints: Vec::new(),
        constraints: Vec::new(),
        explicit_deadlock: false,
        format: InputFormat::Safety,
        init: body(&ir, "Init")?,
        invariants: Vec::new(),
        next: body(&ir, "Next")?,
        overrides: BTreeMap::new(),
        profile,
        specification: None,
        step_properties: None,
        symmetry: None,
        ir,
    };
    let limits = Limits::default();
    let mut manager = Manager::with_bits(["b0", "b1"], &limits).map_err(text)?;
    let mut model = Model::new(doc.clone(), &manager);
    let mut probe = Silent;
    let mut cx = Cx::new(
        &doc.ir,
        &mut manager,
        &mut model,
        &Base,
        &limits,
        &mut probe,
    );
    test(&mut cx)
}

fn value(cx: &mut Cx<'_>, name: &str) -> Result<Value, Error> {
    let expr = cx
        .ir
        .root_def(name)
        .map(|def| cx.ir.def(def).body)
        .ok_or_else(|| Error::Bug(format!("no {name}")))?;
    eval::eval(cx, expr, &Env::default(), &Assigned::new())
}

fn refusal<T: std::fmt::Debug>(result: Result<T, Error>) -> Outcome<String> {
    match result {
        Err(Error::Refusal(reason)) => Ok(reason),
        other => Err(format!("expected a refusal: {other:?}")),
    }
}

fn refusals(extends: &str, cases: &[(&str, &str)]) -> Outcome<()> {
    let defs: Vec<String> = cases
        .iter()
        .enumerate()
        .map(|(index, (expr, _))| format!("D{index} == {expr}"))
        .collect();
    with_defs(extends, &defs.join("\n"), |cx| {
        for (index, (expr, reason)) in cases.iter().enumerate() {
            assert_eq!(refusal(value(cx, &format!("D{index}")))?, *reason, "{expr}");
        }
        Ok(())
    })
}

fn truth(cx: &mut Cx<'_>, name: &str) -> Outcome<bool> {
    match value(cx, name).map_err(text)? {
        Value::Bool(f) if cx.manager.is_true(&f) => Ok(true),
        Value::Bool(f) if cx.manager.is_false(&f) => Ok(false),
        other => Err(format!("{name} is not a constant Boolean: {other:?}")),
    }
}

/// Every definition `T<i>` of `defs` is `TRUE`.
fn all_true(extends: &str, cases: &[&str]) -> Outcome<()> {
    let defs: Vec<String> = cases
        .iter()
        .enumerate()
        .map(|(index, expr)| format!("T{index} == {expr}"))
        .collect();
    with_defs(extends, &defs.join("\n"), |cx| {
        for (index, expr) in cases.iter().enumerate() {
            assert!(truth(cx, &format!("T{index}"))?, "{expr}");
        }
        Ok(())
    })
}

fn bits(cx: &mut Cx<'_>) -> Outcome<(Bdd, Bdd)> {
    Ok((
        cx.manager.current(Bit(0)).map_err(text)?,
        cx.manager.current(Bit(1)).map_err(text)?,
    ))
}

fn atom(entries: &[(Key, &Bdd)]) -> Value {
    Atom::from_iter(
        entries
            .iter()
            .map(|(key, when)| (key.clone(), (*when).clone())),
    )
    .into()
}

fn members(entries: &[(Key, &Bdd)]) -> Value {
    Members::from_iter(
        entries
            .iter()
            .map(|(key, when)| (key.clone(), (*when).clone())),
    )
    .into()
}

fn ints(cx: &Cx<'_>, range: std::ops::RangeInclusive<i64>) -> Value {
    let truth = cx.manager.constant(true);
    Members::new(
        range.map(|n| (Key::Int(n), truth.clone())),
        Enumeration::Reducible,
    )
    .into()
}

#[test]
fn naturals_operators_evaluate_as_in_tla() -> Outcome<()> {
    all_true(
        "Naturals, FiniteSets",
        &[
            "1 + 2 = 3",
            "5 - 7 = 0 - 2",
            "3 * 4 = 12",
            "7 % 3 = 1",
            "1 < 2 /\\ ~(2 < 2)",
            "2 <= 2 /\\ ~(3 <= 2)",
            "3 > 2 /\\ ~(2 > 2)",
            "2 >= 2 /\\ ~(1 >= 2)",
            "1..3 = {3, 2, 1}",
            "3..1 = {}",
            "2 \\in 1..3 /\\ 4 \\notin 1..3",
            "2147483646 + 1 = 2147483647",
            "(0 - 2147483647) - 1 < 0",
            "Cardinality({}) = 0",
            "Cardinality({1, 2, 2}) = 2",
            "Cardinality(1..300) = 300",
        ],
    )
}

/// `%` is floor modulo, as in Python and TLA+: the result has the sign of
/// the (positive) divisor.
#[test]
fn modulo_is_floor_modulo() -> Outcome<()> {
    all_true(
        "Integers",
        &[
            "(0 - 7) % 3 = 2",
            "(0 - 7) % 1 = 0",
            "(0 - 6) % 3 = 0",
            "7 % 3 = 1",
            "0 % 5 = 0",
            "(0 - 2147483647 - 1) % 2147483647 = 2147483646",
        ],
    )
}

/// `\div` is floor division, as in TLA+ and Python's `//`, for a divisor
/// of either sign; unary minus negates.
#[test]
fn division_floors_and_negation_negates() -> Outcome<()> {
    let cases = [
        "7 \\div 2 = 3",
        "(-7) \\div 2 = -4",
        "7 \\div (-2) = -4",
        "(-7) \\div (-2) = 3",
        "(-1) \\div 2 = -1",
        "6 \\div (-3) = -2",
        "0 \\div (-5) = 0",
        "-(3) = 0 - 3",
        "-(-3) = 3",
        "-0 = 0",
        "-2147483647 = 0 - 2147483647",
        "(-2147483647 - 1) \\div 2147483647 = -2",
    ];
    all_true("Integers", &cases)?;
    with_defs_in(
        Profile::Default,
        "Integers",
        &cases
            .iter()
            .enumerate()
            .map(|(index, expr)| format!("T{index} == {expr}"))
            .collect::<Vec<_>>()
            .join("\n"),
        |cx| {
            for (index, expr) in cases.iter().enumerate() {
                assert!(truth(cx, &format!("T{index}"))?, "{expr}");
            }
            Ok(())
        },
    )
}

/// A specification that loads `Naturals` but not `Integers` divides as
/// TLC's `Naturals.Divide` in the TLC profile, as Core does: a negative
/// quotient that truncates to 0 stays 0, and `-2^31 \div -1` wraps. The
/// default profile floors.
#[test]
fn naturals_division_follows_core_in_each_profile() -> Outcome<()> {
    let defs = "A == (0 - 1) \\div 2\nB == 1 \\div (0 - 2)\nC == (0 - 7) \\div 2\nD == ((0 - 2147483647) - 1) \\div (0 - 1)";
    let keys = |cx: &mut Cx<'_>, name: &str| -> Outcome<Vec<Key>> {
        match value(cx, name).map_err(text)? {
            Value::Atom(atom) => Ok(atom.0.keys().cloned().collect()),
            other => Err(format!("{name} is not a scalar: {other:?}")),
        }
    };
    with_defs("Naturals", defs, |cx| {
        assert_eq!(keys(cx, "A")?, [Key::Int(0)]);
        assert_eq!(keys(cx, "B")?, [Key::Int(0)]);
        assert_eq!(keys(cx, "C")?, [Key::Int(-4)]);
        assert_eq!(keys(cx, "D")?, [Key::Int(-2_147_483_648)]);
        Ok(())
    })?;
    with_defs_in(Profile::Default, "Naturals", defs, |cx| {
        assert_eq!(keys(cx, "A")?, [Key::Int(-1)]);
        assert_eq!(keys(cx, "B")?, [Key::Int(-1)]);
        assert_eq!(keys(cx, "C")?, [Key::Int(-4)]);
        assert_eq!(keys(cx, "D")?, [Key::Int(2_147_483_648)]);
        Ok(())
    })
}

/// The divisor is checked on each live pair: a zero that the state can
/// take refuses, one under a dead condition does not.
#[test]
fn a_zero_divisor_is_refused_per_live_pair() -> Outcome<()> {
    with_defs("Integers", "", |cx| {
        let (b0, _) = bits(cx)?;
        let n0 = cx.manager.not(&b0).map_err(text)?;
        let truth = cx.manager.constant(true);
        let falsity = cx.manager.constant(false);
        let seven = atom(&[(Key::Int(-7), &truth)]);
        let divisor = atom(&[(Key::Int(2), &b0), (Key::Int(0), &n0)]);
        assert_eq!(
            refusal(numeric::numeric(
                cx,
                StdOp::IntegersDiv,
                &[seven.clone(), divisor]
            ))?,
            "division by zero"
        );
        let divisor = atom(&[
            (Key::Int(2), &b0),
            (Key::Int(-2), &n0),
            (Key::Int(0), &falsity),
        ]);
        assert_eq!(
            numeric::numeric(cx, StdOp::IntegersDiv, &[seven, divisor]).map_err(text)?,
            atom(&[(Key::Int(-4), &b0), (Key::Int(3), &n0)])
        );
        Ok(())
    })
}

/// Negation keeps each alternative's condition and gives the canonical key
/// at the edge of 64 bits: `-(-2^63)` is wide, `-(2^63)` is small again.
#[test]
fn negation_is_exact_at_the_edges_of_64_bits() -> Outcome<()> {
    let defs =
        "Min == (0 - 9223372036854775807) - 1\nN == -Min\nM == -N\nW == -18446744073709551616";
    with_defs_in(Profile::Default, "Integers", defs, |cx| {
        let always = cx.manager.constant(true);
        let wide = |n: BigInt| Key::BigInt(n);
        assert_eq!(
            value(cx, "N").map_err(text)?,
            atom(&[(wide(BigInt::from(1_u8) << 63_u32), &always)])
        );
        assert_eq!(
            value(cx, "M").map_err(text)?,
            atom(&[(Key::Int(i64::MIN), &always)])
        );
        assert_eq!(
            value(cx, "W").map_err(text)?,
            atom(&[(wide(-(BigInt::from(1_u8) << 64_u32)), &always)])
        );
        let (b0, _) = bits(cx)?;
        let n0 = cx.manager.not(&b0).map_err(text)?;
        let operand = atom(&[(Key::Int(3), &b0), (Key::Int(-3), &n0)]);
        assert_eq!(
            numeric::numeric(cx, StdOp::IntegersNeg, &[operand]).map_err(text)?,
            atom(&[(Key::Int(-3), &b0), (Key::Int(3), &n0)])
        );
        Ok(())
    })
}

#[test]
fn the_integers_twins_evaluate_like_the_naturals() -> Outcome<()> {
    all_true(
        "Integers",
        &[
            "1 + 2 = 3",
            "5 - 7 = 0 - 2",
            "3 * 4 = 12",
            "1 < 2",
            "2 <= 2",
            "3 > 2",
            "2 >= 2",
            "1..3 = {1, 2, 3}",
        ],
    )
}

/// `f \in [S -> Nat]` and `[S -> Int]` evaluate `S` and decide each value
/// of `f`; a value that is not a choice among integers is refused.
#[test]
fn integer_function_sets_are_decided_per_value() -> Outcome<()> {
    all_true(
        "Integers",
        &[
            "[p \\in {1, 2} |-> p] \\in [{1, 2} -> Nat]",
            "[p \\in {1, 2} |-> p - 2] \\notin [{1, 2} -> Nat]",
            "[p \\in {1, 2} |-> p - 2] \\in [{1, 2} -> Int]",
            "[p \\in {1, 2} |-> p] \\notin [{1} -> Nat]",
        ],
    )?;
    refusals(
        "Integers",
        &[
            (
                "[p \\in {1} |-> \"a\"] \\in [{1} -> Nat]",
                "integer membership requires finite integer alternatives",
            ),
            ("1 \\in [{1} -> Int]", "function-space element kind"),
        ],
    )
}

#[test]
fn values_have_the_python_shape() -> Outcome<()> {
    let defs = "Interval == (0 - 1)..2\nEmpty == 3..1\nSum == 2 + 3\nCount == Cardinality({1, 2, 3})\nCompare == 1 > 2";
    with_defs("Naturals, FiniteSets", defs, |cx| {
        assert_eq!(value(cx, "Interval").map_err(text)?, ints(cx, -1..=2));
        let Value::Members(interval) = value(cx, "Interval").map_err(text)? else {
            return Err("an interval is a set".to_owned());
        };
        assert_eq!(interval.enumeration, Enumeration::Reducible);
        assert_eq!(
            interval.items.keys().cloned().collect::<Vec<_>>(),
            [-1, 0, 1, 2].map(Key::Int)
        );
        let Value::Members(empty) = value(cx, "Empty").map_err(text)? else {
            return Err("an empty interval is a set".to_owned());
        };
        assert!(empty.items.is_empty());
        assert_eq!(empty.enumeration, Enumeration::Reducible);
        let always = cx.manager.constant(true);
        assert_eq!(
            value(cx, "Sum").map_err(text)?,
            atom(&[(Key::Int(5), &always)])
        );
        assert_eq!(
            value(cx, "Count").map_err(text)?,
            atom(&[(Key::Int(3), &always)])
        );
        assert!(!truth(cx, "Compare")?);
        Ok(())
    })
}

#[test]
fn every_refusal_carries_the_python_text() -> Outcome<()> {
    refusals(
        "Naturals, FiniteSets",
        &[
            // Membership in Nat is decided; enumerating it is refused.
            ("Nat = {}", "IR standard operator NaturalsNat"),
            ("7 \\div 0 = 3", "division by zero"),
            ("2^3 = 8", "IR standard operator NaturalsExpt"),
            ("1 + \"a\" = 1", "integer operands for NaturalsPlus"),
            ("TRUE < 1", "integer operands for NaturalsLt"),
            ("{1} >= 1", "integer operands for NaturalsGeq"),
            ("1..\"b\" = {}", "integer operands for NaturalsDotDot"),
            ("7 % 0 = 0", "modulus must be a positive integer"),
            ("1..16385 = {}", "nonconstant or oversized integer interval"),
            (
                "2147483647 + 1 > 0",
                "integer outside the nominal TLC range",
            ),
            (
                "(0 - 2147483647) - 2 < 0",
                "integer outside the nominal TLC range",
            ),
            ("65536 * 65536 > 0", "integer outside the nominal TLC range"),
            ("Cardinality(3) = 1", "Cardinality requires a finite set"),
            ("Cardinality(3) <= 1", "Cardinality requires a finite set"),
            (
                "Cardinality(SUBSET {1}) = 1",
                "Cardinality requires a finite set",
            ),
        ],
    )?;
    // Python renames an Integers operator to its Naturals twin first, so
    // the refusals name the Naturals operator.
    refusals(
        "Integers",
        &[
            ("-\"a\" < 0", "integer operands for NaturalsNeg"),
            ("-{1} < 0", "integer operands for NaturalsNeg"),
            (
                "-(-2147483647 - 1) > 0",
                "integer outside the nominal TLC range",
            ),
            ("Int = {}", "IR standard operator NaturalsInt"),
            ("SUBSET Nat = {}", "IR standard operator NaturalsNat"),
            ("\"a\" \\div 2 = 3", "integer operands for NaturalsDiv"),
            ("7 \\div (1 - 1) = 3", "division by zero"),
            (
                "(-2147483647 - 1) \\div (-1) > 0",
                "integer outside the nominal TLC range",
            ),
            ("{1} + 1 = 1", "integer operands for NaturalsPlus"),
            ("1 * \"a\" = 1", "integer operands for NaturalsTimes"),
            ("\"a\" - 1 = 1", "integer operands for NaturalsMinus"),
            ("\"a\" % 1 = 1", "integer operands for NaturalsMod"),
            ("\"a\" > 1", "integer operands for NaturalsGt"),
            ("7 % (0 - 2) = 0", "modulus must be a positive integer"),
        ],
    )
}

#[test]
fn python_names_rename_only_the_integers_prefix() {
    assert_eq!(numeric::python_name(StdOp::IntegersPlus), "NaturalsPlus");
    assert_eq!(numeric::python_name(StdOp::NaturalsPlus), "NaturalsPlus");
    assert_eq!(numeric::python_name(StdOp::IntegersInt), "NaturalsInt");
    assert_eq!(
        numeric::python_name(StdOp::FiniteSetsIsFiniteSet),
        "FiniteSetsIsFiniteSet"
    );
}

/// The operands are evaluated left to right before the operator is looked
/// at; `Cardinality(S) <= n` evaluates `n` first.
#[test]
fn operands_are_evaluated_in_python_order() -> Outcome<()> {
    refusals(
        "Naturals, FiniteSets",
        &[
            ("(7 % 0) \\div 2", "modulus must be a positive integer"),
            ("(7 % 0) + (1..16385)", "modulus must be a positive integer"),
            (
                "(1..16385) + (7 % 0)",
                "nonconstant or oversized integer interval",
            ),
            (
                "Cardinality(3) <= 1 % 0",
                "modulus must be a positive integer",
            ),
            (
                "Cardinality(3) >= 1 % 0",
                "Cardinality requires a finite set",
            ),
            (
                "Cardinality({1}) <= \"a\"",
                "integer operands for NaturalsLeq",
            ),
            (
                "Cardinality(3) <= \"a\"",
                "Cardinality requires a finite set",
            ),
            (
                "Cardinality(1 % 0) <= {1}",
                "modulus must be a positive integer",
            ),
        ],
    )
}

#[test]
fn cardinality_bounds_answer_without_counting() -> Outcome<()> {
    all_true(
        "Naturals, FiniteSets",
        &[
            "Cardinality({1, 2}) <= 2",
            "Cardinality({1, 2}) <= 5",
            "~(Cardinality({1, 2, 3}) <= 1)",
            "Cardinality({1, 2, 3}) <= 3",
            "~(Cardinality({1}) <= 0 - 1)",
            "Cardinality({}) <= 0",
            "Cardinality({1, 2}) <= (IF TRUE THEN 2 ELSE 0)",
        ],
    )
}

/// Each sum is the disjunction of the pairs that produce it, in the order
/// the pairs first produce it.
#[test]
fn arithmetic_merges_alternatives_in_first_seen_order() -> Outcome<()> {
    with_defs("Naturals", "", |cx| {
        let (b0, b1) = bits(cx)?;
        let n0 = cx.manager.not(&b0).map_err(text)?;
        let n1 = cx.manager.not(&b1).map_err(text)?;
        let a = atom(&[(Key::Int(1), &b0), (Key::Int(2), &n0)]);
        let b = atom(&[(Key::Int(1), &b1), (Key::Int(0), &n1)]);
        let sum =
            numeric::numeric(cx, StdOp::NaturalsPlus, &[a.clone(), b.clone()]).map_err(text)?;
        let both = cx.manager.and(&b0, &b1).map_err(text)?;
        let neither = cx.manager.and(&n0, &n1).map_err(text)?;
        let two = cx.manager.or(&both, &neither).map_err(text)?;
        let one = cx.manager.and(&b0, &n1).map_err(text)?;
        let three = cx.manager.and(&n0, &b1).map_err(text)?;
        assert_eq!(
            sum,
            atom(&[
                (Key::Int(2), &two),
                (Key::Int(1), &one),
                (Key::Int(3), &three)
            ])
        );
        // No pair of a in {1, 2} and b in {1, 0} has a < b; every pair but
        // (1, 1) has a > b.
        let less =
            numeric::numeric(cx, StdOp::NaturalsLt, &[a.clone(), b.clone()]).map_err(text)?;
        assert_eq!(less, Value::Bool(cx.manager.constant(false)));
        let more = numeric::numeric(cx, StdOp::IntegersGt, &[a, b]).map_err(text)?;
        let not_one_one = cx.manager.not(&both).map_err(text)?;
        assert_eq!(more, Value::Bool(not_one_one));
        Ok(())
    })
}

/// A pair under a false guard and a spare bit pattern are skipped before
/// the operands are checked.
#[test]
fn dead_pairs_and_padding_are_skipped() -> Outcome<()> {
    with_defs("Naturals", "", |cx| {
        let truth = cx.manager.constant(true);
        let falsity = cx.manager.constant(false);
        let a = atom(&[
            (Key::Str("dead".to_owned()), &falsity),
            (Key::Padding(3), &truth),
            (Key::Int(4), &truth),
        ]);
        let b = atom(&[(Key::Int(2), &truth), (Key::Padding(0), &truth)]);
        assert_eq!(
            numeric::numeric(cx, StdOp::NaturalsTimes, &[a.clone(), b.clone()]).map_err(text)?,
            atom(&[(Key::Int(8), &truth)])
        );
        assert_eq!(
            numeric::numeric(cx, StdOp::NaturalsDotDot, &[a, b]).map_err(text)?,
            Value::from(Members::new([], Enumeration::Reducible))
        );
        Ok(())
    })
}

/// When no operand pair is live, an interval is the empty scalar, not a
/// set: the Python engine falls out of its loop and returns the empty
/// arithmetic result.
#[test]
fn an_interval_without_a_live_pair_is_the_empty_scalar() -> Outcome<()> {
    with_defs("Naturals", "", |cx| {
        let truth = cx.manager.constant(true);
        let falsity = cx.manager.constant(false);
        let one = atom(&[(Key::Int(1), &truth)]);
        let cases = [
            (Value::from(Atom::default()), one.clone()),
            (one.clone(), Value::from(Atom::default())),
            (atom(&[(Key::Padding(0), &truth)]), one.clone()),
            (atom(&[(Key::Int(1), &falsity)]), one.clone()),
        ];
        for (a, b) in cases {
            assert_eq!(
                numeric::numeric(cx, StdOp::NaturalsDotDot, &[a, b]).map_err(text)?,
                Value::from(Atom::default())
            );
        }
        // Arithmetic and comparison of the same operands.
        let empty = Value::from(Atom::default());
        assert_eq!(
            numeric::numeric(cx, StdOp::NaturalsPlus, &[empty.clone(), one.clone()])
                .map_err(text)?,
            empty
        );
        assert_eq!(
            numeric::numeric(cx, StdOp::NaturalsLeq, &[empty, one]).map_err(text)?,
            Value::Bool(falsity)
        );
        Ok(())
    })
}

/// An interval with a constant first live pair answers there. With ends
/// that vary, each integer is present under the pairs that hold it (#1638).
#[test]
fn an_interval_answers_at_a_constant_pair_or_spreads() -> Outcome<()> {
    with_defs("Naturals", "", |cx| {
        let (b0, _) = bits(cx)?;
        let n0 = cx.manager.not(&b0).map_err(text)?;
        let truth = cx.manager.constant(true);
        let varying = atom(&[(Key::Int(1), &b0), (Key::Int(2), &n0)]);
        let three = atom(&[(Key::Int(3), &truth)]);
        let Value::Members(spread) =
            numeric::numeric(cx, StdOp::NaturalsDotDot, &[varying.clone(), three.clone()])
                .map_err(text)?
        else {
            return Err("a varying interval is not a set".to_owned());
        };
        assert_eq!(spread.enumeration, Enumeration::Unique);
        let keys: Vec<&Key> = spread.items.keys().collect();
        assert_eq!(keys, [&Key::Int(1), &Key::Int(2), &Key::Int(3)]);
        assert_eq!(spread.items.get(&Key::Int(1)), Some(&b0));
        for key in [Key::Int(2), Key::Int(3)] {
            let present = spread
                .items
                .get(&key)
                .ok_or_else(|| "a missing member".to_owned())?;
            assert!(cx.manager.is_true(present), "{key:?}");
        }
        // Varying ends still refuse an interval of 16384 or more beyond its first.
        let far = atom(&[(Key::Int(16_386), &truth)]);
        assert_eq!(
            refusal(numeric::numeric(cx, StdOp::NaturalsDotDot, &[varying, far]))?,
            "nonconstant or oversized integer interval"
        );
        // The first live pair is constant: later pairs are never looked at.
        let later = atom(&[(Key::Int(1), &truth), (Key::Str("s".to_owned()), &b0)]);
        assert_eq!(
            numeric::numeric(cx, StdOp::NaturalsDotDot, &[later, three]).map_err(text)?,
            ints(cx, 1..=3)
        );
        // 16383 members beyond the first are allowed, 16384 are not.
        let zero = atom(&[(Key::Int(0), &truth)]);
        let last = atom(&[(Key::Int(16_383), &truth)]);
        let over = atom(&[(Key::Int(16_384), &truth)]);
        assert_eq!(
            numeric::numeric(cx, StdOp::NaturalsDotDot, &[zero.clone(), last]).map_err(text)?,
            ints(cx, 0..=16_383)
        );
        assert_eq!(
            refusal(numeric::numeric(cx, StdOp::NaturalsDotDot, &[zero, over]))?,
            "nonconstant or oversized integer interval"
        );
        Ok(())
    })
}

/// The modulus is checked on each live pair, before the operator acts.
#[test]
fn the_modulus_is_checked_per_live_pair() -> Outcome<()> {
    with_defs("Naturals", "", |cx| {
        let (b0, _) = bits(cx)?;
        let n0 = cx.manager.not(&b0).map_err(text)?;
        let truth = cx.manager.constant(true);
        let seven = atom(&[(Key::Int(-7), &truth)]);
        let divisor = atom(&[(Key::Int(3), &b0), (Key::Int(0), &n0)]);
        assert_eq!(
            refusal(numeric::numeric(
                cx,
                StdOp::IntegersMod,
                &[seven.clone(), divisor]
            ))?,
            "modulus must be a positive integer"
        );
        let divisor = atom(&[(Key::Int(3), &b0), (Key::Int(4), &n0)]);
        assert_eq!(
            numeric::numeric(cx, StdOp::IntegersMod, &[seven, divisor]).map_err(text)?,
            atom(&[(Key::Int(2), &b0), (Key::Int(1), &n0)])
        );
        Ok(())
    })
}

/// The count of a set whose members depend on the state: one alternative
/// per possible count, impossible counts left out.
#[test]
fn cardinality_counts_under_every_state() -> Outcome<()> {
    with_defs("Naturals", "", |cx| {
        let (b0, b1) = bits(cx)?;
        let truth = cx.manager.constant(true);
        let set = members(&[(Key::Int(1), &b0), (Key::Int(2), &b1)]);
        let count = numeric::numeric(cx, StdOp::FiniteSetsCardinality, std::slice::from_ref(&set))
            .map_err(text)?;
        let n0 = cx.manager.not(&b0).map_err(text)?;
        let n1 = cx.manager.not(&b1).map_err(text)?;
        let none = cx.manager.and(&n0, &n1).map_err(text)?;
        let one = cx.manager.xor(&b0, &b1).map_err(text)?;
        let both = cx.manager.and(&b0, &b1).map_err(text)?;
        assert_eq!(
            count,
            atom(&[
                (Key::Int(0), &none),
                (Key::Int(1), &one),
                (Key::Int(2), &both)
            ])
        );
        let fixed = members(&[(Key::Int(1), &truth), (Key::Int(2), &b1)]);
        let count = numeric::numeric(cx, StdOp::FiniteSetsCardinality, &[fixed]).map_err(text)?;
        assert_eq!(count, atom(&[(Key::Int(1), &n1), (Key::Int(2), &b1)]));
        Ok(())
    })
}

/// `Cardinality(S) <= n` is the disjunction of the counts up to `n`.
#[test]
fn cardinality_bound_agrees_with_the_count() -> Outcome<()> {
    with_defs("Naturals", "", |cx| {
        let (b0, b1) = bits(cx)?;
        let truth = cx.manager.constant(true);
        let falsity = cx.manager.constant(false);
        let n0 = cx.manager.not(&b0).map_err(text)?;
        let set = members(&[
            (Key::Int(1), &b0),
            (Key::Int(2), &b1),
            (Key::Int(3), &truth),
            (Key::Int(4), &n0),
            (Key::Int(5), &falsity),
        ]);
        let Value::Atom(count) =
            numeric::numeric(cx, StdOp::FiniteSetsCardinality, std::slice::from_ref(&set))
                .map_err(text)?
        else {
            return Err("a count is a scalar".to_owned());
        };
        for bound in -2..=7 {
            let mut expected = cx.manager.constant(false);
            for (key, when) in count.0.iter() {
                if let Key::Int(n) = key
                    && *n <= bound
                {
                    expected = cx.manager.or(&expected, when).map_err(text)?;
                }
            }
            let got = numeric::cardinality_bound(cx, &set, bound).map_err(text)?;
            assert_eq!(got, expected, "bound {bound}");
        }
        assert_eq!(
            refusal(numeric::cardinality_bound(cx, &atom(&[]), 1))?,
            "Cardinality requires a finite set"
        );
        Ok(())
    })
}

/// Shapes no exporter writes, where Python fails by accident: an operator
/// passed as an operand and a wrong number of operands.
#[test]
fn malformed_applications_are_refused_by_name() -> Outcome<()> {
    with_defs("Naturals", "One == 1", |cx| {
        let one = body(cx.ir, "One")?;
        let expr = Arg::Expr {
            expr: one,
            pass: Pass::Direct,
        };
        let op = Arg::Op {
            op: OpRef::Std(StdOp::NaturalsPlus),
            level: Level::Constant,
        };
        let env = Env::default();
        let assigned = Assigned::new();
        let cases: [(StdOp, Vec<Arg>, &str); 5] = [
            (
                StdOp::NaturalsPlus,
                vec![expr.clone(), op.clone()],
                "operator argument",
            ),
            (
                StdOp::NaturalsLeq,
                vec![expr.clone(), op.clone()],
                "operator argument",
            ),
            (
                StdOp::IntegersLeq,
                vec![expr.clone()],
                "standard operator arity: NaturalsLeq",
            ),
            (
                StdOp::NaturalsTimes,
                vec![expr.clone(), expr.clone(), expr.clone()],
                "standard operator arity: NaturalsTimes",
            ),
            (
                StdOp::FiniteSetsCardinality,
                Vec::new(),
                "standard operator arity: FiniteSetsCardinality",
            ),
        ];
        for (op, args, reason) in cases {
            assert_eq!(
                refusal(numeric::apply_std(cx, op, &args, &env, &assigned))?,
                reason,
                "{op:?}"
            );
        }
        Ok(())
    })
}

/// The default profile holds every integer of magnitude below 2^4096:
/// what overflows TLC's 32 bits or 64 bits is exact, `%` is floor modulo of
/// a negative dividend, a result equal to a small integer is that integer,
/// and a result of 2^4096 or more in magnitude is refused by name.
#[test]
fn the_default_profile_holds_wide_integers() -> Outcome<()> {
    let (holds, refused) = wide_cases();
    let mut defs: Vec<String> = holds
        .iter()
        .enumerate()
        .map(|(index, expr)| format!("T{index} == {expr}"))
        .collect();
    defs.extend(
        refused
            .iter()
            .enumerate()
            .map(|(index, (expr, _))| format!("R{index} == {expr}")),
    );
    with_defs_in(
        Profile::Default,
        "Integers, FiniteSets",
        &defs.join("\n"),
        |cx| {
            for (index, expr) in holds.iter().enumerate() {
                assert!(truth(cx, &format!("T{index}"))?, "{expr}");
            }
            for (index, (expr, reason)) in refused.iter().enumerate() {
                assert_eq!(refusal(value(cx, &format!("R{index}")))?, *reason, "{expr}");
            }
            Ok(())
        },
    )?;
    // The same values are outside TLC's integers, refused in its profile.
    with_defs(
        "Integers",
        "R0 == 2147483647 + 1 > 0\nR1 == 18446744073709551616 > 0",
        |cx| {
            for name in ["R0", "R1"] {
                assert_eq!(
                    refusal(value(cx, name))?,
                    "integer outside the nominal TLC range",
                    "{name}"
                );
            }
            Ok(())
        },
    )
}

/// The expressions that hold in the default profile, and those it refuses
/// with their reasons.
fn wide_cases() -> (Vec<String>, Vec<(String, &'static str)>) {
    let top = BigInt::from(1_u8) << ops::ENGINE_BITS;
    let below = &top - 1_u8;
    let holds: Vec<String> = [
        "2147483647 + 1 = 2147483648",
        "(0 - 2147483647) - 2 = 0 - 2147483649",
        "65536 * 65536 = 4294967296",
        "(0 - 9223372036854775807) - 1 < 0",
        "9223372036854775807 - 1 = 9223372036854775806",
        "(0 - 7) % 3 = 2",
        "(0 - 1099511627776) % 7 = 5",
        "Cardinality(4294967296..4294967298) = 3",
        "4294967297 \\in 4294967296..4294967298",
        "Cardinality(1152921504606846974..1152921504606846975) = 2",
        "9223372036854775807 + 1 = 9223372036854775808",
        "((0 - 9223372036854775807) - 1) - 1 = 0 - 9223372036854775809",
        "3037000500 * 3037000500 = 9223372037000250000",
        "18446744073709551616 - 18446744073709551615 = 1",
        "3 < 18446744073709551616",
        "0 - 18446744073709551616 < 0 - 9223372036854775808",
        "(18446744073709551616 * 18446744073709551616) % 7 = 4",
        "(0 - 18446744073709551617) % 5 = 3",
        "7 % 18446744073709551616 = 7",
        "(0 - 7) % 18446744073709551616 = 18446744073709551609",
        // Equal low 64 bits are not equal integers.
        "18446744073709551617 # 1",
        "18446744073709551616 * 18446744073709551616 # 0",
        "(0 - 18446744073709551616) + 7 # 7",
        // A bound outside i64 takes the shortcut rather than counting
        // the set's sizes one by one.
        "Cardinality(1..16000) <= 18446744073709551616",
        "~(Cardinality(1..16000) <= 0 - 18446744073709551616)",
    ]
    .into_iter()
    .map(str::to_owned)
    .chain([format!("{below} > 0"), format!("(0 - {below}) < 0")])
    .collect();
    let outside = "integer outside the symbolic engine's range";
    let refused = [
        (format!("{top} > 0"), outside),
        (format!("{below} + 1 > 0"), outside),
        (format!("(0 - {below}) - 1 < 0"), outside),
        ("7 % 0 = 0".to_owned(), "modulus must be a positive integer"),
        (
            "7 % (0 - 2) = 0".to_owned(),
            "modulus must be a positive integer",
        ),
        (
            "7 % (0 - 18446744073709551616) = 0".to_owned(),
            "modulus must be a positive integer",
        ),
        (
            "1152921504606846976..1152921504606846977 = {}".to_owned(),
            "integer interval bound outside the core's 61-bit range",
        ),
        (
            "(0 - 1152921504606846977)..(0 - 1152921504606846976) = {}".to_owned(),
            "integer interval bound outside the core's 61-bit range",
        ),
        (
            "18446744073709551616..18446744073709551617 = {}".to_owned(),
            "integer interval bound outside the core's 61-bit range",
        ),
        (
            "0..18446744073709551616 = {}".to_owned(),
            "nonconstant or oversized integer interval",
        ),
        // An end past 64 bits is refused, never wrapped into range, even
        // when the interval would be empty or the other end is small.
        (
            "18446744073709551616..3 = {}".to_owned(),
            "integer interval bound outside the core's 61-bit range",
        ),
        (
            "(0 - 18446744073709551616)..(0 - 18446744073709551615) = {}".to_owned(),
            "integer interval bound outside the core's 61-bit range",
        ),
        (
            "18446744073709551617..18446744073709551617 = {}".to_owned(),
            "integer interval bound outside the core's 61-bit range",
        ),
    ];
    (holds, refused.into())
}

/// Every integer outside 64 bits is a [`Key::BigInt`] and every one inside a
/// [`Key::Int`], so a wide result that is small again is the small key.
#[test]
fn wide_results_take_the_canonical_key() -> Outcome<()> {
    with_defs_in(
        Profile::Default,
        "Integers",
        "W == 18446744073709551616 + 1\nS == W - 18446744073709551615",
        |cx| {
            let wide = value(cx, "W").map_err(text)?;
            let small = value(cx, "S").map_err(text)?;
            let keys = |value: &Value| match value {
                Value::Atom(atom) => atom.0.keys().cloned().collect::<Vec<Key>>(),
                _ => Vec::new(),
            };
            assert_eq!(keys(&wide), [Key::BigInt(BigInt::from(u64::MAX) + 2_u8)]);
            assert_eq!(keys(&small), [Key::Int(2)]);
            Ok(())
        },
    )
}
