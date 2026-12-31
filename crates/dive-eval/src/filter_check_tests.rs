#![allow(clippy::expect_used, reason = "finite assertions")]

use std::cell::Cell;
use std::sync::Arc;

use dive_value::Value;

use crate::tla_cmp::tests::READ;

thread_local! {
    /// How often a filter's check has evaluated the condition.
    pub(super) static TESTED: Cell<usize> = const { Cell::new(0) };
}

/// The value of `test`, the elements read by membership tests and the number
/// of conditions evaluated by the check.
fn run(test: &str) -> (Result<Value, String>, usize, usize) {
    let source = format!(
        "---- MODULE Check ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\n\
         N == 7\nI == N = 7 /\\ x = 0 /\\ {test}\n====\n"
    );
    let analysis = dive_sema::analyze_source("Check.tla", &source, &dive_sema::Options::default());
    let ir = Arc::new(dive_ir::lower(&analysis).expect("lower"));
    let ev =
        crate::Evaluator::new(crate::Model::new(ir), crate::Options::dive()).expect("evaluator");
    let def = ev.ir().root_def("I").expect("definition");
    let state = crate::St::state(vec![Some(Value::Int(0))].into());
    READ.with(|read| read.set(0));
    TESTED.with(|count| count.set(0));
    let value = ev.eval_in(def, ev.ir().def(def).body, &state);
    let value = value.map_err(|error| error.message().to_owned());
    (value, READ.with(Cell::get), TESTED.with(Cell::get))
}

/// Searching a listed set for each of its elements would read `N * N` of them.
#[test]
fn a_check_reads_its_sets_a_few_times_only() {
    const N: usize = 2000;
    // Building a list of tuples compares each with those before it.
    const M: usize = 300;
    let mixed = format!(r#"({{"a"}} \cup (1..{N}))"#);
    let texts = format!(r"({{1}} \cup {{ToString(i) : i \in 1..{N}}})");
    let tuples = format!(r#"({{<<i, i>> : i \in 1..{M}}} \cup {{<<3, "a">>}})"#);
    for (size, element, domain) in [
        (N, "5", format!(r"({mixed} \ {{3}})")),
        (N, "5", format!(r"({mixed} \cap (2..{N}))")),
        (
            N,
            "5",
            format!(r"{{j \in ({mixed} \ {{3}}) : j \notin {{4}}}}"),
        ),
        (
            N,
            "5",
            format!(r#"({mixed} \ ({{"b"}} \cup ({}..{N})))"#, 3 * N / 4),
        ),
        (
            N,
            "5",
            format!(r#"({mixed} \ ({{"b"}} \cup ({N}..{})))"#, 2 * N),
        ),
        (N, r#""5""#, format!(r#"({texts} \ {{"3", 2}})"#)),
        (M, "<<5, 5>>", format!(r#"({tuples} \ {{<<4, "b">>}})"#)),
        (
            M,
            "<<5, 5>>",
            format!(r#"({tuples} \cap ({{<<4, "b">>}} \cup {{<<i, i>> : i \in 5..{M}}}))"#),
        ),
    ] {
        // An open condition would have the whole test evaluated under each
        // reading, and build the domain each time.
        let seven = if size == M { "<<7, 7>>" } else { "7" };
        // What building the domain and asking it once reads is not counted.
        let (_, built, _) = run(&format!(r"{element} \in {domain}"));
        let (value, read, tested) = run(&format!(
            r"{element} \in {{k \in {domain} : k \notin {{{seven}}}}}"
        ));
        let read = read.saturating_sub(built);
        // The element may equal one of another kind on the right of `\`.
        let open = |error: &String| {
            error.starts_with("unspecified-value") || error.starts_with("undecided-unspecified")
        };
        assert!(
            value == Ok(Value::TRUE) || value.as_ref().is_err_and(open),
            "{domain}: {value:?}"
        );
        assert!(tested > size / 2, "{domain}: {tested} conditions evaluated");
        assert!(read < 80 * size, "{domain}: {read} elements read");
    }
}

/// A part that stands in the domain more than once is asked once for each
/// element. Asking per use would take 2^60 steps, which no machine finishes.
#[test]
fn a_shared_part_is_asked_once() {
    let mut set = r#"({"b"} \cup (1..3)) \ {"a"}"#.to_owned();
    for i in 0..60 {
        set = format!(r"LET d{i} == {set} IN d{i} \cup d{i}");
    }
    let (value, ..) = run(&format!(
        r"2 \in {{k \in (({set}) \cup {{2}}) : k \notin {{7}}}}"
    ));
    assert_eq!(value, Ok(Value::TRUE));
}

/// A condition is passed over only where evaluating it cannot fail, so one
/// that fails for an element not asked about always stops the evaluation.
#[test]
fn a_condition_that_can_fail_is_evaluated() {
    let ints = r#"((1..9) \ {"a", 3})"#;
    let mixed = r#"(({"a"} \cup (1..9)) \ {3})"#;
    let bools = r#"({TRUE, FALSE} \ {"a", 3})"#;
    let models = r#"(({"a"} \cup (1..9)) \ {<<3>>})"#;
    for (domain, condition, evaluated, fails) in [
        (ints, "k > 0", false, false),
        (ints, "k > x /\\ k # N", false, false),
        (ints, "k % 2 = 0 => k + 1 > 3", false, false),
        (ints, "~(k = \"b\") <=> (k - 1 <= 9)", false, false),
        (ints, "k = 5 \\/ 10 \\div k > 0", true, false),
        (ints, "k = 5 \\/ 10 \\div (k - 1) > 0", true, true),
        (ints, "k % x = 0", true, true),
        (ints, "k", true, true),
        (ints, "k + 1", true, true),
        (ints, "k = 5 \\/ Head(<<>>) = k", true, true),
        (ints, "k = 5 \\/ k", true, true),
        (mixed, "k # 7", false, false),
        (mixed, "k = x \\/ k = N \\/ TRUE", false, false),
        (mixed, "k > 0", true, true),
        (mixed, "k + 1 # 7", true, true),
        (mixed, "k", true, true),
        (bools, "k \\/ x = 0", false, false),
        (bools, "k = TRUE => k", false, false),
        (bools, "k > 0", true, true),
        (models, "k # 7", true, false),
    ] {
        let element = if domain == bools { "TRUE" } else { "5" };
        let (value, _, tested) = run(&format!(
            r"({element} \in {{k \in {domain} : {condition}}}) \in {{TRUE, FALSE}}"
        ));
        assert_eq!(tested > 0, evaluated, "{domain} : {condition}: {tested}");
        let failed = value.as_ref().is_err_and(|error| {
            !error.starts_with("unspecified-value") && !error.starts_with("undecided")
        });
        assert_eq!(failed, fails, "{domain} : {condition}: {value:?}");
    }
    // A filter inside the domain is asked again for each element.
    let inner = format!(r"{{j \in {ints} : j > 0}}");
    let (value, _, tested) = run(&format!(r"5 \in {{k \in {inner} : k > 1}}"));
    assert!(value.is_err() && tested == 0, "{value:?} {tested}");
}

/// A condition given as an operator is checked unless the operator may have an
/// effect.
#[test]
fn an_operator_with_an_effect_is_refused() {
    let filter = |operator: &str| {
        run(&format!(
            "LET P(j) == {operator}\n        \
             Fl(Q(_), a) == a \\in {{k \\in ({{\"a\", 2}} \\ {{1, 2}}) : Q(k)}}\n    \
             IN Fl(P, 2)"
        ))
        .0
    };
    assert_eq!(filter("j # 5"), Ok(Value::FALSE));
    let refused = filter("PrintT(j)").expect_err("an effect");
    assert!(refused.contains("possible effects"), "{refused}");
}
