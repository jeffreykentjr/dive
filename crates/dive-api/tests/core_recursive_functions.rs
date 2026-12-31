//! Operator arguments and enclosing values that a recursive `LET` function
//! reads, as in the folds of the community modules (#2946, #2947).
//!
//! Every value and exit code was run on pinned TLC tlc-2026.10.06.014338, jar
//! SHA-256 7beec0f04818732a62fa193731711a99aa4f11279499b2360a7d156c519ea78d,
//! one worker, with the pinned community modules.
#![allow(clippy::expect_used, reason = "test fixtures")]

use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};

const MODULE: &str = r#"---- MODULE M ----
EXTENDS Integers, FiniteSets, Sequences, FiniteSetsExt, SequencesExt, TLC
VARIABLE x
I1 == INSTANCE Inner WITH K <- x, Op <- LAMBDA q : q * 2
I2 == INSTANCE Inner WITH K <- 7, Op <- LAMBDA q : q + x
RECURSIVE Down(_), Tree(_), Hidden(_), Loop(_)
Down(n) == IF n <= 0 THEN <<>> ELSE <<n>> \o Down(n - 1)
Tree(n) == IF n = 0 THEN 1 ELSE Tree(n - 1) + Tree(n - 1)
Hidden(n) == IF n = 0 THEN IF PrintT("hidden") THEN 1 ELSE 2 ELSE Hidden(n - 1)
Loop(n) == IF n = 0 THEN 0 ELSE Loop(n + 1)
Plus(a, b) == a + b
Size(m) == m.size
Msgs == {[size |-> 1, id |-> 1], [size |-> 2, id |-> x], [size |-> 2, id |-> 9]}
Total[n \in 0..4] == IF n = 0 THEN 0 ELSE n + Total[n - 1]
F1(op(_), S) ==
  LET it[s \in SUBSET S] ==
        IF s = {} THEN 0 ELSE LET y == CHOOSE y \in s : TRUE IN op(y) + it[s \ {y}]
  IN it[S]
F2(op(_, _), S) ==
  LET it[s \in SUBSET S] ==
        IF s = {} THEN 0 ELSE LET y == CHOOSE y \in s : TRUE IN op(y, it[s \ {y}])
  IN it[S]
Printed(op(_, _), S) ==
  LET it[s \in SUBSET S] ==
        IF s = {} THEN 0
        ELSE LET y == CHOOSE y \in s : TRUE
             IN op(y, IF PrintT(y) THEN it[s \ {y}] ELSE 0)
  IN it[S]
Endless(op(_, _), S) ==
  LET it[s \in SUBSET S] ==
        IF s = {} THEN 0 ELSE LET y == CHOOSE y \in s : TRUE IN op(y, it[s])
  IN it[S]
G2(op(_, _), S) == F2(op, S) + F2(LAMBDA a, b : op(a, b) + 1, S)
From(a, S) ==
  LET it[s \in SUBSET S] ==
        IF s = {} THEN a ELSE LET y == CHOOSE y \in s : TRUE IN y + it[s \ {y}]
  IN it[S]
Outer[n \in 0..3] == IF n = 0 THEN 1 ELSE F2(LAMBDA a, b : a + b + Outer[n - 1], {1, n})
Flat[n \in 0..3] == IF n = 0 THEN <<1>> ELSE FlattenSeq(<<Flat[n - 1], <<n>>>>)
"#;

const INNER: &str = r"---- MODULE Inner ----
EXTENDS Integers
CONSTANT K, Op(_)
IMap(f(_), n) ==
  LET g[i \in 0..4] == IF i = 0 THEN K ELSE Op(i) + f(i) + g[i - 1] IN g[n]
====
";

/// Where a claim stands: the definitions and the configuration around it.
const PLACES: &[(&str, &str)] = &[
    (
        "Init == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == x = 1 => (@)",
        "INVARIANT Inv",
    ),
    (
        "Init == x \\in 0..2 /\\ (x = 1 => (@))\nNext == x < 2 /\\ x' = x + 1",
        "",
    ),
    (
        "Init == x = 0\nNext == x < 2 /\\ (x = 1 => (@)) /\\ x' = x + 1",
        "",
    ),
    (
        "Init == x = 0\nNext == x < 2 /\\ x' = x + 1\nCon == x = 1 => (@)",
        "CONSTRAINT Con",
    ),
    (
        "Init == x = 0\nNext == x < 2 /\\ x' = x + 1\nPr == [][x = 1 => (@)]_x",
        "PROPERTY Pr",
    ),
    (
        "Init == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == x = 1 => ENABLED ((@) /\\ x' = x + 1)",
        "INVARIANT Inv",
    ),
    (
        "Init == x = 0\nNext == x < 2 /\\ x' = x + 1 /\\ (x = 0 => (@)')",
        "",
    ),
];

/// The exit code and the distinct states of each place, for a true claim and
/// for its negation.
const ENDS: &[[(i32, u64); 2]] = &[
    [(0, 3), (12, 2)],
    [(0, 3), (0, 3)],
    [(0, 3), (0, 2)],
    [(0, 3), (0, 1)],
    [(0, 3), (13, 3)],
    [(0, 3), (12, 2)],
    [(0, 3), (0, 1)],
];

struct Run {
    exit: i32,
    distinct: Option<u64>,
    validation: String,
    message: String,
}

fn run(tag: &str, place: usize, claim: &str, compat_tlc: bool) -> Run {
    let dir = std::env::temp_dir().join(format!("dive-callbacks-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let (text, check) = PLACES[place];
    let file = dir.join("M.tla");
    let text = text.replace('@', claim);
    std::fs::write(&file, format!("{MODULE}{text}\n====\n")).expect("module");
    std::fs::write(dir.join("Inner.tla"), INNER).expect("instance");
    let config = dir.join("M.cfg");
    std::fs::write(
        &config,
        format!("INIT Init\nNEXT Next\n{check}\nCHECK_DEADLOCK FALSE\n"),
    )
    .expect("cfg");
    let request = CheckRequest {
        config: Some(config),
        file,
        workers: Some(1),
        compat_tlc,
        ..CheckRequest::default()
    };
    let report = check_file_core_opts(&request, "").expect("core runs");
    std::fs::remove_dir_all(&dir).expect("removed");
    let doc = report.to_json();
    Run {
        exit: report.exit_code_for(ExitConvention::Tlc).into(),
        distinct: doc["statistics"]["distinct"].as_u64(),
        validation: doc["counterexample"]["validation"]
            .as_str()
            .unwrap_or_default()
            .to_owned(),
        message: doc["message"].as_str().unwrap_or_default().to_owned(),
    }
}

/// `claim` holds at `x = 1`: it and its negation end as on TLC in `place`.
fn holds(tag: &str, place: usize, claim: &str) {
    for compat in [false, true] {
        for (negated, &(exit, distinct)) in ENDS[place].iter().enumerate() {
            let claim = if negated == 1 {
                format!("~({claim})")
            } else {
                claim.to_owned()
            };
            let got = run(&format!("{tag}{negated}{compat}"), place, &claim, compat);
            let at = format!("{claim} in place {place}: {}", got.message);
            assert_eq!((got.exit, got.distinct), (exit, Some(distinct)), "{at}");
            if exit != 0 {
                assert_eq!(got.validation, "valid", "{at}");
            }
        }
    }
}

/// Values at `x = 1`.
const VALUES: &[(&str, &str)] = &[
    ("MapThenSumSet(LAMBDA m : m.size, Msgs)", "5"),
    ("MapThenSumSet(LAMBDA m : 1, Msgs)", "3"),
    ("MapThenSumSet(Size, Msgs)", "5"),
    ("MapThenSumSet(LAMBDA m : m.size + x, Msgs)", "8"),
    ("MapThenSumSet(LAMBDA m : Tree(m.size), Msgs)", "10"),
    ("MapThenSumSet(LAMBDA m : Total[m.size], Msgs)", "7"),
    (
        "MapThenFoldSet(LAMBDA a, b : a + b, 0, LAMBDA e : e, LAMBDA T : CHOOSE t \\in T : TRUE, {x, 5})",
        "6",
    ),
    ("F2(Plus, {1, 5, x})", "6"),
    ("F2(+, {1, 5, x})", "6"),
    ("F2(LAMBDA a, b : a + Tree(b % 3), {1, 5, x})", "2"),
    (
        "F1(LAMBDA a : F2(LAMBDA b, c : a * b + c, {1, 2}), {1, 3, x})",
        "12",
    ),
    ("G2(Plus, {1, 5})", "14"),
    ("Outer[2]", "7"),
    ("Flat[3]", "<<1, 1, 2, 3>>"),
    (
        "{F2(LAMBDA a, b : a + b + z, {1, 5}) : z \\in 1..3}",
        "{8, 10, 12}",
    ),
    (
        "[z \\in 1..3 |-> F2(LAMBDA a, b : a + b + z, {1, z})]",
        "<<2, 7, 10>>",
    ),
    (
        "LET r[n \\in 0..3] == IF n = 0 THEN 0 ELSE F2(LAMBDA a, b : a + b + n, {n, 9}) + r[n - 1] IN r[3]",
        "45",
    ),
    ("Len(FlattenSeq(<<Down(x), <<x>>>>))", "2"),
    ("From(From(Tree(2), {3}), {1, 2})", "10"),
    ("[z \\in 1..3 |-> From(Tree(z), {z})]", "<<3, 6, 11>>"),
    (
        "LET w == Down(3) IN FlattenSeq(<<w, w>>)",
        "<<3, 2, 1, 3, 2, 1>>",
    ),
];

#[test]
fn folds_have_the_values_of_tlc() {
    for (i, (value, is)) in VALUES.iter().enumerate() {
        holds(&format!("v{i}-"), 0, &format!("({value}) = {is}"));
    }
}

#[test]
fn folds_are_checked_in_every_place() {
    for place in 1..PLACES.len() {
        for (i, claim) in [
            "\\A z \\in {1, 2} : MapThenSumSet(LAMBDA m : m.size + z, Msgs) = 5 + 3 * z",
            "Len(FlattenSeq(<<Down(x), <<x>>>>)) = 2",
        ]
        .into_iter()
        .enumerate()
        {
            holds(&format!("p{place}-{i}-"), place, claim);
        }
    }
}

/// One operator, two instances of the function that applies it.
#[test]
fn a_fold_of_an_instance_reads_its_own_substitutions() {
    // 1 + (2 + 4 + 6) + 3 * (1 + 2 + 3), and 7 + (2 + 3) + (1 + 2).
    for (i, claim) in [
        "I1!IMap(LAMBDA q : q * 3, 3) = 31",
        "I2!IMap(LAMBDA q : q, 2) = 15",
        "I1!IMap(LAMBDA q : q * 3, 3) + I2!IMap(LAMBDA q : q, 2) = 46",
        "\\A z \\in {1, 2} : I1!IMap(LAMBDA q : q * z, 3) = 13 + 6 * z",
    ]
    .into_iter()
    .enumerate()
    {
        holds(&format!("i{i}-"), 0, claim);
    }
}

/// An effect is never hidden behind the call of the function, whether it is
/// the operator's, one of its calls', an argument's or a captured value's.
#[test]
fn an_effect_is_still_refused() {
    for (i, (value, named)) in [
        (
            "F2(LAMBDA a, b : IF PrintT(a) THEN a + b ELSE 0, {1, 5})",
            "",
        ),
        (
            "F2(LAMBDA a, b : a + b + Hidden(1), {1, 5})",
            "in a plan with effects",
        ),
        ("Printed(Plus, {1, 5})", ""),
        ("Printed(LAMBDA a, b : b + b, {1, 5})", ""),
        ("From(Hidden(2), {1})", "in a plan with effects"),
    ]
    .into_iter()
    .enumerate()
    {
        for compat in [false, true] {
            let got = run(
                &format!("e{i}{compat}"),
                0,
                &format!("{value} < 99"),
                compat,
            );
            assert_eq!(got.exit, 3, "{value}: {}", got.message);
            assert!(got.message.contains(named), "{value}: {}", got.message);
        }
    }
}

/// A recursion without end in the operator, its argument or a captured value
/// ends the check.
#[test]
fn a_recursion_without_end_is_refused() {
    for (i, value) in [
        "F2(LAMBDA a, b : a + b + Loop(1), {1})",
        "Endless(Plus, {1})",
        "From(Loop(1), {1})",
    ]
    .into_iter()
    .enumerate()
    {
        for compat in [false, true] {
            let got = run(
                &format!("l{i}{compat}"),
                0,
                &format!("{value} < 99"),
                compat,
            );
            assert_eq!(got.exit, 3, "{value}: {}", got.message);
            assert!(
                got.message.contains("recursive-call depth limit"),
                "{value}: {}",
                got.message
            );
        }
    }
}
