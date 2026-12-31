//! A union of a set that stays lazy, such as `[{"a", "b"} -> 1..3]`, and an
//! element of another kind. In the default profile Core finds the violation and
//! the independent validator lists the same union, although TLC's comparison
//! cannot order a function and a string. A claim that holds has exit 0.
//! What reads a set in order, such as `SetToSeq` or `CHOOSE`, gives no result
//! where the order compares values of different kinds: the check stops with
//! an evaluation error, as in TLC (#2853).
//! `""` and `<<>>` are one value, so a set has one order whichever of them it
//! holds.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Checks `Inv == x = 1 => claim`, with `x` going from 0 to 2.
fn check(name: &str, claim: &str, exit: i32) -> TestResult {
    let output = run(name, claim, &[])?;
    assert_eq!(output.status.code(), Some(exit), "{name}: {output:?}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    let confirmed = report["counterexample"]["validation"].as_str();
    assert_eq!(
        confirmed,
        (![0, 3].contains(&exit)).then_some("valid"),
        "{name}: {report}"
    );
    Ok(())
}

/// The run of [`check`], with more arguments.
fn run(name: &str, claim: &str, args: &[&str]) -> Result<Output, Box<dyn std::error::Error>> {
    command(name, claim, "check", args)
}

/// The exit of `validate-trace` for the trace in which `claim` fails.
fn replay(name: &str, claim: &str) -> Result<Option<i32>, Box<dyn std::error::Error>> {
    let output = command(name, claim, "validate-trace", &["--trace", "trace.json"])?;
    Ok(output.status.code())
}

/// A command of dive on the model of [`check`].
fn command(
    name: &str,
    claim: &str,
    command: &str,
    args: &[&str],
) -> Result<Output, Box<dyn std::error::Error>> {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-lazy-union-kinds-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, SequencesExt, FiniteSetsExt, Functions, Bags, BagsExt, TLC, Json\nCONSTANT C\nVARIABLE x\n\
             S == [{{\"a\", \"b\"}} -> 1..3]\nT == [{{\"a\", \"b\"}} -> 1..2]\n\
             R == [a : 1..3, b : 1..3]\n\
             O == {{<<{{\"b\", 10}}, 2>>, <<{{\"a\", TRUE}}, 9>>, <<{{}}, 1>>}}\n\
             P == {{<<<<{{\"a\", TRUE}}>>, 9>>, <<{{1}}, 2>>}}\n\
             Q == {{<<1, 2>>, <<\"a\", 3>>}}\n\
             Ch(s) == CHOOSE e \\in s : TRUE\n\
             UG == INSTANCE UndirectedGraphs\n\
             A == {{[p |-> 1, q |-> 1, r |-> \"a\"], [p |-> \"a\", q |-> 2, r |-> 1]}}\n\
             B == A \\cup {{[p |-> 2, q |-> \"a\", r |-> 2]}}\n\
             F == FoldFunction(LAMBDA e, acc : acc * 10 + e, 0, [e \\in Q |-> e[2]])\n\
             Init == x = 0\nNext == x < 2 /\\ x' = x + 1\n\
             Inv == x = 1 => ({claim})\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT C = C\n",
    )?;
    fs::write(
        folder.0.join("trace.json"),
        r#"{"format": "dive-trace", "version": 1, "variables": ["x"],
            "states": [{"values": {"x": 0}}, {"values": {"x": 1}}],
            "ending": {"kind": "invariant", "name": "Inv"}}"#,
    )?;
    Ok(Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args([command, "M.tla", "--config", "M.cfg", "--output", "json"])
        .args(args)
        .output()?)
}

#[test]
fn a_violation_that_lists_the_union_is_confirmed() -> TestResult {
    for (name, claim) in [
        ("string", r#"(S \cup {"a"}) \subseteq T"#),
        ("string-first", r#"({"a"} \cup S) \subseteq T"#),
        ("boolean", r"(S \cup {TRUE}) \subseteq T"),
        ("number", r"(S \cup {x}) \subseteq T"),
        ("set", r"(S \cup {{x}}) \subseteq T"),
        ("records", r#"(R \cup {"a"}) \subseteq T"#),
        ("quantifier", r#"\A e \in S \cup {"a"} : e \in T"#),
        ("powerset", r#"(S \cup {"a"}) \in SUBSET T"#),
        ("filter", r#"{e \in S \cup {"a"} : e \in S} \subseteq T"#),
        ("difference", r#"(S \cup {"a"}) \ T = {}"#),
        ("size", r#"Cardinality(S \cup {"a"}) = 9"#),
        (
            "every-reading",
            r"IsFiniteSet([Nat -> (({x, TRUE} \X {x}) \cup ({3} \X {x}))])",
        ),
    ] {
        check(name, claim, 12)?;
    }
    Ok(())
}

#[test]
fn the_claims_that_hold_pass() -> TestResult {
    for (name, claim) in [
        ("inclusion", r#"T \subseteq (S \cup {"a"})"#),
        ("size", r#"Cardinality(S \cup {"a"}) = 10"#),
        ("quantifier", r#"\E e \in S \cup {"a"} : e = "a""#),
    ] {
        check(name, claim, 0)?;
    }
    Ok(())
}

/// Neither a claim nor its negation passes or is violated.
#[test]
fn members_of_open_size_have_no_order() -> TestResult {
    for (name, claim, exit) in [
        ("second", r#"SetToSeq(O)[2] = <<{"a", TRUE}, 9>>"#, 76),
        ("not-second", r#"SetToSeq(O)[2] # <<{"a", TRUE}, 9>>"#, 76),
        ("function-beside-set", r"SetToSeq(P)[1][2] = 9", 76),
        ("function-beside-set-length", r"Len(SetToSeq(P)) = 3", 76),
        ("choice", r"(CHOOSE e \in P : TRUE)[2] = 9", 76),
        ("no-choice", r"(CHOOSE e \in P : TRUE)[2] # 9", 76),
        ("fold", "F = 23", 76),
        ("no-fold", "F # 23", 76),
        ("domain", r"DOMAIN [e \in Q |-> e[2]] # Q", 12),
        (
            "without-a-model-value",
            r"(CHOOSE e \in P \ {<<C, 4>>} : TRUE)[2] # 9",
            76,
        ),
        (
            "without-a-model-value-violated",
            r"(CHOOSE e \in P \ {<<C, 4>>} : TRUE)[2] = 9",
            76,
        ),
    ] {
        check(name, claim, exit)?;
    }
    Ok(())
}

/// If `"a" = 1`, `{1, "a"}` is `{1}` and `{<<1, 3>>, <<"a", 2>>}` is
/// `{<<1, 3>>, <<1, 2>>}`, so an order that puts `1` before `"a"` contradicts
/// the order of the integers. TLC stops at each of these claims.
#[test]
fn an_order_that_compares_two_kinds_gives_no_result() -> TestResult {
    for (i, claim) in [
        r#"Ch({{1, "a"}, {3}}) = {3} /\ Ch({{1}, {3}}) = {1}"#,
        r#"Ch({<<1, 3>>, <<"a", 2>>}) = <<1, 3>> /\ Ch({<<1, 3>>, <<1, 2>>}) = <<1, 2>>"#,
        r#"SetToSeq({{1, "a"}, {3}})[1] = {3}"#,
        "SetToSeq(Q)[1] = <<1, 2>>",
        "FoldSet(LAMBDA e, acc : acc * 10 + e[2], 0, Q) = 23",
        r"FoldFunctionOnSet(LAMBDA e, acc : acc * 10 + e, 0, [e \in Q \cup {<<7, 7>>} |-> e[2]], Q) = 23",
        r"FoldBag(LAMBDA acc, e : acc * 10 + e[2], 0, [e \in Q |-> 1]) = 23",
        r#"Ch({[a |-> 1, b |-> 2], [a |-> "x", b |-> 2]}).a = 1"#,
        r#"Ch({{<<1, 5>>, <<2, 6>>}, {<<1, "a">>, <<2, 7>>}}) = {<<1, 5>>, <<2, 6>>}"#,
        r"(CHOOSE s \in SUBSET Q : s # {}) = {<<1, 2>>}",
        r"(CHOOSE s \in Q \X {1, 2} : TRUE)[1] = <<1, 2>>",
        r"(CHOOSE s \in [{1} -> Q] : TRUE)[1] = <<1, 2>>",
        r"(CHOOSE s \in [a : Q] : TRUE).a = <<1, 2>>",
        // TLC sorts a set before it compares sizes.
        r"Ch({Q, {}}) = {}",
        // No order of the field names avoids `1` beside `"a"` for the first
        // record and the last.
        r#"SetToSeq({[p |-> <<1, 2>>, q |-> 1], [p |-> <<1, 2>>, q |-> 2], [p |-> <<"a", 3>>, q |-> 1]})[3].q = 1"#,
        r#"ToString(Q) = "{<<1, 2>>, <<\"a\", 3>>}""#,
        r#"ToString(<<Q>>) = "<<{<<1, 2>>, <<\"a\", 3>>}>>""#,
    ]
    .iter()
    .enumerate()
    {
        check(&format!("kinds-{i}"), claim, 76)?;
        check(&format!("kinds-not-{i}"), &format!("~({claim})"), 76)?;
        let output = run(&format!("kinds-tlc-{i}"), claim, &["--compat=tlc"])?;
        assert!(
            ![Some(0), Some(4), Some(12)].contains(&output.status.code()),
            "{claim}: {output:?}"
        );
    }
    // Refused by name.
    for (name, claim) in [
        ("json", r#"ToJson(Q) = "[[1,2],[\"a\",3]]""#),
        ("large", r"(CHOOSE s \in [1..30 -> Q] : TRUE)[1] = <<1, 2>>"),
    ] {
        check(&format!("kinds-{name}"), claim, 3)?;
        check(&format!("kinds-not-{name}"), &format!("~({claim})"), 3)?;
    }
    Ok(())
}

/// An error stands inside `e = e`, and a text that `Assert` prints is no
/// evidence of where an error comes from. TLC stops at each claim.
#[test]
fn an_error_of_order_stands_beside_itself() -> TestResult {
    for (i, claim) in [
        "Ch(Q) = Ch(Q)",
        "Ch(Q)[9] = Ch(Q)[9]",
        r"<<Ch(Q), 1 \div 0>> = <<Ch(Q), 1 \div 0>>",
        "<<Ch(Q), Head(<<>>)>> = <<Ch(Q), Head(<<>>)>>",
        "SetToSeq(Q) = SetToSeq(Q)",
        "ToString(Q) = ToString(Q)",
        r#"LET E == Assert(FALSE, "the order of a set needs a comparison of values of different kinds, which TLA+ does not give") IN E = E"#,
    ]
    .iter()
    .enumerate()
    {
        check(&format!("itself-{i}"), claim, 76)?;
        check(&format!("itself-not-{i}"), &format!("~({claim})"), 76)?;
    }
    Ok(())
}

/// One order of the names must serve the whole set. Each two records of `B`
/// have a field that avoids `1` beside `"a"`, and no field does for all three.
/// TLC stops at each claim.
#[test]
fn one_order_of_the_names_serves_the_whole_set() -> TestResult {
    for (i, claim) in [
        "SetToSeq(B)[1].p = 1",
        "Ch(B).p = 1",
        r#"ToString(<<A, B>>) # """#,
        // `A` needs `q` first, and the other set `p` or `r`.
        r#"Ch({A, {[p |-> 1, q |-> "a", r |-> 1], [p |-> 2, q |-> 1, r |-> 2]}}) = A"#,
        "Ch({<<B>>, <<{1}>>}) = <<B>>",
        "Ch({[e \\in B |-> 0], [e \\in B |-> 1]})[Ch(A)] = 0",
    ]
    .iter()
    .enumerate()
    {
        check(&format!("whole-{i}"), claim, 76)?;
        check(&format!("whole-not-{i}"), &format!("~({claim})"), 76)?;
    }
    Ok(())
}

/// `AntiFunction` gives the first of the arguments that a function maps to one
/// value, so those need an order, and others do not.
#[test]
fn the_first_of_several_arguments_needs_an_order() -> TestResult {
    for (i, (claim, exit)) in [
        (r"AntiFunction([e \in Q |-> 0])[0] = <<1, 2>>", 76),
        (r"AntiFunction([e \in Q |-> 0])[0] # <<1, 2>>", 76),
        (r"AntiFunction([e \in Q |-> e[2]])[2] = <<1, 2>>", 0),
        (r"AntiFunction([e \in Q |-> e[2]])[2] # <<1, 2>>", 12),
    ]
    .iter()
    .enumerate()
    {
        check(&format!("preimage-{i}"), claim, *exit)?;
    }
    Ok(())
}

/// The order needs no comparison of two kinds: a value of one kind, a size or
/// a model value decides, or one element satisfies the predicate.
#[test]
fn an_order_within_one_kind_gives_a_result() -> TestResult {
    for (i, claim) in [
        r#"Ch({<<1, "a">>, <<2, 3>>}) = <<1, "a">>"#,
        r#"Ch({<<1>>, <<"a", 2>>}) = <<1>>"#,
        r#"Ch({{1, 2}, {"a"}}) = {"a"}"#,
        // The size of a set decides, whatever its element is.
        r#"Ch({{{1, "a"}}, {}}) = {}"#,
        r#"SetToSeq({{{1, "a"}}, {}})[1] = {}"#,
        r#"SetToSeq({1, "a"} \X {}) = <<>>"#,
        r"Ch({C, 1}) = C",
        r#"Ch({<<"a">>, <<C>>}) = <<C>>"#,
        r"Ch({<<C, 1>>, <<C, 2>>}) = <<C, 1>>",
        r#"Ch({"a", ""}) = """#,
        "Ch({<<1>>, <<>>}) = <<>>",
        r#"(CHOOSE e \in {{1, "a"}, {3}} : 3 \in e /\ Cardinality(e) = 1) = {3}"#,
        r"(CHOOSE e \in Q \cup {<<1, 1>>} : e[2] < 3) = <<1, 1>>",
        r"(CHOOSE e \in Q : e[2] = 3)[2] = 3",
        r"(CHOOSE s \in Q \X {1, 2} : s[1][2] = 3)[2] = 1",
        r#"FoldSet(LAMBDA e, acc : acc * 10 + e[1], 0, {<<2, 3>>, <<1, "a">>}) = 12"#,
        r#"SetToSeq({<<2, 3>>, <<1, "a">>})[1] = <<1, "a">>"#,
    ]
    .iter()
    .enumerate()
    {
        check(&format!("kind-{i}"), claim, 0)?;
        check(&format!("kind-not-{i}"), &format!("~({claim})"), 12)?;
    }
    Ok(())
}

/// An operator that builds a function or a set of its own from the elements
/// needs no order between them, in the search and in the replay alike. TLC
/// stops with exit 76 at every claim but the one with a single update.
#[test]
fn an_operator_builds_its_result_from_values_of_different_kinds() -> TestResult {
    let p = "<<1, 2>>";
    let q = r#"<<"a", 3>>"#;
    for (i, claim) in [
        "SetToBag(Q)[PP] = 1",
        "SetToBag({PP}) (+) SetToBag({QQ}) = SetToBag(Q)",
        "SetToBag(Q) (-) SetToBag({<<5, 5>>}) = SetToBag(Q)",
        "BagUnion({SetToBag({PP}), SetToBag({QQ})}) = SetToBag(Q)",
        "BagOfAll(LAMBDA e : e, SetToBag(Q)) = SetToBag(Q)",
        "UG!ConnectedComponents([node |-> Q, edge |-> {}]) = {{QQ}, {PP}}",
        "UG!ConnectedComponents([node |-> Q, edge |-> {Q}]) = {Q}",
        r"UG!AreConnectedIn(PP, QQ, [node |-> Q, edge |-> {Q}])",
        r"[[e \in Q |-> 1] EXCEPT ![PP] = 5][PP] = 5",
        r"[[e \in Q |-> 1] EXCEPT ![PP] = 5, ![QQ] = 6] = [e \in Q |-> IF e = PP THEN 5 ELSE 6]",
    ]
    .iter()
    .enumerate()
    {
        let claim = claim.replace("PP", p).replace("QQ", q);
        check(&format!("builds-{i}"), &claim, 0)?;
        check(&format!("builds-not-{i}"), &format!("~({claim})"), 12)?;
    }
    Ok(())
}

/// A state holds such a bag. The report's trace, read back, is confirmed.
#[test]
fn a_trace_whose_state_holds_a_bag_of_values_of_different_kinds_is_read_back() -> TestResult {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-lazy-union-kinds-state-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        "---- MODULE M ----\nEXTENDS Integers, Bags\nVARIABLE y\n\
         Init == y = SetToBag({<<1, 2>>, <<\"a\", 3>>})\n\
         Next == y' = [y EXCEPT ![<<\"a\", 3>>] = @ + 1]\n\
         Inv == y[<<\"a\", 3>>] < 3\n====\n",
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )?;
    let dive = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder.0)
            .env_remove("DIVE_COMPAT")
            .args(args)
            .args(["--config", "M.cfg", "--output", "json"])
            .output()
    };
    let found = dive(&["check", "M.tla"])?;
    assert_eq!(found.status.code(), Some(12), "{found:?}");
    let report: serde_json::Value = serde_json::from_slice(&found.stdout)?;
    let trace = serde_json::to_vec(&report["counterexample"]["trace"])?;
    fs::write(folder.0.join("trace.json"), trace)?;
    let read = dive(&["validate-trace", "M.tla", "--trace", "trace.json"])?;
    assert_eq!(read.status.code(), Some(0), "{read:?}");
    Ok(())
}

/// Only an order that reads `zq` before `ap` sorts these records, and dive's
/// order of the names reads `ap` first and puts `1` before `"a"`. TLC takes
/// `zq` first, as the module does, and gives the record with `zq = 1`, so an
/// answer in dive's order would be the opposite. Each claim that TLC passes
/// comes first; it is refused by name, and so is its negation.
#[test]
fn an_order_that_only_other_names_give_is_refused() -> TestResult {
    let two = r#"[zq |-> 2, ap |-> 1], [zq |-> 1, ap |-> "a"]"#;
    for (i, claim) in [
        "Ch({TWO}).zq = 1",
        "Ch({TWO}).zq # 2",
        r"(CHOOSE e \in {TWO, [zq |-> 3, ap |-> 2]} : e.zq < 3).zq = 1",
        "SetToSeq({TWO})[1].zq = 1",
        "FoldSet(LAMBDA e, acc : acc * 10 + e.zq, 0, {TWO}) = 12",
        r"FoldFunction(LAMBDA e, acc : acc * 10 + e, 0, [e \in {TWO} |-> e.zq]) = 12",
        r"FoldFunctionOnSet(LAMBDA e, acc : acc * 10 + e, 0, [e \in {TWO} |-> e.zq], {TWO}) = 12",
        r"FoldBag(LAMBDA acc, e : acc * 10 + e.zq, 0, [e \in {TWO} |-> 1]) = 12",
        r"AntiFunction([e \in {TWO} |-> 0])[0].zq = 1",
        r#"ToString({TWO}) # """#,
        r#"ToJson({TWO}) # """#,
        r"Ch({<<e, e.zq + 4>> : e \in {TWO}})[2] = 5",
        "Ch({{TWO}, {}}) = {}",
    ]
    .iter()
    .enumerate()
    {
        let claim = claim.replace("TWO", two);
        check(&format!("names-{i}"), &claim, 3)?;
        check(&format!("names-not-{i}"), &format!("~({claim})"), 3)?;
        assert_eq!(
            replay(&format!("names-replay-{i}"), &claim)?,
            Some(3),
            "{claim}"
        );
    }
    // One element satisfies the predicate, or a function's argument is alone.
    for (i, claim) in [
        r"(CHOOSE e \in {TWO} : e.zq = 2).ap = 1",
        r"AntiFunction([e \in {TWO} |-> e.zq])[2].ap = 1",
        r"\A e \in {TWO} : e.zq < 3",
    ]
    .iter()
    .enumerate()
    {
        let claim = claim.replace("TWO", two);
        check(&format!("names-one-{i}"), &claim, 0)?;
        check(&format!("names-one-not-{i}"), &format!("~({claim})"), 12)?;
    }
    Ok(())
}

/// `Q \cup P` has no order, but the elements that satisfy the predicate, the
/// model values, have one. A `SYMMETRY` of them would hide the state where the
/// claim fails, so the check runs without it.
#[test]
fn a_choice_among_permuted_values_in_a_mixed_set_ends_the_reduction() -> TestResult {
    for (i, claim) in ["y # Pick", "y = Pick"].iter().enumerate() {
        let folder = Folder(std::env::temp_dir().join(format!(
            "dive-lazy-union-kinds-permuted-{i}-{}",
            std::process::id()
        )));
        fs::create_dir_all(&folder.0)?;
        fs::write(
            folder.0.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers, TLC\nCONSTANT P\nVARIABLE y\n\
                 Q == {{<<1, 2>>, <<\"a\", 3>>}}\n\
                 Pick == CHOOSE e \\in Q \\cup P : e \\in P\n\
                 Sym == Permutations(P)\n\
                 Init == y \\in P\nNext == UNCHANGED y\nInv == {claim}\n====\n"
            ),
        )?;
        fs::write(
            folder.0.join("M.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCONSTANT P = {m1, m2}\n",
        )?;
        let output = Command::new(env!("CARGO_BIN_EXE_dive"))
            .current_dir(&folder.0)
            .env_remove("DIVE_COMPAT")
            .args(["check", "M.tla", "--config", "M.cfg", "--output", "json"])
            .output()?;
        assert_eq!(output.status.code(), Some(12), "{claim}: {output:?}");
    }
    Ok(())
}

/// `{"", "a"} = {<<>>, "a"}`, so what reads their elements in order gives one
/// value. A violated negation shows that independent validation agrees.
#[test]
fn a_set_has_one_order_whichever_form_of_the_empty_sequence_it_holds() -> TestResult {
    let pairs = [
        (r#"{"", "a"}"#, r#"{<<>>, "a"}"#),
        (r#"{"", "b", "a"}"#, r#"{"b", "a", <<>>}"#),
        (r#"{<<"", 1>>, <<"a", 0>>}"#, r#"{<<"a", 0>>, <<<<>>, 1>>}"#),
        (r#"{<<"", 2>>, <<<<>>, 1>>}"#, r#"{<<<<>>, 2>>, <<"", 1>>}"#),
        (r#"{{"", "b"}, {"a", "b"}}"#, r#"{{"a", "b"}, {<<>>, "b"}}"#),
    ];
    for (i, (a, b)) in pairs.iter().enumerate() {
        for (reads, equal) in [
            (
                "choose",
                format!(r"(CHOOSE e \in {a} : TRUE) = (CHOOSE e \in {b} : TRUE)"),
            ),
            ("sequence", format!("SetToSeq({a}) = SetToSeq({b})")),
            (
                "subset",
                format!("SetToSeq(SUBSET {a}) = SetToSeq(SUBSET {b})"),
            ),
            (
                "fold",
                format!(
                    r"LET G(s) == FoldFunction(LAMBDA e, acc : <<e, acc>>, 0, [k \in s |-> k]) IN G({a}) = G({b})"
                ),
            ),
        ] {
            check(&format!("empty-{reads}-{i}"), &equal, 0)?;
            check(
                &format!("empty-not-{reads}-{i}"),
                &format!("~({equal})"),
                12,
            )?;
        }
    }
    Ok(())
}

/// `<<>>` stands among the strings of a set, and is still told from them:
/// `{"", <<>>, "a"}` has two elements.
#[test]
fn the_empty_sequence_among_strings_is_one_element_with_the_empty_string() -> TestResult {
    for (i, (claim, exit)) in [
        (r#"Cardinality({<<>>, "a", ""}) = 2"#, 0),
        (r#"Cardinality({<<>>, "a", ""}) # 2"#, 12),
        (r#"{"", "a", <<>>} = {<<>>, "a"}"#, 0),
        (r#"{"", "a", <<>>} # {"", "a"}"#, 12),
        (r#""" \in {<<>>, "a", "b"}"#, 0),
        (r#"<<>> \notin {"", "a", "b"}"#, 12),
        (r#""c" \in {"", <<>>, "a"}"#, 12),
        (r#"Cardinality({"", "a"} \cup {<<>>, "b"}) = 3"#, 0),
        (r#"{<<>>, "a"} \cap {"", "b"} # {""}"#, 12),
        (r#"{<<>>, "a"} \subseteq {"", "a"}"#, 0),
    ]
    .iter()
    .enumerate()
    {
        check(&format!("among-{i}"), claim, *exit)?;
    }
    Ok(())
}

/// An equality that TLA+ leaves open is the same one with `""` and with `<<>>`,
/// so both sides of these equations change together, and the search and
/// independent validation agree on them.
#[test]
fn an_open_equality_is_one_for_both_forms_of_the_empty_sequence() -> TestResult {
    for (i, (a, b)) in [
        (
            r#"("a" \in {{1}, {"", 1}})"#,
            r#"("a" \in {{<<>>, 1}, {1}})"#,
        ),
        (
            r#"({<<>>, <<1>>} \subseteq {"", {1}, 1})"#,
            r#"({<<1>>, ""} \subseteq {"", {1}, 1})"#,
        ),
        (r#"("" = 1)"#, "(<<>> = 1)"),
        // No set is its own member, so neither form is in these sets.
        (r#"("" \in {"B", {""}})"#, r#"("" \in {{<<>>}, "B"})"#),
        (r#"({"", 1} = {1})"#, "({<<>>, 1} = {1})"),
    ]
    .iter()
    .enumerate()
    {
        check(&format!("open-{i}"), &format!("{a} = {b}"), 0)?;
        check(&format!("open-not-{i}"), &format!("~({a} = {b})"), 12)?;
    }
    // A string and a set have no order.
    let claim = r#"SetToSeq({"", {""}}) = SetToSeq({{<<>>}, <<>>})"#;
    check("open-order", claim, 76)?;
    check("open-order-not", &format!("~({claim})"), 76)
}

/// The exit code for `x = <<>>` and a step to `<<S>>` for each `S` in
/// `domain`, with `rest` as another disjunct of `Next`, and whether the
/// counterexample is confirmed.
fn step(
    name: &str,
    domain: &str,
    rest: &str,
    inv: &str,
) -> Result<(Option<i32>, bool), Box<dyn std::error::Error>> {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-lazy-union-kinds-{name}-{}",
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<>>\n\
             Next == (\\E S \\in {domain} : x = <<>> /\\ x' = <<S>>) \\/ ({rest})\nInv == {inv}\n====\n"
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--output", "json"])
        .output()?;
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    let valid = report["counterexample"]["validation"] == "valid";
    Ok((output.status.code(), valid))
}

/// `Next` draws from a powerset and a value of another kind, and fails in a
/// later state. The validator lists the domain as Core does (#2916).
#[test]
fn an_error_after_a_step_from_a_mixed_domain_is_confirmed() -> TestResult {
    for (name, domain, value) in [
        ("number", r"(SUBSET {1}) \cup {0}", "0"),
        ("number-first", r"{0} \cup SUBSET {1}", "0"),
        ("tuple", r"(SUBSET {1}) \cup {<<>>}", "<<>>"),
        ("minus-left", r"((SUBSET {1}) \ {{}}) \cup {<<>>}", "<<>>"),
        ("nested", r"((SUBSET {1}) \cup {0}) \cup {<<5>>}", "0"),
        ("union", r"UNION {SUBSET {1}, {0}}", "0"),
        (
            "union-of-union",
            r"UNION {(SUBSET {1}) \cup {0}, {<<5>>}}",
            "0",
        ),
        (
            "union-of-powersets",
            r"UNION {(SUBSET {<<>>}) \cup (SUBSET {1}), SUBSET {2}}",
            "0",
        ),
        ("union-of-one", r"UNION {(SUBSET {1}) \cup {0}}", "0"),
        ("filter", r"{s \in (SUBSET {1}) \cup {0} : TRUE}", "0"),
    ] {
        let rest = format!(r"x # <<>> /\ Head(x) # {value} /\ x' = <<>>");
        let found = step(name, domain, &rest, "TRUE")?;
        assert_eq!(found, (Some(75), true), "{domain}");
        // Without the comparison, every step is one in each reading.
        let rest = r"x # <<>> /\ x' = <<>>";
        let inv = format!("Len(x) < 2 /\\ {domain} # {{}}");
        assert_eq!(
            step(name, domain, rest, &inv)?,
            (Some(0), false),
            "{domain}"
        );
        let found = step(name, domain, rest, "x = <<>>")?;
        assert_eq!(found, (Some(12), true), "{domain}");
    }
    // Whether 0 is an element depends on `0 = {1}`.
    let domain = r"((SUBSET {1}) \cup {0}) \ {{1}}";
    let found = step("open", domain, r"x # <<>> /\ x' = <<>>", "TRUE")?;
    assert!(matches!(found, (Some(3 | 75), _)), "{found:?}");
    // The initial state violates the invariant before any step.
    let domain = r#"({"a", {1}} \cap UNION {{1} \X {2, 3}, {"a", 1}})"#;
    let found = step("open-later", domain, "FALSE", "x # <<>>")?;
    assert_eq!(found, (Some(12), true), "{domain}");
    Ok(())
}
