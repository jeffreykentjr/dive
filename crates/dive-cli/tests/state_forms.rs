//! Forms that Core evaluates in a state: each claim holds in every state, and
//! its opposite is violated with a trace that the replay confirms, wherever
//! the claim stands and in both profiles.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

type TestResult = Result<(), Box<dyn std::error::Error>>;

const PROFILES: [&str; 2] = ["dive", "tlc"];

/// The exit code, in TLC's numbering, and the JSON report of `dive check`.
fn check(
    name: &str,
    module: &str,
    config: &str,
    profile: &str,
) -> Result<(Option<i32>, String), Box<dyn std::error::Error>> {
    let folder = Folder(
        std::env::temp_dir().join(format!("dive-state-forms-{name}-{}", std::process::id())),
    );
    fs::create_dir_all(&folder.0)?;
    fs::write(folder.0.join("M.tla"), module)?;
    fs::write(folder.0.join("M.cfg"), config)?;
    let output = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--workers", "1", "--output", "json"])
        .args(["--exit-codes", "tlc", "--compat", profile])
        .output()?;
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    Ok((output.status.code(), text))
}

/// The value of a number in the report.
fn number(report: &str, key: &str) -> Option<u64> {
    let (_, rest) = report.split_once(&format!("\"{key}\":"))?;
    let rest = rest.trim_start();
    rest[..rest.find(|c: char| !c.is_ascii_digit())?]
        .parse()
        .ok()
}

/// Where a claim stands, and the exit code and distinct states of a claim that
/// is false in every state. `x` takes the values 0, 1 and 2.
const PLACES: [(&str, i32, u64); 6] = [
    ("Inv", 12, 1),
    ("Init", 0, 0),
    ("Guard", 0, 1),
    ("Constraint", 0, 0),
    ("Action", 13, 2),
    ("Enabled", 12, 1),
];

/// Checks each claim, which holds in every state, and its opposite.
fn hold(
    name: &str,
    extends: &str,
    definitions: &str,
    profiles: &[&str],
    claims: &[&str],
) -> TestResult {
    for claim in claims {
        for (place, code, distinct) in PLACES {
            for opposite in [false, true] {
                let claim = if opposite {
                    format!("~({claim})")
                } else {
                    format!("({claim})")
                };
                let at = |here: &str| if here == place { &*claim } else { "TRUE" };
                let module = format!(
                    "---- MODULE M ----\nEXTENDS Integers, {extends}\nVARIABLE x\n{definitions}\n\
                     Init == x = 0 /\\ {}\nNext == x < 2 /\\ {} /\\ x' = x + 1\n\
                     Inv == {} /\\ ENABLED (x < 3 /\\ {} /\\ x' = x + 1)\n\
                     Constraint == {}\nAction == [][{}]_x\n\
                     Spec == Init /\\ [][Next]_x\n====\n",
                    at("Init"),
                    at("Guard"),
                    at("Inv"),
                    at("Enabled"),
                    at("Constraint"),
                    at("Action"),
                );
                let config = "SPECIFICATION Spec\nINVARIANT Inv\nCONSTRAINT Constraint\n\
                              PROPERTY Action\nCHECK_DEADLOCK FALSE\n";
                let expected = if opposite { (code, distinct) } else { (0, 3) };
                for profile in profiles {
                    let (exit, report) = check(name, &module, config, profile)?;
                    assert_eq!(
                        (exit, number(&report, "distinct")),
                        (Some(expected.0), Some(expected.1)),
                        "{claim} in {place}, {profile}: {report}"
                    );
                    assert!(
                        !report.contains("not independently validated"),
                        "{claim} in {place}, {profile}: {report}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// Checks that the invariant ends with `exit` and a report that names
/// `reason`.
fn ends(
    name: &str,
    extends: &str,
    profile: &str,
    inv: &str,
    exit: i32,
    reason: &str,
) -> TestResult {
    let module = format!(
        "---- MODULE M ----\nEXTENDS Integers, {extends}\nVARIABLE x\nInit == x = 0\n\
         Next == x < 2 /\\ x' = x + 1\nInv == {inv}\n====\n"
    );
    let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (code, report) = check(name, &module, config, profile)?;
    assert_eq!(code, Some(exit), "{inv}, {profile}: {report}");
    assert!(report.contains(reason), "{inv}, {profile}: {report}");
    Ok(())
}

#[test]
fn strings_are_joined_and_cut() -> TestResult {
    let extends = "Sequences, TLC";
    // Under TLC's string order a string that the module does not write is
    // refused by name, so these results are all in the module.
    hold(
        "joins",
        extends,
        "",
        &PROFILES,
        &[
            r#""n" \o ToString(x) \in {"n0", "n1", "n2"} /\ "0" # "1" /\ "2" # "" "#,
            r#""n" \o (IF x = 0 THEN "a" ELSE "b") = (IF x = 0 THEN "na" ELSE "nb")"#,
            r#"Tail(IF x = 0 THEN "abc" ELSE "xbc") = "bc""#,
            r#"SubSeq("abc", 1, x) = (<<"", "a", "ab">>)[x + 1]"#,
            r#"SubSeq("abc", x + 2, x + 1) = """#,
        ],
    )?;
    hold(
        "runtime-joins",
        extends,
        r#"RECURSIVE Rep(_)
Rep(n) == IF n = 0 THEN "" ELSE "ab" \o Rep(n - 1)"#,
        &["dive"],
        &[
            r#"Len("a" \o ToString(x) \o "b") = 3"#,
            r#"Rep(x + 1) = Rep(x) \o "ab""#,
            r#"[a0 |-> 0, a1 |-> 1, a2 |-> 2]["a" \o ToString(x)] = x"#,
            // Characters are counted in UTF-16 units, as in TLC.
            "SubSeq(\"\u{1f600}\" \\o ToString(x), 1, 2) = \"\u{1f600}\"",
        ],
    )
}

#[test]
fn a_joined_string_is_stored() -> TestResult {
    for (inv, exit) in [(r#"x \in {"n0", "n0a"}"#, 0), (r#"x # "n0a""#, 12)] {
        let module = format!(
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE x\nInit == x = \"n\" \\o \"0\"\n\
             Next == x = \"n0\" /\\ x' = x \\o \"a\"\nInv == {inv}\n====\n"
        );
        let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        for profile in PROFILES {
            let (code, report) = check("stored", &module, config, profile)?;
            assert_eq!(code, Some(exit), "{inv}, {profile}: {report}");
            assert_eq!(number(&report, "distinct"), Some(2), "{report}");
        }
    }
    Ok(())
}

#[test]
fn a_string_is_not_a_tuple() -> TestResult {
    for profile in PROFILES {
        for inv in [
            r#"(IF x = 0 THEN "a" ELSE "b") \o <<x>> = <<>>"#,
            r#"<<x>> \o (IF x = 0 THEN "a" ELSE "b") = <<>>"#,
            r#"Head(IF x = 0 THEN "a" ELSE "b") = "a""#,
            r#"Append(IF x = 0 THEN "a" ELSE "b", "c") = "ac""#,
            r#"(IF x = 0 THEN "a" ELSE "b")[1] = "a""#,
            r#"Tail(IF x = 0 THEN "" ELSE "b") = """#,
            r#"SubSeq(IF x = 0 THEN "a" ELSE "b", 0, 1) = "a""#,
            r#"SubSeq(IF x = 0 THEN "a" ELSE "b", 1, 2) = "a""#,
        ] {
            ends("not-a-tuple", "Sequences", profile, inv, 75, "")?;
        }
    }
    // TLC keeps half of the character here.
    ends(
        "half",
        "Sequences, TLC",
        "dive",
        "Tail(\"\u{1f600}\" \\o ToString(x)) = \"\"",
        3,
        "ends inside a character",
    )
}

#[test]
fn tlc_eval_gives_its_argument() -> TestResult {
    hold(
        "tlc-eval",
        "Sequences, FiniteSets, TLC",
        "Ev(v) == TLCEval({v})",
        &PROFILES,
        &[
            r"LET s == TLCEval([i \in 1..3 |-> i + x]) IN s[2] = x + 2",
            "TLCEval({x, 5}) = {5, x}",
            r"TLCEval({i \in 0..9 : i % 2 = x % 2}) = {i \in 0..9 : (i + x) % 2 = 0}",
            "Cardinality(TLCEval(SUBSET (0..x))) = 2^(x + 1)",
            r"\A f \in TLCEval([0..x -> 0..1]) : f[x] < 2",
            r"x \in TLCEval(Nat) /\ -1 \notin TLCEval(Nat)",
            "Ev(x) = {x}",
        ],
    )?;
    // The parts of a set that TLA+ does not compare need no comparison here.
    hold(
        "tlc-eval-mixed",
        "TLC",
        "",
        &["dive"],
        &[
            r#"TLCEval({x, "a"}) = {"a", x}"#,
            r#"x \in TLCEval({x, "a"})"#,
            r#"TLCEval(x = "a") \/ x < 3"#,
        ],
    )?;
    for profile in PROFILES {
        for inv in [
            r"TLCEval(1 \div x) = 1",
            r"TLCEval([i \in 0..2 |-> 6 \div i])[x + 1] > 0",
            r"{x} \in TLCEval(SUBSET Nat)",
        ] {
            ends("tlc-eval-errors", "TLC", profile, inv, 75, "")?;
        }
    }
    Ok(())
}

#[test]
fn a_recursive_function_takes_several_arguments() -> TestResult {
    hold(
        "recursive-functions",
        "Sequences",
        r"P[i \in 0..4, j \in 0..4] ==
  IF j = 0 \/ i = j THEN 1 ELSE IF j > i THEN 0 ELSE P[i - 1, j - 1] + P[i - 1, j]
Grid[a, b \in 0..2] == IF a = 0 THEN b ELSE Grid[a - 1, b] + 1
Pat[<<a, b>> \in (0..3) \X (0..3)] == IF a = 0 THEN b ELSE Pat[<<a - 1, b>>] + 1
Mix[k \in 0..3, <<a, b>> \in (0..3) \X (0..3)] == IF k = 0 THEN a - b ELSE Mix[k - 1, <<b, a>>]
Gcd[a \in Nat, b \in Nat] == IF b = 0 THEN a ELSE Gcd[b, a % b]",
        &PROFILES,
        &[
            "P[4, x] = (<<1, 4, 6>>)[x + 1]",
            "Grid[x, 1] = x + 1",
            "LET t == <<x, 1>> IN Grid[t] = x + 1",
            "Pat[<<x, 1>>] = x + 1",
            "Mix[x, <<3, 1>>] = (IF x = 1 THEN -2 ELSE 2)",
            "Gcd[2 * x + 2, 2] = 2",
            r"LET g[a \in 0..2, b \in 0..2] == IF a = 0 THEN b ELSE g[a - 1, b] + 1 IN g[x, 1] = x + 1",
            r"\A y \in 0..2 :
                LET h[a \in 0..2, b \in 0..2] == IF a = 0 THEN b + y ELSE h[a - 1, b] + x
                IN h[2, 1] = 1 + y + 2 * x",
        ],
    )?;
    // The replay prints no domain of such a function, so it refuses what it
    // cannot confirm. TLA+ leaves open whether a number is a pair.
    for (arg, dive, tlc) in [
        (
            "x + 3, 1",
            (3, "outside its domain"),
            (3, "outside its domain"),
        ),
        (
            "1, x + 3",
            (3, "outside its domain"),
            (3, "outside its domain"),
        ),
        ("x", (3, "TLA+ does not say which"), (75, "")),
        ("<<x, 1, 2>>", (3, "wrong length"), (3, "wrong length")),
    ] {
        let inv = format!(
            r"(LET g[a \in 0..2, b \in 0..2] == IF a = 0 THEN b ELSE g[a - 1, b] IN g[{arg}]) = 1"
        );
        for (profile, (exit, reason)) in PROFILES.into_iter().zip([dive, tlc]) {
            ends("recursive-domain", "Sequences", profile, &inv, exit, reason)?;
        }
    }
    Ok(())
}

#[test]
fn a_recursive_function_of_several_arguments_is_a_value() -> TestResult {
    // Two and three arguments, a pattern, and a pattern beside
    // another bound; at top level, over outer variables, and in an instance.
    let arguments = [
        (
            r"a, b \in 0..1",
            "a - 1, b",
            r"(0..1) \X (0..1)",
            "1, 1",
            "<<5, 1>>",
        ),
        (
            "a \\in 0..1, b \\in 0..1, c \\in {7}",
            "a - 1, b, c",
            r"(0..1) \X (0..1) \X {7}",
            "1, 1, 7",
            "<<5, 1, 7>>",
        ),
        (
            r"<<a, b>> \in (0..1) \X (0..1)",
            "<<a - 1, b>>",
            r"(0..1) \X (0..1)",
            "<<1, 1>>",
            "<<5, 1>>",
        ),
        (
            r"<<a, b>> \in (0..1) \X (0..1), c \in {7}",
            "<<a - 1, b>>, c",
            r"((0..1) \X (0..1)) \X {7}",
            "<<1, 1>>, 7",
            "<<<<5, 1>>, 7>>",
        ),
    ];
    for (bounds, call, domain, key, other) in arguments {
        let body = |name: &str, more: &str| {
            format!("{name}[{bounds}] == IF a = 0 THEN b + {more} ELSE {name}[{call}] + 1")
        };
        let definitions = format!(
            "---- MODULE In ----\nEXTENDS Integers\nVARIABLE v\n{}\n====\n\
             I == INSTANCE In WITH v <- x\n{}\nAt(f) == f[{key}]\nDom(f) == DOMAIN f",
            body("V", "v"),
            body("W", "0"),
        );
        let local = body("w", "x");
        let mut claims = Vec::new();
        for (name, more) in [("W", "0"), ("I!V", "x"), ("w", "x")] {
            for claim in [
                format!("DOMAIN {name} = {domain} /\\ x < 3"),
                format!("{name} = [{bounds} |-> a + b + {more}] /\\ x < 3"),
                format!(
                    "[{name} EXCEPT ![{}] = 9][{key}] = 2 + {more} + 0 * x",
                    key.replace('1', "0")
                ),
                format!(
                    "(({name} @@ ({other} :> 1))[{other}] = 1) /\\ At({name}) = 2 + {more} + 0 * x"
                ),
                format!("Dom({name} @@ ({other} :> 1)) = {{{other}}} \\cup Dom({name}) /\\ x < 3"),
            ] {
                claims.push(if name == "w" {
                    format!("LET {local} IN {claim}")
                } else {
                    claim
                });
            }
        }
        let claims: Vec<&str> = claims.iter().map(String::as_str).collect();
        hold(
            "recursive-values",
            "Sequences, TLC",
            &definitions,
            &PROFILES,
            &claims,
        )?;
    }
    Ok(())
}

#[test]
fn a_function_mixes_a_tuple_pattern_with_other_bounds() -> TestResult {
    hold(
        "mixed-bounds",
        "Sequences",
        r"F == [a \in 0..2, <<b, c>> \in (0..1) \X (0..1) |-> a + b + c]
G(d) == [<<b, c>> \in {<<0, 1>>, <<d, 5>>}, a, e \in 0..2, <<f>> \in {<<7>>} |-> <<b, c, a, e, f>>]",
        &PROFILES,
        &[
            "F[x, <<1, 0>>] = x + 1",
            r"x < 3 /\ DOMAIN F = (0..2) \X ((0..1) \X (0..1))",
            "G(x)[<<x, 5>>, 1, 2, <<7>>] = <<x, 5, 1, 2, 7>>",
            r"\A p \in DOMAIN F : F[p] + x = p[1] + p[2][1] + p[2][2] + x",
            "[F EXCEPT ![x, <<0, 0>>] = 9][x, <<0, 0>>] = 9",
        ],
    )
}

#[test]
fn k_subset_gives_the_subsets_of_one_size() -> TestResult {
    let extends = "FiniteSets, FiniteSetsExt";
    hold(
        "k-subset",
        extends,
        "",
        &PROFILES,
        &[
            r"\A s \in kSubset(2, {x, 5, 6}) : Cardinality(s) = 2",
            "kSubset(2, {x, 5, 6}) = {{x, 5}, {5, 6}, {6, x}}",
            r"\A k \in -1..4 : kSubset(k, {x, 5, 6}) = {s \in SUBSET {x, 5, 6} : Cardinality(s) = k}",
            r"Cardinality(kSubset(2, 0..x + 3)) = ((x + 4) * (x + 3)) \div 2",
            r"x < 3 /\ Cardinality(kSubset(0, Nat)) = 1 /\ kSubset(-1, Nat) = {}",
        ],
    )?;
    for profile in PROFILES {
        for inv in [
            "kSubset({x}, {1}) = {}",
            "kSubset(1, x) = {}",
            "kSubset(-1, x) = {}",
        ] {
            ends("k-subset-errors", extends, profile, inv, 75, "")?;
        }
        for inv in [
            r"\A s \in kSubset(1, Nat) : x \in s",
            "Cardinality(kSubset(20, 1..40)) = x",
            // Few subsets, but each with almost all elements.
            "Cardinality(kSubset(4999, 1..5000)) = x",
        ] {
            ends("k-subset-refused", extends, profile, inv, 3, "kSubset")?;
        }
    }
    // D-092: TLC gives the text of a definition here.
    hold(
        "k-subset-text",
        "Sequences, TLC, FiniteSets, FiniteSetsExt",
        "",
        &["dive"],
        &[r#"SubSeq(ToString(kSubset(2, {2 * i : i \in 0..(x + 12)})), 1, 9) = "{{0, 2}, ""#],
    )?;
    Ok(())
}

#[test]
fn a_fold_takes_each_element_of_a_union_once() -> TestResult {
    hold(
        "union-folds",
        "FiniteSets, FiniteSetsExt, Functions",
        r"Nodes == 1..3
Quorums == {q \in SUBSET Nodes : Cardinality(q) = 2}",
        &PROFILES,
        &[
            "SumSet(UNION {0..2, {0, x}}) = 3",
            r"FoldSet(LAMBDA a, b : a + b, x, UNION Quorums) = 6 + x",
            r"SumSet(UNION {s \in SUBSET {1, x} : s # {}}) = (IF x = 1 THEN 1 ELSE 1 + x)",
            r"SumFunctionOnSet([i \in 0..3 |-> i + x], UNION {0..2, {1, x}}) = 3 + 3 * x",
        ],
    )?;
    // The same without the state. Under `--compat=tlc` the replay refuses a
    // set that TLC visits in the order of its members.
    for (inv, exits) in [("= 3", [0, 3]), ("# 3", [151, 3])] {
        let inv = format!("SumSet(UNION {{0..2, {{0, 2}}}}) {inv}");
        for (profile, exit) in PROFILES.into_iter().zip(exits) {
            ends("union-constant", "FiniteSetsExt", profile, &inv, exit, "")?;
        }
    }
    Ok(())
}
