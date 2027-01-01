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
