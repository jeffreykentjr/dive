//! A long chain of values, each of which uses the one before it twice, is
//! answered or refused by name, or stops at a limit: nothing reads each path
//! to a part, of which there are 2^n (#2932, #2979, #3008).

use std::fmt::Write;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// An exit code and what was printed.
type End = (Option<i32>, String);

type TestResult = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A chain: its name, the first value, each next one with `@` for the value
/// before it, and the claim about the last one. `$` is the last one of a second
/// chain, which is equal and shares no part with the first.
type Chain = (&'static str, &'static str, &'static str, &'static str);

/// Each of these holds, and a check with its negation ends with exit 12, or
/// with 151 for a claim without a variable.
const ANSWERED: &[Chain] = &[
    ("product", "{x}", r"@ \X @", "@ # {}"),
    ("product-empty", r"{y \in {x} : y > 9}", r"@ \X @", "@ = {}"),
    ("product-finite", "{x}", r"@ \X @", "IsFiniteSet(@)"),
    ("product-infinite", "Nat", r"@ \X @", "~IsFiniteSet(@)"),
    ("product-size", "{x}", r"@ \X @", "Cardinality(@) = 1"),
    ("product-equal", "{x}", r"@ \X @", r"@ = (@ \cup {})"),
    (
        "product-choose",
        "{x}",
        r"@ \X @",
        r"(CHOOSE e \in @ : TRUE) \in @",
    ),
    (
        "product-member",
        "{x}",
        r"@ \X @",
        r"<<1, 1>> \in @ \/ x = 1",
    ),
    (
        "product-filter",
        "{x}",
        r"{e \in @ \X @ : TRUE}",
        r"\E e \in @ : TRUE",
    ),
    ("nested", "{x}", r"@ \X (@ \X {1})", "@ # {}"),
    (
        "nested-size",
        "{x}",
        r"@ \X (@ \X {1})",
        "Cardinality(@) = 1",
    ),
    (
        "nested-some",
        "{x}",
        r"@ \X (@ \X {1})",
        r"\E e \in @ : TRUE",
    ),
    (
        "nested-equal",
        "{x}",
        r"@ \X (@ \X {1})",
        r"@ = (@ \cup {})",
    ),
    ("functions", "{x}", "[@ -> @]", "@ # {}"),
    ("functions-size", "{x}", "[@ -> @]", "Cardinality(@) = 1"),
    ("functions-some", "{x}", "[@ -> @]", r"\E e \in @ : TRUE"),
    ("functions-equal", "{x}", "[@ -> @]", r"@ = (@ \cup {})"),
    (
        "functions-domain",
        "{x}",
        r"[@ \X {1} -> @]",
        "Cardinality(@) = 1",
    ),
    ("records", "{x}", "[a : @, b : @]", "@ # {}"),
    ("records-equal", "{x}", "[a : @, b : @]", r"@ = (@ \cup {})"),
    (
        "difference",
        "Nat",
        r"(@ \X @) \ {<<1, 1>>}",
        "~IsFiniteSet(@)",
    ),
    ("tuple", "<<x>>", "<<@, @>>", "@ # <<>>"),
    ("sequence", "<<x>>", r"@ \o <<@>>", "@ # <<>>"),
    ("tuples-equal", "<<x>>", "<<@, @>>", "@ = $"),
    ("tuples-one", "<<x>>", "<<@, @>>", "Cardinality({@, $}) = 1"),
    ("tuples-member", "<<x>>", "<<@, @>>", r"@ \in {$, <<@, @>>}"),
    (
        "records-one",
        "[a |-> x]",
        "[a |-> @, b |-> @]",
        "Cardinality({@, $}) = 1",
    ),
    (
        "sets-one",
        "{x}",
        "{<<@, 1>>, <<@, 2>>}",
        "Cardinality({@, $}) = 1",
    ),
];

/// Each of these is too large, which the refusal says.
const REFUSED: &[Chain] = &[
    ("product-sizes", "{x, 0}", r"@ \X @", "Cardinality(@) > 0"),
    ("product-some", "{x, 7}", r"@ \X @", r"\E e \in @ : TRUE"),
    ("subsets", "{x}", r"SUBSET (@ \X @)", "@ # {}"),
    ("union", "{x}", r"@ \cup (@ \X {1})", r"\E e \in @ : TRUE"),
    ("text", "ToString(x)", r"@ \o @", r#"@ # """#),
    ("text-of-tuple", "<<x>>", "<<@, @>>", r#"ToString(@) # """#),
];

/// How a check ended: its exit code and what it printed, or `None` when it
/// was still running after `most`.
fn check(
    (name, first, next, claim): Chain,
    values: usize,
    holds: bool,
    temporal: bool,
    options: &[&str],
    most: Duration,
) -> Result<Option<End>, Box<dyn std::error::Error>> {
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-long-chain-{name}-{values}-{holds}-{temporal}-{}-{}",
        options.join(""),
        std::process::id()
    )));
    fs::create_dir_all(&folder.0)?;
    let mut chain = format!("LET v0 == {first}\n");
    if claim.contains('$') {
        writeln!(chain, "           u0 == {}", first.replace('x', "(x + 0)"))?;
    }
    for i in 1..values {
        for name in ["v", "u"] {
            if name == "v" || claim.contains('$') {
                let value = next.replace('@', &format!("{name}{}", i - 1));
                writeln!(chain, "           {name}{i} == {value}")?;
            }
        }
    }
    let claim = claim
        .replace('@', &format!("v{}", values - 1))
        .replace('$', &format!("u{}", values - 1));
    let claim = if holds { claim } else { format!("~({claim})") };
    fs::write(
        folder.0.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\nVARIABLE x\n\
             Init == x = 1\nNext == x' = {}\nInv == {chain}       IN {claim}\n\
             Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nEnds == <>[]Inv\n====\n",
            if temporal { "3 - x" } else { "x" }
        ),
    )?;
    fs::write(
        folder.0.join("M.cfg"),
        if temporal {
            "SPECIFICATION Spec\nPROPERTY Ends\n"
        } else {
            "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        },
    )?;
    let output = folder.0.join("output");
    let mut child = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
        .env_remove("DIVE_COMPAT")
        .args(["check", "M.tla", "--exit-codes", "tlc", "--workers", "1"])
        .args(options)
        .stdout(fs::File::create(&output)?)
        .stderr(Stdio::null())
        .spawn()?;
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(Some((status.code(), fs::read_to_string(&output)?)));
        }
        if start.elapsed() > most {
            child.kill()?;
            child.wait()?;
            return Ok(None);
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

const SOON: Duration = Duration::from_secs(20);

#[test]
fn a_chain_is_answered_without_a_limit() -> TestResult {
    for &chain in ANSWERED {
        for values in [24, 40, 60] {
            let constant = chain.1 == "Nat";
            for (holds, code) in [(true, 0), (false, if constant { 151 } else { 12 })] {
                let end = check(chain, values, holds, false, &[], SOON)?;
                let code = Some(Some(code));
                let name = chain.0;
                assert_eq!(
                    end.as_ref().map(|end| end.0),
                    code,
                    "{name}, {values} values, {holds}: {end:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn a_chain_in_a_temporal_property_is_answered_without_a_limit() -> TestResult {
    for &chain in ANSWERED {
        // With `x = 2` the question compares an integer with a tuple.
        if chain.0 == "product-member" {
            continue;
        }
        for (holds, code) in [(true, 0), (false, 13)] {
            let end = check(chain, 40, holds, true, &[], SOON)?;
            let name = chain.0;
            assert_eq!(
                end.as_ref().map(|end| end.0),
                Some(Some(code)),
                "{name}, {holds}: {end:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn a_chain_of_large_values_is_refused_or_stops_at_the_memory_limit() -> TestResult {
    for &chain in REFUSED {
        for values in [30, 60] {
            for holds in [true, false] {
                let options = ["--max-memory", "300m"];
                let end = check(chain, values, holds, false, &options, SOON)?;
                let code = end.as_ref().and_then(|end| end.0);
                let name = chain.0;
                assert!(
                    matches!(code, Some(3 | 5)),
                    "{name}, {values} values, {holds}: {end:?}"
                );
                if code == Some(3) {
                    let text = end.map(|end| end.1).unwrap_or_default();
                    assert!(text.contains("unsupported: "), "{name}: {text}");
                }
            }
        }
    }
    Ok(())
}

/// The functions of a chain over `Nat` are applied 2^n times, as in TLC.
#[test]
fn a_chain_of_functions_stops_at_the_time_limit() -> TestResult {
    for (name, next) in [
        ("sum", "[k \\in Nat |-> (@[k + 1] + @[k + 2]) % 7]"),
        ("same", "[k \\in Nat |-> (@[k] + @[k]) % 7]"),
    ] {
        for holds in [true, false] {
            let chain = (name, "[k \\in Nat |-> x + k]", next, "@[1] < 9");
            let end = check(chain, 60, holds, false, &["--time-limit", "1s"], SOON)?;
            let code = end.as_ref().map(|end| end.0);
            assert_eq!(code, Some(Some(5)), "{name}, {holds}: {end:?}");
        }
    }
    Ok(())
}

/// Each union has twice the elements of the one before, so that none of these
/// ends by itself. A set that fails to be listed is not listed again.
#[test]
fn a_chain_of_unions_stops_at_each_limit() -> TestResult {
    for claim in [r"\E e \in @ : TRUE", "@ # {}"] {
        let chain = ("unions", "{x}", r"(@ \X {1}) \cup (@ \X {2})", claim);
        for temporal in [false, true] {
            for limit in [["--time-limit", "1s"], ["--max-memory", "300m"]] {
                for profile in [&[][..], &["--compat=tlc"]] {
                    // TLC's sort takes longer than the memory lasts.
                    let mut options = [&limit, profile].concat();
                    if limit[0] == "--max-memory" {
                        options.extend(["--time-limit", "3s"]);
                    }
                    let end = check(chain, 60, true, temporal, &options, SOON)?;
                    assert!(
                        matches!(end, Some((Some(3 | 5), _))),
                        "{claim}, {temporal}, {options:?}: {end:?}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// TLC cannot compare the elements of the third set, so each later one fails to
/// be listed. It fails once, not twice for each set before it.
#[test]
fn a_chain_of_sets_that_cannot_be_listed_ends() -> TestResult {
    let chain = ("failed", "{x}", r"(@ \X {1}) \cup (@ \X @)", "@ # {}");
    for holds in [true, false] {
        let end = check(chain, 60, holds, true, &["--compat=tlc"], SOON)?;
        assert!(
            matches!(&end, Some((Some(3), text)) if text.contains("Attempted to compare")),
            "{holds}: {end:?}"
        );
    }
    Ok(())
}

/// A tuple whose text is 2^60 values long. An error shows a placeholder for
/// it, and printing it stops at a limit.
#[test]
fn a_text_of_a_long_chain_ends() -> TestResult {
    for profile in [&[][..], &["--compat=tlc"]] {
        for (name, claim) in [("number", "@ + 1 = 1"), ("assert", "Assert(FALSE, @)")] {
            let chain = (name, "<<x>>", "<<@, @>>", claim);
            let end = check(chain, 60, true, false, profile, SOON)?;
            assert!(
                matches!(&end, Some((Some(75), text)) if text.len() < 1 << 20),
                "{name}: {:?}",
                end.map(|(code, text)| (code, text.len()))
            );
        }
        let options = [&["--time-limit", "1s"][..], profile].concat();
        let chain = ("print", "<<x>>", "<<@, @>>", "PrintT(@)");
        let end = check(chain, 60, true, false, &options, SOON)?;
        assert!(matches!(end, Some((Some(3 | 5), _))), "{end:?}");
    }
    Ok(())
}
