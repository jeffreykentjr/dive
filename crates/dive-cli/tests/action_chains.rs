//! A long chain of operators, each of which uses the one before it twice, as a
//! next-state action, an initial predicate, an invariant, a constraint, a
//! specification or a property stops at a limit or is refused by name (#2972).
//! A model with as many actions in one `\E` is answered.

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

/// How each operator uses the one before it, `@`. Without `(n)` the operators
/// have no parameter.
const FORMS: &[&str] = &[
    r"@(n) \/ @(n + 1)",
    r"@(n) /\ @(n)",
    r"\E k \in {1, 2} : @(n + k) \/ @(n)",
    r"LET m == n + 1 IN @(m) \/ @(n)",
    r"@ /\ @",
    r"@ \/ @",
];

/// Where the last operator stands: the first operator of a chain that holds,
/// that of one that does not, the definitions around the last one, `@`, and
/// the configuration.
struct Place {
    name: &'static str,
    holds: &'static str,
    fails: &'static str,
    around: &'static str,
    config: &'static str,
    violated: i32,
}

const PLACES: &[Place] = &[
    Place {
        name: "constraint",
        holds: "x < 2",
        fails: "x < 4",
        around: "Init == x = 0\nNext == x' = x + 1\nInv == x < 3\nCon == @",
        config: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\n",
        violated: 12,
    },
    Place {
        name: "action constraint",
        holds: "x' < 2",
        fails: "x' < 4",
        around: "Init == x = 0\nNext == x' = x + 1\nInv == x < 3\nCon == @",
        config: "INIT Init\nNEXT Next\nINVARIANT Inv\nACTION_CONSTRAINT Con\n",
        violated: 12,
    },
    Place {
        name: "next",
        holds: "x' = (x + n) % 3",
        fails: "x' = x + n + 9",
        around: "Init == x = 0\nNext == @\nInv == x < 3",
        config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        violated: 12,
    },
    Place {
        name: "init",
        holds: "x = n % 3",
        fails: "x = n + 9",
        around: "Init == @\nNext == x' = x\nInv == x < 3",
        config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        violated: 12,
    },
    Place {
        name: "invariant",
        holds: "x + n < 99",
        fails: "x + n < 1",
        around: "Init == x = 0\nNext == x' = (x + 1) % 3\nInv == @",
        config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        violated: 12,
    },
    Place {
        name: "specification",
        holds: "x = 0",
        fails: "x = 9",
        around: "Spec == @ /\\ [][x' = (x + 1) % 3]_x\nInv == x < 3",
        config: "SPECIFICATION Spec\nINVARIANT Inv\n",
        violated: 12,
    },
    Place {
        name: "property",
        holds: "[][x' # n + 9]_x",
        fails: "[][x' # 2]_x",
        around: "Init == x = 0\nNext == x' = (x + 1) % 3\nProp == @",
        config: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        violated: 13,
    },
];

/// Checks the chain of `length` operators. The exit code and the output, or
/// `None` when the run was still going after `most`.
fn check(
    place: &Place,
    form: &str,
    length: usize,
    holds: bool,
    options: &[&str],
) -> Result<Option<End>, Box<dyn std::error::Error>> {
    let first = if holds { place.holds } else { place.fails };
    let (parameter, argument) = if form.contains("(n)") {
        ("(n)", "(0)")
    } else {
        ("", "")
    };
    let zero = if parameter.is_empty() { "n == 0\n" } else { "" };
    let mut text = format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n{zero}A0{parameter} == {first}\n"
    );
    for i in 1..length {
        let body = form.replace('@', &format!("A{}", i - 1));
        writeln!(text, "A{i}{parameter} == {body}")?;
    }
    let last = format!("A{}{argument}", length - 1);
    writeln!(text, "{}\n====", place.around.replace('@', &last))?;
    run(&[("M.tla", &text)], place.config, options)
}

/// Checks the module `M` of `files`.
fn run(
    files: &[(&str, &str)],
    config: &str,
    options: &[&str],
) -> Result<Option<End>, Box<dyn std::error::Error>> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let folder = Folder(std::env::temp_dir().join(format!(
        "dive-action-chains-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    )));
    fs::create_dir_all(&folder.0)?;
    for (name, text) in files {
        fs::write(folder.0.join(name), text)?;
    }
    fs::write(
        folder.0.join("M.cfg"),
        format!("{config}CHECK_DEADLOCK FALSE\n"),
    )?;
    let output = folder.0.join("output");
    let mut child = Command::new(env!("CARGO_BIN_EXE_dive"))
        .current_dir(&folder.0)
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
        if start.elapsed() > Duration::from_secs(60) {
            child.kill()?;
            child.wait()?;
            return Ok(None);
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

/// Short chains are checked: TLC ends with the same codes.
#[test]
fn a_short_chain_is_answered() -> TestResult {
    for place in PLACES {
        for form in FORMS {
            // TLC takes no disjunction of `[][A]_v`, and dive refuses a long one.
            if place.name == "property" && !form.contains(r"/\") {
                continue;
            }
            for (holds, code) in [(true, 0), (false, place.violated)] {
                let end = check(place, form, 4, holds, &[])?;
                assert_eq!(
                    end.as_ref().map(|end| end.0),
                    Some(Some(code)),
                    "{}, {form}, {holds}: {end:?}",
                    place.name
                );
            }
        }
    }
    Ok(())
}

/// Long chains at one place end with a limit's exit code, or are refused by
/// name.
fn a_long_chain_ends(place: &str) -> TestResult {
    let place = PLACES
        .iter()
        .find(|known| known.name == place)
        .ok_or("no such place")?;
    for form in FORMS {
        for length in [24, 60] {
            for options in [["--time-limit", "300ms"], ["--max-memory", "300m"]] {
                let end = check(place, form, length, true, &options)?;
                let case = format!("{}, {form}, {length}, {options:?}", place.name);
                let Some((Some(code), text)) = end else {
                    return Err(format!("{case}: still running, or ended by a signal").into());
                };
                assert!(matches!(code, 0 | 3 | 5), "{case}: {code} {text}");
                if code == 3 {
                    assert!(text.contains("unsupported: "), "{case}: {text}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_long_chain_in_a_constraint_ends() -> TestResult {
    a_long_chain_ends("constraint")
}

#[test]
fn a_long_chain_in_an_action_constraint_ends() -> TestResult {
    a_long_chain_ends("action constraint")
}

#[test]
fn a_long_chain_in_next_ends() -> TestResult {
    a_long_chain_ends("next")
}

#[test]
fn a_long_chain_in_init_ends() -> TestResult {
    a_long_chain_ends("init")
}

#[test]
fn a_long_chain_in_an_invariant_ends() -> TestResult {
    a_long_chain_ends("invariant")
}

#[test]
fn a_long_chain_in_a_specification_ends() -> TestResult {
    a_long_chain_ends("specification")
}

#[test]
fn a_long_chain_in_a_property_ends() -> TestResult {
    a_long_chain_ends("property")
}

/// `D` is read outside the instance and inside it, where its constant stands
/// for a temporal formula. TLC ends with the same codes.
#[test]
fn a_definition_has_its_own_level_in_an_instance() -> TestResult {
    let constants = "---- MODULE N ----\nCONSTANT C\nE == C\nD == E\n====\n";
    for (constant, role, invariant, code) in [
        ("TRUE", "SPECIFICATION Spec\nINVARIANT Q\n", "x < 2", 76),
        ("FALSE", "SPECIFICATION Part\nINVARIANT Inv\n", "x < 2", 0),
        ("FALSE", "SPECIFICATION Part\nINVARIANT Inv\n", "x < 1", 12),
    ] {
        let text = format!(
            "---- MODULE M ----\nEXTENDS Integers, N\nVARIABLE x\n\
             I == INSTANCE N WITH C <- <>(x = 9)\nQ == D \\/ I!D\nNext == x' = 1 - x\n\
             Spec == x = 0 /\\ [][Next]_x /\\ WF_x(Next)\nPart == Spec /\\ (Q \\/ TRUE)\n\
             Inv == {invariant}\n====\n"
        );
        let config = format!("{role}CONSTANT C = {constant}\n");
        let end = run(&[("M.tla", &text), ("N.tla", constants)], &config, &[])?;
        assert_eq!(
            end.as_ref().map(|end| end.0),
            Some(Some(code)),
            "{constant}, {role}, {invariant}: {end:?}"
        );
    }
    Ok(())
}

/// More than 2^20 actions, or a plan of as many action nodes: TLC answers
/// with the same counts.
#[test]
fn a_wide_action_is_answered() -> TestResult {
    for (next, generated, distinct) in [
        (
            r"\E i, j, k \in 1..102 : x < i /\ x' = (i + j * k) % 7 /\ y' = y",
            7_209_973,
            7,
        ),
        (
            r"\E i \in 1..1000000 : x < i /\ x' = i % 7 /\ y' = y",
            6_999_980,
            7,
        ),
        (
            r"\E i \in 1..800000 : x < i /\ i % 2 = 0 /\ x' = i % 7 /\ y' = (IF i > 5 THEN y ELSE (y + 1) % 3)",
            8_399_974,
            21,
        ),
    ] {
        let text = format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
             Next == {next}\nInv == x < 7\n====\n"
        );
        let config = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let Some((code, output)) = run(&[("M.tla", &text)], config, &[])? else {
            return Err(format!("{next}: still running").into());
        };
        let counts = format!("{generated} states generated, {distinct} distinct");
        assert!(
            code == Some(0) && output.contains(&counts),
            "{next}: {code:?} {output}"
        );
    }
    Ok(())
}
