//! `ENABLED` in an instance that renames a variable and gives a constant a
//! value (issue #3051). The exit codes are the pinned TLC's. `--compat=tlc`
//! refuses a renamed instance by name (D-027).

use std::fmt::Write as _;
use std::path::PathBuf;

use dive_api::symbolic::{self, ExitStatus, Json, Outcome, PathReceipt, Row, Strategy};
use dive_api::{CheckRequest, ExitConvention, check_file};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// `Can` holds while `x` is below 2, and the other questions hold with it.
const INNER: &str = r"---- MODULE Inner ----
EXTENDS Integers
CONSTANT L
VARIABLE x
Step == x < L /\ x' = x + 1
Kept == x < L /\ x' = L /\ L' = x'
Named == LET top == L IN x < top /\ x' \in {0, top}
Can == ENABLED Step
CanKeep == ENABLED Kept
CanName == ENABLED Named
====
";

const ROOT: &str = r"---- MODULE Root ----
EXTENDS Integers, TLC
CONSTANT K
VARIABLE n
Two == 1 + 1
Down[i \in 0..2] == IF i = 0 THEN 2 ELSE Down[i - 1]
INSTANCES
Init == n = 0
Next == GUARD /\ n' = (n + 1) % 4
Spec == Init /\ [][Next]_n
Inv == CLAIM
Prop == []Inv
====
";

/// Instances whose `L` is 2, and how each is asked.
const FIXED: &[(&str, &str)] = &[
    ("I == INSTANCE Inner WITH x <- n, L <- 2", "I"),
    ("L == 2\nI == INSTANCE Inner WITH x <- n", "I"),
    ("I == INSTANCE Inner WITH x <- n, L <- Two", "I"),
    ("I == INSTANCE Inner WITH x <- n, L <- K", "I"),
    ("I == INSTANCE Inner WITH x <- n, L <- Down[1]", "I"),
    (
        r"I == INSTANCE Inner WITH x <- n, L <- CHOOSE i \in 0..3 : i * i = 4",
        "I",
    ),
];
const PARAMETERS: &[(&str, &str)] = &[
    ("I(L) == INSTANCE Inner WITH x <- n", "I(2)"),
    ("I(p) == INSTANCE Inner WITH x <- n, L <- p + 1", "I(1)"),
];

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-enabled-constants-{name}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        std::fs::write(path.join("Inner.tla"), INNER)?;
        Ok(Self(path))
    }

    /// Writes the model and gives Core's exit code and report.
    fn core(
        &self,
        root: &str,
        role: &str,
        tlc: bool,
    ) -> Result<(u8, serde_json::Value), Box<dyn std::error::Error>> {
        std::fs::write(self.0.join("Root.tla"), root)?;
        std::fs::write(
            self.0.join("Root.cfg"),
            format!("SPECIFICATION Spec\n{role}\nCONSTANT K = 2\nCHECK_DEADLOCK FALSE\n"),
        )?;
        let request = CheckRequest {
            file: self.0.join("Root.tla"),
            config: Some(self.0.join("Root.cfg")),
            workers: Some(1),
            compat_tlc: tlc,
            ..CheckRequest::default()
        };
        let report = check_file(&request)?;
        Ok((report.exit_code_for(ExitConvention::Tlc), report.to_json()))
    }

    /// The exit code and the row of a symbolic strategy on the written model.
    fn symbolic(
        &self,
        strategy: Strategy,
        tlc: bool,
    ) -> Result<(u8, Row), Box<dyn std::error::Error>> {
        let mut request =
            symbolic::CheckRequest::new(self.0.join("Root.tla"), self.0.join("Root.cfg"), strategy);
        request.compat_tlc = tlc;
        let mut rows: Vec<Row> = Vec::new();
        let mut exit = ExitStatus::default();
        let outcome = symbolic::check(&request, &mut |row| {
            exit.observe(row);
            rows.push(row.clone());
        })?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        let row = rows.pop().ok_or("no row")?;
        Ok((exit.code(status, ExitConvention::Tlc), row))
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn root(instances: &str, guard: &str, claim: &str) -> String {
    ROOT.replace("INSTANCES", instances)
        .replace("GUARD", guard)
        .replace("CLAIM", claim)
}

/// The models that ask `QUESTION`: a claim and its opposite, as an invariant
/// and as `[]P`, and the question as a guard. Each has TLC's exit code.
fn models(instances: &str, question: &str) -> Vec<(String, &'static str, u8)> {
    let holds = format!(r"{question} \/ n > 1");
    let fails = format!("~{question}");
    vec![
        (root(instances, "TRUE", &holds), "INVARIANT Inv", 0),
        (root(instances, "TRUE", &fails), "INVARIANT Inv", 12),
        (root(instances, "TRUE", &holds), "PROPERTY Prop", 0),
        (root(instances, "TRUE", &fails), "PROPERTY Prop", 12),
        (root(instances, question, "n < 3"), "INVARIANT Inv", 0),
        (root(instances, question, "n < 2"), "INVARIANT Inv", 12),
    ]
}

#[test]
fn core_answers_enabled_in_an_instance_with_fixed_constants() -> Checked {
    let folder = Folder::new("core")?;
    let mut failures = String::new();
    for (instances, name) in FIXED.iter().chain(PARAMETERS) {
        for action in ["Can", "CanKeep", "CanName"] {
            // The one action of the instance that an `ENABLED` asks about.
            let inner = INNER
                .lines()
                .filter(|line| !line.contains("ENABLED") || line.starts_with(&format!("{action} ")))
                .collect::<Vec<_>>()
                .join("\n");
            std::fs::write(folder.0.join("Inner.tla"), inner)?;
            for (root, role, expected) in models(instances, &format!("{name}!{action}")) {
                for tlc in [false, true] {
                    let (code, report) = folder.core(&root, role, tlc)?;
                    if code != if tlc { 3 } else { expected } {
                        writeln!(failures, "{code} tlc: {tlc} {role}\n{root}{report}")?;
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{failures}");
    Ok(())
}

#[test]
fn symbolic_strategies_answer_enabled_in_an_instance_with_fixed_constants() -> Checked {
    let folder = Folder::new("symbolic")?;
    let inner = INNER
        .replace("CanKeep == ENABLED Kept\n", "")
        .replace("CanName == ENABLED Named\n", "");
    std::fs::write(folder.0.join("Inner.tla"), inner)?;
    let mut failures = String::new();
    for (instances, name) in FIXED {
        for (root, role, expected) in models(instances, &format!("{name}!Can")) {
            folder.core(&root, role, false)?;
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::symbolic_path(vec![6], None, PathReceipt::default()),
            ] {
                for tlc in [false, true] {
                    let (code, row) = folder.symbolic(strategy.clone(), tlc)?;
                    let searched = row.get("witness_strategy") == Some(&Json::from("core"));
                    if searched || code != if tlc { 3 } else { expected } {
                        writeln!(
                            failures,
                            "{code} tlc: {tlc} {strategy:?} {role}\n{root}{row:?}"
                        )?;
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{failures}");
    Ok(())
}

/// What the proof does not cover keeps its refusal: a variable bound to an
/// expression, a value drawn at random, and two mappings of one variable.
#[test]
fn other_bindings_stay_refused() -> Checked {
    let folder = Folder::new("refused")?;
    let inner = INNER
        .replace("CanKeep == ENABLED Kept\n", "")
        .replace("CanName == ENABLED Named\n", "");
    std::fs::write(folder.0.join("Inner.tla"), inner)?;
    for (instances, question) in [
        ("I == INSTANCE Inner WITH x <- n + 0, L <- 2", "I!Can"),
        (
            "I == INSTANCE Inner WITH x <- n, L <- RandomElement({2})",
            "I!Can",
        ),
        (
            "I == INSTANCE Inner WITH x <- n, L <- 2\nJ == INSTANCE Inner WITH x <- 2 - n, L <- 2",
            r"(I!Can \/ J!Can)",
        ),
    ] {
        for (root, role, _) in models(instances, question) {
            for tlc in [false, true] {
                let (code, report) = folder.core(&root, role, tlc)?;
                assert_eq!(code, 3, "{role}\n{root}{report}");
            }
        }
    }
    Ok(())
}
