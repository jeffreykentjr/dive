//! `(ENABLED A)'` in the symbolic strategies (#3070).
//!
//! The prime asks whether `A` is enabled in the successor. The strategies read
//! `A` from what `A` itself assigns and passed false properties, so they
//! refuse it by name wherever it stands.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

type Failure = Box<dyn std::error::Error>;

const REASON: &str = "ENABLED inside a primed expression";

/// Actions that fix a next value, and one that reads the current state for it.
const ACTIONS: &[&str] = &[
    r"n' = 2 /\ m' = 0 /\ n # 2",
    r"UNCHANGED n /\ m' = 0 /\ n < 2",
    r"UNCHANGED <<n, m>> /\ n < 2",
    r"n' = n + 1 /\ m' = 0 /\ n < 2",
];

/// `(ENABLED Act)'` in each form it can be written.
const FORMS: &[&str] = &[
    "(ENABLED Act)'",
    "LET e == ENABLED Act IN e'",
    r"\E i \in 0..1 : (ENABLED (Act /\ i = 1))'",
    "Next_(ENABLED Act)",
    "(Holds(1))'",
    "(ENABLED I!Act)'",
    "(ENABLED J!Act)'",
    "J!On'",
];

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-symbolic-enabled-prime-{name}-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    /// Writes the model with `action` as `Act`, here and in an instance with
    /// and one without a constant parameter.
    fn write(&self, action: &str, next: &str, claim: &str, cfg: &str) -> std::io::Result<()> {
        std::fs::write(
            self.0.join("Sub.tla"),
            format!(
                "---- MODULE Sub ----\nEXTENDS Integers\nVARIABLES n, m\n\
                 Act == {action}\nOn == ENABLED Act\n====\n"
            ),
        )?;
        std::fs::write(
            self.0.join("Par.tla"),
            format!(
                "---- MODULE Par ----\nEXTENDS Integers\nCONSTANT K\nVARIABLES n, m\n\
                 Act == {action} /\\ K = 1\nOn == ENABLED Act\n====\n"
            ),
        )?;
        std::fs::write(
            self.0.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLES n, m\n\
                 I == INSTANCE Sub\nJ == INSTANCE Par WITH K <- 1\n\
                 Act == {action}\nNext_(p) == p'\nHolds(k) == ENABLED (Act /\\ k = 1)\n\
                 Init == n = 0 /\\ m = 0\nStep == n' = (n + 1) % 3 /\\ m' = 0\n\
                 Next == {next}\nClaim == {claim}\nInv == n < 1\n\
                 Spec == Init /\\ [][Next]_<<n, m>>\n\
                 Box == [][Claim]_<<n, m>>\n\
                 Fair == Spec /\\ WF_<<n, m>>(Next /\\ Claim)\nLive == <>(n = 1)\n====\n"
            ),
        )?;
        std::fs::write(
            self.0.join("M.cfg"),
            format!("{cfg}\nCHECK_DEADLOCK FALSE\n"),
        )
    }

    /// The status and last row of each strategy in both profiles.
    fn check(&self) -> Result<Vec<(Status, Row)>, Failure> {
        let mut answers = Vec::new();
        for compat_tlc in [false, true] {
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
            ] {
                let mut request =
                    CheckRequest::new(self.0.join("M.tla"), self.0.join("M.cfg"), strategy);
                request.proof_key = ProofKey::None;
                request.compat_tlc = compat_tlc;
                let mut rows = Vec::new();
                let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                let Outcome::Done(status) = outcome else {
                    return Err(format!("no row: {outcome:?}").into());
                };
                answers.push((status, rows.pop().ok_or("no row")?));
            }
        }
        Ok(answers)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const PROPERTY: &str = "SPECIFICATION Spec\nPROPERTY Box";

/// Each place a claim about a step can stand, as `Next` and the configuration.
const PLACES: &[(&str, &str)] = &[
    ("Step", PROPERTY),
    (r"Step /\ Claim", "SPECIFICATION Spec\nINVARIANT Inv"),
    (
        "Step",
        "SPECIFICATION Spec\nACTION_CONSTRAINT Claim\nINVARIANT Inv",
    ),
    ("Step", "SPECIFICATION Fair\nPROPERTY Live"),
];

/// Every form and place refuses `ACTIONS[number]`.
fn is_refused(number: usize) -> Result<(), Failure> {
    let folder = Folder::new(&format!("refused-{number}"))?;
    let action = ACTIONS[number];
    for form in FORMS {
        for claim in [(*form).to_owned(), format!("~({form})")] {
            for (next, cfg) in PLACES {
                // `Claim` is written out where `Next` is defined before it.
                let next = next.replace("Claim", &format!("({claim})"));
                folder.write(action, &next, &claim, cfg)?;
                for (status, row) in folder.check()? {
                    let model = format!("{action}; {claim}; {cfg}: {row:?}");
                    assert_eq!(status, Status::Unsupported, "{model}");
                    // The front end refuses such a fairness condition
                    // first, with reasons of its own.
                    if cfg.contains("Fair") {
                        continue;
                    }
                    let Some(Json::Str(reason)) = row.get("reason") else {
                        return Err(format!("no reason: {model}").into());
                    };
                    assert!(reason.contains(REASON), "{model}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_primed_enabled_of_a_fixed_next_value_is_refused() -> Result<(), Failure> {
    is_refused(0)
}

#[test]
fn a_primed_enabled_of_unchanged_is_refused() -> Result<(), Failure> {
    is_refused(1)
}

#[test]
fn a_primed_enabled_of_an_unchanged_tuple_is_refused() -> Result<(), Failure> {
    is_refused(2)
}

#[test]
fn a_primed_enabled_of_an_increment_is_refused() -> Result<(), Failure> {
    is_refused(3)
}

/// `ENABLED` without a prime, and the prime of what it stands for, keep their
/// answers.
#[test]
fn an_enabled_without_a_prime_is_answered() -> Result<(), Failure> {
    let folder = Folder::new("answered")?;
    for action in ACTIONS {
        for (claim, expected) in [
            ("(ENABLED Act) <=> n < 2", Status::Success),
            ("~((ENABLED Act) <=> n < 2)", Status::Violation),
            ("(ENABLED J!Act) <=> n < 2", Status::Success),
            ("~((ENABLED J!Act) <=> n < 2)", Status::Violation),
            ("(n < 2)'", Status::Violation),
            ("(n < 3)'", Status::Success),
        ] {
            folder.write(action, "Step", claim, PROPERTY)?;
            for (status, row) in folder.check()? {
                assert_eq!(status, expected, "{action}; {claim}: {row:?}");
            }
        }
    }
    Ok(())
}
