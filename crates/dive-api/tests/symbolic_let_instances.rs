//! An instance written in a `LET`, which brings every definition of its
//! module there: the symbolic strategies read those the `LET` uses, as Core
//! and TLC do. Every answer here is TLC's.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Outcome, PathReceipt, ProofKey, Row, Status, Strategy,
};

type Failure = Box<dyn std::error::Error>;

/// `Unused` and the recursive `Down` are read by no claim.
const COUNTER: &str = r"---- MODULE Counter ----
EXTENDS Integers
VARIABLE x
Inc == x < 2 /\ x' = x + 1
Can == ENABLED Inc
Low == x < 2
Small == x \in Nat /\ x < 3
Unused == ENABLED (x' = x)
RECURSIVE Down(_)
Down(k) == IF k = 0 THEN x ELSE Down(k - 1)
====
";

const PAIR: &str = r"---- MODULE Pair ----
CONSTANT L
VARIABLES a, b
Step == a' = L /\ b' = a /\ a # L
Can == ENABLED Step
====
";

/// Claims about `n`, which counts to 2, and `m`, one behind it. Each holds in
/// every state.
const CLAIMS: &[(&str, &str)] = &[
    (
        "a definition without ENABLED",
        r"(LET I == INSTANCE Counter WITH x <- n IN I!Low) \/ n = 2",
    ),
    (
        "ENABLED",
        r"(LET I == INSTANCE Counter WITH x <- n IN I!Can) \/ n = 2",
    ),
    (
        "two variables and a constant",
        r"(LET I == INSTANCE Pair WITH a <- n, b <- m, L <- 2 IN I!Can) \/ n = 2",
    ),
    (
        "two instances in one LET",
        "(LET I == INSTANCE Counter WITH x <- n\n       \
         J == INSTANCE Counter WITH x <- m IN I!Can /\\ J!Low) \\/ n = 2",
    ),
    (
        "a LET value that reads the instance",
        "(LET I == INSTANCE Counter WITH x <- n\n       \
         both == I!Low /\\ I!Can IN both) \\/ n = 2",
    ),
    ("a LET in an operator", r"InDefinition \/ n = 2"),
    (
        "a LET in an operator with a parameter",
        r"\E k \in 0..2 : k = n /\ (WithParameter(k) \/ k = 2)",
    ),
    (
        "a LET in an IF",
        "IF n < 2 THEN (LET I == INSTANCE Counter WITH x <- n IN I!Can) ELSE n = 2",
    ),
    (
        "a LET in a quantifier",
        r"\A k \in 0..1 : n = k => LET I == INSTANCE Counter WITH x <- n IN I!Can /\ k < 2",
    ),
    (
        "a LET beside a top-level instance",
        r"((LET I == INSTANCE Counter WITH x <- n IN I!Can) /\ Top!Low) \/ n = 2",
    ),
];

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-symbolic-let-instances-{name}-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&path)?;
        std::fs::write(path.join("Counter.tla"), COUNTER)?;
        std::fs::write(path.join("Pair.tla"), PAIR)?;
        std::fs::write(
            path.join("Model.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Claim\nCHECK_DEADLOCK FALSE\n",
        )?;
        Ok(Self(path))
    }

    /// Writes the model with `claim`.
    fn write(&self, claim: &str) -> std::io::Result<()> {
        std::fs::write(
            self.0.join("Model.tla"),
            format!(
                "---- MODULE Model ----\nEXTENDS Integers\nVARIABLES n, m\n\
                 Top == INSTANCE Counter WITH x <- m\n\
                 InDefinition == LET I == INSTANCE Counter WITH x <- n IN I!Can\n\
                 WithParameter(k) == LET I == INSTANCE Counter WITH x <- n IN I!Can /\\ k = n\n\
                 Init == n = 0 /\\ m = 0\n\
                 Next == n < 2 /\\ n' = n + 1 /\\ m' = n\n\
                 Claim == {claim}\n====\n"
            ),
        )
    }

    fn check(&self, strategy: Strategy) -> Result<(Status, Option<Row>), Failure> {
        let mut request =
            CheckRequest::new(self.0.join("Model.tla"), self.0.join("Model.cfg"), strategy);
        request.proof_key = ProofKey::None;
        let mut rows = Vec::new();
        match symbolic::check(&request, &mut |row| rows.push(row.clone()))? {
            Outcome::Done(status) => Ok((status, rows.pop())),
            other => Err(format!("no answer: {other:?}").into()),
        }
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn strategies() -> [Strategy; 3] {
    [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
    ]
}

/// The three strategies agree with Core on `claim`, which holds or not.
fn agree(folder: &Folder, name: &str, claim: &str) -> Result<bool, Failure> {
    folder.write(claim)?;
    let request = dive_api::CheckRequest {
        file: folder.0.join("Model.tla"),
        config: Some(folder.0.join("Model.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    let core = dive_api::check_file(&request)?.to_json();
    let holds = core["verdict"] == "success";
    assert!(
        holds || core["verdict"] == "invariant-violation",
        "{name}: {claim}: {core}"
    );
    let expected = if holds {
        Status::Success
    } else {
        Status::Violation
    };
    for strategy in strategies() {
        let used = format!("{strategy:?}");
        let (status, row) = folder
            .check(strategy)
            .map_err(|why| format!("{name}: {claim}: {used}: {why}"))?;
        assert_eq!(status, expected, "{name}: {claim}: {used}: {row:?}");
    }
    Ok(holds)
}

#[test]
fn an_instance_in_a_let_is_read_as_one_at_the_top() -> Result<(), Failure> {
    let folder = Folder::new("claims")?;
    for (name, claim) in CLAIMS {
        assert!(agree(&folder, name, claim)?, "{name}");
        let opposite = format!("n = 2 \\/ ~({claim})");
        assert!(!agree(&folder, name, &opposite)?, "{name}: {opposite}");
    }
    Ok(())
}

/// `standard_instances` has the answers of both profiles.
#[test]
fn a_standard_set_of_an_instance_in_a_let_reads_as_core_reads_it() -> Result<(), Failure> {
    let folder = Folder::new("standard")?;
    for set in ["I!Nat", "I!Int"] {
        let claim = format!("LET I == INSTANCE Counter WITH x <- n IN n \\in {set}");
        let holds = agree(&folder, set, &claim)?;
        assert_eq!(
            agree(&folder, set, &format!("~({claim})"))?,
            !holds,
            "{set}"
        );
    }
    Ok(())
}
