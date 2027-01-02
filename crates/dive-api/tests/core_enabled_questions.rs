//! `ENABLED` in an instance that renames its variables is decided for each
//! question: what else the specification holds does not bring a refusal
//! (#3051).
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use dive_api::symbolic::{self, Outcome, PathReceipt, ProofKey, Status, Strategy};
use dive_api::{CheckRequest, check_file};

/// What a row adds to the smallest model.
#[derive(Clone, Copy, Default)]
struct Row {
    name: &'static str,
    /// Definitions of `M` before the instance `I`.
    before: &'static str,
    /// Definitions of `M` after the instance `I`.
    after: &'static str,
    /// Conjuncts of `Spec`.
    fairness: &'static str,
    /// Declarations of `Y`, in addition to `VARIABLE x`.
    parameters: &'static str,
    /// Definitions of `Y`.
    inner: &'static str,
    /// The bound in `Y`.
    limit: &'static str,
    /// The query, `I!Can` if empty.
    query: &'static str,
}

/// Every row has the answers of the first one. The added parts are not used,
/// except in the last rows, where `query` or `limit` names them.
const ROWS: &[Row] = &[
    Row::new("alone"),
    Row {
        fairness: r" /\ WF_<<n, s>>(A)",
        ..Row::new("weak fairness")
    },
    Row {
        fairness: r" /\ SF_<<n, s>>(A)",
        ..Row::new("strong fairness")
    },
    Row {
        after: "Live == WF_n(A)",
        ..Row::new("unused fairness")
    },
    Row {
        after: "Free == ENABLED A",
        ..Row::new("an ENABLED of the root module")
    },
    Row {
        inner: "CanDec == ENABLED Dec",
        ..Row::new("a second ENABLED of the instance")
    },
    Row {
        after: "J == INSTANCE Y WITH x <- s",
        ..Row::new("a second instance")
    },
    Row {
        after: "J == INSTANCE Y WITH x <- n + 0",
        ..Row::new("a second instance with an expression")
    },
    Row {
        after: "J == INSTANCE Z WITH w <- n",
        ..Row::new("a second module")
    },
    Row {
        after: "J == INSTANCE Two WITH v <- n, w <- n",
        ..Row::new("an instance that merges two variables")
    },
    Row {
        after: "J == INSTANCE Outer WITH w <- n",
        query: "J!Can",
        ..Row::new("a nested instance")
    },
    Row {
        before: "L == 2",
        parameters: "CONSTANT L",
        limit: "L",
        ..Row::new("a constant parameter")
    },
    Row {
        before: "L == 2",
        parameters: "CONSTANT L",
        limit: "L",
        fairness: r" /\ WF_<<n, s>>(A)",
        inner: "CanDec == ENABLED Dec",
        after: "J == INSTANCE Z WITH w <- s\nFree == ENABLED A",
        ..Row::new("all together")
    },
];

impl Row {
    const fn new(name: &'static str) -> Self {
        Self {
            name,
            before: "",
            after: "",
            fairness: "",
            parameters: "",
            inner: "",
            limit: "2",
            query: "I!Can",
        }
    }

    /// The modules of the row, with the invariant `claim`.
    fn modules(&self, claim: &str) -> BTreeMap<&'static str, String> {
        let Self {
            before,
            after,
            fairness,
            parameters,
            inner,
            limit,
            ..
        } = self;
        BTreeMap::from([
            (
                "Y.tla",
                format!(
                    "---- MODULE Y ----\nEXTENDS Integers\n{parameters}\nVARIABLE x\n\
                     Inc == x < {limit} /\\ x' = x + 1\nDec == x > 0 /\\ x' = x - 1\n\
                     Can == ENABLED Inc\n{inner}\n====\n"
                ),
            ),
            (
                "Z.tla",
                "---- MODULE Z ----\nEXTENDS Integers\nVARIABLE w\nTop == w = 2\n====\n".into(),
            ),
            (
                "Outer.tla",
                "---- MODULE Outer ----\nEXTENDS Integers\nVARIABLE w\n\
                 In == INSTANCE Y WITH x <- w\nCan == In!Can\n====\n"
                    .into(),
            ),
            (
                "Two.tla",
                "---- MODULE Two ----\nEXTENDS Integers\nVARIABLES v, w\n\
                 Apart == ENABLED (v' = 0 /\\ w' = 1)\n====\n"
                    .into(),
            ),
            (
                "M.tla",
                format!(
                    "---- MODULE M ----\nEXTENDS Integers\nVARIABLES n, s\n{before}\n\
                     I == INSTANCE Y WITH x <- n\n\
                     A == n < 2 /\\ n' = n + 1 /\\ s' = s\n{after}\n\
                     Init == n = 0 /\\ s = 0\nSpec == Init /\\ [][A]_<<n, s>>{fairness}\n\
                     P == {claim}\n====\n"
                ),
            ),
            (
                "M.cfg",
                "SPECIFICATION Spec\nINVARIANT P\nCHECK_DEADLOCK FALSE\n".into(),
            ),
        ])
    }

    /// Writes the row with the invariant `claim` and gives its folder to
    /// `check`.
    fn with_folder<T>(&self, claim: &str, check: impl FnOnce(&Path) -> T) -> T {
        static CALLS: AtomicUsize = AtomicUsize::new(0);
        let call = CALLS.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "dive-enabled-questions-{}-{call}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).expect("temp dir");
        for (name, text) in self.modules(claim) {
            std::fs::write(dir.join(name), text).expect("module");
        }
        let result = check(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        result
    }

    /// Core's report on the invariant `claim`.
    fn core(&self, claim: &str) -> serde_json::Value {
        self.with_folder(claim, |dir| {
            check_file(&CheckRequest {
                file: dir.join("M.tla"),
                config: Some(dir.join("M.cfg")),
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                ..CheckRequest::default()
            })
            .expect("check runs")
            .to_json()
        })
    }

    /// What `symbolic-path` says of `claim`, past the last state.
    fn symbolic_path(&self, claim: &str) -> Status {
        self.with_folder(claim, |dir| {
            let mut request = symbolic::CheckRequest::new(
                dir.join("M.tla"),
                dir.join("M.cfg"),
                Strategy::symbolic_path(vec![4], None, PathReceipt::default()),
            );
            request.proof_key = ProofKey::None;
            match symbolic::check(&request, &mut |_| {}).expect("check runs") {
                Outcome::Done(status) => status,
                // A refusal before the first row.
                _ => Status::Unsupported,
            }
        })
    }
}

#[test]
fn what_else_the_specification_holds_does_not_matter() {
    let mut wrong = Vec::new();
    for row in ROWS {
        for (claim, verdict) in [
            (format!(r"{} \/ n = 2", row.query), "success"),
            (format!("~{}", row.query), "invariant-violation"),
            (format!(r"n = 2 => {}", row.query), "invariant-violation"),
        ] {
            let report = row.core(&claim);
            let confirmed =
                verdict == "success" || report["counterexample"]["validation"] == "valid";
            if report["verdict"] != verdict || !confirmed {
                wrong.push(format!(
                    "{}: {claim}: {} {}",
                    row.name, report["verdict"], report["message"]
                ));
            }
            let status = row.symbolic_path(&claim);
            if (status == Status::Success) != (verdict == "success")
                || (status == Status::Violation) != (verdict == "invariant-violation")
            {
                wrong.push(format!("{}: {claim}: symbolic-path {status:?}", row.name));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `v'` and `w'` are two variables of `Two`, also where the instance writes
/// one variable for both, so `Apart` is TRUE (D-081). A refusal is right too.
#[test]
fn a_question_about_merged_variables_is_never_answered_wrong() {
    let row = Row {
        after: "J == INSTANCE Two WITH v <- n, w <- n",
        ..Row::new("merged")
    };
    for (claim, holds) in [
        ("J!Apart", true),
        ("~J!Apart", false),
        (r"J!Apart /\ (I!Can \/ n = 2)", true),
        (r"~(J!Apart /\ I!Can)", false),
    ] {
        let report = row.core(claim);
        let opposite = if holds {
            "invariant-violation"
        } else {
            "success"
        };
        assert_ne!(report["verdict"], opposite, "{claim}: {report}");
        let opposite = if holds {
            Status::Violation
        } else {
            Status::Success
        };
        assert_ne!(row.symbolic_path(claim), opposite, "{claim}, symbolic-path");
    }
}

/// A model whose action asks a renamed instance first. Fairness and an
/// `ENABLED` of the property hold that action, and so the question in it.
const GUARDED: &str = r"---- MODULE M ----
EXTENDS Integers
VARIABLES n, s
I == INSTANCE Y WITH x <- n, L <- 2
vars == <<n, s>>
A == I!Can /\ n' = n + 1 /\ s' = s
Init == n = 0 /\ s = 0
Spec == Init /\ [][A]_vars /\ WF_vars(A)
Free == Init /\ [][A]_vars
Ends == <>(n = 2)
NeverEnds == ~<>(n = 2)
Stops == <>[]~(ENABLED A /\ s = 0)
Repeats == []<>(ENABLED A /\ s = 0)
====
";

#[test]
fn a_fair_action_may_ask_a_renamed_instance() {
    let dir = std::env::temp_dir().join(format!("dive-enabled-fair-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    std::fs::write(dir.join("M.tla"), GUARDED).expect("module");
    std::fs::write(
        dir.join("Y.tla"),
        "---- MODULE Y ----\nEXTENDS Integers\nCONSTANT L\nVARIABLE x\n\
         Inc == x < L /\\ x' = x + 1\nCan == ENABLED Inc\n====\n",
    )
    .expect("module");
    for (spec, property, holds) in [
        ("Spec", "Ends", true),
        ("Spec", "NeverEnds", false),
        ("Spec", "Stops", true),
        ("Spec", "Repeats", false),
        ("Free", "Ends", false),
        ("Free", "Stops", false),
    ] {
        std::fs::write(
            dir.join("M.cfg"),
            format!("SPECIFICATION {spec}\nPROPERTY {property}\nCHECK_DEADLOCK FALSE\n"),
        )
        .expect("config");
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: dir.join("M.tla"),
                config: Some(dir.join("M.cfg")),
                workers: Some(1),
                seed: Some(0),
                fp: Some(0),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check runs")
            .to_json();
            let name = format!("{spec} {property} compat {compat_tlc}: {report}");
            if compat_tlc {
                assert_eq!(report["verdict"], "unsupported", "{name}");
            } else if holds {
                assert_eq!(report["verdict"], "success", "{name}");
                assert_eq!(report["statistics"]["distinct"], 3, "{name}");
            } else {
                assert_eq!(report["verdict"], "liveness-violation", "{name}");
                assert_eq!(report["counterexample"]["validation"], "valid", "{name}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}
