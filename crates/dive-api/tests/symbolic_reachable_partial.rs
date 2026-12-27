//! Partial operators checked against the states the symbolic routes reach
//! (#1815, #1816).
//!
//! `CHOOSE` without a witness, `%` by zero and the other partial operators
//! of #1659 stop Core with an evaluation error only in a state it reaches.
//! The symbolic engine records the current states in which a constraint, an
//! invariant or an action reaches one, projected onto the current state,
//! and names the operator when the states a route reasons about meet it:
//! the reached layers of a search or a path, a recheck's reused layers, a
//! k-induction frontier, a direct induction's candidate or a property
//! proof's closure.
//! A failure TLC never reaches does not refuse the model. Each exact search
//! or path check can report the error after confirmation on Core.
//! The compiled search checks each generated row and each expansion.
//! Automatic selection keeps the diagram search for these models.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Mode, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
    Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

const NO_WITNESS: &str = "CHOOSE with no element satisfying its predicate";

const MODULUS: &str = "modulus must be a positive integer";

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Folder {
    /// A folder holding `Model.tla` and `Model.cfg`.
    fn new(name: &str, module: &str, cfg: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-reachable-partial-{name}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        let folder = Self(path);
        std::fs::write(folder.file("Model.tla"), module)?;
        std::fs::write(folder.file("Model.cfg"), cfg)?;
        Ok(folder)
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn run(&self, mut request: CheckRequest) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let mut rows = Vec::new();
        request.trace = Some(self.file("word.json"));
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
    }

    /// A request for `strategy` in `mode`, without a proof key.
    fn request(&self, strategy: Strategy, mode: Mode) -> CheckRequest {
        let mut request =
            CheckRequest::new(self.file("Model.tla"), self.file("Model.cfg"), strategy);
        request.proof_key = ProofKey::None;
        request.mode = mode;
        request
    }

    /// The whole-model check with `strategy`.
    fn exact(&self, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let _ = std::fs::remove_file(self.file("word.json"));
        self.run(self.request(strategy, Mode::Search))
    }

    /// The symbolic check in `mode`: a direct induction or a property
    /// proof.
    fn prove(&self, mode: Mode) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        self.run(self.request(Strategy::Symbolic, mode))
    }

    /// The symbolic search and `auto` give Core's answer: its counts where
    /// it succeeds, its depth and a replayed word where it finds a
    /// violation.
    fn search_agrees_with_core(&self) -> Checked {
        let core = self.core()?;
        for auto in [false, true] {
            let (status, row) = if auto {
                // `auto` keeps a validated word in its row.
                let request = self.request(Strategy::auto(1), Mode::Search);
                let mut rows = Vec::new();
                let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                let Outcome::Done(status) = outcome else {
                    return Err(format!("auto: {outcome:?}").into());
                };
                (status, rows.pop().ok_or("no auto row")?)
            } else {
                self.exact(Strategy::Symbolic)?
            };
            match core["verdict"].as_str() {
                Some("success") => {
                    assert_eq!(status, Status::Success, "auto {auto}: {row:?}");
                    for key in ["distinct", "generated", "depth"] {
                        assert_eq!(row.get(key), Some(&number(&core, key)?), "{key}: {core}");
                    }
                }
                Some("invariant-violation") => {
                    assert_eq!(status, Status::Violation, "auto {auto}: {row:?}");
                    assert_eq!(row.get("depth"), Some(&number(&core, "depth")?), "{core}");
                    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                    if !auto {
                        self.replay()?;
                    }
                }
                other => return Err(format!("Core answered {other:?}: {core}").into()),
            }
        }
        Ok(())
    }

    /// The exact search reports a confirmed error or names the refusal.
    /// Auto always hands the model back to Core.
    fn search_partial(&self, reason: &str, exit: Option<u64>) -> Checked {
        let (status, row) = self.exact(Strategy::Symbolic)?;
        if let Some(exit) = exit {
            crate::symbolic_golden::evaluation(status, &row, exit, true);
        } else {
            assert_eq!(status, Status::Unsupported, "{row:?}");
        }
        assert_eq!(text(&row, "reason"), reason, "{row:?}");
        let request = self.request(Strategy::auto(1), Mode::Search);
        let outcome = symbolic::check(&request, &mut |_| {})?;
        assert!(
            matches!(&outcome, Outcome::UseCore { reason: core, .. } if core == reason),
            "{outcome:?}"
        );
        Ok(())
    }

    /// Symbolic paths of up to `bound` steps, then a k-induction step of
    /// `induction` when given.
    fn path(
        &self,
        bound: u32,
        induction: Option<u32>,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let _ = std::fs::remove_file(self.file("word.json"));
        let request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::symbolic_path(vec![bound], induction, PathReceipt::default()),
        );
        self.run(request)
    }

    /// Core's report at one worker.
    fn core(&self) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
        let request = dive_api::CheckRequest {
            file: self.file("Model.tla"),
            config: Some(self.file("Model.cfg")),
            workers: Some(1),
            ..dive_api::CheckRequest::default()
        };
        Ok(dive_api::check_file(&request)?.to_json())
    }

    /// Replays the word the last path check wrote, independently of it.
    fn replay(&self) -> Checked {
        let text = std::fs::read_to_string(self.file("word.json"))?;
        let word = json(&serde_json::from_str(&text)?);
        let revision = Revision::new(self.file("Model.tla"), self.file("Model.cfg"));
        symbolic::validate_trace(&revision, &word, Replay::Default)?;
        Ok(())
    }

    /// Core reaches no evaluation error, and the path of `bound` steps
    /// gives its answer: bounded safety where it succeeds, its depth and a
    /// replayed word where it finds a violation.
    fn agrees_with_core(&self, bound: u32) -> Checked {
        let core = self.core()?;
        let (status, row) = self.path(bound, None)?;
        match core["verdict"].as_str() {
            Some("success") => {
                assert_eq!(status, Status::Success, "{row:?}");
                assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
            }
            Some("invariant-violation") => {
                assert_eq!(status, Status::Violation, "{row:?}");
                let length = core["counterexample"]["trace"]["states"]
                    .as_array()
                    .ok_or("no Core word")?
                    .len();
                let depth = row
                    .get("path_depth")
                    .and_then(Json::as_int)
                    .and_then(|depth| i64::try_from(depth).ok());
                assert_eq!(depth, Some(i64::try_from(length)? - 1), "{core}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                self.replay()?;
            }
            other => return Err(format!("Core answered {other:?}: {core}").into()),
        }
        Ok(())
    }

    /// Core stops without a verdict, and the path of `bound` steps refuses
    /// `reason`.
    fn refuses(&self, bound: u32, reason: &str) -> Checked {
        let core = self.core()?;
        assert!(
            !matches!(
                core["verdict"].as_str(),
                Some("success" | "invariant-violation" | "deadlock")
            ),
            "{core}"
        );
        self.path_refuses(bound, None, reason)
    }

    /// The path of `bound` steps, and `induction` steps when given,
    /// refuses `reason`.
    fn path_refuses(&self, bound: u32, induction: Option<u32>, reason: &str) -> Checked {
        let (status, row) = self.path(bound, induction)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), reason, "{row:?}");
        Ok(())
    }
}

/// Core's `statistics` member `key`.
fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
}

/// `value` as the engine's JSON.
fn json(value: &serde_json::Value) -> Json {
    match value {
        serde_json::Value::Null => Json::Null,
        serde_json::Value::Bool(flag) => Json::Bool(*flag),
        serde_json::Value::Number(number) => number
            .as_i64()
            .map_or_else(|| Json::Float(number.as_f64().unwrap_or(0.0)), Json::from),
        serde_json::Value::String(text) => Json::Str(text.clone()),
        serde_json::Value::Array(items) => Json::Array(items.iter().map(json).collect()),
        serde_json::Value::Object(members) => Json::object(
            members
                .iter()
                .map(|(key, value)| (key.clone(), json(value))),
        ),
    }
}

fn text(row: &Row, key: &str) -> String {
    row.get(key)
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n";

/// The shape of `CigaretteSmokers`: the choice has no witness where every
/// flag is off, which no reached state is. One flag is on at a time.
fn smokers(extra: &str) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES on, busy
TypeInvariant == on \in [1..3 -> BOOLEAN] /\ busy \in BOOLEAN
Init == on = [i \in 1..3 |-> i = 1] /\ busy = FALSE
Start == /\ ~busy
         /\ LET r == CHOOSE i \in 1..3 : on[i]
            IN on' = [i \in 1..3 |-> i = (r % 3) + 1]
         /\ busy' = TRUE
Stop == busy /\ busy' = FALSE /\ on' = on
{extra}
Next == Start \/ Stop{}
NotThree == ~on[3]
OneOn == \E i \in 1..3 : on[i]
====
",
        if extra.is_empty() { "" } else { " \\/ Clear" }
    )
}

#[test]
fn a_choice_without_a_witness_only_in_unreached_states_agrees_with_core() -> Checked {
    let folder = Folder::new("smokers", &smokers(""), CFG)?;
    folder.agrees_with_core(5)?;
    folder.search_agrees_with_core()?;
    let violation = Folder::new(
        "smokers-violation",
        &smokers(""),
        &format!("{CFG}INVARIANT NotThree\n"),
    )?;
    violation.agrees_with_core(5)?;
    violation.search_agrees_with_core()
}

/// `Clear` turns every flag off after a step, so the state without a
/// witness is reached at depth 2.
const CLEAR: &str = r"Clear == busy /\ busy' = FALSE /\ on' = [i \in 1..3 |-> FALSE]";

#[test]
fn a_reached_state_without_a_witness_is_refused() -> Checked {
    let folder = Folder::new("smokers-reached", &smokers(CLEAR), CFG)?;
    folder.refuses(5, NO_WITNESS)?;
    folder.search_partial(NO_WITNESS, None)?;
    // Reached only in the last layer: Core evaluates the choice there.
    folder.path_refuses(2, None, NO_WITNESS)?;
    // Paths of one step reach no such state.
    let (status, row) = folder.path(1, None)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
    Ok(())
}

/// The choice reads `x'`, whose alternatives come from `x' \in {0, 1}`:
/// at `y = 1` the alternative `x' = 1` has no witness, the other one does.
/// `y = 1` is reached after one step.
const PRIMED: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeInvariant == x \in {0, 1} /\ y \in {0, 1, 2}
Init == x = 0 /\ y = 2
Next == /\ x' \in {0, 1}
        /\ y' = CHOOSE v \in {1, y} : v > x'
====
";

#[test]
fn a_choice_failing_after_one_more_emission_replays() -> Checked {
    let folder = Folder::new("primed", PRIMED, CFG)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "evaluation-error");
    for path in [false, true] {
        let (status, row) = if path {
            folder.path(3, None)?
        } else {
            folder.exact(Strategy::Symbolic)?
        };
        crate::symbolic_golden::evaluation(status, &row, 75, true);
        assert_eq!(text(&row, "reason"), NO_WITNESS);
        assert_eq!(text(&row, "error_class"), "TLC_NESTED_EXPRESSION");
        for (field, expected) in [
            ("tlc_code", 2103_u64),
            ("generated", 4),
            ("distinct", 3),
            ("depth", 2),
        ] {
            assert_eq!(row.get(field), Some(&Json::from(expected)), "{row:?}");
        }
        folder.replay()?;
    }
    Ok(())
}

/// The corpus pins the original errors, including the one Core cannot
/// verify. A checked word is replayed again from the published file.
#[test]
fn confirmed_reached_failures_match_the_pinned_tlc_codes() -> Checked {
    let spec = "symbolic-reached-errors/specifications/ReachedError";
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let corpus = root.join("corpus").join(spec);
    let golden = root.join("golden/tlc-2026.10.06.014338").join(spec);
    let dir = Folder::new("confirmed", "", "")?;
    let module = corpus.join("ReachedError.tla");
    for name in ["Initial", "Later", "Lookup", "Choice", "BadStep", "Mixed"] {
        let cfg = corpus.join(format!("{name}.cfg"));
        let source = Revision::new(module.clone(), cfg.clone());
        let oracle: serde_json::Value =
            serde_json::from_slice(&std::fs::read(golden.join(format!("{name}.cfg.json")))?)?;
        let expected = &oracle["result"];
        assert_eq!(expected["verdict"], "evaluation-error");
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
        ] {
            for compat_tlc in [false, true] {
                let mut request = CheckRequest::new(module.clone(), cfg.clone(), strategy.clone());
                request.compat_tlc = compat_tlc;
                let (status, row) = dir.run(request)?;
                if name == "Initial" {
                    assert_eq!(expected["verdict_code"], 2147);
                    assert_eq!(status, Status::Unsupported, "{row:?}");
                    assert_eq!(text(&row, "reason"), "index outside finite function domain");
                    continue;
                }
                crate::symbolic_golden::evaluation(
                    status,
                    &row,
                    expected["exit_code"].as_u64().ok_or("exit code")?,
                    true,
                );
                assert_eq!(text(&row, "error_class"), expected["error_class"]);
                assert_eq!(row.get("tlc_code"), Some(&json(&expected["verdict_code"])));
                let word = json(&serde_json::from_slice(&std::fs::read(
                    dir.file("word.json"),
                )?)?);
                symbolic::validate_trace(
                    &source,
                    &word,
                    if compat_tlc {
                        Replay::Tlc
                    } else {
                        Replay::Default
                    },
                )?;
            }
        }
    }
    Ok(())
}

/// The selected predicate is undefined only when there is an actual
/// comparison to make. A guarded expression and an empty filter can avoid
/// it entirely.
#[test]
fn incompatible_scalars_fail_only_when_compared() -> Checked {
    for (name, predicate, expected) in [
        ("boolean", r"x=0 \/ x=TRUE", Status::Violation),
        ("reversed", r"x=0 \/ TRUE=x", Status::Violation),
        ("string", r#"x=0 \/ x # "s""#, Status::Violation),
        (
            "live-filter",
            r#"x \notin {v \in {"s"} : x=1}"#,
            Status::Violation,
        ),
        (
            "empty-filter",
            r#"x \notin {v \in {"s"} : FALSE}"#,
            Status::Success,
        ),
        ("disabled", r"x<2 \/ x=TRUE", Status::Success),
        (
            "conditional",
            r#"x \notin (IF x>1 THEN {"s"} ELSE {})"#,
            Status::Success,
        ),
        ("initial", "x = TRUE", Status::Unsupported),
        (
            "heterogeneous",
            r#"x=0 \/ x \in {1,"s"}"#,
            Status::Unsupported,
        ),
    ] {
        let module = modulus(TOGGLE).replace("6 % (2 - x) # 5", predicate);
        let folder = Folder::new(name, &module, &format!("{CFG}INVARIANT Safe\n"))?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ] {
            for compat_tlc in [false, true] {
                let mut request = folder.request(strategy.clone(), Mode::Search);
                request.compat_tlc = compat_tlc;
                let (status, row) = folder.run(request)?;
                assert_eq!(status, expected, "{name} {compat_tlc}: {row:?}");
                match expected {
                    Status::Violation => {
                        crate::symbolic_golden::evaluation(status, &row, 76, true);
                        assert_eq!(text(&row, "error_class"), "TLC_INVARIANT_EVALUATION_FAILED");
                        let word = json(&serde_json::from_slice(&std::fs::read(
                            folder.file("word.json"),
                        )?)?);
                        symbolic::validate_trace(
                            &Revision::new(folder.file("Model.tla"), folder.file("Model.cfg")),
                            &word,
                            if compat_tlc {
                                Replay::Tlc
                            } else {
                                Replay::Default
                            },
                        )?;
                    }
                    Status::Unsupported => {
                        let reason = if name == "initial" {
                            "mixed-type equality"
                        } else {
                            "incomparable finite values"
                        };
                        assert_eq!(text(&row, "reason"), reason, "{name}: {row:?}");
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

/// The unused fourth code is impossible in every legal state. Only the
/// active alternative can make equality or membership fail.
#[test]
fn an_inactive_spare_is_not_a_scalar_alternative() -> Checked {
    for maximum in [2, 4] {
        for (name, predicate, expected) in [
            (
                "boolean",
                r"IF x=0 THEN TRUE ELSE x # TRUE",
                Status::Violation,
            ),
            (
                "empty",
                r"x=0 \/ x \notin {v \in BOOLEAN : FALSE}",
                Status::Success,
            ),
            (
                "selected",
                r#"x=0 \/ (IF x=1 THEN "bad" ELSE "ok") # TRUE"#,
                Status::Violation,
            ),
            (
                "false",
                r"x=0 \/ x \in {v \in BOOLEAN : FALSE}",
                Status::Violation,
            ),
        ] {
            let module = modulus(TOGGLE)
                .replace("0..3", &format!("0..{maximum}"))
                .replace("6 % (2 - x) # 5", predicate);
            let folder = Folder::new(
                &format!("spare-{maximum}-{name}"),
                &module,
                &format!("{CFG}INVARIANT Safe\n"),
            )?;
            for strategy in [
                Strategy::Symbolic,
                Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
            ] {
                let (status, row) = folder.exact(strategy)?;
                assert_eq!(status, expected, "{name}: {row:?}");
                if name == "false" {
                    assert_eq!(text(&row, "verdict"), "invariant-violation");
                    folder.replay()?;
                } else if expected == Status::Violation {
                    crate::symbolic_golden::evaluation(status, &row, 76, true);
                    folder.replay()?;
                }
            }
        }
    }
    Ok(())
}

#[test]
fn an_action_constraint_error_includes_the_emitted_state() -> Checked {
    for (name, next) in [("loop", "x' = x"), ("advance", "x' = 1")] {
        let module = modulus(next).replace("6 % (2 - x) # 5", r"1 \div x > 0");
        let folder = Folder::new(name, &module, &format!("{CFG}ACTION_CONSTRAINT Safe\n"))?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ] {
            let (status, row) = folder.exact(strategy)?;
            crate::symbolic_golden::evaluation(status, &row, 255, true);
            let word: serde_json::Value =
                serde_json::from_slice(&std::fs::read(folder.file("word.json"))?)?;
            assert_eq!(word["ending"]["endpoint"]["site"], "action-constraint");
            assert_eq!(word["states"].as_array().map(Vec::len), Some(2));
            folder.replay()?;
        }
    }
    Ok(())
}

/// `Safe` divides by zero at `x = 2`. With `CYCLE` the path stays at
/// `x \in {0, 1}`; with `CLIMB` it reaches `x = 2`, where `Small` fails
/// too.
fn modulus(next: &str) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == {next}
Small == x < 2
Safe == 6 % (2 - x) # 5
====
"
    )
}

const CYCLE: &str = r"x' = 1 - x";

/// [`CYCLE`] within the layout from every legal state, as the exhaustive
/// routes bind each one.
const TOGGLE: &str = r"x' = IF x = 1 THEN 0 ELSE 1";

const CLIMB: &str = r"x < 3 /\ x' = x + 1";

#[test]
fn an_invariant_partial_operator_in_unreached_states_agrees_with_core() -> Checked {
    let cfg = format!("{CFG}INVARIANT Safe\n");
    Folder::new("cycle", &modulus(CYCLE), &cfg)?.agrees_with_core(4)?;
    Folder::new("toggle", &modulus(TOGGLE), &cfg)?.search_agrees_with_core()
}

#[test]
fn an_invariant_error_is_reported_only_when_it_comes_first() -> Checked {
    for (name, cfg) in [
        (
            "small-first",
            format!("{CFG}INVARIANT Small\nINVARIANT Safe\n"),
        ),
        (
            "safe-first",
            format!("{CFG}INVARIANT Safe\nINVARIANT Small\n"),
        ),
    ] {
        let folder = Folder::new(name, &modulus(CLIMB), &cfg)?;
        let core = folder.core()?;
        assert_ne!(core["verdict"], "success", "{core}");
        if name == "safe-first" {
            assert_eq!(core["verdict"], "evaluation-error", "{core}");
            let (status, row) = folder.path(4, None)?;
            crate::symbolic_golden::evaluation(status, &row, 76, true);
            assert_eq!(text(&row, "reason"), MODULUS);
            folder.replay()?;
            folder.search_partial(MODULUS, Some(76))?;
        } else {
            assert_eq!(core["verdict"], "invariant-violation", "{core}");
            folder.path_refuses(4, None, MODULUS)?;
            folder.search_partial(MODULUS, None)?;
        }
    }
    Ok(())
}

#[test]
fn k_induction_over_an_unreached_partial_state_refuses_or_proves() -> Checked {
    // The candidate `TypeInvariant` holds where every flag is off, so the
    // induction chain starts there and reaches the choice without a
    // witness.
    let folder = Folder::new("smokers-induction", &smokers(""), CFG)?;
    folder.path_refuses(2, Some(1), NO_WITNESS)?;
    // `OneOn` leaves that state out of the candidate, which is then
    // inductive.
    let strengthened = Folder::new(
        "smokers-strengthened",
        &smokers(""),
        &format!("{CFG}INVARIANT OneOn\n"),
    )?;
    let (status, row) = strengthened.path(2, Some(1))?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "inductive-safety", "{row:?}");
    // The same with an invariant partial operator in an unreached legal
    // state.
    Folder::new(
        "cycle-induction",
        &modulus(CYCLE),
        &format!("{CFG}INVARIANT Safe\n"),
    )?
    .path_refuses(2, Some(1), MODULUS)
}

/// `Inv` divides by zero at `x = 2`; the implication keeps the other
/// values from reading it.
fn deadlock_module(init: &str, next: &str) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeInvariant == x \in 0..5 /\ y \in 0..1
Init == {init}
Next == {next}
Inv == x = 2 => 6 % (2 - x) # 7
====
"
    )
}

/// A layer with a deadlocked state and a state whose successor reaches the
/// failing invariant: Core reports whichever its search order meets first,
/// which is not ported, so the path refuses.
#[test]
fn a_deadlock_beside_a_successors_failing_invariant_is_refused() -> Checked {
    let cfg = format!("{CFG}INVARIANT Inv\n");
    for (name, init, next) in [
        (
            "deadlock-first-layer",
            r"x \in {0, 1} /\ y = 0",
            r"x = 0 /\ x' = 2 /\ y' = y",
        ),
        (
            "deadlock-second-layer",
            r"x = 0 /\ y = 0",
            r"\/ x = 0 /\ x' \in {1, 5} /\ y' = y
        \/ x = 1 /\ x' = 2 /\ y' = y",
        ),
    ] {
        let folder = Folder::new(name, &deadlock_module(init, next), &cfg)?;
        let core = folder.core()?;
        assert!(
            matches!(
                core["verdict"].as_str(),
                Some("evaluation-error" | "deadlock")
            ),
            "{name}: {core}"
        );
        for bound in [0, 1, 2, 3] {
            if name == "deadlock-second-layer" && bound == 0 {
                continue;
            }
            folder.path_refuses(bound, None, MODULUS)?;
        }
    }
    Ok(())
}

/// The failing invariant lies two layers past the deadlock: Core and the
/// path both report the deadlock, with a word that replays.
#[test]
fn a_deadlock_before_a_failing_invariant_agrees_with_core() -> Checked {
    let module = deadlock_module(
        r"x = 0 /\ y \in {0, 1}",
        r"y = 0 /\ x < 2 /\ x' = x + 1 /\ y' = y",
    );
    let folder = Folder::new(
        "deadlock-control",
        &module,
        &format!("{CFG}INVARIANT Inv\n"),
    )?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "deadlock", "{core}");
    let (status, row) = folder.path(3, None)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(text(&row, "verdict"), "deadlock", "{row:?}");
    let length = core["counterexample"]["trace"]["states"]
        .as_array()
        .ok_or("no Core word")?
        .len();
    let depth = row
        .get("path_depth")
        .and_then(Json::as_int)
        .and_then(|depth| i64::try_from(depth).ok());
    assert_eq!(depth, Some(i64::try_from(length)? - 1), "{core}");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    folder.replay()
}

/// Generated rows are checked for invariant failures even when they
/// cannot be expanded. Action failures only apply to admitted rows.
#[test]
fn the_compiled_search_checks_partial_operators_on_reached_rows() -> Checked {
    for (name, module, cfg) in [
        ("compiled-smokers", smokers(""), CFG.to_owned()),
        (
            "compiled-toggle",
            modulus(TOGGLE),
            format!("{CFG}INVARIANT Safe\n"),
        ),
        (
            "compiled-excluded",
            smokers(CLEAR),
            format!("{CFG}CONSTRAINT OneOn\n"),
        ),
    ] {
        let folder = Folder::new(name, &module, &cfg)?;
        let core = folder.core()?;
        assert_eq!(core["verdict"], "success", "{core}");
        for workers in [1, 4] {
            let (status, row) = folder.exact(Strategy::compiled(workers))?;
            assert_eq!(status, Status::Success, "{name}: {row:?}");
            for key in ["distinct", "generated", "depth"] {
                assert_eq!(row.get(key), Some(&number(&core, key)?), "{key}: {core}");
            }
        }
    }
    for (name, module, cfg, reason) in [
        ("compiled-clear", smokers(CLEAR), CFG.to_owned(), NO_WITNESS),
        (
            "compiled-primed",
            PRIMED.to_owned(),
            CFG.to_owned(),
            NO_WITNESS,
        ),
        (
            "compiled-reached",
            modulus(CLIMB),
            format!("{CFG}INVARIANT Safe\n"),
            MODULUS,
        ),
        (
            "compiled-rejected",
            modulus(CLIMB),
            format!("{CFG}INVARIANT Safe\nCONSTRAINT Small\n"),
            MODULUS,
        ),
    ] {
        let folder = Folder::new(name, &module, &cfg)?;
        let (status, row) = folder.exact(Strategy::compiled(1))?;
        if matches!(name, "compiled-reached" | "compiled-primed") {
            let exit = if name == "compiled-primed" { 75 } else { 76 };
            crate::symbolic_golden::evaluation(status, &row, exit, true);
            folder.replay()?;
        } else {
            assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
        }
        assert_eq!(
            text(&row, "reason"),
            format!("compiled search with a partial operator that can fail: {reason}"),
            "{name}"
        );
    }
    Ok(())
}

#[test]
fn compiled_faults_keep_their_layer_and_endpoint() -> Checked {
    for (name, guard, rule, exit, trace) in [
        ("first", r"1 \div x > 0", "", 75, false),
        ("admitted", r"1 \div (2-x) >= 0", "", 76, true),
        (
            "excluded",
            r"1 \div (2-x) >= 0",
            "CONSTRAINT Small",
            255,
            true,
        ),
    ] {
        let module = modulus(CLIMB).replace("6 % (2 - x) # 5", guard);
        let folder = Folder::new(
            &format!("compiled-fault-{name}"),
            &module,
            &format!("{CFG}INVARIANT Safe\n{rule}\n"),
        )?;
        for workers in [1, 4] {
            let (status, row) = folder.exact(Strategy::compiled(workers))?;
            crate::symbolic_golden::evaluation(status, &row, exit, trace);
            if trace {
                assert_eq!(text(&row, "witness_strategy"), "core");
                folder.replay()?;
            } else {
                assert!(!folder.file("word.json").exists());
            }
        }
    }
    Ok(())
}

#[test]
fn the_compiled_search_replays_a_violation_beside_an_unreached_fault() -> Checked {
    let folder = Folder::new(
        "compiled-not-three",
        &smokers(""),
        &format!("{CFG}INVARIANT NotThree\n"),
    )?;
    let core = folder.core()?;
    let (status, row) = folder.exact(Strategy::compiled(1))?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("depth"), Some(&number(&core, "depth")?), "{core}");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    folder.replay()
}

/// An excluded initial row still belongs to the layout, so inferring
/// a smaller one cannot eliminate its ill-typed action operand (#2166).
#[test]
fn a_constraint_can_exclude_a_boolean_error_in_an_assignment() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Integers
VARIABLES x, y, s
TypeOK == x \in 0..2 /\ y \in 0..2 /\ s \in 0..1
Keep == x # 2
Init == x \in {0,2} /\ y = 0 /\ s = 0
Next == /\ x' = IF x=0 THEN 1 ELSE 0
        /\ s' = s /\ y' = IF x # 2 THEN (y + 1) % 3 ELSE y /\ s = 0
Safe == y < 2
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let kept = format!("{cfg}CONSTRAINT Keep\n");
    let folder = Folder::new("excluded-type-error", module, &kept)?;
    let reached = Folder::new("reached-type-error", module, cfg)?;
    let bad = Folder::new(
        "excluded-error-mutant",
        module,
        &format!("{kept}INVARIANT Safe\n"),
    )?;
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (status, row) = folder.exact(strategy.clone())?;
        assert_eq!(status, Status::Success, "{row:?}");
        for (key, count) in [("generated", 8_u64), ("distinct", 6), ("depth", 6)] {
            assert_eq!(row.get(key), Some(&Json::from(count)), "{key}: {row:?}");
        }
        let (status, row) = reached.exact(strategy.clone())?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert!(
            text(&row, "reason").ends_with("expected a Boolean expression"),
            "{row:?}"
        );
        let (status, row) = bad.exact(strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("depth"), Some(&Json::from(3_u64)));
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        bad.replay()?;
    }
    folder.agrees_with_core(6)?;
    reached.path_refuses(5, None, "expected a Boolean expression")?;
    bad.agrees_with_core(4)
}

/// A direct induction checks every state of its candidate, the
/// conjunction of the invariants: the state without a witness is in
/// `TypeInvariant` and out of `OneOn`.
#[test]
fn a_direct_induction_refuses_a_candidate_that_meets_a_partial_operator() -> Checked {
    let folder = Folder::new("direct-smokers", &smokers(""), CFG)?;
    let (status, row) = folder.prove(Mode::ProveInductive)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), NO_WITNESS, "{row:?}");
    let strengthened = Folder::new(
        "direct-strengthened",
        &smokers(""),
        &format!("{CFG}INVARIANT OneOn\n"),
    )?;
    let (status, row) = strengthened.prove(Mode::ProveInductive)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "proof"), "inductive-safety", "{row:?}");
    Ok(())
}

/// A property proof closes the initial states over the property's
/// support. `OneOn` reads every variable, so its closure is the reached
/// states and the unreached failure leaves the proof standing. The
/// support of `TypeInvariant`, which every legal state satisfies, is
/// empty: its closure is every legal state, which meets the failure.
#[test]
fn a_property_proof_refuses_a_closure_that_meets_a_partial_operator() -> Checked {
    let mode = |property: &str| Mode::PropertyProof {
        property: property.to_owned(),
    };
    let folder = Folder::new(
        "proof-smokers",
        &smokers(""),
        &format!("{CFG}INVARIANT OneOn\n"),
    )?;
    let (status, row) = folder.prove(mode("OneOn"))?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "proof"), "inductive-safety", "{row:?}");
    let (status, row) = folder.prove(mode("TypeInvariant"))?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), NO_WITNESS, "{row:?}");
    let reached = Folder::new("proof-reached", &smokers(CLEAR), CFG)?;
    let (status, row) = reached.prove(mode("TypeInvariant"))?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), NO_WITNESS, "{row:?}");
    Ok(())
}

/// The edit reuses layers but newly reaches a partial operator. Core
/// confirms the modulus error. A CHOOSE without a verified failure still
/// has its original named refusal.
#[test]
fn a_recheck_confirms_only_the_edited_models_reached_failure() -> Checked {
    let safe = format!("{CFG}INVARIANT Safe\n");
    for (name, (before, after), cfg, reason) in [
        (
            "recheck-smokers",
            (smokers(""), smokers(CLEAR)),
            CFG.to_owned(),
            NO_WITNESS,
        ),
        (
            "recheck-modulus",
            (modulus(TOGGLE), modulus(CLIMB)),
            safe,
            MODULUS,
        ),
    ] {
        let first = Folder::new(&format!("{name}-before"), &before, &cfg)?;
        let second = Folder::new(&format!("{name}-after"), &after, &cfg)?;
        let core = first.core()?;
        assert_eq!(core["verdict"], "success", "{name}: {core}");
        let mut request = first.request(Strategy::Symbolic, Mode::Search);
        request.revisions.push(Revision::new(
            second.file("Model.tla"),
            second.file("Model.cfg"),
        ));
        request.trace = Some(second.file("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let [answered, result] = rows.as_slice() else {
            return Err(format!("{name}: {rows:?}").into());
        };
        assert_eq!(text(answered, "verdict"), "success", "{answered:?}");
        for key in ["distinct", "generated", "depth"] {
            let expected = number(&core, key)?;
            assert_eq!(answered.get(key), Some(&expected), "{name} {key}: {core}");
        }
        assert_eq!(text(result, "reason"), reason, "{name}: {result:?}");
        if reason == MODULUS {
            assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
            crate::symbolic_golden::evaluation(Status::Violation, result, 76, true);
            assert_eq!(
                text(result, "error_class"),
                "TLC_INVARIANT_EVALUATION_FAILED"
            );
            assert_eq!(result.get("depth"), Some(&Json::from(3_u64)));
            second.replay()?;
        } else {
            assert_eq!(outcome, Outcome::Done(Status::Unsupported), "{rows:?}");
            assert_eq!(text(result, "verdict"), "unsupported", "{result:?}");
            assert!(!second.file("word.json").exists());
        }
    }
    Ok(())
}

/// A later evaluation error keeps its own validated word in the row.
/// The trace file must still validate under the first revision.
#[test]
fn a_recheck_preserves_an_earlier_counterexample_file() -> Checked {
    let first = Folder::new(
        "first-finding",
        &modulus(CLIMB),
        &format!("{CFG}INVARIANT Small\n"),
    )?;
    let second = Folder::new(
        "second-error",
        &modulus(CLIMB),
        &format!("{CFG}INVARIANT Safe\n"),
    )?;
    let edited = Revision::new(second.file("Model.tla"), second.file("Model.cfg"));
    for compat in [false, true] {
        let mut request = first.request(Strategy::Symbolic, Mode::Search);
        request.compat_tlc = compat;
        request.revisions.push(edited.clone());
        request.trace = Some(first.file("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        assert_eq!(outcome, Outcome::Done(Status::Violation), "{rows:?}");
        let [earlier, later] = rows.as_slice() else {
            return Err(format!("{rows:?}").into());
        };
        assert_eq!(text(earlier, "verdict"), "invariant-violation");
        assert!(earlier.get("trace_file").is_some());
        let profile = if compat { Replay::Tlc } else { Replay::Default };
        let saved = json(&serde_json::from_str(&std::fs::read_to_string(
            first.file("word.json"),
        )?)?);
        symbolic::validate_trace(&request.revisions[0], &saved, profile)?;
        crate::symbolic_golden::evaluation(Status::Violation, later, 76, true);
        assert!(later.get("trace_file").is_none());
        let word = later.get("trace").ok_or("missing error trace")?;
        symbolic::validate_trace(&edited, word, profile)?;
        assert!(symbolic::validate_trace(&edited, &saved, profile).is_err());
    }
    Ok(())
}

/// `Cons` admits `x \in 0..1`; the step from `x = 1` emits `x = 2`, which
/// Core does not expand but whose invariants it reads. `safe` fails at
/// `x = 2` or `x = 3`.
fn constrained(next: &str, safe: &str) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == {next}
Cons == x < 2
Safe == {safe}
====
"
    )
}

const CONSTRAINED_CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Safe\nCONSTRAINT Cons\n";

const AROUND: &str = r"x' = (x + 1) % 4";

const STEP: &str = r"x < 2 /\ x' = x + 1";

/// The symbolic search, with and without `--refine-domains`, in one
/// session of `revisions` folders.
fn searched(
    folders: &[&Folder],
    refine: bool,
) -> Result<(Outcome, Vec<Row>), Box<dyn std::error::Error>> {
    let mut request = folders[0].request(Strategy::Symbolic, Mode::Search);
    request.refine_domains = refine;
    for folder in &folders[1..] {
        request.revisions.push(Revision::new(
            folder.file("Model.tla"),
            folder.file("Model.cfg"),
        ));
    }
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    Ok((outcome, rows))
}

/// Core reads the invariants of a successor the constraint excludes, so
/// a partial operator failing there must stop the symbolic search too.
#[test]
fn a_constraint_excluded_successor_that_meets_a_partial_operator_stops_search() -> Checked {
    for (name, next, safe, reason) in [
        ("excluded-modulus", AROUND, r"6 % (2 - x) # 5", MODULUS),
        (
            "excluded-div",
            AROUND,
            r"6 \div (2 - x) # 5",
            "division by zero",
        ),
        ("excluded-step", STEP, r"6 % (2 - x) # 5", MODULUS),
    ] {
        let folder = Folder::new(name, &constrained(next, safe), CONSTRAINED_CFG)?;
        let core = folder.core()?;
        assert_eq!(core["verdict"], "evaluation-error", "{name}: {core}");
        for refine in [false, true] {
            let (outcome, rows) = searched(&[&folder], refine)?;
            let row = rows.last().ok_or("no row")?;
            if name == "excluded-div" && !refine {
                assert_eq!(outcome, Outcome::Done(Status::Violation));
                crate::symbolic_golden::evaluation(Status::Violation, row, 255, true);
            } else {
                assert_eq!(
                    outcome,
                    Outcome::Done(Status::Unsupported),
                    "{name} {refine}: {rows:?}"
                );
            }
            assert_eq!(text(row, "reason"), reason, "{name} {refine}: {row:?}");
        }
        if name == "excluded-div" {
            let (status, row) = folder.path(3, None)?;
            crate::symbolic_golden::evaluation(status, &row, 255, true);
            assert_eq!(text(&row, "reason"), reason);
            folder.replay()?;
        } else {
            folder.path_refuses(3, None, reason)?;
        }
    }
    Ok(())
}

/// The control: `x = 3` fails and is never emitted, so Core succeeds with
/// the counts the searches give. A recheck whose edit emits `x = 3` from
/// an admitted state refuses.
#[test]
fn a_partial_operator_past_the_excluded_successors_agrees_with_core() -> Checked {
    let safe = r"6 % (3 - x) # 5";
    let folder = Folder::new(
        "excluded-control",
        &constrained(AROUND, safe),
        CONSTRAINED_CFG,
    )?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "success", "{core}");
    for refine in [false, true] {
        let (outcome, rows) = searched(&[&folder], refine)?;
        assert_eq!(
            outcome,
            Outcome::Done(Status::Success),
            "{refine}: {rows:?}"
        );
        let row = rows.last().ok_or("no row")?;
        for key in ["distinct", "generated", "depth"] {
            assert_eq!(
                row.get(key),
                Some(&number(&core, key)?),
                "{refine} {key}: {core}"
            );
        }
    }
    let jump = r"x' = IF x = 1 THEN 3 ELSE (x + 1) % 4";
    let edited = Folder::new("excluded-jump", &constrained(jump, safe), CONSTRAINED_CFG)?;
    assert_eq!(edited.core()?["verdict"], "evaluation-error");
    for refine in [false, true] {
        let (outcome, rows) = searched(&[&folder, &edited], refine)?;
        assert_eq!(
            outcome,
            Outcome::Done(Status::Unsupported),
            "{refine}: {rows:?}"
        );
        let row = rows.last().ok_or("no row")?;
        assert_eq!(text(row, "reason"), MODULUS, "{refine}: {row:?}");
    }
    Ok(())
}

const CONSTRAINED: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\n";

/// `Con` divides by `x` where `y = 1`. With `next` = `x' = 1 - x` the two
/// flip together, so no reached state pairs `y = 1` with `x = 0`; with
/// `x' = x` one is reached after one step. The layout is inferred.
fn constrained_modulus(next: &str) -> String {
    format!(
        r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == {next} /\ y' = 1 - y
Inv == x < 2
Con == (IF y = 1 THEN 5 % x ELSE 0) < 9
====
"
    )
}

/// `Con` takes `Head` of the empty sequence where `y = 1` and `s = <<>>`,
/// which no reached state is.
const CONSTRAINED_SEQUENCE: &str = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLES s, y
Init == s = <<>> /\ y = 0
Next == \/ y = 0 /\ s' = Append(s, 1) /\ y' = 1
        \/ y = 1 /\ s' = Tail(s) /\ y' = 0
Con == y = 1 => Head(s) = 1
Inv == y < 2
====
";

#[test]
fn a_constraint_partial_operator_in_unreached_states_agrees_with_core() -> Checked {
    Folder::new(
        "constraint-modulus",
        &constrained_modulus("x' = 1 - x"),
        CONSTRAINED,
    )?
    .agrees_with_core(4)?;
    Folder::new("constraint-sequence", CONSTRAINED_SEQUENCE, CONSTRAINED)?.agrees_with_core(4)
}

#[test]
fn a_reached_constraint_partial_operator_is_refused() -> Checked {
    let folder = Folder::new(
        "constraint-reached",
        &constrained_modulus("x' = x"),
        CONSTRAINED,
    )?;
    folder.refuses(4, MODULUS)?;
    // Reached in the last layer: Core reads its constraint there.
    folder.path_refuses(1, None, MODULUS)?;
    let (status, row) = folder.path(0, None)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
    Ok(())
}

#[test]
fn k_induction_reads_a_constraint_in_every_legal_state() -> Checked {
    // The legal state x = 0, y = 1 divides by zero in its constraint, so
    // the induction step refuses before the constraint can bound a chain.
    Folder::new(
        "constraint-induction",
        &constrained_modulus("x' = 1 - x"),
        CONSTRAINED,
    )?
    .path_refuses(2, Some(1), MODULUS)
}

/// [`constrained_modulus`] with a `TypeInvariant`, for the exact searches.
fn typed_constrained_modulus(next: &str) -> String {
    constrained_modulus(next).replace(
        "Init ==",
        "TypeInvariant == x \\in 0..1 /\\ y \\in 0..1\nInit ==",
    )
}

const TYPED_CONSTRAINED: &str =
    "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Inv\nCONSTRAINT Con\n";

/// The exact searches, with and without `--refine-domains`, give Core's
/// counts when no reached state meets the constraint's failure.
#[test]
fn every_search_reads_a_constraint_only_in_the_states_it_reaches() -> Checked {
    let folder = Folder::new(
        "constraint-search",
        &typed_constrained_modulus("x' = 1 - x"),
        TYPED_CONSTRAINED,
    )?;
    folder.search_agrees_with_core()?;
    let core = folder.core()?;
    let (outcome, rows) = searched(&[&folder], true)?;
    assert_eq!(outcome, Outcome::Done(Status::Success), "{rows:?}");
    let row = rows.last().ok_or("no row")?;
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(row.get(key), Some(&number(&core, key)?), "{key}: {core}");
    }
    Ok(())
}

/// A reached state meets the constraint's failure: every search refuses,
/// and so does a recheck whose edit reaches it after an answered revision.
#[test]
fn every_search_refuses_a_reached_constraint_partial_operator() -> Checked {
    let reached = Folder::new(
        "constraint-search-reached",
        &typed_constrained_modulus("x' = x"),
        TYPED_CONSTRAINED,
    )?;
    reached.search_partial(MODULUS, None)?;
    let unreached = Folder::new(
        "constraint-search-unreached",
        &typed_constrained_modulus("x' = 1 - x"),
        TYPED_CONSTRAINED,
    )?;
    for refine in [false, true] {
        let (outcome, rows) = searched(&[&reached], refine)?;
        assert_eq!(
            outcome,
            Outcome::Done(Status::Unsupported),
            "{refine}: {rows:?}"
        );
        let row = rows.last().ok_or("no row")?;
        assert_eq!(text(row, "reason"), MODULUS, "{refine}: {row:?}");
        let (outcome, rows) = searched(&[&unreached, &reached], refine)?;
        assert_eq!(
            outcome,
            Outcome::Done(Status::Unsupported),
            "recheck {refine}: {rows:?}"
        );
        let row = rows.last().ok_or("no row")?;
        assert_eq!(text(row, "reason"), MODULUS, "recheck {refine}: {row:?}");
    }
    Ok(())
}

/// `Cons` excludes `x = 2`, which `AROUND` emits from `x = 1`. Core reads
/// the constraint of that successor in order: `6 % (2 - x)` first fails
/// there, `x < 2` first stops before it.
fn constrained_by(cons: &str) -> String {
    constrained(AROUND, "x # 4").replace("Cons == x < 2", &format!("Cons == {cons}"))
}

#[test]
fn a_constraint_failing_on_the_successor_it_excludes_is_refused() -> Checked {
    let folder = Folder::new(
        "constraint-excluded",
        &constrained_by(r"6 % (2 - x) # 5 /\ x < 2"),
        CONSTRAINED_CFG,
    )?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "evaluation-error", "{core}");
    for refine in [false, true] {
        let (outcome, rows) = searched(&[&folder], refine)?;
        assert_eq!(
            outcome,
            Outcome::Done(Status::Unsupported),
            "{refine}: {rows:?}"
        );
        let row = rows.last().ok_or("no row")?;
        assert_eq!(text(row, "reason"), MODULUS, "{refine}: {row:?}");
    }
    folder.path_refuses(3, None, MODULUS)?;
    let guarded = Folder::new(
        "constraint-excluded-guarded",
        &constrained_by(r"x < 2 /\ 6 % (2 - x) # 5"),
        CONSTRAINED_CFG,
    )?;
    guarded.search_agrees_with_core()?;
    // Layer 2 holds the excluded x = 2, where the path reads the
    // constraint too; no execution of two steps stays admitted.
    let (status, row) = guarded.path(2, None)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "executions-too-short", "{row:?}");
    Ok(())
}

/// A `LET` value that is a top-level predicate with a choice that can fail.
/// The property proof keeps such a predicate's value, read under no
/// context, with the failure recorded wherever it can occur. The `LET`'s
/// eager reading is dropped with what it recorded (#1833), so the kept
/// value must be dropped too: read again at the use under `~d`, it records
/// the failure again, and the closure of `TypeInvariant`, which holds `~d`
/// with every value 0, refuses.
const LET_PREDICATE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES s, d
TypeInvariant == s \in [{1, 2, 3} -> 0..1] /\ d \in BOOLEAN
Picked == (CHOOSE x \in {1, 2, 3} : s[x] = 1) = 1
Init == s = [i \in {1, 2, 3} |-> 0] /\ d = TRUE
Next == LET p == Picked
        IN \/ d /\ s' = [i \in {1, 2, 3} |-> IF i = 1 THEN 1 ELSE 0] /\ d' = FALSE
           \/ ~d /\ p /\ s' = [i \in {1, 2, 3} |-> 0] /\ d' = TRUE
====
";

#[test]
fn a_lazy_let_predicate_keeps_its_failure_in_a_property_proof() -> Checked {
    let folder = Folder::new("let-predicate", LET_PREDICATE, CFG)?;
    let (status, row) = folder.prove(Mode::PropertyProof {
        property: "TypeInvariant".to_owned(),
    })?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), NO_WITNESS, "{row:?}");
    Ok(())
}

/// The declared layout admits x = 2, but the toggle never reaches it.
/// The ELSE arm reads an integer as a conjunct only when x = 2 (#2166).
#[test]
fn a_boolean_error_in_an_unreached_assignment_arm_does_not_stop_search() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Integers
VARIABLES x, y, s
TypeOK == x \in 0..2 /\ y \in 0..2 /\ s \in 0..1
Init == x = 0 /\ y = 0 /\ s = 0
Next == /\ x' = 1 - x
        /\ s' = s /\ y' = IF x # 2 THEN (y + 1) % 3 ELSE y /\ s = 0
Safe == y < 2
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let folder = Folder::new("unreached-if", module, cfg)?;
    let (status, row) = folder.exact(Strategy::Symbolic)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for (key, count) in [("generated", 7_u64), ("distinct", 6), ("depth", 6)] {
        assert_eq!(row.get(key), Some(&Json::from(count)), "{key}: {row:?}");
    }

    let reached = Folder::new("reached-if", &module.replace("x # 2", "x # 1"), cfg)?;
    let (status, row) = reached.exact(Strategy::Symbolic)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), "expected a Boolean expression");
    assert_eq!(reached.core()?["verdict"], "evaluation-error");

    let bad = Folder::new("violated-if", module, &format!("{cfg}INVARIANT Safe\n"))?;
    let (status, row) = bad.exact(Strategy::Symbolic)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("depth"), Some(&Json::from(3_u64)));
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    bad.replay()
}

/// D-060. The action leaves h free even though the layout only contains
/// h = 0. An unenabled branch has no candidate on which to read h'.
#[test]
fn enabled_can_change_a_free_subscript_variable() -> Checked {
    let base = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, h
TypeInvariant == x \in 0..1 /\ h \in {0}
Init == x = 0 /\ h = 0
Next == x' = 1 - x /\ UNCHANGED h
B == x = 1 /\ x' = 0
C == x = 0 /\ x' = 0
Inv == x = 0 \/ TEST
====";
    for (name, expr) in [
        ("free", "ENABLED <<B>>_h"),
        ("tuple", "ENABLED <<B>>_<<x,h>>"),
        ("disabled", "~ENABLED <<C>>_h"),
    ] {
        let folder = Folder::new(
            &format!("enabled-{name}"),
            &base.replace("TEST", expr),
            "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
        )?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
            Strategy::compiled(1),
        ] {
            for compat_tlc in [false, true] {
                let mut request = folder.request(strategy.clone(), Mode::Search);
                request.compat_tlc = compat_tlc;
                let (status, row) = folder.run(request)?;
                if compat_tlc && name != "disabled" {
                    crate::symbolic_golden::evaluation(status, &row, 76, true);
                } else {
                    assert_eq!(status, Status::Success, "{name}: {row:?}");
                }
            }
        }
    }
    Ok(())
}

/// A computed subscript or a later conjunct can rule out a change.
/// Core can independently confirm TLC's literal ENABLED error there.
#[test]
fn only_the_tlc_profile_confirms_a_free_prime_in_a_computed_subscript() -> Checked {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance");
    let spec = "enabled-free-primes/specifications/EnInv";
    let corpus = root.join("corpus").join(spec);
    let goldens = root.join("golden/tlc-2026.10.06.014338").join(spec);
    let folder = Folder::new("enabled-pending", "", "")?;
    for name in ["InvMod", "InvPend"] {
        let expected: serde_json::Value =
            serde_json::from_slice(&std::fs::read(goldens.join(format!("{name}.cfg.json")))?)?;
        let expected = &expected["result"];
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
            Strategy::compiled(1),
        ] {
            let mut request = CheckRequest::new(
                corpus.join("EnInv.tla"),
                corpus.join(format!("{name}.cfg")),
                strategy,
            );
            let (status, row) = folder.run(request.clone())?;
            assert_eq!(status, Status::Unsupported, "{row:?}");
            request.compat_tlc = true;
            let (status, row) = folder.run(request)?;
            crate::symbolic_golden::evaluation(
                status,
                &row,
                expected["exit_code"].as_u64().ok_or("exit")?,
                true,
            );
            assert_eq!(row.get("tlc_code"), Some(&json(&expected["verdict_code"])));
            assert_eq!(row.get("depth"), Some(&json(&expected["counts"]["depth"])));
        }
    }
    Ok(())
}

/// TLC accepts the earlier witness. No evaluation error can be proven
/// when the diagram also finds an alternative that leaves h free.
#[test]
fn the_internal_confirmation_depth_is_not_a_user_budget_stop() -> Checked {
    let folder = Folder::new(
        "enabled-earlier",
        r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, h
TypeInvariant == x \in 0..1 /\ h \in 0..2
Init == x = 0 /\ h = 0
Next == x' = 1 - x /\ h' = (h + 1) % 3
B == x = 1 /\ x' = 0
Late == (B /\ h' = (h+1)%3) \/ B
Inv == x = 0 \/ ENABLED <<Late>>_h
====",
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Inv\n",
    )?;
    let mut request = folder.request(Strategy::Symbolic, Mode::Search);
    request.compat_tlc = true;
    let (status, row) = folder.run(request)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "primed state read before assignment: h"
    );
    Ok(())
}
