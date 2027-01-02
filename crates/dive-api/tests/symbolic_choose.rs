//! `CHOOSE x \in S : P` on the symbolic routes (#1799).
//!
//! Core takes the first member of `S`, in its value order, that satisfies
//! `P`, and stops with an error where none does. The symbolic engines take
//! the same member in every state, so their verdicts, counts, depths and
//! replayed counterexamples are Core's. A use with no witness reports a
//! confirmed error or a named refusal. A sibling disjunct that emits an
//! earlier candidate does not guard the choice.

use std::fmt::Write as _;
use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
    Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Folder {
    /// A folder holding `Model.tla` and `Model.cfg`.
    fn new(name: &str, module: &str, cfg: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!("dive-choose-{name}-{}", std::process::id()));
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

    /// The full symbolic check, in the TLC profile when `tlc`.
    fn whole(&self, tlc: bool) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let mut request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::Symbolic,
        );
        request.proof_key = ProofKey::None;
        request.type_invariant = Some("TypeOK".to_owned());
        request.compat_tlc = tlc;
        self.run(request)
    }

    /// Symbolic paths of up to `bound` steps.
    fn path(&self, bound: u32) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let _ = std::fs::remove_file(self.file("word.json"));
        let request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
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

    /// Both symbolic checks give Core's answer: its counts where it
    /// succeeds, its depth and a replayed word where it finds a violation.
    fn agrees_with_core(&self, bound: u32) -> Checked {
        let core = self.core()?;
        let (status, row) = self.whole(false)?;
        let (path_status, path_row) = self.path(bound)?;
        match core["verdict"].as_str() {
            Some("success") => {
                assert_eq!(status, Status::Success, "{row:?}");
                for key in ["distinct", "generated", "depth"] {
                    assert_eq!(row.get(key), Some(&number(&core, key)?), "{key}: {core}");
                }
                assert_eq!(path_status, Status::Success, "{path_row:?}");
                assert_eq!(text(&path_row, "verdict"), "bounded-safe");
            }
            Some("invariant-violation") => {
                assert_eq!(status, Status::Violation, "{row:?}");
                assert_eq!(row.get("depth"), Some(&number(&core, "depth")?), "{core}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                assert_eq!(path_status, Status::Violation, "{path_row:?}");
                let length = core["counterexample"]["trace"]["states"]
                    .as_array()
                    .ok_or("no Core word")?
                    .len();
                let depth = path_row
                    .get("path_depth")
                    .and_then(Json::as_int)
                    .and_then(|depth| i64::try_from(depth).ok());
                assert_eq!(depth, Some(i64::try_from(length)? - 1), "{core}");
                assert_eq!(path_row.get("trace_validated"), Some(&Json::Bool(true)));
                self.replay()?;
            }
            other => return Err(format!("Core answered {other:?}: {core}").into()),
        }
        Ok(())
    }

    fn confirms_missing_witness(&self, generated: u64, distinct: u64, depth: u64) -> Checked {
        let reason = "CHOOSE with no element satisfying its predicate";
        self.confirms_error(reason, [generated, distinct, depth])
    }

    /// Every strategy reports Core's error, met where `reason` is recorded,
    /// with Core's counts and a word that replays.
    fn confirms_error(&self, reason: &str, [generated, distinct, depth]: [u64; 3]) -> Checked {
        let core = self.core()?;
        assert_eq!(core["verdict"], "evaluation-error", "{core}");
        for strategy in [
            Strategy::Symbolic,
            Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
            Strategy::compiled(1),
        ] {
            for compat_tlc in [false, true] {
                let revision = Revision::new(self.file("Model.tla"), self.file("Model.cfg"));
                let mut request = CheckRequest::new(
                    revision.module.clone(),
                    revision.config.clone(),
                    strategy.clone(),
                );
                request.compat_tlc = compat_tlc;
                let (status, row) = self.run(request)?;
                crate::symbolic_golden::evaluation(status, &row, 75, true);
                for (name, expected) in [
                    ("generated", generated),
                    ("distinct", distinct),
                    ("depth", depth),
                    ("tlc_code", 2103),
                ] {
                    assert_eq!(row.get(name), Some(&Json::from(expected)), "{row:?}");
                }
                assert_eq!(text(&row, "error_class"), "TLC_NESTED_EXPRESSION");
                assert!(text(&row, "reason").contains(reason), "{row:?}");
                let word = json(&serde_json::from_slice(&std::fs::read(
                    self.file("word.json"),
                )?)?);
                symbolic::validate_trace(
                    &revision,
                    &word,
                    if compat_tlc {
                        Replay::Tlc
                    } else {
                        Replay::Default
                    },
                )?;
            }
        }
        Ok(())
    }

    /// Both symbolic checks refuse with `reason`.
    fn refuses(&self, reason: &str, tlc: bool) -> Checked {
        let (status, row) = self.whole(tlc)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), reason, "{row:?}");
        if !tlc {
            let (status, row) = self.path(3)?;
            assert_eq!(status, Status::Unsupported, "{row:?}");
            assert_eq!(text(&row, "reason"), reason, "{row:?}");
        }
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

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

/// Two candidates satisfy the predicate in most states, so the order
/// decides: `{3, 1, 2}` is walked as `1, 2, 3`. The conjunct to the left
/// rules out the state with no witness.
const ORDER: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == \/ /\ x < 3
           /\ x' = CHOOSE v \in {3, 1, 2} : v > x
        \/ /\ x = 3
           /\ x' = 0
Two == x # 2
====
";

#[test]
fn the_least_witness_in_cores_order_is_chosen() -> Checked {
    Folder::new("order", ORDER, CFG)?.agrees_with_core(6)?;
    Folder::new("order-violation", ORDER, &format!("{CFG}INVARIANT Two\n"))?.agrees_with_core(6)
}

#[test]
fn an_empty_except_index_is_checked_where_the_update_is_reached() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, f
TypeOK == x \in 0..1 /\ f \in [{1} -> 0..1]
Init == x = 0 /\ f = [i \in {1} |-> 0]
Pick == CHOOSE i \in {1} : i = 2
Next == \/ /\ x = 1 /\ f' = [f EXCEPT ![Pick] = 1] /\ UNCHANGED x
        \/ UNCHANGED <<x, f>>
====
";
    Folder::new("except-index-unreachable", module, CFG)?.agrees_with_core(5)?;
    let reached = module.replace("Init == x = 0", "Init == x = 1");
    let folder = Folder::new("except-index-reached", &reached, CFG)?;
    for (status, row) in [folder.whole(false)?, folder.path(3)?] {
        crate::symbolic_golden::evaluation(status, &row, 75, true);
        assert_eq!(
            text(&row, "reason"),
            "CHOOSE with no element satisfying its predicate"
        );
    }
    Ok(())
}

/// The shape of `APCat`, over strings, each choice under the `IF` arm that gives it
/// a witness.
const CAT: &str = r#"---- MODULE Model ----
VARIABLE dir
TypeOK == dir \in {"left", "right"}
Init == dir = "right"
Next == IF dir = "right"
        THEN dir' = CHOOSE d \in {"right", "left"} : d # dir
        ELSE dir' = CHOOSE d \in {"right"} : d # dir
Left == dir # "left"
====
"#;

#[test]
fn choices_under_if_arms_agree_with_core() -> Checked {
    Folder::new("cat", CAT, CFG)?.agrees_with_core(4)?;
    Folder::new("cat-violation", CAT, &format!("{CFG}INVARIANT Left\n"))?.agrees_with_core(4)
}

/// The `\E` binding is part of the path condition: `m` is a member only
/// where `m > x`, which is where the choice has a witness.
const EXISTS: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == \/ \E m \in {k \in 1..3 : k > x} : x' = CHOOSE v \in {m} : v > x
        \/ /\ x = 3
           /\ x' = 0
====
";

#[test]
fn an_exists_binding_guards_the_choice() -> Checked {
    Folder::new("exists", EXISTS, CFG)?.agrees_with_core(6)
}

/// Disruptor's `MinReadSequence` shape: the least value of a state function,
/// chosen from its range. The field of `9..11` has a spare code next to the
/// least value's: its codes follow the values' `repr` order, `10, 11, 9`,
/// then the spare one. The spare code is no candidate.
const RANGE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES f, lo
TypeOK == f \in [{1, 2} -> 9..11] /\ lo \in 9..11
Init == f = [i \in {1, 2} |-> 11] /\ lo = 11
Next == \E i \in {1, 2} :
          /\ f[i] > 9
          /\ f' = [f EXCEPT ![i] = @ - 1]
          /\ lo' = CHOOSE m \in {f[j] : j \in {1, 2}} : \A j \in {1, 2} : m <= f[j]
Low == lo # 9
====
";

#[test]
fn a_choice_from_a_state_functions_range_agrees_with_core() -> Checked {
    // Every path ends where both values are 9, which Core would report as
    // a deadlock.
    let cfg = format!("{CFG}CHECK_DEADLOCK FALSE\n");
    // Every execution has four steps, so paths are checked up to four.
    Folder::new("range", RANGE, &cfg)?.agrees_with_core(4)?;
    Folder::new("range-violation", RANGE, &format!("{cfg}INVARIANT Low\n"))?.agrees_with_core(4)
}

/// The same model with deadlock checking on: Core's deadlock, at its depth,
/// with a word that replays, after a choice in every step to it.
#[test]
fn a_deadlock_after_choices_from_a_range_replays_at_cores_depth() -> Checked {
    let folder = Folder::new("range-deadlock", RANGE, CFG)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "deadlock", "{core}");
    let (status, row) = folder.whole(false)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(text(&row, "verdict"), "deadlock", "{row:?}");
    assert_eq!(row.get("depth"), Some(&number(&core, "depth")?), "{core}");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    let (status, row) = folder.path(4)?;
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
    folder.replay()
}

/// A guard in a sibling disjunct does not guard the choice: at `x = 3` Core
/// evaluates the second disjunct and stops with an error.
const SIBLING: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == \/ /\ x = 3
           /\ x' = 0
        \/ x' = CHOOSE v \in {1, 2, 3} : v > x
====
";

#[test]
fn a_sibling_disjunct_does_not_guard_the_choice() -> Checked {
    let folder = Folder::new("sibling", SIBLING, CFG)?;
    folder.confirms_missing_witness(5, 4, 4)
}

/// Model values, walked by their names' bytes in the default profile; a
/// choice between names follows TLC's intern order in the TLC profile.
const NAMES: &str = r"---- MODULE Model ----
CONSTANTS a, b, c
VARIABLE p
TypeOK == p \in {a, b, c}
Init == p = c
Next == p' = CHOOSE q \in {c, a, b} : q # p
NotB == p # b
====
";

const NAMES_CFG: &str =
    "CONSTANTS\n  a = a\n  b = b\n  c = c\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";

#[test]
fn model_values_follow_their_names_in_the_default_profile() -> Checked {
    Folder::new("names", NAMES, NAMES_CFG)?.agrees_with_core(4)?;
    Folder::new(
        "names-violation",
        NAMES,
        &format!("{NAMES_CFG}INVARIANT NotB\n"),
    )?
    .agrees_with_core(4)
}

#[test]
fn a_choice_between_names_is_refused_in_the_tlc_profile() -> Checked {
    Folder::new("names-tlc", NAMES, NAMES_CFG)?
        .refuses("CHOOSE over names in TLC's intern order", true)
}

/// Members whose order is not ported. The set itself is refused before the
/// choice reads it.
#[test]
fn unported_choices_are_refused_by_name() -> Checked {
    let module = "---- MODULE Model ----\nVARIABLE x\nTypeOK == x \\in {0, 1}\nInit == x = 0\n\
         Next == x' = IF (CHOOSE v \\in {1, TRUE} : TRUE) = 0 THEN 0 ELSE 1\n====\n";
    Folder::new("mixed", module, CFG)?.refuses("incomparable finite values", false)
}

/// A `CHOOSE`, `\A` or `\E` without a domain stops a strategy only where the
/// search reads it.
#[test]
fn an_unbounded_expression_counts_where_it_is_reached() -> Checked {
    for (name, step, reason) in [
        (
            "choose",
            r"x' = IF x = @ THEN None ELSE (x + 1) % 3",
            "unbounded CHOOSE",
        ),
        (
            "guard",
            r"(x = @ => \E v : v = 1) /\ x' = (x + 1) % 3",
            "unbounded binder",
        ),
        (
            "arm",
            r"(x # @ /\ x' = (x + 1) % 3) \/ (x = @ /\ (\A v : v = v) /\ x' = 0)",
            "unbounded binder",
        ),
        (
            "action",
            r"IF x = @ THEN \E v : x' = v ELSE x' = (x + 1) % 3",
            "unbounded binder",
        ),
    ] {
        let module = format!(
            "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLE x\nNone == CHOOSE v : v \\notin Nat\n\
             TypeOK == x \\in 0..5\nInit == x = 0\nNext == {step}\n====\n"
        );
        let unreached = module.replace('@', "5");
        Folder::new(&format!("unbounded-{name}"), &unreached, CFG)?.agrees_with_core(4)?;
        let reached = module.replace('@', "2");
        Folder::new(&format!("unbounded-{name}-reached"), &reached, CFG)?
            .confirms_error(reason, [3, 3, 3])?;
    }
    Ok(())
}

/// The same in an invariant.
#[test]
fn an_unbounded_expression_in_an_invariant_counts_where_it_is_reached() -> Checked {
    for (at, expected) in [(5, "success"), (2, "evaluation-error")] {
        let module = format!(
            "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLE x\nTypeOK == x \\in 0..5\n\
             Init == x = 0\nNext == x' = (x + 1) % 3\nInv == x = {at} => \\A v : v = x\n====\n"
        );
        let folder = Folder::new(
            &format!("unbounded-invariant-{at}"),
            &module,
            &format!("{CFG}INVARIANT Inv\n"),
        )?;
        assert_eq!(folder.core()?["verdict"], expected);
        if at == 5 {
            folder.agrees_with_core(4)?;
        } else {
            let (status, row) = folder.whole(false)?;
            assert_ne!(status, Status::Success, "{row:?}");
            assert!(text(&row, "reason").contains("unbounded binder"), "{row:?}");
        }
    }
    Ok(())
}

/// A choice in a `LET` definition is read where the `LET` stands: after
/// the conjunct `~d`, which rules out the state without a witness.
const LET_GUARDED: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES s, d
TypeOK == s \in [{1, 2, 3} -> 0..1] /\ d \in BOOLEAN
Init == s = [i \in {1, 2, 3} |-> 0] /\ d = TRUE
Start == d /\ s' = [i \in {1, 2, 3} |-> IF i = 1 THEN 1 ELSE 0] /\ d' = FALSE
Stop == /\ ~d
        /\ LET r == CHOOSE x \in {1, 2, 3} : s[x] = 1
           IN s' = [i \in {1, 2, 3} |-> IF i = r THEN 0 ELSE s[i]]
        /\ d' = TRUE
Next == Start \/ Stop
====
";

#[test]
fn a_choice_in_a_let_after_its_guard_agrees_with_core() -> Checked {
    // The legal state `~d` with every value 0 has no witness and is never
    // reached (#1816).
    let folder = Folder::new("let-guarded", LET_GUARDED, CFG)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "success", "{core}");
    folder.agrees_with_core(4)
}

/// The `LET` stands before the disjuncts whose guards rule the failure
/// out. Core reads `r` where each disjunct uses it, and so do the symbolic
/// routes (#1833): its eager reading meets the missing witness, so it is
/// read at its use, under `~d`.
const LET_TWO_USES: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES s, d
TypeOK == s \in [{1, 2, 3} -> 0..1] /\ d \in BOOLEAN
Init == s = [i \in {1, 2, 3} |-> 0] /\ d = TRUE
Next == LET r == CHOOSE x \in {1, 2, 3} : s[x] = 1
        IN \/ d /\ s' = [i \in {1, 2, 3} |-> IF i = 1 THEN 1 ELSE 0] /\ d' = FALSE
           \/ ~d /\ s' = [i \in {1, 2, 3} |-> IF i = r THEN 0 ELSE s[i]] /\ d' = TRUE
====
";

#[test]
fn a_choice_in_a_let_before_its_guards_agrees_with_core() -> Checked {
    let folder = Folder::new("let-two-uses", LET_TWO_USES, CFG)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "success", "{core}");
    folder.agrees_with_core(4)
}

/// A use of the `LET` value in a state with no witness: Core stops with an
/// error, and the symbolic routes confirm it independently.
#[test]
fn a_use_that_reaches_the_missing_witness_is_replayed() -> Checked {
    let module = LET_TWO_USES.replace(
        "           \\/ ~d /\\ s'",
        "           \\/ d /\\ r = 1 /\\ UNCHANGED <<s, d>>\n           \\/ ~d /\\ s'",
    );
    assert!(module.contains("d /\\ r = 1"));
    let folder = Folder::new("let-reached-use", &module, CFG)?;
    folder.confirms_missing_witness(2, 2, 2)
}

/// A `LET` value whose choice can fail and that no disjunct uses: Core never
/// reads it.
#[test]
fn an_unused_failing_let_value_agrees_with_core() -> Checked {
    let module = LET_TWO_USES.replace("IF i = r THEN 0 ELSE s[i]", "0");
    let folder = Folder::new("let-unused", &module, CFG)?;
    folder.agrees_with_core(4)
}

/// A `LET` value defined from a lazy one is lazy too, and both are read at
/// the guarded use.
#[test]
fn a_let_value_built_on_a_lazy_one_agrees_with_core() -> Checked {
    let module = LET_TWO_USES
        .replace(
            "Next == LET r == CHOOSE x \\in {1, 2, 3} : s[x] = 1\n",
            "Next == LET r == CHOOSE x \\in {1, 2, 3} : s[x] = 1\n            t == r + 1\n",
        )
        .replace("IF i = r THEN", "IF i = t - 1 THEN");
    assert!(module.contains("t == r + 1") && module.contains("i = t - 1"));
    let folder = Folder::new("let-chain", &module, CFG)?;
    folder.agrees_with_core(4)
}

/// An invariant's `LET` value read only under the disjunct that rules the
/// failure out.
#[test]
fn a_guarded_let_value_in_an_invariant_agrees_with_core() -> Checked {
    let module = LET_TWO_USES.replace(
        "====",
        "Picked == LET r == CHOOSE x \\in {1, 2, 3} : s[x] = 1 IN d \\/ r = 1\n====",
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Picked\n";
    let folder = Folder::new("let-invariant", &module, cfg)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "success", "{core}");
    folder.agrees_with_core(4)
}

/// A chain of twenty `LET` values, each using the one before three times,
/// on top of a choice that can fail: every value is lazy, and each is read
/// once per use context, not once per path through the chain (3^20).
#[test]
fn a_long_chain_of_lazy_let_values_is_read_once_per_context() -> Checked {
    let mut chain = String::new();
    for k in 1..=20 {
        let prev = k - 1;
        writeln!(chain, "            t{k} == t{prev} + t{prev} - t{prev}")?;
    }
    let defs = format!("LET t0 == CHOOSE x \\in {{1, 2, 3}} : s[x] = 1\n{chain}");
    let module = LET_TWO_USES
        .replace(
            "Next == LET r == CHOOSE x \\in {1, 2, 3} : s[x] = 1\n",
            &format!("Next == {defs}"),
        )
        .replace("IF i = r THEN", "IF i = t20 THEN");
    assert!(module.contains("t20 == t19 + t19 - t19") && module.contains("i = t20"));
    let folder = Folder::new("let-long-chain", &module, CFG)?;
    let started = std::time::Instant::now();
    folder.agrees_with_core(4)?;
    assert!(
        started.elapsed() < std::time::Duration::from_secs(60),
        "{:?}",
        started.elapsed()
    );
    Ok(())
}

/// The reviewer's chain of `n` `LET` values on top of a choice that can
/// fail, each reading the one before under its own `IF` on a state bit, so
/// that the bottom value is read under `2^n` contexts.
fn branching_chain(n: usize) -> Result<String, std::fmt::Error> {
    let mut module = String::from("---- MODULE Model ----\nEXTENDS Naturals\nVARIABLES s, b\n");
    writeln!(module, "N == 1..{n}")?;
    module.push_str(
        "TypeOK == s \\in [{1, 2, 3} -> 0..1] /\\ b \\in [N -> BOOLEAN]\n\
         Init == s = [i \\in {1, 2, 3} |-> 0] /\\ b = [k \\in N |-> FALSE]\n\
         Next == LET r0 == CHOOSE x \\in {1, 2, 3} : s[x] = 1\n",
    );
    for k in 1..=n {
        let prev = k - 1;
        writeln!(
            module,
            "            r{k} == IF b[{k}] THEN r{prev} ELSE r{prev} + 1"
        )?;
    }
    writeln!(
        module,
        "        IN \\/ s[1] = 0 /\\ s' = [s EXCEPT ![1] = 1] /\\ UNCHANGED b\n           \
         \\/ s[1] = 1 /\\ r{n} > 0 /\\ s' = s /\\ UNCHANGED b\n===="
    )?;
    Ok(module)
}

/// A short branching chain is read under every context and agrees with
/// Core; a long one is refused by name once one value has been read under
/// too many contexts, instead of doubling its work at every link.
#[test]
fn a_let_value_read_under_too_many_contexts_is_refused_by_name() -> Checked {
    let started = std::time::Instant::now();
    Folder::new("let-branching-8", &branching_chain(8)?, CFG)?.agrees_with_core(4)?;
    Folder::new("let-branching-16", &branching_chain(16)?, CFG)?
        .refuses("a LET value read under too many contexts", false)?;
    assert!(
        started.elapsed() < std::time::Duration::from_secs(30),
        "{:?}",
        started.elapsed()
    );
    Ok(())
}
