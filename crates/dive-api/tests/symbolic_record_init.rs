//! `Init` choices from sets of records with function fields on the symbolic
//! routes.
//!
//! `x \in [f : S, g : T]`, where a field set is a set of functions, offers
//! every record, the product of what each field offers on its own; the
//! counts, depths and replayed counterexamples are Core's. A field set such
//! as `{TRUE}` names its one member when the layout is read from `Init`. More
//! than 100000 initial records are one choice, not expanded. The Python engine
//! (`scripts/symbolic/engine.py`) reads them the same way.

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
        let path =
            std::env::temp_dir().join(format!("dive-record-init-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        let folder = Self(path);
        std::fs::write(folder.file("Model.tla"), module)?;
        std::fs::write(folder.file("Model.cfg"), cfg)?;
        Ok(folder)
    }

    /// The same folder with `cfg` as the path checks' configuration.
    fn with_path_cfg(self, cfg: &str) -> std::io::Result<Self> {
        std::fs::write(self.file("Path.cfg"), cfg)?;
        Ok(self)
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// `Path.cfg` when given, `Model.cfg` otherwise.
    fn path_cfg(&self) -> PathBuf {
        let path = self.file("Path.cfg");
        if path.exists() {
            path
        } else {
            self.file("Model.cfg")
        }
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
            self.path_cfg(),
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
        );
        self.run(request)
    }

    /// A symbolic path of up to `bound` steps with a `k`-step induction.
    fn induction(&self, bound: u32, k: u32) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let request = CheckRequest::new(
            self.file("Model.tla"),
            self.path_cfg(),
            Strategy::symbolic_path(vec![bound], Some(k), PathReceipt::default()),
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
        let revision = Revision::new(self.file("Model.tla"), self.path_cfg());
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

    /// The path check refuses with `reason`. The whole check refuses too;
    /// it reports the refusal of its explicit-values fallback, which reads
    /// the layout only from an `Init` that requires it.
    fn refuses_on_path(&self, reason: &str) -> Checked {
        let (status, row) = self.whole(false)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        let (status, row) = self.path(3)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), reason, "{row:?}");
        Ok(())
    }

    /// Both routes hold on a model whose one step from each of `initial`
    /// states changes nothing.
    fn stutters_from(&self, initial: u64) -> Checked {
        let (status, row) = self.whole(false)?;
        assert_eq!(status, Status::Success, "{row:?}");
        for (key, count) in [
            ("distinct", initial),
            ("generated", 2 * initial),
            ("depth", 1),
        ] {
            assert_eq!(row.get(key), Some(&Json::from(count)), "{key}: {row:?}");
        }
        let (status, row) = self.path(3)?;
        assert_eq!(status, Status::Success, "{row:?}");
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

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// A record with a function-valued field and a Boolean field.
const RECORD: &str = r"---- MODULE Model ----
VARIABLE r
TypeOK == r \in [flag : BOOLEAN, f : [{1, 2} -> {0, 1}]]
Init == r \in [flag : BOOLEAN, f : [{1, 2} -> {0, 1}]]
Next == r' = [r EXCEPT !.flag = ~@]
Low == ~(r.flag /\ r.f[1] = 1)
====
";

#[test]
fn an_init_choice_of_records_with_function_fields_agrees_with_core() -> Checked {
    Folder::new("record", RECORD, CFG)?.agrees_with_core(3)?;
    Folder::new("record-violation", RECORD, &format!("{CFG}INVARIANT Low\n"))?.agrees_with_core(3)
}

/// `ACP_SB`'s coordinator: single-member field sets. The record keeps its
/// `Init` value.
const COORDINATOR: &str = r#"---- MODULE Model ----
VARIABLES c, v
TypeOK == c \in [alive : BOOLEAN, req : [{"p1", "p2"} -> BOOLEAN]] /\ v \in {"yes", "no"}
Init == c \in [alive : {TRUE}, req : [{"p1", "p2"} -> {FALSE}]] /\ v \in {"yes", "no"}
Next == /\ c.alive = TRUE
        /\ c.req["p1"] = FALSE
        /\ c' = c
        /\ v' = IF v = "yes" THEN "no" ELSE "yes"
Yes == v = "yes"
====
"#;

#[test]
fn single_member_field_sets_agree_with_core() -> Checked {
    Folder::new("coordinator", COORDINATOR, CFG)?.agrees_with_core(3)?;
    Folder::new(
        "coordinator-violation",
        COORDINATOR,
        &format!("{CFG}INVARIANT Yes\n"),
    )?
    .agrees_with_core(3)
}

/// A Boolean whose inferred path layout is `{TRUE}` and a spare code,
/// compared with a Boolean expression that is TRUE at `x = 0` and FALSE at
/// `x = 1`: the sides differ only where one has the spare code and the other
/// FALSE, so the guard holds at `x = 0` and blocks the step at `x = 1`.
const SPARE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES b, x
TypeOK == b \in BOOLEAN /\ x \in {0, 1}
Init == b \in {TRUE} /\ x \in {0}
Next == /\ b = (x = 0)
        /\ x' = 1 - x
        /\ b' = b
One == x # 1
Back == x # 0 \/ b = TRUE
====
";

/// [`SPARE`]'s path configuration: `TypeOK` is not configured, so the path
/// infers the layout `{TRUE}` from `Init` rather than taking `TypeOK`'s.
/// The whole check and Core keep `TypeOK`.
const SPARE_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// A [`SPARE`] folder checking `invariant`.
fn spare(name: &str, invariant: &str) -> std::io::Result<Folder> {
    Folder::new(name, SPARE, &format!("{CFG}INVARIANT {invariant}\n"))?
        .with_path_cfg(&format!("{SPARE_CFG}INVARIANT {invariant}\n"))
}

#[test]
fn a_boolean_with_a_spare_code_compares_as_core_does() -> Checked {
    Folder::new("spare", SPARE, CFG)?
        .with_path_cfg(SPARE_CFG)?
        .agrees_with_core(1)?;
    spare("spare-violation", "One")?.agrees_with_core(1)?;
    spare("spare-back", "Back")?.agrees_with_core(1)?;
    // Induction reasons about states that are not reachable; it starts from
    // the states that hold no spare code, so Core's success is proved.
    let folder = spare("spare-induction", "Back")?;
    assert_eq!(folder.core()?["verdict"], "success");
    let (status, row) = folder.induction(1, 1)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "inductive-safety", "{row:?}");
    // With `TypeOK` configured the path takes its layout, which holds
    // `b = FALSE, x = 1`: a state that satisfies `Back` and steps to
    // `b = FALSE, x = 0`, which does not. The step is satisfiable, so the
    // induction is inconclusive, never a proof: the row stands for the
    // bounded path alone.
    let typed = Folder::new(
        "spare-typed-induction",
        SPARE,
        &format!("{CFG}INVARIANT Back\n"),
    )?;
    let (status, row) = typed.induction(1, 1)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(row.get("model_proved"), Some(&Json::Bool(false)), "{row:?}");
    assert_eq!(text(&row, "verdict"), "induction-inconclusive", "{row:?}");
    assert_eq!(
        row.get("induction")
            .and_then(|induction| induction.get("step")),
        Some(&Json::Str("sat".to_owned())),
        "{row:?}"
    );
    Ok(())
}

/// 10^6 initial records, held as one choice rather than expanded.
const WIDE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE r
TypeOK == r \in [f : [1..3 -> 0..9], g : [1..3 -> 0..9]]
Init == r \in [f : [1..3 -> 0..9], g : [1..3 -> 0..9]]
Next == r' = r
====
";

#[test]
fn more_than_100000_initial_records_are_counted() -> Checked {
    Folder::new("wide", WIDE, CFG)?.stutters_from(1_000_000)
}

/// One field alone offers 7^6 functions.
const WIDE_FIELD: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE r
TypeOK == r \in [f : [1..6 -> 0..6], b : BOOLEAN]
Init == r \in [f : [1..6 -> 0..6], b : BOOLEAN]
Next == r' = r
====
";

#[test]
fn a_field_of_more_than_100000_functions_is_counted() -> Checked {
    Folder::new("wide-field", WIDE_FIELD, CFG)?.stutters_from(2 * 117_649)
}

/// A table with positions 1 and 2 travels with its message. Reading it
/// through the set binder preserves both its domain and its two entries.
const TABLE_MESSAGES: &str = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLES x, msgs
Message(k) == [table |-> [i \in 1..2 |-> IF i=1 THEN k ELSE 2-k]]
Messages == [table : [1..2 -> 0..2]]
Init == x=0 /\ msgs={}
Next == x<2 /\ x'=x+1 /\ msgs'=msgs \cup {Message(x)}
TypeOK == x \in 0..2 /\ msgs \subseteq Messages
Safe == /\ Cardinality(msgs)=x
        /\ \A r \in msgs : r \in Messages /\ r.table[1] + r.table[2] = 2
Bad == \A r \in msgs : r.table[1]=0
====
";

#[test]
fn messages_with_positional_functions_preserve_their_table_entries() -> Checked {
    for prop in ["Safe", "Bad"] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {prop}\nCHECK_DEADLOCK FALSE\n");
        Folder::new("table-message", TABLE_MESSAGES, &cfg)?.agrees_with_core(2)?;
    }
    Ok(())
}

/// The growing set of votes changes the filter and a quantified domain.
const QUORUM_FILTER: &str = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLE votes
V == {1,2}
Messages == [src : V, voters : SUBSET V]
Init == votes={}
Next == votes # V /\ votes' = IF votes={} THEN {1} ELSE V
TypeOK == votes \subseteq V
Remaining == {m \in Messages: votes \subseteq m.voters}
Safe == /\ Cardinality(Remaining) = (IF votes={} THEN 8 ELSE IF votes={1} THEN 4 ELSE 2)
        /\ \A m \in [src : V, voters : SUBSET votes] : m.voters \subseteq votes
Bad == Cardinality(Remaining)=8
Fault == Cardinality({m \in Messages: m.voters=votes /\ 1 \div Cardinality(m.voters)=1}) = 2
====
";

#[test]
fn filters_keep_exactly_the_records_containing_the_observed_votes() -> Checked {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK ";
    for prop in ["Safe", "Bad"] {
        let folder = Folder::new("quorum-filter", QUORUM_FILTER, &format!("{cfg}{prop}\n"))?;
        folder.agrees_with_core(2)?;
    }
    Folder::new("quorum-fault", QUORUM_FILTER, &format!("{cfg}Fault\n"))?
        .refuses_on_path("division by zero")
}

/// A message carries a quorum as one set-valued field. A duplicate
/// message changes no state but contributes a generated successor.
#[test]
fn quorum_records_keep_their_voters_when_sent_and_filtered() -> Checked {
    let source = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLE msgs
Voters == {1,2}
Quorums == {{1},{2},{1,2}}
Message(v,q) == [src |-> v, votes |-> q]
Messages == SPACE
Init == msgs = {}
Next == /\ Cardinality(msgs)<2
        /\ \E v \in Voters, q \in Quorums : v \in q /\ msgs' = msgs \cup {Message(v,q)}
TypeOK == BOUND
Safe == \A m \in msgs : m.src \in m.votes
Bad == Cardinality({m \in msgs: 1 \in m.votes})<=1
====
";
    for (space, bound) in [
        (
            "[src : Voters, votes : Quorums]",
            r"msgs \subseteq Messages",
        ),
        (
            r"{Message(v,q) : v \in Voters, q \in Quorums}",
            r"msgs \subseteq Messages",
        ),
        (
            "[src : Voters, votes : SUBSET Voters]",
            r"msgs \subseteq Messages",
        ),
        (
            "[votes : SUBSET Voters, src : Voters]",
            r"msgs \in SUBSET Messages",
        ),
    ] {
        let module = source.replace("SPACE", space).replace("BOUND", bound);
        for (prop, expected) in [("Safe", Status::Success), ("Bad", Status::Violation)] {
            let cfg =
                format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {prop}\nCHECK_DEADLOCK FALSE\n");
            let folder = Folder::new("message-quorum", &module, &cfg)?;
            let path = Strategy::symbolic_path(vec![3], None, PathReceipt::default());
            for strategy in [Strategy::Symbolic, Strategy::compiled(1), path.clone()] {
                let bounded = strategy == path;
                let mut request =
                    CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
                request.proof_key = ProofKey::None;
                let (status, row) = folder.run(request)?;
                assert_eq!(status, expected, "{module} {row:?}");
                if status == Status::Violation {
                    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                    folder.replay()?;
                } else if !bounded {
                    for (key, count) in [("generated", 21_u64), ("distinct", 11), ("depth", 3)] {
                        assert_eq!(row.get(key), Some(&Json::from(count)), "{row:?}");
                    }
                }
            }
        }
    }
    Ok(())
}

/// Three voters give 24 possible messages. A guard over every pair of sent
/// messages is still one test, so `auto` keeps the finite strategy it picks
/// here instead of expanding the guard and then running Core. The counts are
/// TLC's; the second guard has two witnesses for some messages.
#[test]
fn a_guard_over_all_pairs_of_messages_stays_symbolic() -> Checked {
    let source = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLES x, msgs
Voters == {1,2,3}
Messages == [src : Voters, votes : SUBSET Voters]
Init == x = 0 /\ msgs = {}
Send == /\ Cardinality(msgs) < 2
        /\ \E m \in Messages : msgs' = msgs \cup {m}
        /\ x' = x
Agree == /\ GUARD
         /\ x' = (x + 1) % 3
         /\ msgs' = msgs
Next == Send \/ Agree
TypeOK == x \in 0..2 /\ msgs \subseteq Messages
Safe == Cardinality(msgs) < 3
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Safe\nCHECK_DEADLOCK FALSE\n";
    for (guard, generated) in [
        (
            r"\A m, n \in msgs : (m.src = n.src => m.votes = n.votes)",
            2452_u64,
        ),
        (r"\A m \in msgs : (m.src = 1 \/ 2 \in m.votes)", 2422),
    ] {
        let module = source.replace("GUARD", guard);
        let folder = Folder::new("message-pairs", &module, cfg)?;
        for strategy in [Strategy::Symbolic, Strategy::compiled(1), Strategy::auto(1)] {
            let mut request =
                CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
            request.proof_key = ProofKey::None;
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            assert_eq!(outcome, Outcome::Done(Status::Success), "{guard}");
            let row = rows.pop().ok_or("no row")?;
            for (key, count) in [("generated", generated), ("distinct", 903), ("depth", 5)] {
                assert_eq!(row.get(key), Some(&Json::from(count)), "{guard} {row:?}");
            }
        }
    }
    Ok(())
}

/// Two overlapping witnesses for each of fourteen messages give up to 2^14
/// equal steps from a state. They are counted, not listed one by one, so
/// `auto` keeps the finite strategy and `compiled` stays under its limit on
/// action witnesses. The counts are TLC's.
#[test]
fn a_guard_with_two_witnesses_for_each_message_stays_symbolic() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLES x, msgs, acked
M == 1..14
Init == x = 0 /\ msgs = {} /\ acked = {}
Send == /\ Cardinality(msgs) < 2
        /\ \E m \in M : msgs' = msgs \cup {m}
        /\ UNCHANGED <<x, acked>>
Ack == /\ Cardinality(acked) < 1
       /\ \E m \in msgs : acked' = acked \cup {m}
       /\ UNCHANGED <<x, msgs>>
Close == /\ \A m \in msgs : (m \in acked \/ x = 1)
         /\ x' = (x + 1) % 3
         /\ UNCHANGED <<msgs, acked>>
Next == Send \/ Ack \/ Close
TypeOK == x \in 0..2 /\ msgs \subseteq M /\ acked \subseteq M
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let folder = Folder::new("message-overlap", module, cfg)?;
    for strategy in [Strategy::Symbolic, Strategy::compiled(1), Strategy::auto(1)] {
        let mut request =
            CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
        request.proof_key = ProofKey::None;
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        assert_eq!(outcome, Outcome::Done(Status::Success));
        let row = rows.pop().ok_or("no row")?;
        for (key, count) in [("generated", 2335_u64), ("distinct", 906), ("depth", 6)] {
            assert_eq!(row.get(key), Some(&Json::from(count)), "{row:?}");
        }
    }
    Ok(())
}

const SENT_MESSAGES: &str = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLES votes, msgs
V == {1,2}
Quorums == {{}, {1}, {2}, {1,2}}
Messages == [src : {1,2}, voters : Quorums]
Send == [src |-> IF 1 \in votes THEN 1 ELSE 2, voters |-> votes]
Init == votes={} /\ msgs={}
Next == /\ votes # V
        /\ votes' = IF votes={} THEN {1} ELSE V
        /\ msgs' = msgs \cup {Send}
TypeOK == votes \subseteq V /\ msgs \subseteq Messages
Safe == /\ Cardinality(msgs) = Cardinality(votes)
        /\ \A m \in msgs : m.voters # votes /\ m.voters \subseteq votes
Bad == \A m \in msgs : m.voters = {}
Weights == [m \in Messages |-> Cardinality(m.voters)]
IndexOK == Weights[Send] = Cardinality(votes)
IndexBad == Weights[Send] = 0
Outside == Weights[[voters |-> votes \cup {3}, src |-> 1]] = 1
Updated == [Weights EXCEPT ![Send] = @ + 1]
UpdateOK == /\ Updated[Send] = Cardinality(votes) + 1
            /\ [Weights EXCEPT ![[src |-> 3, voters |-> votes]] = 1 \div 0] = Weights
UpdateBad == Updated[[voters |-> {}, src |-> 2]] = 1
UpdateFault == [Weights EXCEPT ![Send] = 1 \div 0] = Weights
====
";

/// Sending a message captures exactly the current votes. An absent
/// voter must stay absent in the earlier message after a vote arrives.
#[test]
fn sent_records_retain_the_set_at_the_time_of_sending() -> Checked {
    message_checks("sent-record", "Safe", "Bad")
}

#[test]
fn functions_read_the_key_for_the_current_set_of_votes() -> Checked {
    message_checks("sent-index", "IndexOK", "IndexBad")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Outside\nCHECK_DEADLOCK FALSE\n";
    Folder::new("bad-index", SENT_MESSAGES, cfg)?
        .refuses_on_path("index outside finite function domain")
}

#[test]
fn a_message_update_changes_only_its_key_and_reads_only_a_present_value() -> Checked {
    message_checks("sent-update", "UpdateOK", "UpdateBad")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK UpdateFault\nCHECK_DEADLOCK FALSE\n";
    let folder = Folder::new("bad-update", SENT_MESSAGES, cfg)?;
    for (status, row) in [folder.whole(false)?, folder.path(3)?] {
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(text(&row, "verdict"), "evaluation-error");
        assert_eq!(text(&row, "reason"), "division by zero");
        assert_eq!(text(&row, "error_class"), "TLC_NESTED_EXPRESSION");
        assert_eq!(row.get("tlc_exit_status"), Some(&Json::from(75_u64)));
        assert_eq!(row.get("depth"), Some(&Json::from(1_u64)));
    }
    Ok(())
}

fn message_checks(name: &str, safe: &str, bad: &str) -> Checked {
    for (prop, expected) in [(safe, Status::Success), (bad, Status::Violation)] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {prop}\nCHECK_DEADLOCK FALSE\n");
        let folder = Folder::new(name, SENT_MESSAGES, &cfg)?;
        // The two transitions reach a terminal state at depth three.
        folder.agrees_with_core(2)?;
        let mut request = CheckRequest::new(
            folder.file("Model.tla"),
            folder.file("Model.cfg"),
            Strategy::compiled(1),
        );
        request.proof_key = ProofKey::None;
        request.type_invariant = Some("TypeOK".to_owned());
        let (status, row) = folder.run(request)?;
        assert_eq!(status, expected, "{row:?}");
        if status == Status::Violation {
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            folder.replay()?;
        } else {
            for key in ["generated", "distinct", "depth"] {
                assert_eq!(row.get(key), Some(&Json::from(3_u64)), "{row:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn guards_bound_the_set_values_in_a_message() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLE votes
Init == votes={}
Next == /\ Cardinality(votes)<2
        /\ votes'=IF votes={} THEN {1} ELSE {1,2}
TypeOK == votes \subseteq 1..13
Safe == Cardinality(votes)<=2 => \A m \in {[voters |-> votes]} : m.voters=votes
Bad == LET Msg == [voters |-> votes]
       IN /\ Cardinality(votes)<=1 => \A m \in {Msg} : m.voters=votes
          /\ Cardinality(votes)=2 => \A m \in {Msg} : m.voters={}
Fault == Cardinality(votes)<=2 => \A m \in {[voters |-> votes]} : 2 \in m.voters => 1 \div 0=0
Wide == Cardinality({[voters |-> votes]})=1
====
";
    let guarded = |prop: &str| {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {prop}\nCHECK_DEADLOCK FALSE\n");
        Folder::new("guarded-quorum", module, &cfg)
    };
    for (prop, expected) in [("Safe", Status::Success), ("Bad", Status::Violation)] {
        let folder = guarded(prop)?;
        folder.agrees_with_core(2)?;
        let mut request = CheckRequest::new(
            folder.file("Model.tla"),
            folder.file("Model.cfg"),
            Strategy::compiled(1),
        );
        request.proof_key = ProofKey::None;
        request.type_invariant = Some("TypeOK".to_owned());
        let (status, row) = folder.run(request)?;
        assert_eq!(status, expected, "{row:?}");
        if status == Status::Violation {
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            folder.replay()?;
        } else {
            for key in ["generated", "distinct", "depth"] {
                assert_eq!(row.get(key), Some(&Json::from(3_u64)), "{row:?}");
            }
        }
    }
    // All thirteen voters really are possible in the initial layer.
    // A narrow inferred layout cannot avoid this field limit.
    let broad = module.replace("Init == votes={}", r"Init == votes \in SUBSET (1..13)");
    for (prop, source) in [
        ("Wide", module),
        ("Fault", module),
        ("Wide", broad.as_str()),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {prop}\nCHECK_DEADLOCK FALSE\n");
        let folder = Folder::new("quorum-limit", source, &cfg)?;
        let mut request = CheckRequest::new(
            folder.file("Model.tla"),
            folder.path_cfg(),
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        );
        request.type_invariant = Some("TypeOK".to_owned());
        let (status, row) = folder.run(request)?;
        if source == broad {
            assert_eq!(status, Status::Unsupported, "{row:?}");
            assert_eq!(text(&row, "reason"), "set field exceeds 4096 alternatives");
        } else if prop == "Fault" {
            crate::symbolic_golden::evaluation(status, &row, 76, true);
            assert_eq!(text(&row, "reason"), "division by zero");
            assert_eq!(row.get("depth"), Some(&Json::from(3_u64)));
            folder.replay()?;
        } else {
            assert_eq!(status, Status::Success, "{row:?}");
            assert_eq!(text(&row, "verdict"), "bounded-safe");
            assert_eq!(text(&row, "layout"), "inferred");
            assert_eq!(row.get("state_bits"), Some(&Json::from(2_u64)));
        }
    }
    Ok(())
}
