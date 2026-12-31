//! Symbolic paths without a layout invariant: the layout is read from
//! `Init` and grown by the assignments that leave it, and every answer is
//! exact for the original question.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path =
            std::env::temp_dir().join(format!("dive-path-layout-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// Writes `Model.tla` and `Model.cfg` and checks `bound` with no
    /// `--type-invariant`.
    fn check(
        &self,
        module: &str,
        cfg: &str,
        bound: u32,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        std::fs::write(self.file("Model.tla"), module)?;
        std::fs::write(self.file("Model.cfg"), cfg)?;
        self.run(CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
        ))
    }

    fn run(&self, mut request: CheckRequest) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let _ = std::fs::remove_file(self.file("word.json"));
        request.trace = Some(self.file("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        let row = rows.pop().ok_or("no row")?;
        Ok((status, row))
    }

    /// Replays the written word against the model, independently of the
    /// check.
    fn replay(&self) -> Checked {
        let text = std::fs::read_to_string(self.file("word.json"))?;
        let word = json(&serde_json::from_str(&text)?);
        let revision = Revision::new(self.file("Model.tla"), self.file("Model.cfg"));
        symbolic::validate_trace(&revision, &word, Replay::Tlc)?;
        Ok(())
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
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

fn depth(row: &Row) -> Option<i64> {
    row.get("path_depth")
        .and_then(Json::as_int)
        .and_then(|d| i64::try_from(d).ok())
}

const COUNTER: &str = r"---- MODULE Model ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
Safe == x # 3
====
";

#[test]
fn an_invariant_partial_in_induction_can_use_an_inferred_layout() -> Checked {
    check_induction_partial(
        "induction-invariant-partial",
        Some(76),
        "division by zero",
        r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = (x + 1) % 3
Safe == 6 \div (3 - x) >= 0
====
",
    )
}

#[test]
fn an_action_partial_in_induction_can_use_an_inferred_layout() -> Checked {
    check_induction_partial(
        "induction-action-partial",
        None,
        "modulus must be a positive integer",
        r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = (x + 1 + (0 % (3 - x))) % 3
Safe == x >= 0
====
",
    )
}

fn check_induction_partial(name: &str, exit: Option<u64>, reason: &str, module: &str) -> Checked {
    let folder = Folder::new(name)?;
    std::fs::write(folder.file("Model.tla"), module)?;
    std::fs::write(
        folder.file("Model.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Safe\n",
    )?;
    assert_eq!(core(&folder)?["verdict"], "success");
    let request = CheckRequest::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
        Strategy::symbolic_path(vec![3], Some(1), PathReceipt::default()),
    );
    let mut explicit = request.clone();
    explicit.type_invariant = Some("TypeOK".to_owned());
    let (status, row) = folder.run(explicit)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), reason);

    let (status, row) = folder.run(request.clone())?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "inductive-safety");
    assert_eq!(text(&row, "layout"), "inferred");
    assert_eq!(row.get("model_proved"), Some(&Json::Bool(true)));
    assert_eq!(
        row.get("active_properties"),
        Some(&Json::Array(vec![Json::from("TypeOK"), Json::from("Safe")]))
    );

    let reached = module.replace("% 3", "% 4");
    std::fs::write(folder.file("Model.tla"), reached)?;
    let (status, row) = folder.run(request)?;
    assert_eq!(text(&row, "reason"), reason);
    if let Some(exit) = exit {
        crate::symbolic_golden::evaluation(status, &row, exit, true);
        folder.replay()
    } else {
        assert_eq!(status, Status::Unsupported, "{row:?}");
        Ok(())
    }
}

#[test]
fn an_unused_boolean_operand_on_spare_codes_does_not_drop_action_witnesses() -> Checked {
    let folder = Folder::new("spare-operand")?;
    let module = r"---- MODULE Model ----
EXTENDS Integers
VARIABLES x,i
TypeInvariant == x \in 0..2 /\ i \in 0..2
Init == x=0 /\ i=0
Next == i<2 /\ (TRUE \/ TRUE) /\ i'=i+1 /\ x'=x
Safe == x \in 0..2 \/ 2
Implies == x \notin 0..2 => 2
And == ~(x \notin 0..2 /\ 2)
Bad == i<2
Live == i<2 \/ x=1 \/ 2
====
";
    std::fs::write(folder.file("Model.tla"), module)?;
    for (inv, expected) in [
        ("Safe Implies And", Status::Success),
        ("Safe Implies And Bad", Status::Violation),
        ("Live", Status::Unsupported),
    ] {
        let cfg =
            format!("INIT Init\nNEXT Next\nINVARIANT TypeInvariant {inv}\nCHECK_DEADLOCK FALSE\n");
        std::fs::write(folder.file("Model.cfg"), cfg)?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ] {
            let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
            let mut request =
                CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
            request.proof_key = symbolic::ProofKey::None;
            let (status, row) = folder.run(request)?;
            assert_eq!(status, expected, "{inv} {row:?}");
            if status == Status::Unsupported {
                assert_eq!(text(&row, "reason"), "expected a Boolean expression");
            } else if status == Status::Violation {
                let (key, at) = if bounded {
                    ("path_depth", 2_u64)
                } else {
                    ("depth", 3_u64)
                };
                assert_eq!(row.get(key), Some(&Json::from(at)));
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                folder.replay()?;
            } else if bounded {
                assert_eq!(text(&row, "verdict"), "bounded-safe");
            } else {
                for (key, count) in [("generated", 5_u64), ("distinct", 3), ("depth", 3)] {
                    assert_eq!(row.get(key), Some(&Json::from(count)), "{row:?}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_layout_grown_from_init_values_answers_the_bound() -> Checked {
    let folder = Folder::new("values")?;
    // Core reaches x = 3 after three steps with N = 5.
    let cfg = "CONSTANT N = 5\nINIT Init\nNEXT Next\nINVARIANT Safe\n";
    let (status, row) = folder.check(COUNTER, cfg, 5)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(3));
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    folder.replay()?;
    // The binding records that no layout invariant was used.
    let query = row.get("query").ok_or("no query")?;
    assert_eq!(query.get("type_invariant"), Some(&Json::Null));
    // With N = 3 the counter never reaches 3.
    let (status, row) = folder.check(COUNTER, &cfg.replace("N = 5", "N = 3"), 5)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe");
    Ok(())
}

#[test]
fn a_layout_that_keeps_growing_is_refused_by_name() -> Checked {
    let folder = Folder::new("growing")?;
    let module = COUNTER.replace("(x + 1) % N", "x + 1");
    let cfg = "CONSTANT N = 5\nINIT Init\nNEXT Next\nINVARIANT Big\n";
    let module = module.replace("Safe == x # 3", "Big == x < 100");
    // The layout takes one trial for each value the path meets.
    for bound in [5, 20] {
        let (status, row) = folder.check(&module, cfg, bound)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe");
    }
    // A field with more than 256 alternatives costs its share of a budget
    // each time it grows. A path that spends it is a named refusal, never a
    // clean bound.
    let module = module.replace("x < 100", "x < 1000");
    let (status, row) = folder.check(&module, cfg, 257)?;
    assert_eq!(status, Status::Success, "{row:?}");
    let (status, row) = folder.check(&module, cfg, 400)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "inferred layout exceeds 256 alternatives at one field and the budget for larger values"
    );
    Ok(())
}

/// A two-house riddle in the shape of the Einstein puzzle: `Init` is a
/// conjunction of memberships, nothing moves, and the claim is the negated
/// answer.
const RIDDLE: &str = r#"---- MODULE Model ----
EXTENDS Naturals
VARIABLES color1, color2, pet1, pet2
vars == <<color1, color2, pet1, pet2>>
Init ==
    /\ color1 \in {"red", "blue"}
    /\ color2 \in {"red", "blue"}
    /\ pet1 \in {"cat", "dog"}
    /\ pet2 \in {"cat", "dog"}
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars
Solution == /\ color1 = "red" /\ color2 = "blue"
            /\ pet2 = "cat" /\ pet1 # pet2
FindSolution == ~Solution
====
"#;

#[test]
fn an_init_of_memberships_is_its_own_layout() -> Checked {
    let folder = Folder::new("riddle")?;
    let cfg = "INVARIANT FindSolution\nSPECIFICATION Spec\n";
    let (status, row) = folder.check(RIDDLE, cfg, 5)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(0), "a one-state word");
    folder.replay()?;
    // A clue no initial state meets: the claim holds on every state.
    let changed = RIDDLE.replace(r#"pet2 = "cat""#, r#"pet2 = "fish""#);
    let (status, row) = folder.check(&changed, cfg, 5)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe");
    Ok(())
}

/// Core's report on the folder's model, at one worker.
fn core(folder: &Folder) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: folder.file("Model.tla"),
        config: Some(folder.file("Model.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

/// The admitted states of each completed bound of `row`.
fn admitted(row: &Row) -> Vec<i64> {
    row.get("completed_bounds")
        .and_then(|bounds| match bounds {
            Json::Array(bounds) => Some(bounds.clone()),
            _ => None,
        })
        .unwrap_or_default()
        .iter()
        .filter_map(|bound| bound.get("admitted_states").and_then(Json::as_int))
        .filter_map(|states| i64::try_from(states).ok())
        .collect()
}

/// Asserts that Core and the symbolic path find the violation at one depth
/// and that the path's word replays.
fn agrees_on_violation(folder: &Folder, module: &str, cfg: &str, bound: u32) -> Checked {
    let (status, row) = folder.check(module, cfg, bound)?;
    let core = core(folder)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let length = core["counterexample"]["trace"]["states"]
        .as_array()
        .map(Vec::len)
        .ok_or_else(|| format!("no trace in {core}"))?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), i64::try_from(length - 1).ok(), "{row:?}");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    folder.replay()
}

#[test]
fn only_assign_sequence_alternatives_under_the_snapshot_guard() -> Checked {
    let folder = Folder::new("snapshot-guard")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT Nil = Nil\n";
    let template = r"---- MODULE Model ----
EXTENDS Integers, Sequences
CONSTANT Nil
VARIABLES f,i
Init == i=0 /\ f = [j \in {1} |-> <<>>]
V == IF i=0 THEN Nil ELSE <<i>>
Next == i<2 /\ i'=i+1 /\ (STEP)
Inv == PROP
====
";
    for step in [
        "IF V=Nil THEN UNCHANGED f ELSE f'=[f EXCEPT ![1]=V]",
        r"(V=Nil /\ UNCHANGED f) \/ (V#Nil /\ f'=[f EXCEPT ![1]=V])",
        r"IF i=0 THEN UNCHANGED f ELSE f'=[j \in {1} |-> V]",
    ] {
        let model = template.replace("STEP", step);
        let safe = model.replace("PROP", r"i<2 \/ f[1]= <<1>>");
        let (status, row) = folder.check(&safe, cfg, 2)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe");
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let mut request =
                CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
            request.proof_key = symbolic::ProofKey::None;
            let (status, row) = folder.run(request)?;
            assert_eq!(status, Status::Success, "{row:?}");
            for key in ["generated", "distinct", "depth"] {
                assert_eq!(row.get(key), Some(&Json::from(3_u64)), "{row:?}");
            }
        }
        agrees_on_violation(
            &folder,
            &model.replace("PROP", r"i<2 \/ f[1]= <<2>>"),
            cfg,
            2,
        )?;
    }
    let live = template
        .replace("STEP", "f'=[f EXCEPT ![1]=V]")
        .replace("PROP", "Len(f[1])<2");
    let (status, row) = folder.check(&live, cfg, 2)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "scalar assignment outside finite layout"
    );
    Ok(())
}

const PATHS: &str = r#"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<>> \/ s = <<"b", "a">>
Next == \/ s = <<>> /\ s' = Append(s, "a")
        \/ s = <<"b", "a">> /\ s' = Tail(s)
        \/ s = <<"a">> /\ s' = s
Safe == Len(s) <= 2
====
"#;

#[test]
fn a_sequence_reached_two_ways_is_one_state() -> Checked {
    let folder = Folder::new("two-ways")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\n";
    std::fs::write(folder.file("Model.tla"), PATHS)?;
    std::fs::write(folder.file("Model.cfg"), cfg)?;
    let core = core(&folder)?;
    assert_eq!(core["verdict"], "success", "{core}");
    assert_eq!(core["statistics"]["distinct"], 3, "{core}");
    // Depth 0 holds <<>> and <<"b", "a">>; both step to the one state
    // <<"a">>, which Append and Tail encode alike.
    let mut request = CheckRequest::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
        Strategy::symbolic_path(vec![0, 1, 2], None, PathReceipt::default()),
    );
    request.trace = Some(folder.file("word.json"));
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    assert!(
        matches!(outcome, Outcome::Done(Status::Success)),
        "{outcome:?}"
    );
    let row = rows.pop().ok_or("no row")?;
    assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
    assert_eq!(admitted(&row), vec![2, 1, 1], "{row:?}");
    Ok(())
}

#[test]
fn a_growing_sequence_takes_a_trial_per_length() -> Checked {
    let folder = Folder::new("growing-sequence")?;
    let module = r#"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<>>
Next == Len(s) < 4 /\ s' = Append(s, "a")
Short == Len(s) < 4
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Short\n";
    agrees_on_violation(&folder, module, cfg, 6)?;
    // A sequence that keeps growing has one state at each length, up to the
    // longest one a path lays out.
    let endless = module.replace("Len(s) < 4 /\\ ", "");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Huge\n";
    let endless = endless.replace("Short == Len(s) < 4", "Huge == Len(s) < 100");
    for bound in [20, 32] {
        let (status, row) = folder.check(&endless, cfg, bound)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
        assert_eq!(admitted(&row), vec![1], "{row:?}");
    }
    let (status, row) = folder.check(&endless, cfg, 33)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "inferred sequence layout exceeds 32 elements"
    );
    // A shorter counterexample is found before that.
    agrees_on_violation(&folder, &endless.replace("< 100", "< 20"), cfg, 33)?;
    Ok(())
}

#[test]
fn a_search_still_lays_out_sixteen_elements() -> Checked {
    let folder = Folder::new("search-sequence")?;
    let module = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<>>
Next == Len(s) < 16 /\ s' = Append(s, 1)
Fine == Len(s) <= 17
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Fine\nCHECK_DEADLOCK FALSE\n";
    std::fs::write(folder.file("Model.cfg"), cfg)?;
    let check = |module: &str| -> Result<_, Box<dyn std::error::Error>> {
        std::fs::write(folder.file("Model.tla"), module)?;
        let (model, config) = (folder.file("Model.tla"), folder.file("Model.cfg"));
        folder.run(CheckRequest::new(model, config, Strategy::Symbolic))
    };
    let (status, row) = check(module)?;
    assert_eq!(status, Status::Success, "{row:?}");
    let (status, row) = check(&module.replace("< 16", "< 17"))?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    let reason = text(&row, "reason");
    assert!(
        reason.starts_with("inferred sequence layout exceeds 16 elements"),
        "{reason}"
    );
    Ok(())
}

#[test]
fn whole_value_sequence_operators_agree_with_core() -> Checked {
    let cases = [
        (
            "concat",
            r#"Init == s = <<"a">>
Next == Len(s) < 3 /\ s' = s \o <<"b">>
Inv == s # <<"a", "b", "b">>"#,
        ),
        (
            "subseq",
            r#"Init == s = <<"a", "b", "c">>
Next == Len(s) > 0 /\ s' = SubSeq(s, 2, Len(s))
Inv == s # <<"c">>"#,
        ),
        (
            "selectseq",
            r#"Keep(e) == e # "x"
Init == s = <<"x">>
Next == Len(s) < 3 /\ s' = Append(s, "y")
Inv == SelectSeq(s, Keep) # <<"y", "y">>"#,
        ),
        (
            "except",
            r#"Init == s = <<"a", "a">>
Next == \/ s' = [s EXCEPT ![1] = "b"]
        \/ s' = [s EXCEPT ![2] = "b"]
Inv == s # <<"b", "b">>"#,
        ),
    ];
    for (name, body) in cases {
        let folder = Folder::new(name)?;
        let module = format!(
            "---- MODULE Model ----\nEXTENDS Naturals, Sequences\nVARIABLE s\n{body}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        agrees_on_violation(&folder, &module, cfg, 6)?;
    }
    Ok(())
}

/// Two processes and FIFO channels between them, in the shape of
/// `LamportMutex`: a request is appended to the channel, the head is received
/// and acknowledged, and the claim is that no process ever holds two
/// acknowledgements.
const FIFO: &str = r#"---- MODULE Model ----
EXTENDS Naturals, Sequences
Proc == {1, 2}
VARIABLES network, acks
Init == /\ network = [p \in Proc |-> [q \in Proc |-> <<>>]]
        /\ acks = [p \in Proc |-> 0]
Request(p) == /\ acks[p] < 2
              /\ network' = [network EXCEPT ![p] = [q \in Proc |->
                     IF q = p THEN network[p][q] ELSE Append(network[p][q], "req")]]
              /\ UNCHANGED acks
Receive(p, q) == /\ network[q][p] # <<>>
                 /\ LET m == Head(network[q][p]) IN
                    /\ m = "req"
                    /\ network' = [network EXCEPT ![q][p] = Tail(@)]
                    /\ acks' = [acks EXCEPT ![q] = @ + 1]
Next == \E p \in Proc : Request(p) \/ \E q \in Proc \ {p} : Receive(p, q)
Few == \A p \in Proc : acks[p] < 2
====
"#;

#[test]
fn a_fifo_violation_decodes_and_replays() -> Checked {
    let folder = Folder::new("fifo")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Few\nCHECK_DEADLOCK FALSE\n";
    agrees_on_violation(&folder, FIFO, cfg, 8)
}

const TAIL: &str = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<1>>
Next == s' = Tail(s)
Inv == s # <<>>
====
";

/// An action's partial operator on a reached state does not hide that
/// state's violation: `Tail(<<>>)` is only taken from `<<>>`, which already
/// violates `Inv`. Core reports the violation at the second state.
#[test]
fn an_action_partial_leaves_the_violation_it_reaches() -> Checked {
    let folder = Folder::new("tail")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    agrees_on_violation(&folder, TAIL, cfg, 4)
}

const RECORD_QUEUE: &str = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE r
Init == r = [q |-> <<>>, n |-> 0]
Next == /\ r.n < 3
        /\ r' = [r EXCEPT !.q = Append(@, r.n), !.n = @ + 1]
Short == Len(r.q) <= 2
====
";

/// A sequence in a record field is laid out structurally under the
/// record, grows a trial per length and decodes in a counterexample.
#[test]
fn a_sequence_in_a_record_field_grows_and_replays() -> Checked {
    let folder = Folder::new("record-queue")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Short\nCHECK_DEADLOCK FALSE\n";
    agrees_on_violation(&folder, RECORD_QUEUE, cfg, 5)
}

/// A record holding a structural sequence and a Boolean computed from it:
/// the record keeps its Boolean field as a scalar, membership reads the
/// sequence as its whole value, a function is applied to a ground sequence,
/// and a Boolean is tested against `BOOLEAN`.
const RECORD_FLAG: &str = r"---- MODULE Model ----
EXTENDS Naturals, Sequences
VARIABLE r
Cost == [s \in {<<>>, <<1>>, <<1, 1>>, <<1, 1, 1>>} |-> 2 * Len(s)]
Init == r = [q |-> <<>>, ok |-> FALSE]
Next == /\ Len(r.q) < 3
        /\ r' = [q |-> Append(r.q, 1), ok |-> r.q \in {<<>>, <<1>>}]
Cheap == r.ok \in BOOLEAN /\ Len(r.q) < 2 /\ Cost[<<1>>] = 2
====
";

/// The sequence field, the Boolean field computed by a sequence membership
/// and a function applied to a ground sequence agree with Core on the
/// violation.
#[test]
fn a_record_with_a_sequence_and_a_flag_agrees_with_core() -> Checked {
    let folder = Folder::new("record-flag")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Cheap\nCHECK_DEADLOCK FALSE\n";
    agrees_on_violation(&folder, RECORD_FLAG, cfg, 5)
}

/// A function applied to the symbolic sequence field reads its index in
/// each state (#1773), so the violation is Core's.
#[test]
fn a_function_of_a_symbolic_sequence_agrees_with_core() -> Checked {
    let folder = Folder::new("record-cost")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Cheap\nCHECK_DEADLOCK FALSE\n";
    let model = RECORD_FLAG.replace("Len(r.q) < 2 /\\ Cost[<<1>>] = 2", "Cost[r.q] < 4");
    assert!(model.contains("Cost[r.q] < 4"));
    agrees_on_violation(&folder, &model, cfg, 5)
}

/// The disabled state provides an encoding when no state survives, but
/// must never count as an initial witness or replace the surviving state.
#[test]
fn a_later_initial_test_can_rule_out_every_assigned_state() -> Checked {
    let folder = Folder::new("empty-layout")?;
    let source = r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
Init == PRED
Next == UNCHANGED x
Bad == x # 1
====";
    let module = folder.file("Model.tla");
    let config = folder.file("Model.cfg");
    std::fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT Bad\n")?;
    for (init, expected) in [
        (r"x=0 /\ x=1", Status::Success),
        (r"(x=0 /\ x=1) \/ x=1", Status::Violation),
    ] {
        std::fs::write(&module, source.replace("PRED", init))?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ] {
            let (status, row) =
                folder.run(CheckRequest::new(module.clone(), config.clone(), strategy))?;
            assert_eq!(status, expected, "{init}: {row:?}");
            if status == Status::Success {
                for key in ["generated", "distinct", "depth"] {
                    assert_eq!(row.get(key), Some(&Json::from(0_u64)), "{init}: {row:?}");
                }
            } else {
                assert_eq!(
                    row.get("trace_validated"),
                    Some(&Json::Bool(true)),
                    "{row:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn a_configured_layout_can_omit_a_process_variable() -> Checked {
    let folder = Folder::new("partial-declaration")?;
    let module = r"---- MODULE Model ----
EXTENDS Integers
VARIABLES x, pc
Init == x=0 /\ pc=0
Next == x'=1-x /\ pc'=2
TypeInvariant == x \in 0..1
Safe == pc # 1
====";
    let config = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Safe\n";
    let (status, row) = folder.check(module, config, 3)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "layout"), "inferred");
    for change in [
        module.replace("pc # 1", "pc # 2"),
        module.replace("0..1", "0..0"),
    ] {
        let (status, row) = folder.check(&change, config, 3)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("path_depth"), Some(&Json::from(1_u64)));
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    }
    let mut missing = CheckRequest::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
        Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
    );
    missing.type_invariant = Some("Typo".to_owned());
    let (status, row) = folder.run(missing)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(text(&row, "reason").contains("Typo"), "{row:?}");
    Ok(())
}

const LAYER_PROGRESS: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 8 \/ x' = 7
TypeOK == x \in 0..7
Keep == x < 7
Safe == IF x = 4 THEN 1 % (x - x) = 0 ELSE TRUE
====
";

#[test]
fn a_recheck_confirms_the_same_error_as_a_fresh_search() -> Checked {
    let folder = Folder::new("progress-constraint")?;
    std::fs::write(folder.file("Model.tla"), LAYER_PROGRESS)?;
    std::fs::write(
        folder.file("Model.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Safe\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n",
    )?;
    let mut request = CheckRequest::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
        Strategy::Symbolic,
    );
    let (status, confirmed) = folder.run(request.clone())?;
    assert_eq!(status, Status::Violation, "{confirmed:?}");
    assert_eq!(text(&confirmed, "verdict"), "evaluation-error");
    assert_eq!(
        confirmed.get("tlc_exit_status"),
        Some(&Json::from(76_usize))
    );
    folder.replay()?;

    request.revisions.push(Revision::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
    ));
    let (status, row) = folder.run(request)?;
    crate::symbolic_golden::evaluation(status, &row, 76, true);
    assert_eq!(text(&row, "error_class"), "TLC_INVARIANT_EVALUATION_FAILED");
    assert_eq!(text(&row, "reason"), "modulus must be a positive integer");
    assert_eq!(row.get("depth"), Some(&Json::from(5_usize)));
    folder.replay()
}

#[test]
fn an_unconfirmed_recheck_keeps_the_last_completed_sample() -> Checked {
    let folder = Folder::new("progress-unverified")?;
    // Core sees the earlier invariant violation first, so the failing
    // modulus in Safe cannot be reported as the outcome.
    let spec = LAYER_PROGRESS.replace("Safe ==", "First == x # 4\nSafe ==");
    std::fs::write(folder.file("Model.tla"), spec)?;
    std::fs::write(
        folder.file("Model.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK First Safe\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n",
    )?;
    let mut request = CheckRequest::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
        Strategy::Symbolic,
    );
    request.revisions.push(Revision::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
    ));
    for refine_domains in [false, true] {
        request.refine_domains = refine_domains;
        let (status, row) = folder.run(request.clone())?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), "modulus must be a positive integer");
        let sample = row
            .get("progress")
            .ok_or_else(|| format!("no progress: {row:?}"))?;
        // Layer five fails during the invariant scan. Seven was generated
        // at layer two and never admitted.
        assert_eq!(sample.get("depth"), Some(&Json::from(4_usize)));
        assert_eq!(sample.get("admitted_states"), Some(&Json::from(4_usize)));
        assert!(sample.get("nodes").and_then(Json::as_int).is_some());
        assert!(row.get("distinct").is_none());
    }
    Ok(())
}

#[test]
fn a_failed_recheck_does_not_report_the_previous_search() -> Checked {
    let folder = Folder::new("progress-revision")?;
    std::fs::write(folder.file("Model.tla"), LAYER_PROGRESS)?;
    std::fs::write(
        folder.file("Model.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
    )?;
    let mut request = CheckRequest::new(
        folder.file("Model.tla"),
        folder.file("Model.cfg"),
        Strategy::Symbolic,
    );
    request.revisions.push(Revision::new(
        folder.file("Missing.tla"),
        folder.file("Model.cfg"),
    ));
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    assert_eq!(outcome, Outcome::Done(Status::Unsupported), "{rows:?}");
    let [first, second] = rows.as_slice() else {
        return Err(format!("expected two revisions: {rows:?}").into());
    };
    assert_eq!(text(first, "verdict"), "success");
    assert!(first.get("progress").is_none());
    assert_eq!(text(second, "verdict"), "unsupported");
    assert!(second.get("progress").is_none());
    Ok(())
}

/// A function on exactly 1..n is a tuple. Keep a fixed map on its
/// original layout until assigning a tuple requires a sequence layout.
#[test]
fn functions_used_as_bounded_logs_grow_and_shrink() -> Checked {
    let folder = Folder::new("function-log")?;
    let template = r"---- MODULE Model ----
EXTENDS Integers, Sequences, TLC
VARIABLE f
Init == f = INITIAL
Next == ACTION
Inv == PROPERTY_TEST
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (initial, step, good, bad, count, violated) in [
        (
            r"<<>>",
            r"Len(f)<3 /\ f' = f @@ ((Len(f)+1) :> [id |-> Len(f)+1])",
            r"\A j \in DOMAIN f : f[j].id=j",
            r"\A j \in DOMAIN f : f[j].id<3",
            4_u64,
            4_u64,
        ),
        (
            r"[i \in 1..1 |-> <<>>]",
            r"Len(f) < 3 /\ f' = Append(f, <<>>)",
            "Len(f) <= 3",
            "Len(f) < 3",
            3_u64,
            3_u64,
        ),
        (
            r"[i \in {} |-> 1]",
            r"Len(f) < 3 /\ f' = Append(f, Len(f))",
            "Len(f) <= 3",
            "Len(f) < 3",
            4_u64,
            4_u64,
        ),
        (
            r"[i \in 1..2 |-> i]",
            r"Len(f)<4 /\ f' = [i \in 1..(Len(f)+1) |-> i]",
            r"\A j \in DOMAIN f : f[j]=j",
            "Len(f)<4",
            3_u64,
            3_u64,
        ),
        (
            r"[i \in {3,1,2} |-> i]",
            r"Len(f) > 0 /\ f' = Tail(f)",
            r"Len(f) = 0 \/ Head(f) = 4 - Len(f)",
            r"Len(f) = 0 \/ Head(f) <= 2",
            4_u64,
            3_u64,
        ),
    ] {
        let module = template.replace("INITIAL", initial).replace("ACTION", step);
        for (prop, expected) in [(good, Status::Success), (bad, Status::Violation)] {
            let module = module.replace("PROPERTY_TEST", prop);
            std::fs::write(folder.file("Model.tla"), &module)?;
            std::fs::write(folder.file("Model.cfg"), cfg)?;
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::symbolic_path(vec![5], None, PathReceipt::default()),
            ] {
                let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
                let mut request =
                    CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
                request.proof_key = symbolic::ProofKey::None;
                let (status, row) = folder.run(request)?;
                assert_eq!(status, expected, "{module} {row:?}");
                if status == Status::Violation {
                    assert_eq!(
                        row.get("trace_validated"),
                        Some(&Json::from(true)),
                        "{row:?}"
                    );
                    let key = if bounded { "path_depth" } else { "depth" };
                    let depth = if bounded { violated - 1 } else { violated };
                    assert_eq!(row.get(key), Some(&Json::from(depth)), "{row:?}");
                    folder.replay()?;
                } else if !bounded {
                    for key in ["generated", "distinct", "depth"] {
                        assert_eq!(row.get(key), Some(&Json::from(count)), "{row:?}");
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_moving_key_keeps_left_precedence_and_reports_a_missing_read() -> Checked {
    let folder = Folder::new("moving-key")?;
    let module = r"---- MODULE Model ----
EXTENDS Integers, TLC, FiniteSets
VARIABLE i
Init == i=0
Next == i<2 /\ i'=i+1
A == i :> (10+i)
B == (i+1) :> (20+i)
P == A @@ B
Q == (0 :> 99) @@ P
R == P @@ (0 :> 99)
Safe == /\ DOMAIN P={i,i+1}
        /\ P[i]=10+i /\ P[i+1]=20+i
        /\ Q[0]=99 /\ R[0]=(IF i=0 THEN 10 ELSE 99)
        /\ (i=0 => P[0]=10)
Bad == R[0]=10
Missing == P[0]=10
====
";
    let cfg = |inv: &str| format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n");
    let (status, row) = folder.check(module, &cfg("Safe"), 2)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe");
    agrees_on_violation(&folder, module, &cfg("Bad"), 2)?;
    let (status, row) = folder.check(module, &cfg("Missing"), 2)?;
    crate::symbolic_golden::evaluation(status, &row, 76, true);
    assert_eq!(text(&row, "reason"), "index outside finite function domain");
    assert_eq!(row.get("depth"), Some(&Json::from(2_u64)));
    folder.replay()?;
    Ok(())
}

#[test]
fn except_on_a_changing_domain_updates_only_existing_keys() -> Checked {
    let folder = Folder::new("map-except")?;
    let template = r"---- MODULE Model ----
EXTENDS Integers, TLC, FiniteSets
VARIABLES f,i
Init == i=0 /\ f = <<>>
Next == i<3 /\ i'=i+1 /\ f' = STEP
Inv == PROP
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (step, safe, bad) in [
        (
            r"[f EXCEPT ![2*(i-1)].v = @+1] @@ ((2*i) :> [v |-> i+1])",
            r"i<3 \/ f[2].v=3",
            r"i<2 \/ f[0].v=1",
        ),
        (
            r"[f EXCEPT ![2*i] = 1 \div 0] @@ ((2*i) :> i+1)",
            r"Cardinality(DOMAIN f)=i",
            r"i<3 \/ f[4]=1",
        ),
        (
            r"[f EXCEPT ![0] = @+1, ![0] = @+1] @@ ((2*i) :> i+1)",
            r"i=0 \/ f[0]=2*i-1",
            r"i<2 \/ f[0]=2",
        ),
    ] {
        let module = template.replace("STEP", step);
        let (status, row) = folder.check(&module.replace("PROP", safe), cfg, 3)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe");
        let mut request = CheckRequest::new(
            folder.file("Model.tla"),
            folder.file("Model.cfg"),
            Strategy::Symbolic,
        );
        request.proof_key = symbolic::ProofKey::None;
        let (status, row) = folder.run(request)?;
        assert_eq!(status, Status::Success, "{row:?}");
        for key in ["generated", "distinct", "depth"] {
            assert_eq!(row.get(key), Some(&Json::from(4_u64)), "{row:?}");
        }
        agrees_on_violation(&folder, &module.replace("PROP", bad), cfg, 3)?;
    }
    let fault = template
        .replace(
            "STEP",
            r"[f EXCEPT ![2*(i-1)] = 1 \div 0] @@ ((2*i) :> i+1)",
        )
        .replace("PROP", r"i \in 0..3");
    let (status, row) = folder.check(&fault, cfg, 3)?;
    crate::symbolic_golden::evaluation(status, &row, 255, true);
    assert_eq!(text(&row, "reason"), "division by zero");
    assert_eq!(row.get("depth"), Some(&Json::from(2_u64)));
    folder.replay()?;
    Ok(())
}

#[test]
fn a_conditional_assignment_replaces_the_map_domain() -> Checked {
    let folder = Folder::new("conditional-map")?;
    let template = r"---- MODULE Model ----
EXTENDS Integers, TLC
VARIABLES f,i
Init == i=0 /\ f = <<>>
Next == i<3 /\ i'=i+1 /\ f' = UPDATE
Inv == PROP
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (step, safe, bad) in [
        (
            r"IF i=1 THEN <<>> ELSE f @@ ((2*i) :> i+10)",
            r"DOMAIN f=CASE i=1 -> {0} [] i=3 -> {4} [] OTHER -> {}",
            r"i<3 \/ 4 \notin DOMAIN f",
        ),
        (
            r"IF i=0 THEN (4 :> <<>>) ELSE (2 :> 7)",
            r"i<2 \/ DOMAIN f={2}",
            r"i<2 \/ DOMAIN f={4}",
        ),
    ] {
        let module = template.replace("UPDATE", step);
        let (status, row) = folder.check(&module.replace("PROP", safe), cfg, 3)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe");
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let mut request =
                CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
            request.proof_key = symbolic::ProofKey::None;
            let (status, row) = folder.run(request)?;
            assert_eq!(status, Status::Success, "{row:?}");
            for key in ["generated", "distinct", "depth"] {
                assert_eq!(row.get(key), Some(&Json::from(4_u64)), "{row:?}");
            }
        }
        agrees_on_violation(&folder, &module.replace("PROP", bad), cfg, 3)?;
    }
    let missing = template
        .replace("UPDATE", "IF i=1 THEN <<>> ELSE f @@ ((2*i) :> i+10)")
        .replace("PROP", r"i<2 \/ f[0]=10");
    let (status, row) = folder.check(&missing, cfg, 3)?;
    crate::symbolic_golden::evaluation(status, &row, 76, true);
    assert_eq!(text(&row, "reason"), "index outside finite function domain");
    assert_eq!(row.get("depth"), Some(&Json::from(3_u64)));
    folder.replay()?;
    Ok(())
}

#[test]
fn a_later_step_can_expand_an_initially_fixed_map() -> Checked {
    let folder = Folder::new("map-after-counter")?;
    let module = r"---- MODULE Model ----
EXTENDS Integers, TLC
VARIABLES f,i
Init == i=0 /\ f = (1 :> 1)
Next == i<3 /\ i'=i+1 /\ (IF i=0 THEN UNCHANGED f ELSE f' = f @@ ((i+1) :> i+1))
Inv == DOMAIN f=1..(IF i=0 THEN 1 ELSE i)
Bad == i<2 \/ 2 \notin DOMAIN f
====
";
    std::fs::write(folder.file("Model.tla"), module)?;
    for (inv, expected) in [("Inv", Status::Success), ("Bad", Status::Violation)] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n");
        std::fs::write(folder.file("Model.cfg"), cfg)?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
        ] {
            let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
            let mut request =
                CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
            request.proof_key = symbolic::ProofKey::None;
            let (status, row) = folder.run(request)?;
            assert_eq!(status, expected, "{inv} {row:?}");
            if status == Status::Violation {
                let (key, at) = if bounded {
                    ("path_depth", 2_u64)
                } else {
                    ("depth", 3_u64)
                };
                assert_eq!(row.get(key), Some(&Json::from(at)), "{row:?}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                folder.replay()?;
            } else if bounded {
                assert_eq!(text(&row, "verdict"), "bounded-safe");
            } else {
                for key in ["generated", "distinct", "depth"] {
                    assert_eq!(row.get(key), Some(&Json::from(4_u64)), "{row:?}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn optional_integer_slots_preserve_empty_values_and_remove_absent_keys() -> Checked {
    let folder = Folder::new("optional-map")?;
    let template = r"---- MODULE Model ----
EXTENDS Integers, TLC, FiniteSets
VARIABLES f,i
Init == i=0 /\ f = <<>>
Next == i<2 /\ i'=i+1 /\ f' = UPDATE
Inv == TEST
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (step, safe, bad) in [
        (
            "f @@ ((2*i+2) :> [key |-> i+7])",
            r"\A k \in DOMAIN f : f[k].key=6+k \div 2",
            r"\A k \in DOMAIN f : f[k].key<8",
        ),
        (
            "((2*i) :> <<>>) @@ f",
            r"Cardinality(DOMAIN f)=i /\ \A k \in DOMAIN f : f[k]= <<>>",
            "Cardinality(DOMAIN f)<2",
        ),
        (
            "i :> i+7",
            r"i=0 \/ (DOMAIN f={i-1} /\ f[i-1]=i+6)",
            r"i<2 \/ 0 \in DOMAIN f",
        ),
    ] {
        let module = template.replace("UPDATE", step);
        for (inv, expected) in [(safe, Status::Success), (bad, Status::Violation)] {
            let module = module.replace("TEST", inv);
            std::fs::write(folder.file("Model.tla"), &module)?;
            std::fs::write(folder.file("Model.cfg"), cfg)?;
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
            ] {
                let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
                let mut request =
                    CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
                request.proof_key = symbolic::ProofKey::None;
                let (status, row) = folder.run(request)?;
                assert_eq!(status, expected, "{module} {row:?}");
                if status == Status::Violation {
                    let (key, at) = if bounded {
                        ("path_depth", 2_u64)
                    } else {
                        ("depth", 3_u64)
                    };
                    assert_eq!(row.get(key), Some(&Json::from(at)), "{row:?}");
                    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                    folder.replay()?;
                } else if bounded {
                    assert_eq!(text(&row, "verdict"), "bounded-safe");
                } else {
                    for key in ["generated", "distinct", "depth"] {
                        assert_eq!(row.get(key), Some(&Json::from(3_u64)), "{row:?}");
                    }
                }
            }
        }
    }
    let missing = template
        .replace("UPDATE", "f @@ ((2*i) :> 42)")
        .replace("TEST", r"i=0 \/ f[i-1]=42");
    let (status, row) = folder.check(&missing, cfg, 2)?;
    crate::symbolic_golden::evaluation(status, &row, 76, true);
    assert_eq!(text(&row, "reason"), "index outside finite function domain");
    assert_eq!(row.get("depth"), Some(&Json::from(3_u64)));
    folder.replay()?;
    Ok(())
}

#[test]
fn log_comparisons_check_the_domain_and_present_results() -> Checked {
    let folder = Folder::new("compare-domain")?;
    let module = r"---- MODULE Model ----
EXTENDS Integers, TLC
VARIABLES f,i
Init == i=0 /\ f = <<>>
Next == i<2 /\ i'=i+1 /\ f' = f @@ ((2*i) :> i+2)
Inv == PROP
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (predicate, expected) in [
        (r"f=[j \in DOMAIN f |-> 2+j \div 2]", Status::Success),
        (r"f \in [DOMAIN f -> 2..3]", Status::Success),
        (r"f \in [DOMAIN f -> Nat]", Status::Success),
        (r"i<2 \/ f=((0 :> 2) @@ (2 :> 3))", Status::Success),
        (r"f \in [DOMAIN f -> {2}]", Status::Violation),
        (r"i<2 \/ f \in [{0,1} -> Nat]", Status::Violation),
        (r"f=[j \in DOMAIN f |-> 2]", Status::Violation),
    ] {
        let input = module.replace("PROP", predicate);
        std::fs::write(folder.file("Model.tla"), &input)?;
        std::fs::write(folder.file("Model.cfg"), cfg)?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ] {
            let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
            let mut request =
                CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
            request.proof_key = symbolic::ProofKey::None;
            let (status, row) = folder.run(request)?;
            assert_eq!(status, expected, "{input} {row:?}");
            if status == Status::Violation {
                let (key, at) = if bounded {
                    ("path_depth", 2_u64)
                } else {
                    ("depth", 3_u64)
                };
                assert_eq!(row.get(key), Some(&Json::from(at)));
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                folder.replay()?;
            } else if bounded {
                assert_eq!(text(&row, "verdict"), "bounded-safe");
            } else {
                for key in ["generated", "distinct", "depth"] {
                    assert_eq!(row.get(key), Some(&Json::from(3_u64)), "{row:?}");
                }
            }
        }
    }
    let invalid = module.replace("PROP", r"f \in [DOMAIN f -> {1 \div 0}]");
    let (status, row) = folder.check(&invalid, cfg, 2)?;
    crate::symbolic_golden::evaluation(status, &row, 75, false);
    assert_eq!(text(&row, "reason"), "division by zero");
    assert_eq!(text(&row, "error_class"), "TLC_NESTED_EXPRESSION");
    assert_eq!(row.get("tlc_code"), Some(&Json::from(2103_u64)));
    for key in ["generated", "distinct"] {
        assert_eq!(row.get(key), Some(&Json::from(1_u64)), "{row:?}");
    }
    let mixed = module.replace("PROP", r"f \in [DOMAIN f -> BOOLEAN]");
    let (status, row) = folder.check(&mixed, cfg, 2)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), "incomparable finite values");
    Ok(())
}

#[test]
fn two_log_deletions_ignore_absent_indices_of_an_inferred_counter() -> Checked {
    let folder = Folder::new("double-deletion")?;
    let module = r"---- MODULE Model ----
EXTENDS Integers
VARIABLES f,i
Init == i=0 /\ f= <<1,2,3>>
Drop(g,n) == [k \in DOMAIN g \ {n} |-> g[k]]
Next == i<3 /\ i'=i+1 /\ f'=Drop(Drop(f,i),i+1)
Inv == DOMAIN f=(i+1)..3
Bad == i#2 \/ 1 \in DOMAIN f
====
";
    std::fs::write(folder.file("Model.tla"), module)?;
    for (inv, expected) in [("Inv", Status::Success), ("Bad", Status::Violation)] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n");
        std::fs::write(folder.file("Model.cfg"), cfg)?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
        ] {
            let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
            let mut request =
                CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
            request.proof_key = symbolic::ProofKey::None;
            let (status, row) = folder.run(request)?;
            assert_eq!(status, expected, "{inv} {row:?}");
            if status == Status::Violation {
                let (key, at) = if bounded {
                    ("path_depth", 2_u64)
                } else {
                    ("depth", 3_u64)
                };
                assert_eq!(row.get(key), Some(&Json::from(at)), "{row:?}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                folder.replay()?;
            } else if bounded {
                assert_eq!(text(&row, "verdict"), "bounded-safe");
            } else {
                for key in ["generated", "distinct", "depth"] {
                    assert_eq!(row.get(key), Some(&Json::from(4_u64)), "{row:?}");
                }
            }
        }
    }
    Ok(())
}

#[test]
fn removing_a_log_entry_keeps_the_original_indices() -> Checked {
    let folder = Folder::new("deleted-key")?;
    let module = r"---- MODULE Model ----
EXTENDS Integers, FiniteSets
VARIABLE f
Init == f = <<1,2>>
Next == \E id \in DOMAIN f : f' = [k \in (DOMAIN f \ {id}) |-> RESULT]
Safe == \A i \in DOMAIN f : f[i]=i
Bad == DOMAIN f#{}
Size == Cardinality(DOMAIN f)<=2
====
";
    for (result, inv, expected) in [
        ("f[k]", "Safe", Status::Success),
        ("f[k]", "Bad", Status::Violation),
        (r"1 \div (k-id)", "Size", Status::Success),
    ] {
        let input = module.replace("RESULT", result);
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n");
        std::fs::write(folder.file("Model.tla"), &input)?;
        std::fs::write(folder.file("Model.cfg"), &cfg)?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ] {
            let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
            let mut request =
                CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
            request.proof_key = symbolic::ProofKey::None;
            let (status, row) = folder.run(request)?;
            assert_eq!(status, expected, "{input} {row:?}");
            if status == Status::Violation {
                let (key, at) = if bounded {
                    ("path_depth", 2_u64)
                } else {
                    ("depth", 3_u64)
                };
                assert_eq!(row.get(key), Some(&Json::from(at)));
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                folder.replay()?;
            } else if bounded {
                assert_eq!(text(&row, "verdict"), "bounded-safe");
            } else {
                for (key, count) in [("generated", 5_u64), ("distinct", 4), ("depth", 3)] {
                    assert_eq!(row.get(key), Some(&Json::from(count)), "{row:?}");
                }
            }
        }
    }
    let input = module.replace("RESULT", r"1 \div (k-k)");
    let (status, row) = folder.check(
        &input,
        "INIT Init\nNEXT Next\nINVARIANT Size\nCHECK_DEADLOCK FALSE\n",
        2,
    )?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), "division by zero");
    Ok(())
}

#[test]
fn optional_map_entries_hold_the_sequence_at_the_time_of_the_write() -> Checked {
    let folder = Folder::new("sequence-map-entry")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let template = r"---- MODULE Model ----
EXTENDS Integers, TLC, Sequences, FiniteSets
VARIABLES q,f,i
Init == i=0 /\ f = <<>> /\ q= <<>>
Next == i<3 /\ i'=i+1 /\ q'=Append(q,i) /\ f'=STEP
Inv == PROP
====
";
    for (step, safe, bad) in [
        (
            "f @@ ((2*i) :> q)",
            r"i<3 \/ f[4]= <<0,1>>",
            r"i<3 \/ f[4]= <<0,2>>",
        ),
        (
            "f @@ (2 :> q)",
            r"i=0 \/ f[2]= <<>>",
            r"i<3 \/ f[2]= <<0,1>>",
        ),
        (
            "(2 :> q) @@ f",
            r"i<3 \/ f[2]= <<0,1>>",
            r"i<3 \/ f[2]= <<>>",
        ),
    ] {
        let model = template.replace("STEP", step);
        let (status, row) = folder.check(&model.replace("PROP", safe), cfg, 3)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe");
        let mut request = CheckRequest::new(
            folder.file("Model.tla"),
            folder.file("Model.cfg"),
            Strategy::Symbolic,
        );
        request.proof_key = symbolic::ProofKey::None;
        let (status, row) = folder.run(request)?;
        assert_eq!(status, Status::Success, "{row:?}");
        for key in ["generated", "distinct", "depth"] {
            assert_eq!(row.get(key), Some(&Json::from(4_u64)), "{row:?}");
        }
        agrees_on_violation(&folder, &model.replace("PROP", bad), cfg, 3)?;
    }
    let absent = template
        .replace("STEP", "f @@ ((2*i) :> q)")
        .replace("PROP", r"i=0 \/ Len(f[1])=0");
    let (status, row) = folder.check(&absent, cfg, 3)?;
    crate::symbolic_golden::evaluation(status, &row, 76, true);
    assert_eq!(text(&row, "reason"), "index outside finite function domain");
    assert_eq!(row.get("tlc_code"), Some(&Json::from(2111_u64)));
    for key in ["generated", "distinct", "depth"] {
        assert_eq!(row.get(key), Some(&Json::from(2_u64)), "{row:?}");
    }
    folder.replay()?;
    Ok(())
}
