//! An action that leaves the finite layout only from states the search
//! never reaches (#1847).
//!
//! The symbolic search records the sources of such an escape and refuses
//! only when a reached, constraint-admitted state is one of them, so it
//! answers Core's counts where every escaping source is unreachable.
//! Induction refuses a hypothesis that holds an escaping source. Every
//! other route reads the effects as exact and keeps the bind's refusal:
//! compiled, occupancy and symmetry; a property proof infers a layout. The
//! Python engine
//! (`scripts/symbolic/engine.py`) applies the same rule.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Mode, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
    Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// The bind's refusal of an escape, where it is not deferred.
const BIND: &str = "scalar assignment outside finite layout";

/// The search's refusal of a reached escaping source.
const REACHED: &str = "reachable source emits an assignment outside finite layout";

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Folder {
    /// A folder holding `Model.tla` and the configuration `Model.cfg`.
    fn new(name: &str, module: &str, cfg: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-reachable-escape-{name}-{}",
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

    fn request(&self, strategy: Strategy) -> CheckRequest {
        let mut request =
            CheckRequest::new(self.file("Model.tla"), self.file("Model.cfg"), strategy);
        request.proof_key = ProofKey::None;
        request.trace = Some(self.file("word.json"));
        request
    }

    /// The last row of `request`.
    fn run(request: &CheckRequest) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let mut rows = Vec::new();
        let outcome = symbolic::check(request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
    }

    fn check(&self, strategy: Strategy) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        Self::run(&self.request(strategy))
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

    /// The symbolic search succeeds with Core's counts.
    fn agrees(&self) -> Result<Row, Box<dyn std::error::Error>> {
        let core = self.core()?;
        assert_eq!(core["verdict"].as_str(), Some("success"), "{core}");
        let (status, row) = self.check(Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{row:?}");
        for key in ["distinct", "generated", "depth"] {
            let expected = core["statistics"][key].as_u64().map(Json::from);
            assert_eq!(row.get(key), expected.as_ref(), "{key}: {core}");
        }
        Ok(row)
    }

    /// Replays the word the last check wrote, independently of it.
    fn replay(&self) -> Checked {
        let text = std::fs::read_to_string(self.file("word.json"))?;
        let word = json(&serde_json::from_str(&text)?);
        let revision = Revision::new(self.file("Model.tla"), self.file("Model.cfg"));
        symbolic::validate_trace(&revision, &word, Replay::Default)?;
        Ok(())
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

fn refused(found: (Status, Row), reason: &str) {
    let (status, row) = found;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), reason, "{row:?}");
}

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// A counter that stops at 2. The guard also holds at 3, which the
/// counter never reaches, and the step leaves `0..3` from there.
const UNREACHED: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x # 2 /\ x' = x + 1
Safe == x <= 2
TypeOK == x \in 0..3
Bound == x < 3
====
";

/// The same counter without its stop: it reaches 3 and leaves the layout.
fn reached() -> String {
    UNREACHED.replace(r"Next == x # 2 /\ x' = x + 1", r"Next == x' = x + 1")
}

#[test]
fn an_escape_only_from_unreached_states_agrees_with_core() -> Checked {
    let folder = Folder::new("unreached", UNREACHED, &format!("{CFG}INVARIANT TypeOK\n"))?;
    let row = folder.agrees()?;
    assert_eq!(text(&row, "layout"), "invariant:TypeOK", "{row:?}");
    Ok(())
}

#[test]
fn a_reached_escaping_source_is_a_violation() -> Checked {
    let folder = Folder::new("reached", &reached(), &format!("{CFG}INVARIANT TypeOK\n"))?;
    let core = folder.core()?;
    assert_eq!(
        core["verdict"].as_str(),
        Some("invariant-violation"),
        "{core}"
    );
    let (status, row) = folder.check(Strategy::Symbolic)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(text(&row, "layout"), "inferred", "{row:?}");
    let expected = core["statistics"]["depth"].as_u64().map(Json::from);
    assert_eq!(row.get("depth"), expected.as_ref(), "{core}");
    folder.replay()
}

/// The escaping source 3 is generated but excluded by the constraint: it is
/// neither expanded nor refused, as Core does not expand it.
#[test]
fn an_escape_behind_the_constraint_is_never_taken() -> Checked {
    let cfg = format!("{CFG}INVARIANT TypeOK\nCONSTRAINT Bound\n");
    let folder = Folder::new("constraint", &reached(), &cfg)?;
    folder.agrees()?;
    Ok(())
}

/// A path bound whose last layer holds the escaping source answers within
/// the bound; one step more is Core's violation, with a replayed word.
#[test]
fn an_escape_at_the_last_path_layer_is_not_taken() -> Checked {
    let folder = Folder::new("path", &reached(), &format!("{CFG}INVARIANT TypeOK\n"))?;
    let path = |bound| {
        Folder::run(&folder.request(Strategy::symbolic_path(
            vec![bound],
            None,
            PathReceipt::default(),
        )))
    };
    let (status, row) = path(3)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
    assert_eq!(text(&row, "layout"), "invariant:TypeOK", "{row:?}");
    let (status, row) = path(4)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    folder.replay()
}

#[test]
fn induction_refuses_a_hypothesis_holding_an_escaping_source() -> Checked {
    // `Safe /\ TypeOK` leaves out 3 and is inductive.
    let folder = Folder::new(
        "inductive",
        UNREACHED,
        &format!("{CFG}INVARIANT Safe TypeOK\n"),
    )?;
    let mut request = folder.request(Strategy::Symbolic);
    request.mode = Mode::ProveInductive;
    let (status, row) = Folder::run(&request)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "proof"), "inductive-safety", "{row:?}");
    // `TypeOK` alone holds 3.
    let folder = Folder::new(
        "inductive-wide",
        UNREACHED,
        &format!("{CFG}INVARIANT TypeOK\n"),
    )?;
    let mut request = folder.request(Strategy::Symbolic);
    request.mode = Mode::ProveInductive;
    refused(Folder::run(&request)?, REACHED);
    Ok(())
}

#[test]
fn a_written_predicate_of_the_reached_states_verifies() -> Checked {
    let folder = Folder::new("predicate", UNREACHED, &format!("{CFG}INVARIANT TypeOK\n"))?;
    let file = folder.file("reached.json");
    let mut writing = folder.request(Strategy::Symbolic);
    writing.write_predicate = Some(file.clone());
    let (status, row) = Folder::run(&writing)?;
    assert_eq!(status, Status::Success, "{row:?}");
    let mut verifying = folder.request(Strategy::Symbolic);
    verifying.verify_predicate = Some(file);
    let (status, row) = Folder::run(&verifying)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "proof"), "inductive-safety", "{row:?}");
    verifying.budget.image_threads = 4;
    let (status, row) = Folder::run(&verifying)?;
    assert_eq!(row.get("workers_used"), Some(&Json::from(1_u64)));
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}

/// Inferring a single scalar alphabet cannot represent an integer
/// together with FALSE. Only expansion of the excluded row emits FALSE.
#[test]
fn compiled_checks_the_source_of_an_unrepresentable_successor() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..2
Keep == x # 2
Safe == x # 1
Init == x \in {0, 2}
Next == x' = IF x = 2 THEN FALSE ELSE 1 - x
====";
    let cfg = format!("{CFG}INVARIANT TypeOK\n");
    let kept = format!("{cfg}CONSTRAINT Keep\n");
    let ok = Folder::new("packed-excluded", module, &kept)?;
    let (status, row) = ok.check(Strategy::compiled(1))?;
    assert_eq!(status, Status::Success, "{row:?}");
    for (key, expected) in [("distinct", 2_u64), ("generated", 4), ("depth", 2)] {
        assert_eq!(row.get(key), Some(&Json::from(expected)), "{row:?}");
    }
    let bad = Folder::new(
        "packed-excluded-mutant",
        module,
        &format!("{kept}INVARIANT Safe\n"),
    )?;
    let (status, row) = bad.check(Strategy::compiled(1))?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(row.get("depth"), Some(&Json::from(2_u64)));
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    bad.replay()?;
    let live = Folder::new("packed-included", module, &cfg)?;
    refused(live.check(Strategy::compiled(1))?, REACHED);
    Ok(())
}

/// Inference still answers a model when it can represent every successor.
#[test]
fn routes_that_read_effects_as_exact_keep_the_refusal() -> Checked {
    let folder = Folder::new("exact", UNREACHED, &format!("{CFG}INVARIANT Safe TypeOK\n"))?;
    // The compiled search infers a layout that holds the escaping values.
    let (status, row) = folder.check(Strategy::compiled(1))?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "layout"), "inferred", "{row:?}");
    let (status, row) = folder.check(Strategy::occupancy(None))?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    let mut proof = folder.request(Strategy::Symbolic);
    proof.mode = Mode::PropertyProof {
        property: "Safe".to_owned(),
    };
    proof.type_invariant = Some("TypeOK".to_owned());
    // A property proof infers a layout that holds the escaping values.
    let (status, row) = Folder::run(&proof)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "layout"), "inferred", "{row:?}");
    proof.budget.image_threads = 4;
    let (status, row) = Folder::run(&proof)?;
    assert_eq!(row.get("workers_used"), Some(&Json::from(1_u64)));
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}

/// Each process counts to 1; a count of 2, never reached, would step to 3.
const PROCESSES: &str = r"---- MODULE Model ----
EXTENDS Naturals, TLC
CONSTANT Procs
VARIABLE c
TypeOK == c \in [Procs -> 0..2]
Init == c = [p \in Procs |-> 0]
Next == \E p \in Procs : c[p] # 1 /\ c' = [c EXCEPT ![p] = @ + 1]
Sym == Permutations(Procs)
====
";

#[test]
fn symmetry_keeps_the_refusal() -> Checked {
    let cfg = format!("CONSTANT Procs = {{p1, p2}}\n{CFG}INVARIANT TypeOK\n");
    let folder = Folder::new("processes", PROCESSES, &cfg)?;
    folder.agrees()?;
    let folder = Folder::new("symmetric", PROCESSES, &format!("{cfg}SYMMETRY Sym\n"))?;
    refused(folder.check(Strategy::Symbolic)?, BIND);
    Ok(())
}

/// A record layout the whole-values route takes, as it took the refused bind.
const RECORD: &str = r#"---- MODULE Model ----
VARIABLE r
TypeOK == r \in [s : {"a", "b", "c"}]
Init == TypeOK /\ r = [s |-> "a"]
Next == \/ r.s = "a" /\ r' = [s |-> "b"]
        \/ r.s = "c" /\ r' = [s |-> "d"]
====
"#;

#[test]
fn a_record_layout_keeps_the_whole_values_route() -> Checked {
    let folder = Folder::new("record", RECORD, &format!("{CFG}INVARIANT TypeOK\n"))?;
    let row = folder.agrees()?;
    assert_eq!(text(&row, "encoding"), "whole-values", "{row:?}");
    // The bind succeeds here too. A deferred escape selects the whole-values
    // route explicitly, while the ablation keeps the successful bit layout.
    let mut ordered = folder.request(Strategy::Symbolic);
    ordered.ablation.order_by_path = true;
    let (status, bits) = Folder::run(&ordered)?;
    assert_eq!(status, Status::Success, "{bits:?}");
    assert_ne!(text(&bits, "encoding"), "whole-values", "{bits:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(bits.get(key), row.get(key), "{key}: {bits:?}");
    }
    Ok(())
}

#[test]
fn serial_routes_report_one_worker_when_more_are_requested() -> Checked {
    let cfg = format!("{CFG}INVARIANT TypeOK\n");
    let records = Folder::new("serial", RECORD, &cfg)?;
    let bits = Folder::new("adaptive", UNREACHED, &format!("{cfg}INVARIANT Safe\n"))?;
    for width in [1, 4] {
        let expected = (width > 1).then(|| Json::from(1_u64));
        let mut request = records.request(Strategy::Symbolic);
        request.budget.image_threads = width;
        let (status, row) = Folder::run(&request)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "encoding"), "whole-values");
        assert_eq!(row.get("workers_used"), expected.as_ref());

        let mut request = bits.request(Strategy::Symbolic);
        request.budget.image_threads = width;
        let (status, row) = Folder::run(&request)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert!(row.get("workers_used").is_none(), "{row:?}");
        request.mode = Mode::ProveInductive;
        let (status, row) = Folder::run(&request)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(row.get("workers_used"), expected.as_ref());
    }
    let mutant = RECORD.replace("====", "Safe == r.s # \"b\"\n====");
    let violation = Folder::new("serial-failure", &mutant, &format!("{cfg}INVARIANT Safe\n"))?;
    let mut request = violation.request(Strategy::Symbolic);
    request.budget.image_threads = 4;
    let (status, row) = Folder::run(&request)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(text(&row, "encoding"), "whole-values");
    assert_eq!(row.get("workers_used"), Some(&Json::from(1_u64)));
    violation.replay()
}

#[test]
fn automatic_symbolic_search_is_serial() -> Checked {
    let source = UNREACHED.replace("x # 2", "x < 2");
    let folder = Folder::new("serial-auto", &source, &format!("{CFG}INVARIANT TypeOK\n"))?;
    let mut request = folder.request(Strategy::auto(4));
    request.trace = None;
    let (status, row) = Folder::run(&request)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "strategy"), "symbolic");
    assert_eq!(row.get("workers_used"), Some(&Json::from(1_u64)));
    Ok(())
}

/// The whole-values route is a plain search: a refinement, an ablation or an
/// induction proof keeps the bit-level bind, whose escape stays deferred.
#[test]
fn options_the_whole_values_route_cannot_honor_keep_the_bind() -> Checked {
    let folder = Folder::new(
        "record-options",
        RECORD,
        &format!("{CFG}INVARIANT TypeOK\n"),
    )?;
    let mut single = folder.request(Strategy::Symbolic);
    single.ablation.single_partition = true;
    let mut refined = folder.request(Strategy::Symbolic);
    refined.refine_domains = true;
    let mut inductive = folder.request(Strategy::Symbolic);
    inductive.mode = Mode::ProveInductive;
    for (name, request) in [
        ("single-partition", single),
        ("refine-domains", refined),
        ("prove-inductive", inductive),
    ] {
        let (_, row) = Folder::run(&request)?;
        assert_ne!(text(&row, "encoding"), "whole-values", "{name}: {row:?}");
    }
    Ok(())
}

/// A record layout no longer forces a refusal in the bit-level bind
/// when an initial equality tests an existing assignment (#2046).
#[test]
fn record_init_filters_the_existing_assignment() -> Checked {
    for initial in [
        r"r = [a |-> 0] /\ r = [a |-> 0]",
        r"r \in [a : 0..1] /\ r = [a |-> 0]",
        r"TypeInvariant /\ r = [a |-> 0]",
        r"(r = [a |-> 0] /\ r = [a |-> 1]) \/ r = [a |-> 0]",
    ] {
        let source = format!(
            r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE r
TypeInvariant == r \in [a : 0..1]
Bad == r.a # 0
Init == {initial}
Next == UNCHANGED r
===="
        );
        let folder = Folder::new(
            "record-filter",
            &source,
            &format!("{CFG}INVARIANT TypeInvariant\n"),
        )?;
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let (status, row) = folder.check(strategy)?;
            assert_eq!(status, Status::Success, "{initial}: {row:?}");
            for (key, expected) in [("generated", 2_u64), ("distinct", 1), ("depth", 1)] {
                assert_eq!(
                    row.get(key),
                    Some(&Json::from(expected)),
                    "{initial}: {row:?}"
                );
            }
        }
        let mutant = Folder::new(
            "record-filter-mutant",
            &source,
            &format!("{CFG}INVARIANT TypeInvariant Bad\n"),
        )?;
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![1], None, PathReceipt::default()),
        ] {
            let (status, row) = mutant.check(strategy)?;
            assert_eq!(status, Status::Violation, "{initial}: {row:?}");
            assert_eq!(
                row.get("depth"),
                Some(&Json::from(1_u64)),
                "{initial}: {row:?}"
            );
            mutant.replay()?;
        }
    }
    Ok(())
}

#[test]
fn a_singleton_boolean_guards_a_broadcast_outside_the_declared_type() -> Checked {
    let source = include_str!(
        "../../../conformance/corpus/symbolic-except/specifications/EarlyBroadcast/EarlyBroadcast.tla"
    ).replace("EarlyBroadcast", "Model");
    let cfg = include_str!(
        "../../../conformance/corpus/symbolic-except/specifications/EarlyBroadcast/EarlyBroadcast.cfg"
    );
    let folder = Folder::new("early-broadcast", &source, cfg)?;
    for strategy in [
        Strategy::Symbolic,
        Strategy::symbolic_path(vec![1], None, PathReceipt::default()),
    ] {
        let (status, row) = folder.check(strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("depth"), Some(&Json::from(2_u64)));
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        assert_eq!(
            row.get("ending")
                .and_then(|end| end.get("name"))
                .and_then(Json::as_str),
            Some("TypeInv")
        );
        folder.replay()?;
    }
    // With the guard closed, the assignment is unreachable.
    let closed = source.replace("{TRUE}", "{FALSE}");
    let folder = Folder::new("closed-broadcast", &closed, cfg)?;
    folder.agrees()?;
    Ok(())
}

#[test]
fn different_set_sizes_decide_an_offer_even_with_unrelated_elements() -> Checked {
    let source = include_str!(
        "../../../conformance/corpus/compiled-inferred-layout/specifications/MixedOffer/MixedOffer.tla"
    ).replace("MixedOffer", "Model");
    let cfg = include_str!(
        "../../../conformance/corpus/compiled-inferred-layout/specifications/MixedOffer/MixedOffer.cfg"
    );
    let folder = Folder::new("mixed-offer", &source, cfg)?;
    for strategy in [
        Strategy::Symbolic,
        Strategy::symbolic_path(vec![1], None, PathReceipt::default()),
    ] {
        let (status, row) = folder.check(strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("depth"), Some(&Json::from(2_u64)));
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        assert_eq!(
            row.get("ending")
                .and_then(|end| end.get("name"))
                .and_then(Json::as_str),
            Some("TypeOK")
        );
        folder.replay()?;
    }
    let valid = Folder::new("empty-offer", &source.replace("{{}}", "{}"), cfg)?;
    valid.agrees()?;
    // A singleton containing the empty set cannot be compared with
    // a singleton containing a string. Both have the same cardinality.
    let singleton = source.replace(r#"{"a", "b"}"#, r#"{"a"}"#);
    let invalid = Folder::new("invalid-offer", &singleton, cfg)?;
    refused(
        invalid.check(Strategy::symbolic_path(
            vec![1],
            None,
            PathReceipt::default(),
        ))?,
        "incomparable finite values",
    );
    Ok(())
}
