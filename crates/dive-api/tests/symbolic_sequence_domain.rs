//! `DOMAIN` and `SelectSeq` over sequences that depend on the state, on
//! symbolic paths without a layout invariant, against Core (#1806).

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-sequence-domain-{name}-{}",
            std::process::id()
        ));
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
        let _ = std::fs::remove_file(self.file("word.json"));
        let mut request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
        );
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

/// A queue of numbers or of `<<n, 3 - n>>` pairs up to length 3.
fn queue(element: &str, rest: &str) -> String {
    format!(
        "---- MODULE Model ----\nEXTENDS Naturals, Sequences\nVARIABLE q\n\
         IsOdd(n) == n % 2 = 1\nOne(p) == p[1] = 1\nToSet(s) == {{s[i] : i \\in DOMAIN s}}\n\
         Init == q = <<>>\nNext == Len(q) < 3 /\\ \\E v \\in 1..2 : q' = Append(q, {element})\n\
         {rest}\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// Each holding invariant: Core succeeds and the bounded path is safe.
#[test]
fn selections_and_domains_of_a_growing_queue_agree_with_core() -> Checked {
    for (name, element, inv) in [
        ("kept", "v", r"Inv == Len(SelectSeq(q, IsOdd)) <= Len(q)"),
        (
            "kept-head",
            "v",
            r"Inv == LET s == SelectSeq(q, IsOdd) IN s # <<>> => s[1] = 1",
        ),
        ("domain", "v", r"Inv == \A i \in DOMAIN q : q[i] \in 1..2"),
        (
            "to-set",
            "<<v, 3 - v>>",
            r"Inv == {p[2] : p \in ToSet(SelectSeq(q, One))} \subseteq {2}",
        ),
    ] {
        let folder = Folder::new(name)?;
        std::fs::write(folder.file("Model.tla"), queue(element, inv))?;
        std::fs::write(folder.file("Model.cfg"), CFG)?;
        let core = core(&folder)?;
        assert_eq!(core["verdict"], "success", "{name}: {core}");
        let (status, row) = folder.check(&queue(element, inv), CFG, 3)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe", "{name}: {row:?}");
    }
    Ok(())
}

/// Each failing invariant: the path finds Core's violation at its depth.
#[test]
fn violations_over_selections_and_domains_agree_with_core() -> Checked {
    for (name, element, inv) in [
        ("kept-short", "v", r"Inv == Len(SelectSeq(q, IsOdd)) < 2"),
        ("domain-short", "v", r"Inv == \A i \in DOMAIN q : q[i] = 1"),
        (
            "to-set-small",
            "<<v, 3 - v>>",
            r"Inv == Cardinality(ToSet(SelectSeq(q, One))) < 1 \/ Len(q) < 2",
        ),
    ] {
        let folder = Folder::new(name)?;
        let module = queue(element, inv).replace("Sequences\n", "Sequences, FiniteSets\n");
        agrees_on_violation(&folder, &module, CFG, 5)?;
    }
    Ok(())
}

/// `s[i]` in a set map or filter over `DOMAIN s` is read only where `i` is
/// an index: the selection's shorter alternatives do not make it partial.
#[test]
fn an_index_bound_by_the_domain_is_read_only_inside_it() -> Checked {
    for (name, inv) in [
        (
            "bound-map",
            r"Inv == LET s == SelectSeq(q, IsOdd) IN {s[i] : i \in DOMAIN s} \subseteq {1}",
        ),
        (
            "bound-filter",
            r"Inv == LET s == SelectSeq(q, IsOdd) IN {i \in DOMAIN s : s[i] = 1} = DOMAIN s",
        ),
    ] {
        let folder = Folder::new(name)?;
        std::fs::write(folder.file("Model.tla"), queue("v", inv))?;
        std::fs::write(folder.file("Model.cfg"), CFG)?;
        assert_eq!(core(&folder)?["verdict"], "success", "{name}");
        let (status, row) = folder.check(&queue("v", inv), CFG, 3)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe", "{name}: {row:?}");
    }
    Ok(())
}

/// Each call must use its own captured cutoff. One predicate travels
/// through an operator argument and another is local to a LET expression.
#[test]
fn selection_reads_the_lexical_test_at_each_call() -> Checked {
    let definitions = r"Keep(P(_)) == SelectSeq(q, P)
Via(n) == Keep(LAMBDA e : e = n)
Local(n) == LET Match(e) == e = n IN SelectSeq(q, Match)
Inv == /\ Via(1) = Local(1)
       /\ Via(2) = SelectSeq(q, LAMBDA e : e = 2)
       /\ Len(Via(1)) + Len(Local(2)) = Len(q)";
    let module = queue("v", definitions);
    let folder = Folder::new("selection-closures")?;
    let (status, row) = folder.check(&module, CFG, 3)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe");
    assert_eq!(core(&folder)?["verdict"], "success");
    for (name, expression) in [("lambda", "Via(2)"), ("local", "Local(2)")] {
        let folder = Folder::new(name)?;
        let changed = module.replace("Via(1) = Local(1)", &format!("Via(1) = {expression}"));
        agrees_on_violation(&folder, &changed, CFG, 3)?;
    }
    Ok(())
}

/// A function's fixed domain.
#[test]
fn the_domain_of_a_function_agrees_with_core() -> Checked {
    let module = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE f
Init == f = [i \in 1..2 |-> 0]
Next == \E i \in DOMAIN f : f[i] = 0 /\ f' = [f EXCEPT ![i] = 1]
Inv == \E i \in DOMAIN f : f[i] = 0
====
";
    let folder = Folder::new("function")?;
    agrees_on_violation(&folder, module, CFG, 4)
}

/// `DOMAIN` of an integer is refused by name.
#[test]
fn the_domain_of_an_integer_is_refused_by_name() -> Checked {
    let folder = Folder::new("integer")?;
    let module = queue("v", r"Inv == DOMAIN Len(q) = {}");
    let (status, row) = folder.check(&module, CFG, 3)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "DOMAIN of a value that is not a function"
    );
    Ok(())
}

/// A selection whose test reads the state.
#[test]
fn a_state_dependent_test_agrees_with_core() -> Checked {
    let late = |bound: &str| {
        queue("v", &format!("Inv == Len(SelectSeq(q, Late)) <= {bound}"))
            .replace("IsOdd(n) ==", "Late(n) == n < Len(q)\nIsOdd(n) ==")
    };
    let folder = Folder::new("state-test")?;
    let (status, row) = folder.check(&late("3"), CFG, 3)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe", "{row:?}");
    assert_eq!(core(&folder)?["verdict"], "success");
    let folder = Folder::new("state-test-violation")?;
    agrees_on_violation(&folder, &late("1"), CFG, 5)
}

/// The partial read of an index outside a finite function domain (#1773)
/// never fires for `s[i]` with `i` bound by `DOMAIN s`, even in reached
/// states where `s` is shorter than its longest alternative: the holding
/// reads stay safe and the failing one finds Core's violation. An index
/// that `DOMAIN` does not bound is read outside the sequence in a reached
/// state and is refused by name, as Core stops there with an error.
#[test]
fn a_domain_bound_index_never_reads_outside_the_sequence() -> Checked {
    for (name, inv) in [
        (
            "bound-all",
            r"Inv == \A x \in {q[i] : i \in DOMAIN q} : x \in 1..2",
        ),
        (
            "bound-selected",
            r"Inv == LET s == SelectSeq(q, IsOdd) IN \A x \in {s[i] : i \in DOMAIN s} : x = 1",
        ),
    ] {
        let folder = Folder::new(name)?;
        std::fs::write(folder.file("Model.tla"), queue("v", inv))?;
        std::fs::write(folder.file("Model.cfg"), CFG)?;
        assert_eq!(core(&folder)?["verdict"], "success", "{name}");
        let (status, row) = folder.check(&queue("v", inv), CFG, 3)?;
        assert_eq!(status, Status::Success, "{name}: {row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe", "{name}: {row:?}");
    }
    let folder = Folder::new("bound-violation")?;
    agrees_on_violation(
        &folder,
        &queue("v", r"Inv == {q[i] : i \in DOMAIN q} \subseteq {1}"),
        CFG,
        5,
    )?;
    let folder = Folder::new("unbound")?;
    let unbound = queue(
        "v",
        r"Inv == Len(q) = 0 \/ {q[i] : i \in 1..2} \subseteq 1..2",
    );
    std::fs::write(folder.file("Model.tla"), &unbound)?;
    std::fs::write(folder.file("Model.cfg"), CFG)?;
    assert_eq!(core(&folder)?["verdict"], "evaluation-error");
    let (status, row) = folder.check(&unbound, CFG, 3)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(
        text(&row, "reason").contains("index outside finite function domain"),
        "{row:?}"
    );
    Ok(())
}
