//! Symbolic paths over roles reached through `INSTANCE`: plain renamings are
//! read through, instances of root variables are written out, and any other
//! substitution keeps a named refusal.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path =
            std::env::temp_dir().join(format!("dive-instance-roles-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        std::fs::write(path.join("Counter.tla"), COUNTER)?;
        Ok(Self(path))
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// Writes `Wrap.tla` and `Wrap.cfg` and checks the length-five bound.
    fn check(&self, module: &str, cfg: &str) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        self.strategy(
            module,
            cfg,
            Strategy::symbolic_path(vec![5], None, PathReceipt::default()),
        )
    }

    fn strategy(
        &self,
        module: &str,
        cfg: &str,
        strategy: Strategy,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        std::fs::write(self.file("Wrap.tla"), module)?;
        std::fs::write(self.file("Wrap.cfg"), cfg)?;
        let _ = std::fs::remove_file(self.file("word.json"));
        let mut request = CheckRequest::new(self.file("Wrap.tla"), self.file("Wrap.cfg"), strategy);
        request.type_invariant = Some("TypeOK".to_owned());
        request.trace = Some(self.file("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        let row = rows.pop().ok_or("no row")?;
        Ok((status, row))
    }

    /// Replays the written word against the wrapper, independently of the
    /// check.
    fn replay(&self) -> Checked {
        let text = std::fs::read_to_string(self.file("word.json"))?;
        let word = json(&serde_json::from_str(&text)?);
        let revision = Revision::new(self.file("Wrap.tla"), self.file("Wrap.cfg"));
        symbolic::validate_trace(&revision, &word, Replay::Default)?;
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

const COUNTER: &str = r"---- MODULE Counter ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
Spec == Init /\ [][Next]_x
FairSpec == Init /\ [][Next]_x /\ WF_x(Next)
Fairness == \A i \in 1..2 : SF_x(Next /\ x # i)
ListSpec ==
    /\ Init
    /\ [][Next]_x
    /\ WF_x(Next)
    /\ Fairness
BoxSpec == Init /\ [][Next]_x /\ [](x # 3)
TypeOK == x \in 0..4
Safe == x # 3
====
";

const WRAP: &str =
    "---- MODULE Wrap ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\nINSTANCE Counter\n====\n";

const CFG: &str = "CONSTANT N = 5\nINIT Init\nNEXT Next\nINVARIANT TypeOK Safe\n";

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

fn ending(row: &Row) -> String {
    row.get("ending")
        .and_then(|e| e.get("name"))
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

#[test]
fn unnamed_renaming_instances_check_their_roles() -> Checked {
    let folder = Folder::new("renaming")?;
    // Core reaches x = 3 after three steps with N = 5.
    for cfg in [
        CFG,
        "CONSTANT N = 5\nSPECIFICATION Spec\nINVARIANT TypeOK Safe\n",
    ] {
        let (status, row) = folder.check(WRAP, cfg)?;
        assert_eq!(status, Status::Violation, "{cfg}: {row:?}");
        assert_eq!(depth(&row), Some(3), "{row:?}");
        assert_eq!(ending(&row), "Safe");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        folder.replay()?;
    }
    // With N = 3 the counter never reaches 3, so the length-five bound holds.
    let (status, row) = folder.check(WRAP, &CFG.replace("N = 5", "N = 3"))?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe");
    // The explicit `WITH x <- x, N <- N` is the same renaming.
    let explicit = WRAP.replace("INSTANCE Counter", "INSTANCE Counter WITH x <- x, N <- N");
    let (status, row) = folder.check(&explicit, CFG)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(3));
    folder.replay()?;
    Ok(())
}

#[test]
fn a_configured_instance_value_hides_the_original_body() -> Checked {
    let folder = Folder::new("assigned")?;
    let module = r"---- MODULE Wrap ----
EXTENDS Naturals
VARIABLE x
INSTANCE Leaf WITH v <- x
TypeOK == x \in 0..6
Init == x = 0
Next == x' = (x + D) % 7
Safe == x # 6
====";
    for (body, entry) in [("1", "D = 3"), ("v + 1", "D = [Leaf] 3")] {
        std::fs::write(
            folder.file("Leaf.tla"),
            format!("---- MODULE Leaf ----\nEXTENDS Naturals\nVARIABLE v\nD == {body}\n====\n"),
        )?;
        let cfg = format!("CONSTANT {entry}\nINIT Init\nNEXT Next\nINVARIANT TypeOK Safe\n");
        let (status, row) = folder.check(module, &cfg)?;
        assert_eq!(status, Status::Violation, "{entry}: {row:?}");
        assert_eq!(depth(&row), Some(2));
        assert_eq!(ending(&row), "Safe");
        folder.replay()?;
    }
    Ok(())
}

#[test]
fn a_named_renaming_instance_is_read_through() -> Checked {
    let folder = Folder::new("named")?;
    let wrap = "---- MODULE Wrap ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\n\
                C == INSTANCE Counter\n\
                Init == C!Init\nNext == C!Next\nTypeOK == C!TypeOK\nSafe == C!Safe\n====\n";
    let (status, row) = folder.check(wrap, CFG)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(3));
    folder.replay()?;
    Ok(())
}

#[test]
fn instances_with_different_captures_are_written_out() -> Checked {
    let folder = Folder::new("captures")?;
    // Conflating the two values of N would change the answer: with N = 2 the
    // counter stays below 3, with N = 5 it reaches 3.
    let pair = "---- MODULE Wrap ----\nEXTENDS Naturals\nVARIABLE x\n\
                Slow == INSTANCE Counter WITH N <- 2\nFast == INSTANCE Counter WITH N <- 5\n\
                Init == Slow!Init\nNext == Slow!Next\nTypeOK == Fast!TypeOK\nSafe == Fast!Safe\n\
                ====\n";
    let renamed = "---- MODULE Wrap ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE y\n\
                   INSTANCE Counter WITH x <- y\n====\n";
    let (status, row) = folder.check(pair, "INIT Init\nNEXT Next\nINVARIANT TypeOK Safe\n")?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe");
    // Renaming `x` to `y` is written out: Core reaches y = 3 after three
    // steps with N = 5.
    let (status, row) = folder.check(renamed, CFG)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(3));
    folder.replay()?;
    Ok(())
}

#[test]
fn the_exported_document_has_no_substitution_left() -> Checked {
    let folder = Folder::new("document")?;
    std::fs::write(folder.file("Wrap.tla"), WRAP)?;
    std::fs::write(folder.file("Wrap.cfg"), CFG)?;
    let input = symbolic::export_file(
        Path::new(&folder.file("Wrap.tla")),
        Path::new(&folder.file("Wrap.cfg")),
        symbolic::InputFormat::Safety,
        symbolic::Profile::Default,
    )?;
    let names: Vec<_> = input.invariants.iter().map(|i| i.name.as_str()).collect();
    assert_eq!(names, ["TypeOK", "Safe"]);
    let json = serde_json::to_string(&input)?;
    assert!(!json.contains("SubstRef"), "{json}");
    Ok(())
}

#[test]
fn fairness_in_the_specification_leaves_the_invariant_question() -> Checked {
    let folder = Folder::new("fairness")?;
    // Fairness constrains only infinite behaviors: the length-five answer is
    // the one of `Init /\ [][Next]_x`, as Core gives it.
    for spec in ["FairSpec", "ListSpec"] {
        let cfg = format!("CONSTANT N = 5\nSPECIFICATION {spec}\nINVARIANT TypeOK Safe\n");
        let (status, row) = folder.check(WRAP, &cfg)?;
        assert_eq!(status, Status::Violation, "{spec}: {row:?}");
        assert_eq!(depth(&row), Some(3));
        assert_eq!(ending(&row), "Safe");
        folder.replay()?;
        let (status, row) = folder.check(WRAP, &cfg.replace("N = 5", "N = 3"))?;
        assert_eq!(status, Status::Success, "{spec}: {row:?}");
        assert_eq!(text(&row, "verdict"), "bounded-safe");
    }
    // `[](x # 3)` is not fairness: as a premise it makes `Safe` hold on every
    // behavior of the specification, so dropping it would change the
    // question. Binding refuses it as TLC does. A configured `Spec` is
    // checked as a property, so `Safe` is still found violated.
    let cfg = "CONSTANT N = 5\nSPECIFICATION BoxSpec\nINVARIANT TypeOK Safe\n";
    let (status, row) = folder.check(WRAP, cfg)?;
    assert_eq!(status, Status::Unsupported, "{cfg}: {row:?}");
    let reason = "TLC cannot handle the temporal formula";
    assert!(text(&row, "reason").contains(reason), "{cfg}: {row:?}");
    let cfg = "CONSTANT N = 5\nSPECIFICATION FairSpec\nINVARIANT TypeOK Safe\nPROPERTY Spec\n";
    let (status, row) = folder.check(WRAP, cfg)?;
    assert_eq!(status, Status::Violation, "{cfg}: {row:?}");
    assert_eq!(
        text(&row, "verdict"),
        "invariant-violation",
        "{cfg}: {row:?}"
    );
    Ok(())
}

const SLOTS: &str = r"---- MODULE Slots ----
EXTENDS Naturals
CONSTANT N, Values
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
TypeOK == x \in 0..4
Safe == x \in Values
Counted == \A v \in Values : v # 7
====
";

/// A wrapper that instantiates `Slots` with `Values <- values` and checks
/// `invariant` of the instance.
fn slots(values: &str, invariant: &str) -> String {
    format!(
        "---- MODULE Wrap ----\nEXTENDS Integers\nCONSTANT N\nVARIABLE x\n\
         S == INSTANCE Slots WITH Values <- {values}\n\
         Init == S!Init\nNext == S!Next\nTypeOK == S!TypeOK\nSafe == S!{invariant}\n====\n"
    )
}

#[test]
fn a_constant_substituted_by_a_closed_expression_is_read_as_it() -> Checked {
    let folder = Folder::new("closed")?;
    std::fs::write(folder.file("Slots.tla"), SLOTS)?;
    // `x \in Int` holds in every state; Core's answer is bounded-safe.
    let (status, row) = folder.check(&slots("Int", "Safe"), CFG)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(text(&row, "verdict"), "bounded-safe");
    // With `0..2` the counter leaves the set after three steps.
    let (status, row) = folder.check(&slots("0..2", "Safe"), CFG)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(3));
    assert_eq!(ending(&row), "Safe");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    folder.replay()?;
    // The initial 0 is in `Int` and so not in `Int \ Nat`; quantifying over
    // `Int` is refused by name.
    let (status, row) = folder.check(&slots("Int \\ Nat", "Safe"), CFG)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(0));
    let (status, row) = folder.check(&slots("Int", "Counted"), CFG)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(
        text(&row, "reason").contains("standard operator NaturalsInt"),
        "{row:?}"
    );
    Ok(())
}

/// The root's finite set and the instance's unbounded set are both
/// read, even when the function set equality follows a state predicate.
#[test]
fn function_sets_use_the_configured_range_alongside_instance_membership() -> Checked {
    let folder = Folder::new("range")?;
    let cfg = "CONSTANT Nat = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT TypeOK Safe\n";
    let module = |comparison: &str| {
        format!(
            r"---- MODULE Wrap ----
EXTENDS Naturals
I == INSTANCE Naturals
VARIABLE x
TypeOK == x \in 0..2
Init == x = 0
Next == x' = (x + 1) % 3
Safe == (x \in I!Nat) /\ ({comparison})
====
"
        )
    };
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (status, row) = folder.strategy(
            &module("[{1} -> Nat] = [{1} -> {0, 1}]"),
            cfg,
            strategy.clone(),
        )?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(row.get("distinct"), Some(&Json::from(3_u64)));
        assert_eq!(row.get("generated"), Some(&Json::from(4_u64)));
        let (status, row) =
            folder.strategy(&module("[{1} -> Nat] = [{1} -> {0, 1, x}]"), cfg, strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("depth"), Some(&Json::from(3_u64)));
        folder.replay()?;
    }
    for comparison in [
        "[{1} -> Nat] = [{1} -> {0, 1}]",
        "[{1} -> Nat] # [{2} -> Nat]",
    ] {
        let (status, row) = folder.check(&module(comparison), cfg)?;
        assert_eq!(status, Status::Success, "{comparison}: {row:?}");
    }
    for (comparison, at) in [
        ("[{1} -> Nat] = [{1} -> {0}]", 0),
        ("[{1} -> Nat] = [{1} -> {0, 1, x}]", 2),
        ("[{1} -> Nat] # [{x} -> Nat]", 1),
    ] {
        let (status, row) = folder.check(&module(comparison), cfg)?;
        assert_eq!(status, Status::Violation, "{comparison}: {row:?}");
        assert_eq!(depth(&row), Some(at), "{comparison}: {row:?}");
        folder.replay()?;
    }
    for comparison in ["[{} -> Nat] = [{} -> {0}]", "[{1} -> {}] = [{2} -> {}]"] {
        let (status, row) = folder.check(&module(comparison), cfg)?;
        assert_eq!(status, Status::Unsupported, "{comparison}: {row:?}");
        assert!(
            text(&row, "reason").contains("nonempty domains and ranges"),
            "{row:?}"
        );
    }
    Ok(())
}

/// A configuration that gives `Nat` or `Int` a value replaces the set, so
/// membership is in that set, directly and through an instance substitution.
/// TLC reports `Safe` violated for `Nat = {0, 1}` (x = 0, 1, 2).
#[test]
fn a_configured_value_of_nat_or_int_replaces_the_set() -> Checked {
    let folder = Folder::new("replaced")?;
    std::fs::write(folder.file("Slots.tla"), SLOTS)?;
    let direct = |extends: &str, set: &str| {
        format!(
            "---- MODULE Wrap ----\nEXTENDS {extends}\nVARIABLE x\n\
             TypeOK == x \\in 0..3\nInit == x = 0\nNext == x' = (x + 1) % 4\n\
             Safe == x \\in {set}\n====\n"
        )
    };
    let cases = [
        (
            direct("Naturals", "Nat"),
            "CONSTANT Nat = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT TypeOK Safe\n",
        ),
        (
            direct("Integers", "Int"),
            "CONSTANT Int = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT TypeOK Safe\n",
        ),
        (
            slots("Nat", "Safe"),
            "CONSTANT N = 5\nCONSTANT Nat = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT TypeOK Safe\n",
        ),
        (
            slots("Int", "Safe"),
            "CONSTANT N = 5\nCONSTANT Int = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT TypeOK Safe\n",
        ),
    ];
    for (module, cfg) in cases {
        let (status, row) = folder.check(&module, cfg)?;
        assert_eq!(status, Status::Violation, "{module}{cfg}{row:?}");
        assert_eq!(depth(&row), Some(2), "{module}{cfg}{row:?}");
    }
    Ok(())
}

#[test]
fn a_named_instance_with_no_bindings_keeps_its_own_operator() -> Checked {
    let folder = Folder::new("plain-copy")?;
    std::fs::write(
        folder.file("Add.tla"),
        "---- MODULE Add ----\nEXTENDS Naturals\nF(v) == v + 1\n====\n",
    )?;
    let module = r"---- MODULE Wrap ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE Add
Call(v) == I!F(v)
G(v) == v + 2
Init == x = 0
Next == x < 3 /\ x' = Call(x)
TypeOK == x \in 0..4
Safe == x # 3
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Safe\nCHECK_DEADLOCK FALSE\n";
    let (status, row) = folder.check(module, cfg)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(3));
    assert_eq!(ending(&row), "Safe");
    folder.replay()?;
    let (status, row) = folder.check(
        &module.replace("x # 3", "x # 4"),
        &format!("{cfg}CONSTANT I!F <- G\n"),
    )?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(2));
    folder.replay()?;
    Ok(())
}
