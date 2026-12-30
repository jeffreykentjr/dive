//! Symbolic paths over sets whose members are sets, as in `APSpanTree`'s
//! `Edges` and `APCigaretteSmokers`' `Offers`: every answer is Core's. A
//! member set that depends on the state is each set it can be, and a step may
//! choose from a map of such sets.

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "dive-sets-of-sets-{name}-{}-{id}",
                std::process::id()
            ));
            match std::fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error),
            }
        }
    }

    fn file(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// Writes `Model.tla` and `Model.cfg` and checks paths of up to `bound`
    /// steps.
    fn check(
        &self,
        module: &str,
        cfg: &str,
        bound: u32,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        self.check_strategy(
            module,
            cfg,
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
        )
    }

    fn check_strategy(
        &self,
        module: &str,
        cfg: &str,
        strategy: Strategy,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        std::fs::write(self.file("Model.tla"), module)?;
        std::fs::write(self.file("Model.cfg"), cfg)?;
        let _ = std::fs::remove_file(self.file("word.json"));
        let mut request =
            CheckRequest::new(self.file("Model.tla"), self.file("Model.cfg"), strategy);
        request.trace = Some(self.file("word.json"));
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        let row = rows.pop().ok_or("no row")?;
        Ok((status, row))
    }

    /// Core's report on the files [`Self::check`] wrote, at one worker.
    fn core(&self) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
        let request = dive_api::CheckRequest {
            file: self.file("Model.tla"),
            config: Some(self.file("Model.cfg")),
            workers: Some(1),
            ..dive_api::CheckRequest::default()
        };
        Ok(dive_api::check_file(&request)?.to_json())
    }

    /// Replays the written word against the model, independently of the
    /// check.
    fn replay(&self) -> Checked {
        let text = std::fs::read_to_string(self.file("word.json"))?;
        let word = json(&serde_json::from_str(&text)?);
        let revision = Revision::new(self.file("Model.tla"), self.file("Model.cfg"));
        symbolic::validate_trace(&revision, &word, Replay::Default)?;
        Ok(())
    }

    /// Checks `module` both ways: a violation where Core finds one, at
    /// Core's depth and with a word that replays; bounded-safe otherwise.
    fn agrees_with_core(&self, module: &str, cfg: &str, bound: u32) -> Checked {
        let (status, row) = self.check(module, cfg, bound)?;
        let core = self.core()?;
        match core["verdict"].as_str() {
            Some("invariant-violation") => {
                assert_eq!(status, Status::Violation, "{row:?}");
                let length = core["counterexample"]["trace"]["states"]
                    .as_array()
                    .ok_or("no Core word")?
                    .len();
                assert_eq!(depth(&row), Some(i64::try_from(length)? - 1), "{core}");
                assert_eq!(ending(&row), core["property"].as_str().unwrap_or_default());
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                self.replay()?;
            }
            Some("success") => {
                assert_eq!(status, Status::Success, "{row:?}");
                assert_eq!(text(&row, "verdict"), "bounded-safe");
            }
            other => return Err(format!("Core answered {other:?}: {core}").into()),
        }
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

fn ending(row: &Row) -> String {
    row.get("ending")
        .and_then(|e| e.get("name"))
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

/// A configured set of sets, and a set of state variables tested against it.
const CONFIGURED: &str = r#"---- MODULE Model ----
CONSTANTS Nodes, Edges
VARIABLE at
NodesVal == {"a", "b", "c"}
EdgesVal == {{"a", "b"}, {"b", "c"}}
TypeInvariant == at \in Nodes
Init == at = "a"
Next == \E m \in Nodes : {at, m} \in Edges /\ at' = m
Far == at # "c"
Listed == {at, "b"} \in Edges \/ at = "b"
====
"#;

const CONFIGURED_CFG: &str =
    "CONSTANTS\n  Nodes <- NodesVal\n  Edges <- EdgesVal\nINIT Init\nNEXT Next\n";

/// A mapped set of sets, a function on it, and bound elements read as sets.
const MAPPED: &str = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
CONSTANT Items
VARIABLE n
ItemsVal == {1, 2, 3}
Offers == { Items \ {i} : i \in Items }
Price == [r \in Offers |-> Cardinality(r \cup {7})]
TypeInvariant == n \in 0..9
Init == n \in { Cardinality(r) - 2 : r \in Offers }
Next == \E r \in Offers :
          /\ 1 \in r
          /\ r \subseteq Items
          /\ n' = (n + Price[r] + IF 2 \in r THEN 1 ELSE 0) % 10
Small == n # 7
Listed == {1, 2, n + 10} \notin Offers /\ {1} \notin Offers /\ Items \notin Offers
====
";

const MAPPED_CFG: &str = "CONSTANT Items <- ItemsVal\nINIT Init\nNEXT Next\n";

/// Two checks can use the same model and worker count concurrently.
#[test]
fn two_copies_of_a_model_keep_distinct_inputs() -> Checked {
    let first = Folder::new("SetKeyMembers")?;
    std::fs::write(first.file("Model.cfg"), "INVARIANT Safe")?;
    let second = Folder::new("SetKeyMembers")?;
    assert_ne!(first.0, second.0);
    std::fs::write(second.file("Model.cfg"), "INVARIANT Low")?;
    drop(second);
    assert_eq!(
        std::fs::read_to_string(first.file("Model.cfg"))?,
        "INVARIANT Safe"
    );
    Ok(())
}

#[test]
fn sets_of_sets_agree_with_core() -> Checked {
    let folder = Folder::new("agree")?;
    // `Far` and `Small` fail after two steps; `Listed` holds throughout.
    for (module, cfg, invariant) in [
        (CONFIGURED, CONFIGURED_CFG, "Far"),
        (CONFIGURED, CONFIGURED_CFG, "Listed"),
        (MAPPED, MAPPED_CFG, "Small"),
        (MAPPED, MAPPED_CFG, "Listed"),
    ] {
        let cfg = format!("{cfg}INVARIANT TypeInvariant {invariant}\n");
        folder.agrees_with_core(module, &cfg, 4)?;
    }
    Ok(())
}

/// `{{x}}` is one of three sets, and `Low` fails where it is `{{2}}`.
#[test]
fn a_member_set_that_depends_on_the_state_is_each_set_it_can_be() -> Checked {
    let folder = Folder::new("state-member")?;
    let module = "---- MODULE Model ----\nEXTENDS Naturals, FiniteSets\nVARIABLE x\n\
                  TypeInvariant == x \\in 0..2\nInit == x = 0\nNext == x' = (x + 1) % 3\n\
                  Wrapped == {{x}} # {} /\\ Cardinality({{x}, {0}}) <= 2\n\
                  Low == {{x}} # {{2}}\n\
                  Paired == <<{x}, x>> \\in {<<{y}, y>> : y \\in 0..2}\n\
                  Apart == Cardinality({<<{x, y}, y>> : y \\in 0..1}) = 2\n\
                  Second == <<{x}, {x, 0}>> \\notin {<<{y}, {0, 1}>> : y \\in 0..2}\n====\n";
    for invariant in ["Wrapped", "Low", "Paired", "Apart", "Second"] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT TypeInvariant {invariant}\n");
        folder.agrees_with_core(module, &cfg, 3)?;
    }
    Ok(())
}

/// Steps that choose from a map of sets, with the pinned TLC's counts.
/// `Same` gives one set for several `s`; each counts once.
const CHOSEN: &str = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLES b, k
TypeOK == b \in SUBSET SUBSET (1..3) /\ k \in 1..3
Init == b = {{1, 2}, {3}} /\ k = 1
Turn == k' = (k % 3) + 1
Same == b' \in {b \ {s} : s \in SUBSET (1..3)} /\ Turn
Pick == CHOOSE s \in b : \A t \in b : Cardinality(t) <= Cardinality(s)
Moves(j) == LET pair(s) == <<s, {x \in s : x # j}>>
                moved == {pair(s) : s \in b} \cup {<<Pick, {j}>>}
                free == {<<s, m>> \in moved : m \notin b}
            IN {(b \ {s}) \cup {m} : <<s, m>> \in free}
Move == b # {} /\ b' \in Moves(k) /\ Turn
Start == k \in 1..3 /\ b \in {{s, {k}} : s \in {{1}, {2}}}
Stay == UNCHANGED <<b, k>>
====
";

#[test]
fn a_step_chooses_each_set_of_a_map_once() -> Checked {
    for (init, next, distinct, generated, depth) in [
        ("Init", "Same", 12, 25, 5),
        ("Init", "Move", 9, 10, 7),
        ("Start", "Stay", 6, 12, 1),
    ] {
        for typed in ["TypeOK", ""] {
            let cfg = format!(
                "INIT {init}\nNEXT {next}\nCHECK_DEADLOCK FALSE\n{}\n",
                if typed.is_empty() {
                    String::new()
                } else {
                    format!("INVARIANT {typed}")
                }
            );
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::compiled(4),
            ] {
                let folder = Folder::new("chosen")?;
                let (status, row) = folder.check_strategy(CHOSEN, &cfg, strategy)?;
                assert_eq!(status, Status::Success, "{next} {typed}: {row:?}");
                for (key, expected) in [
                    ("distinct", distinct),
                    ("generated", generated),
                    ("depth", depth),
                ] {
                    assert_eq!(
                        count(&row, key),
                        Some(expected),
                        "{next} {typed} {key}: {row:?}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// The steps reach 18 pieces, so a board over them can be 2^18 sets, more than
/// a member may. Pinned TLC counts.
const WIDE: &str = r"---- MODULE Model ----
EXTENDS Naturals, FiniteSets
VARIABLE b
Init == b = {{1}, {10}}
Next == b' \in {(b \ {s}) \cup {{(x % 18) + 1 : x \in s}} : s \in b}
Single == \A s \in b : Cardinality(s) = 1
Far == b # {{4}, {12}}
====
";

#[test]
fn a_step_chooses_from_a_map_with_more_sets_than_can_be_listed() -> Checked {
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let folder = Folder::new("wide")?;
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Single\n";
        let (status, row) = folder.check_strategy(WIDE, cfg, strategy.clone())?;
        assert_eq!(status, Status::Success, "{row:?}");
        for (key, expected) in [("distinct", 171), ("generated", 325), ("depth", 25)] {
            assert_eq!(count(&row, key), Some(expected), "{key}: {row:?}");
        }
        let (status, row) =
            folder.check_strategy(WIDE, &format!("{cfg}INVARIANT Far\n"), strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    }
    Ok(())
}

/// A module of the `symbolic-symmetry` corpus and its configuration.
macro_rules! corpus {
    ($name:literal) => {
        (
            $name,
            include_str!(concat!(
                "../../../conformance/corpus/symbolic-symmetry/specifications/",
                $name,
                "/",
                $name,
                ".tla"
            )),
            include_str!(concat!(
                "../../../conformance/corpus/symbolic-symmetry/specifications/",
                $name,
                "/",
                $name,
                ".cfg"
            )),
        )
    };
}

/// The row of `strategy` on a corpus module.
fn row_of(
    (name, module, cfg): (&str, &str, &str),
    strategy: Strategy,
) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let folder = Folder::new(&format!("{name}-{strategy:?}").replace([' ', '{', '}', ':'], ""))?;
    let (tla, config) = (
        folder.file(&format!("{name}.tla")),
        folder.file(&format!("{name}.cfg")),
    );
    std::fs::write(&tla, module)?;
    std::fs::write(&config, cfg)?;
    let mut rows = Vec::new();
    let outcome = symbolic::check(&CheckRequest::new(tla, config, strategy), &mut |row| {
        rows.push(row.clone());
    })?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no row: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

fn count(row: &Row, key: &str) -> Option<i64> {
    row.get(key)
        .and_then(Json::as_int)
        .and_then(|value| i64::try_from(value).ok())
}

/// The counts are the pinned TLC's, as in the corpus goldens.
#[test]
fn symmetry_over_set_keys_counts_orbits() -> Checked {
    for (model, distinct, generated) in [
        (corpus!("SetKeyMembers"), 4, 13),
        (corpus!("SetKeyDomain"), 4, 13),
        (corpus!("SetKeyLanes"), 104, 937),
        (corpus!("SetKeyLanesInvariant"), 16, 97),
        (corpus!("EmptyEffectWitnesses"), 6, 34),
        (corpus!("SetValuedScalar"), 2, 6),
        (corpus!("SetUnionMember"), 2, 5),
        (corpus!("ExceptAtVariable"), 18, 99),
    ] {
        let (status, row) = row_of(model, Strategy::Symbolic)?;
        assert_eq!(status, Status::Success, "{}: {row:?}", model.0);
        assert_eq!(
            count(&row, "distinct"),
            Some(distinct),
            "{}: {row:?}",
            model.0
        );
        assert_eq!(
            count(&row, "generated"),
            Some(generated),
            "{}: {row:?}",
            model.0
        );
    }
    Ok(())
}

/// Checked programs also count orbits that need permutations of model
/// values inside an index key, a scalar, or both. Pinned TLC counts.
#[test]
fn compiled_counts_symmetry_over_set_keys() -> Checked {
    for (model, distinct, generated, depth) in [
        (corpus!("SetKeyMembers"), 4, 13, 4),
        (corpus!("SetKeyDomain"), 4, 13, 4),
        (corpus!("SetKeyLanes"), 104, 937, 10),
        (corpus!("SetKeyLanesInvariant"), 16, 97, 7),
        (corpus!("EmptyEffectWitnesses"), 6, 34, 1),
        (corpus!("ExceptAtVariable"), 18, 99, 1),
        (corpus!("SetUnionMember"), 2, 5, 2),
    ] {
        for workers in [1, 4] {
            let (status, row) = row_of(model, Strategy::compiled(workers))?;
            assert_eq!(status, Status::Success, "{}: {row:?}", model.0);
            for (key, expected) in [
                ("distinct", distinct),
                ("generated", generated),
                ("depth", depth),
            ] {
                assert_eq!(
                    count(&row, key),
                    Some(expected),
                    "{} {key}: {row:?}",
                    model.0
                );
            }
        }
    }
    Ok(())
}

#[test]
fn compiled_replays_an_orbit_witness_and_refuses_asymmetric_inputs() -> Checked {
    let (name, module, cfg) = corpus!("SetKeyMembers");
    let bad = module.replace("====", "Safe == x # T\n====");
    let config = cfg.replace("INVARIANT TypeOK", "INVARIANT TypeOK Safe");
    let (status, row) = row_of((name, &bad, &config), Strategy::compiled(1))?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(count(&row, "depth"), Some(4), "{row:?}");
    assert_eq!(text(&row, "witness_strategy"), "compiled");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));

    let skew = module
        .replace("CONSTANT S", "CONSTANT S, K")
        .replace("x = {}", "x = {{K}}");
    let config = format!("{cfg}\nCONSTANT K = a\n");
    let (status, row) = row_of((name, &skew, &config), Strategy::compiled(1))?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "asymmetric Init, constraint or invariant (the layout inferred from Init was refused \
         too: asymmetric finite index domain or scalar alphabet)",
        "{row:?}"
    );
    Ok(())
}

/// `auto` must not take the packed search for these: it counts them with the
/// symbolic one.
#[test]
fn auto_counts_symmetry_over_set_keys() -> Checked {
    for (model, distinct, generated) in [
        (corpus!("SetKeyMembers"), 4, 13),
        (corpus!("SetKeyDomain"), 4, 13),
        (corpus!("SetKeyLanes"), 104, 937),
    ] {
        let (status, row) = row_of(model, Strategy::auto(1))?;
        assert_eq!(status, Status::Success, "{}: {row:?}", model.0);
        assert_eq!(text(&row, "strategy"), "symbolic", "{}: {row:?}", model.0);
        assert_eq!(
            count(&row, "distinct"),
            Some(distinct),
            "{}: {row:?}",
            model.0
        );
        assert_eq!(
            count(&row, "generated"),
            Some(generated),
            "{}: {row:?}",
            model.0
        );
    }
    Ok(())
}

/// `\E <<v>> \in {0, 1}` is an evaluation error in TLA+.
#[test]
fn a_tuple_pattern_over_scalars_is_refused() -> Checked {
    // TLC stops with an error the harness cannot record as a golden (exit 75,
    // context messages only), so the model is here and not in the corpus.
    let module = r"---- MODULE TuplePattern ----
VARIABLE x
TypeOK == x \in [a : {0, 1}]
Init == TypeOK /\ x.a = 0
Next == \E <<v>> \in {0, 1} : x' = [a |-> v]
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let (status, row) = row_of(("TuplePattern", module, cfg), Strategy::Symbolic)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "tuple binder arity differs from domain element"
    );
    Ok(())
}

const FAMILY_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nCHECK_DEADLOCK FALSE\n";
const FAMILY: &str = r"---- MODULE Model ----
EXTENDS Integers, FiniteSets
VARIABLE x
T == {{},{1},{2},{1,2}}
Init == x \in T
TypeInvariant == x \in T
Next == (COND) /\ UNCHANGED x
====";

const COPY: &str = r"---- MODULE Model ----
EXTENDS Integers, FiniteSets
VARIABLES x,y
T == {{},{1},{2},{1,2}}
Init == x = {} /\ y = {}
TypeInvariant == x \in T /\ y \subseteq {1,2}
Next == x' = EXPR /\ y' \in T
Bad == Cardinality(x) < 2
====";

/// The pinned one-worker TLC counts, including the initial choices.
fn family_counts(
    folder: &Folder,
    module: &str,
    generated: u64,
    distinct: u64,
    depth: u64,
) -> Checked {
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (status, row) = folder.check_strategy(module, FAMILY_CFG, strategy)?;
        assert_eq!(status, Status::Success, "{module}\n{row:?}");
        for (key, count) in [
            ("generated", generated),
            ("distinct", distinct),
            ("depth", depth),
        ] {
            assert_eq!(row.get(key), Some(&Json::from(count)), "{module}\n{row:?}");
        }
    }
    Ok(())
}

#[test]
fn a_variable_from_a_finite_family_is_a_set() -> Checked {
    let folder = Folder::new("family")?;
    for (guard, generated) in [
        ("x # {2,1}", 7),
        (r"x \cup {1} # {1,2}", 6),
        ("Cardinality(x) < 2", 7),
        (r"x \in SUBSET {1,2}", 8),
        (r"SUBSET x \subseteq T", 8),
        (r"\E e \in x : e = 1", 6),
        (r"x \subseteq {1,2}", 8),
        (r"1 \in x", 6),
        (r"2 \notin x", 6),
        (r"x \cap {1,2} = x", 8),
        (r"x \ {2} # {}", 6),
    ] {
        family_counts(&folder, &FAMILY.replace("COND", guard), generated, 4, 1)?;
    }
    Ok(())
}

#[test]
fn a_set_computed_from_the_state_can_be_a_family_member() -> Checked {
    let folder = Folder::new("family-copy")?;
    for (value, generated, distinct, depth) in [
        ("y", 65, 16, 3),
        (r"y \cup {1}", 37, 9, 3),
        (r"x \ {1}", 17, 4, 2),
        (r"x \cup y", 65, 16, 3),
    ] {
        family_counts(
            &folder,
            &COPY.replace("EXPR", value),
            generated,
            distinct,
            depth,
        )?;
    }
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
    ] {
        let (status, row) = folder.check_strategy(
            &COPY.replace("EXPR", "y"),
            &format!("{FAMILY_CFG}INVARIANT Bad\n"),
            strategy,
        )?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::Bool(true)),
            "{row:?}"
        );
        assert_eq!(ending(&row), "Bad");
        folder.replay()?;
    }
    Ok(())
}

#[test]
fn a_missing_set_cannot_alias_a_family_member() -> Checked {
    let folder = Folder::new("family-outside")?;
    let module = COPY
        .replace("EXPR", "y")
        .replace("x \\in T", "x \\in {{},{1},{2}}");
    // Pinned TLC reports `TypeInvariant` after three states.
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::compiled(4),
        Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
    ] {
        let (status, row) = folder.check_strategy(&module, FAMILY_CFG, strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(ending(&row), "TypeInvariant");
        assert_eq!(row.get("depth"), Some(&Json::from(3_u64)), "{row:?}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::Bool(true)),
            "{row:?}"
        );
        folder.replay()?;
    }
    Ok(())
}

#[test]
fn powersets_combine_with_finite_families() -> Checked {
    let folder = Folder::new("powerset-operation")?;
    for (cond, generated) in [
        (r"Cardinality((SUBSET x) \ {{}}) = 1", 6),
        (r"Cardinality((SUBSET x) \cup {{1}}) = 2", 6),
        (r"Cardinality({{1},{2}} \cap (SUBSET x)) = 1", 6),
        (r"Cardinality(T \ (SUBSET x)) = 3", 5),
    ] {
        family_counts(&folder, &FAMILY.replace("COND", cond), generated, 4, 1)?;
    }
    let module = FAMILY.replace("COND", "TRUE").replace(
        "====",
        r"Bad == {1} \notin ((SUBSET x) \ {{}})
====",
    );
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
    ] {
        let (status, row) =
            folder.check_strategy(&module, &format!("{FAMILY_CFG}INVARIANT Bad\n"), strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(ending(&row), "Bad");
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        folder.replay()?;
    }
    Ok(())
}

/// A PlusCal temporary first holds a model value and then a set.
const TEMPORARY: &str = r"---- MODULE Model ----
EXTENDS Naturals
CONSTANT unset
VARIABLES pc, temp
Init == pc = 0 /\ temp = [i \in {1} |-> unset]
Next == \/ pc = 0 /\ pc' = 1 /\ temp' = [temp EXCEPT ![1] = {1,2}]
        \/ pc = 1 /\ temp[1] # {} /\ pc' = 1
           /\ \E j \in temp[1] : temp' = [temp EXCEPT ![1] = @ \ {j}]
        \/ pc = 1 /\ temp[1] = {} /\ pc' = 2 /\ UNCHANGED temp
Safe == ((pc = 0) = (temp[1] = unset)) /\ (pc = 2 => temp[1] = {})
Bad == pc # 2
====";

#[test]
fn an_inferred_temporary_keeps_its_initial_value_distinct_from_the_empty_set() -> Checked {
    let folder = Folder::new("temporary-set")?;
    let cfg =
        "CONSTANT unset = unset\nINIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
    let (status, row) = folder.check_strategy(TEMPORARY, cfg, Strategy::Symbolic)?;
    assert_eq!(status, Status::Success, "{row:?}");
    for (key, count) in [("generated", 7_u64), ("distinct", 6), ("depth", 5)] {
        assert_eq!(row.get(key), Some(&Json::from(count)), "{row:?}");
    }
    let typed = cfg.replace("unset = unset", "unset = A_1");
    let (status, row) = folder.check_strategy(TEMPORARY, &typed, Strategy::Symbolic)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    let (status, row) = folder.check(TEMPORARY, &typed, 2)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    let bad = cfg.replace("Safe", "Safe Bad");
    let (status, row) = folder.check_strategy(TEMPORARY, &bad, Strategy::Symbolic)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(ending(&row), "Bad");
    assert_eq!(row.get("depth"), Some(&Json::from(5_u64)));
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    folder.replay()?;
    let live = TEMPORARY.replace("pc = 1 /\\ temp[1] # {}", "pc # 2 /\\ temp[1] # {}");
    let (status, row) = folder.check_strategy(&live, cfg, Strategy::Symbolic)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    let (status, row) = folder.check(&live, cfg, 2)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), "binder over a non-atomic set");
    // Once the layout holds both alternatives, putting the model value
    // back before enumeration must still fail at that source.
    let (prefix, _) = TEMPORARY.split_once("Safe ==").ok_or("missing invariant")?;
    let later = format!(
        r"{prefix}        \/ pc = 2 /\ pc' = 1 /\ temp' = [temp EXCEPT ![1] = unset]
Safe == pc \in 0..2
===="
    );
    let (status, row) = folder.check(&later, cfg, 7)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(text(&row, "reason"), "expected a finite set");
    Ok(())
}
