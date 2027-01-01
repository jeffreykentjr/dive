//! Symbolic paths through operators passed as arguments, as in
//! `APCigaretteSmokers`'s `ChooseOne(S, P(_))` called with a `LAMBDA`: an
//! operator argument is passed by name, and every answer is Core's.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-operator-arguments-{name}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        Ok(Self(path))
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
        self.run(
            module,
            cfg,
            Strategy::symbolic_path(vec![bound], None, PathReceipt::default()),
        )
    }

    /// Writes `Model.tla` and `Model.cfg` and checks them with `strategy`.
    fn run(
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

/// A named definition and a `LAMBDA` passed as operator arguments: passed
/// on from one operator to another (`F(P)` calls `G(P)`), and one parameter
/// applied twice in one body.
const OPERATORS: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..4
Inc(n) == (n + 1) % 5
Twice(P(_), v) == P(P(v))
G(Q(_), v) == Q(v) /\ Q(v + 1)
F(P(_), v) == G(P, v)
Init == x = 0
Next == x' = Inc(x)
Small == F(LAMBDA n : n < 5, x)
Ahead == Twice(Inc, x) # 3
Wraps == Twice(Inc, x) \in 0..4
====
";

/// An operator argument that reads a primed variable inside an action: a
/// guard on `y'` after each assignment of `y'`, which keeps only `y' = x'`.
const PRIMED: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeInvariant == x \in 0..3 /\ y \in 0..3
Holds(P(_), v) == P(v)
Init == x = 0 /\ y = 0
Next == /\ x' = (x + 1) % 4
        /\ \/ y' = x
           \/ y' = (x + 1) % 4
        /\ Holds(LAMBDA v : y' # v, x)
Same == y = x
Low == x < 3
====
";

/// A `LAMBDA` that reads a bound variable of the frame of its use.
const CAPTURE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..4
G(Q(_), v) == Q(v) /\ Q(v + 1)
F(P(_), v) == G(P, v)
Init == x = 0
Next == x' = (x + 1) % 5
Capture == \A k \in 0..1 : F(LAMBDA n : n # k + 3, x)
====
";

#[test]
fn operator_arguments_agree_with_core() -> Checked {
    let folder = Folder::new("agree")?;
    // `Small` fails at `x = 4` (`G` applies `P` to `x + 1`), `Ahead` at
    // `x = 1` and `Low` at `x = 3`; `Wraps` and `Same` hold (the guard rules out `y' = x`).
    for (module, invariants) in [
        (OPERATORS, "TypeInvariant Wraps"),
        (OPERATORS, "TypeInvariant Small"),
        (OPERATORS, "TypeInvariant Ahead"),
        (CAPTURE, "TypeInvariant Capture"),
        (PRIMED, "TypeInvariant Same"),
        (PRIMED, "TypeInvariant Low"),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {invariants}\nCHECK_DEADLOCK FALSE\n");
        folder.agrees_with_core(module, &cfg, 5)?;
    }
    Ok(())
}

#[test]
fn a_builtin_argument_is_refused() -> Checked {
    let folder = Folder::new("refused")?;
    // A built-in operator passed as an argument is refused by name.
    let definition = "Pair(B(_, _)) == B({x}, {2})\nCapture == Pair(\\cup) # {}";
    let module = OPERATORS.replace("====", &format!("{definition}\n===="));
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Capture\nCHECK_DEADLOCK FALSE\n";
    let (status, row) = folder.check(&module, cfg, 5)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(
        text(&row, "reason").contains("operator argument"),
        "{row:?}"
    );
    Ok(())
}

/// Issue #1817's shape: `Init` assigns the state variable inside a `LAMBDA`
/// passed to an operator.
const INIT_LAMBDA: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Set(P(_)) == P(1)
Init == Set(LAMBDA v : x = v)
Next == x' = x + 1
Inv == x < 4
====
";

/// [`INIT_LAMBDA`] with the counter saturating at 8 and a finite layout, so
/// the exhaustive strategies can represent it.
const INIT_LAMBDA_BOUNDED: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..8
Set(P(_)) == P(1)
Init == Set(LAMBDA v : x = v)
Next == x' = IF x < 8 THEN x + 1 ELSE x
Inv == x < 4
====
";

#[test]
fn an_init_through_an_operator_argument_validates_core_s_word() -> Checked {
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
    let folder = Folder::new("init-lambda")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    // Core's word x = 1, 2, 3, 4, which the independent validator accepts
    // and symbolic-path reproduces.
    folder.agrees_with_core(INIT_LAMBDA, cfg, 6)?;
    let core = folder.core()?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    assert_eq!(core["property"], "Inv");
    let word = core["counterexample"]["trace"]["states"]
        .as_array()
        .ok_or("no Core word")?;
    let xs: Vec<_> = word.iter().map(|s| s["values"]["x"].clone()).collect();
    assert_eq!(xs, [1, 2, 3, 4].map(serde_json::Value::from), "{core}");
    let model = SpecModel::load(
        &folder.file("Model.tla"),
        &folder.file("Model.cfg"),
        &TraceOptions::default(),
    )?;
    let genuine = TraceDoc::from_json(&core["counterexample"]["trace"])?;
    assert_eq!(model.validate(&genuine).validation, Validation::Valid);
    // `Init` admits only x = 1, so a word from x = 2 is forged.
    let mut forged = genuine.clone();
    forged.states.remove(0);
    let validation = model.validate(&forged).validation;
    assert!(
        matches!(validation, Validation::Invalid(_)),
        "{validation:?}"
    );

    // Bounded, both exhaustive strategies report Core's violation at depth 4
    // with a validated word.
    let cfg =
        "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let name = strategy.name();
        let (status, row) = folder.run(INIT_LAMBDA_BOUNDED, cfg, strategy)?;
        assert_eq!(status, Status::Violation, "{name}: {row:?}");
        assert_eq!(ending(&row), "Inv", "{name}");
        assert_eq!(
            row.get("trace_validated"),
            Some(&Json::Bool(true)),
            "{name}"
        );
        folder.replay()?;
    }
    folder.agrees_with_core(INIT_LAMBDA_BOUNDED, cfg, 6)?;
    Ok(())
}

/// A comparison passed to an assumption as in btree, then forwarded
/// from a LET operator into a guard and used in an invariant.
const COMPARISONS: &str = r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..2
Ordered(P(_,_), S) == /\ \A i \in S : ~P(i,i)
                      /\ \A i,j \in S : i # j => P(i,j) \/ P(j,i)
ASSUME Ordered(<, 0..2)
Apply(P(_,_), a, b) == P(a,b)
Step(P(_,_)) == LET Test(b) == Apply(P,x,b)
                 IN Test(2) /\ x' = x + 1
Init == x = 0
Next == Step(<)
Bounds == Apply(>=,x,0) /\ Apply(<=,x,2) /\ ~Apply(>,x,2)
Low == Apply(<,x,2)
====
";

#[test]
fn comparison_arguments_keep_their_direction_and_strictness() -> Checked {
    let folder = Folder::new("comparisons")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInvariant Bounds\nCHECK_DEADLOCK FALSE\n";
    let bad = cfg.replace("Bounds", "Bounds Low");
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        let (status, row) = folder.run(COMPARISONS, cfg, strategy.clone())?;
        assert_eq!(status, Status::Success, "{row:?}");
        for key in ["generated", "distinct", "depth"] {
            assert_eq!(row.get(key), Some(&Json::from(3_u64)), "{row:?}");
        }
        let (status, row) = folder.run(COMPARISONS, &bad, strategy)?;
        assert_eq!(status, Status::Violation, "{row:?}");
        assert_eq!(ending(&row), "Low");
        assert_eq!(row.get("depth"), Some(&Json::from(3_u64)));
        assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        folder.replay()?;
    }
    // The pinned TLC visits x = 0, 1 and 2. The third state is the
    // first one to fail Low, after two transitions.
    for (bound, verdict) in [(2, "bounded-safe"), (3, "executions-too-short")] {
        let (status, row) = folder.check(COMPARISONS, cfg, bound)?;
        assert_eq!(status, Status::Success, "{row:?}");
        assert_eq!(text(&row, "verdict"), verdict, "{row:?}");
    }
    let (status, row) = folder.check(COMPARISONS, &bad, 3)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(depth(&row), Some(2), "{row:?}");
    assert_eq!(ending(&row), "Low");
    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
    folder.replay()
}

/// The operator a step is passed to says what happens to the other variable.
/// No `ENABLED` is needed for its argument to be read as an action.
#[test]
fn an_action_passed_to_an_operator_agrees_with_core() -> Checked {
    let folder = Folder::new("action")?;
    for invariant in [
        "x < 3",
        "x < 4",
        "m = 0",
        "m = 1 => x > 1",
        "~(x = 3 /\\ m = 1)",
        "x = 3 => m < 2",
    ] {
        let module = format!(
            "---- MODULE Model ----\nEXTENDS Naturals\nVARIABLES x, m\n\
             Keep(A) == A /\\ UNCHANGED m\n\
             Mark(A, v) == IF m = 0 THEN A /\\ m' = v ELSE x = 2 /\\ A /\\ m' = m\n\
             Even(A) == x % 2 = 0 /\\ A\n\
             Step(k) == x < 3 /\\ x' = x + k\n\
             Init == x = 0 /\\ m = 0\n\
             Next == Keep(Step(1)) \\/ Mark(Even(Step(1)), 1)\n\
             Inv == {invariant}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        // Every behavior stops after three steps.
        folder.agrees_with_core(&module, cfg, 3)?;
    }
    Ok(())
}
