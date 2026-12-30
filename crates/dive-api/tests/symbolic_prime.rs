//! Symbolic paths through `e'` on an expression, as in
//! `APSyncTerminationDetection`'s `terminationDetected' \in {terminationDetected,
//! terminated'}`: each state read is the successor's as far as the conjuncts
//! to its left have assigned it, and every answer is Core's.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Mode, Outcome, PathReceipt, ProofKey, Replay, Revision, Row, Status,
    Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!("dive-prime-{name}-{}", std::process::id()));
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

    /// The full symbolic check of the files [`Self::check`] wrote, with the
    /// type invariant `typed`, or with `property` its property proof.
    fn whole(
        &self,
        typed: &str,
        property: Option<&str>,
    ) -> Result<(Status, Row), Box<dyn std::error::Error>> {
        let mut request = CheckRequest::new(
            self.file("Model.tla"),
            self.file("Model.cfg"),
            Strategy::Symbolic,
        );
        request.proof_key = ProofKey::None;
        request.type_invariant = Some(typed.to_owned());
        if let Some(property) = property {
            request.mode = Mode::PropertyProof {
                property: property.to_owned(),
            };
        }
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        Ok((status, rows.pop().ok_or("no row")?))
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
    /// The full symbolic check also matches Core's distinct and generated
    /// counts where Core succeeds.
    fn agrees_with_core(&self, module: &str, cfg: &str, typed: &str, bound: u32) -> Checked {
        let (status, row) = self.check(module, cfg, bound)?;
        let core = self.core()?;
        self.whole_agrees(&core, typed)?;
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

impl Folder {
    /// The full symbolic check against Core's report `core`.
    fn whole_agrees(&self, core: &serde_json::Value, typed: &str) -> Checked {
        let (status, row) = self.whole(typed, None)?;
        match core["verdict"].as_str() {
            Some("success") => {
                assert_eq!(status, Status::Success, "{row:?}");
                for key in ["distinct", "generated", "depth"] {
                    assert_eq!(row.get(key), Some(&number(core, key)?), "{key}: {core}");
                }
            }
            Some("invariant-violation") => {
                assert_eq!(status, Status::Violation, "{row:?}");
                assert_eq!(ending(&row), core["property"].as_str().unwrap_or_default());
                assert_eq!(row.get("depth"), Some(&number(core, "depth")?), "{core}");
                assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
            }
            other => return Err(format!("Core answered {other:?}: {core}").into()),
        }
        Ok(())
    }

    /// Checks that both symbolic checks refuse `module`, the path check with
    /// `reason`, where Core gives a verdict; returns Core's report.
    fn refuses(
        &self,
        module: &str,
        cfg: &str,
        reason: &str,
    ) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
        let (status, row) = self.check(module, cfg, 3)?;
        let core = self.core()?;
        eprintln!("Core: {}", core["verdict"]);
        assert!(
            matches!(
                core["verdict"].as_str(),
                Some("invariant-violation" | "success")
            ),
            "{core}"
        );
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert_eq!(text(&row, "reason"), reason, "{row:?}");
        let (status, row) = self.whole("TypeOK", None)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        eprintln!("whole: {}", text(&row, "reason"));
        assert!(text(&row, "reason").contains("rime"), "{row:?}");
        Ok(core)
    }
}

/// Core's `statistics` member `key`.
fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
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

/// Termination detection on two nodes, after `SyncTerminationDetection`;
/// its guards are comparisons.
const SYNC: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES active, done
Node == {1, 2}
terminated == \A n \in Node : ~active[n]
TypeOK == active \in [Node -> BOOLEAN] /\ done \in BOOLEAN
Init == active = [n \in Node |-> TRUE] /\ done = FALSE
Stop(i) == /\ active[i] = TRUE
           /\ active' = [active EXCEPT ![i] = FALSE]
           /\ done' \in {done, terminated'}
Wake(i, j) == active[i] = TRUE /\ active' = [active EXCEPT ![j] = TRUE] /\ UNCHANGED done
Detect == active[1] = FALSE /\ active[2] = FALSE /\ done' = TRUE /\ UNCHANGED active
Next == Detect \/ \E i \in Node : Stop(i) \/ \E j \in Node : Wake(i, j)
Correct == done => terminated
Never == ~done
====
";

/// A primed definition read after its variables are assigned in a
/// different order by each action.
const ORDER: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y, z
D == (x + y) % 3
Dx == x
Typed == x \in 0..2 /\ y \in 0..2 /\ z \in 0..2
Init == x = 0 /\ y = 0 /\ z = 0
A == x' = (x + 1) % 3 /\ y' = y /\ z' = D'
B == y' = (y + 1) % 3 /\ x' = x /\ z' = D'
C == x' = (x + 2) % 3 /\ z' = Dx' /\ y' = y
Next == A \/ B \/ C
Lag == z = (x + y) % 3 \/ z = x
Never == z # 2
====
";

#[test]
fn a_primed_expression_agrees_with_core() -> Checked {
    let folder = Folder::new("agree")?;
    // `Never` fails in both models; `Correct` and `Lag` hold on every
    // path of five steps.
    for (module, typed, invariant) in [
        (SYNC, "TypeOK", "Correct"),
        (SYNC, "TypeOK", "Never"),
        (ORDER, "Typed", "Lag"),
        (ORDER, "Typed", "Never"),
    ] {
        let cfg =
            format!("INIT Init\nNEXT Next\nINVARIANT {typed} {invariant}\nCHECK_DEADLOCK FALSE\n");
        folder.agrees_with_core(module, &cfg, typed, 5)?;
    }
    Ok(())
}

/// `@'` over an `@` bound outside it, whose value is that of the current
/// state: the engines refuse it rather than read `x` for `x'`.
const STALE: &str = "prime of an operator argument or LET value bound outside it";

/// `LET v == x IN y' = v'`: `v'` is `x'`, so `y` follows `x` and reaches
/// `(1, 1)`.
const LET_VALUE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 2 /\ LET v == x IN y' = v'
Inv == ~(x = 1 /\ y = 1)
====
";

/// `F(a) == a'` applied to `x`.
const PARAMETER: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
F(a) == a'
TypeOK == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 2 /\ y' = F(x)
Inv == ~(x = 1 /\ y = 1)
====
";

/// `Changed(a) == a' # a` applied to `x`, which every step changes.
const CHANGED: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
Changed(a) == a' # a
TypeOK == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 2 /\ y' = IF Changed(x) THEN 1 ELSE 0
Inv == y = 0
====
";

/// `LET v == x * 1 IN y' = v'`. SANY gives `x * 1` the constant level, since
/// its `Naturals` module defines `a*b` as `TRUE`.
const PRODUCT: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 2 /\ LET v == x * 1 IN y' = v'
Inv == ~(x = 1 /\ y = 1)
====
";

/// `F(a) == a'` applied to `x * 1`.
const PRODUCT_ARGUMENT: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
F(a) == a'
TypeOK == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 2 /\ y' = F(x * 1)
Inv == ~(x = 1 /\ y = 1)
====
";

/// `LET v == G(0) IN v'`, where the operator argument `G` reads `x`.
const THROUGH_OPERATOR: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
Read(G(_)) == LET v == G(0) IN v'
TypeOK == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 2 /\ y' = Read(LAMBDA z : x)
Inv == ~(x = 1 /\ y = 1)
====
";

/// What `e'` may read: a constant argument, even one computed by an operator
/// that is given the state and ignores it, and a `LET` value bound
/// inside the prime.
const INSIDE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y, z
G(c) == ((x + c) % 2)'
One(a) == 1
TypeOK == x \in 0..1 /\ y \in 0..1 /\ z \in 0..1
Init == x = 0 /\ y = 0 /\ z = 1
Next == x' = (x + 1) % 2 /\ y' = (LET v == x IN v)' /\ z' = G(One(x))
Follow == y = x /\ z # x
Never == x = 0
====
";

/// `T'` read before `x'` is assigned: TLC stops with an error, so the
/// property proof must not prove `Inv` from a cached `T`.
const BEFORE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x
T == x > 0
TypeOK == x \in 0..3
Init == x = 0
Next == x' = IF T' THEN 0 ELSE (x + 1) % 4
Inv == x < 4
====
";

/// `G(b) == b'` reached through `F(a) == G(a)`.
const HOP_CALL: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..2 /\ y \in 0..2
Init == x = 0 /\ y = 0
G(b) == b'
F(a) == G(a)
Next == x' = (x + 1) % 3 /\ y' = F(x)
Inv == ~(x = 1 /\ y = 1)
====
";

/// `G(b) == b'` reached through `F(a) == G(a + 1)`.
const HOP_SUM: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..2 /\ y \in 0..2
Init == x = 0 /\ y = 0
G(b) == b'
F(a) == G(a + 1)
Next == x' = (x + 1) % 3 /\ y' = F(x) % 3
Inv == ~(x = 1 /\ y = 2)
====
";

/// `F(a) == LET w == a IN w'`.
const HOP_LET: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..2 /\ y \in 0..2
Init == x = 0 /\ y = 0
F(a) == LET w == a IN w'
Next == x' = (x + 1) % 3 /\ y' = F(x)
Inv == ~(x = 1 /\ y = 1)
====
";

/// `LET v == x IN LET w == v IN w'`.
const HOP_LET_LET: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..2 /\ y \in 0..2
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 3 /\ y' = LET v == x IN LET w == v IN w'
Inv == ~(x = 1 /\ y = 1)
====
";

/// `LET v == x IN F(v)` with `F(a) == a'`.
const HOP_LET_CALL: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..2 /\ y \in 0..2
Init == x = 0 /\ y = 0
F(a) == a'
Next == x' = (x + 1) % 3 /\ y' = LET v == x IN F(v)
Inv == ~(x = 1 /\ y = 1)
====
";

/// `[f EXCEPT ![1] = G(@)]` with `G(b) == b'`.
const HOP_AT: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES f, y
TypeOK == f \in [{1} -> 0..2] /\ y \in [{1} -> 0..2]
Init == f = [i \in {1} |-> 0] /\ y = f
G(b) == b'
Next == f' = [f EXCEPT ![1] = (@ + 1) % 3] /\ y' = [f EXCEPT ![1] = G(@)]
Inv == ~(f[1] = 1 /\ y[1] = 1)
====
";

#[test]
fn a_prime_over_a_state_level_argument_or_let_value_agrees_with_core() -> Checked {
    let folder = Folder::new("stale")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    // The expression is read in the successor through each operator call and
    // `LET`, where a parameter's own level is constant.
    for module in [
        LET_VALUE,
        PARAMETER,
        CHANGED,
        PRODUCT,
        PRODUCT_ARGUMENT,
        THROUGH_OPERATOR,
        HOP_CALL,
        HOP_SUM,
        HOP_LET,
        HOP_LET_LET,
        HOP_LET_CALL,
    ] {
        folder.agrees_with_core(module, cfg, "TypeOK", 4)?;
    }
    // TLC binds `@` to a value, so Core may read `@'` as `@`; the engines
    // refuse it either way.
    folder.refuses(HOP_AT, cfg, STALE)?;
    Ok(())
}

#[test]
fn a_prime_over_a_constant_argument_or_an_inner_let_agrees_with_core() -> Checked {
    let folder = Folder::new("inside")?;
    for invariant in ["Follow", "Never"] {
        let cfg =
            format!("INIT Init\nNEXT Next\nINVARIANT TypeOK {invariant}\nCHECK_DEADLOCK FALSE\n");
        folder.agrees_with_core(INSIDE, &cfg, "TypeOK", 4)?;
    }
    Ok(())
}

#[test]
fn a_property_proof_does_not_reuse_a_definition_read_under_a_prime() -> Checked {
    let folder = Folder::new("before")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (status, row) = folder.check(BEFORE, cfg, 3)?;
    let core = folder.core()?;
    let verdict = core["verdict"].as_str().unwrap_or_default();
    assert!(
        !matches!(verdict, "success" | "invariant-violation" | "deadlock"),
        "{core}"
    );
    assert_eq!(status, Status::Unsupported, "{row:?}");
    let (status, row) = folder.whole("TypeOK", Some("Inv"))?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        text(&row, "reason"),
        "primed state read before assignment: x",
        "{row:?}"
    );
    Ok(())
}

/// A lazy `LET` value bound outside `e'`: `r`'s first reading meets the
/// missing witness of its choice in the initial state, so it is read where
/// it is used, and `r'` is the choice over `s'`.
const LAZY_OUTSIDE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES s, y
TypeOK == s \in [{1, 2} -> 0..1] /\ y \in 0..2
Init == s = [i \in {1, 2} |-> 0] /\ y = 0
Next == LET r == CHOOSE i \in {1, 2} : s[i] = 1
        IN \/ s[1] = 0 /\ s' = [s EXCEPT ![1] = 1] /\ y' = y
           \/ s[1] = 1 /\ s' = s /\ y' = r'
Inv == y # 1
====
";

/// A lazy `LET` value bound inside `e'`: `r` reads the successor's `s`,
/// whose choice has no witness on the second step, so it is read at its
/// use under the `IF`, in the successor.
const LAZY_INSIDE: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES s, y
TypeOK == s \in [{1, 2} -> 0..1] /\ y \in 0..2
Init == s = [i \in {1, 2} |-> 0] /\ y = 0
Next == \/ s[1] = 0 /\ s' = [s EXCEPT ![1] = 1] /\ y' = y
        \/ s[1] = 1 /\ s' = [s EXCEPT ![1] = 0]
           /\ y' = (LET r == CHOOSE i \in {1, 2} : s[i] = 1 IN IF s[2] = 1 THEN r ELSE 2)'
Inv == y # 1
====
";

#[test]
fn a_lazy_let_value_forced_inside_a_prime_is_read_in_the_successor() -> Checked {
    let folder = Folder::new("lazy")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    folder.agrees_with_core(LAZY_OUTSIDE, cfg, "TypeOK", 4)?;
    folder.agrees_with_core(LAZY_INSIDE, cfg, "TypeOK", 4)?;
    Ok(())
}

/// `Field' = e` assigns the variable that `Field` names, as in TLC, and a
/// second one tests what the first assigned.
#[test]
fn a_definition_that_names_a_variable_assigns_it() -> Checked {
    let folder = Folder::new("named")?;
    let module = |next: &str| {
        format!(
            r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
Field == x
Again == Field
Set == Again' = (x + 1) % 4
TypeOK == x \in 0..3 /\ y \in 0..3
Init == x = 0 /\ y = 0
Next == {next}
Below == x + y < 5
====
"
        )
    };
    for next in [
        r"(Set /\ y' = y) \/ (Field' = x /\ y' = (y + 1) % 4)",
        r"(Set /\ y' = Field') \/ (Field' \in {0, 2} /\ UNCHANGED y)",
        r"x' \in 0..3 /\ Set /\ y' = x",
        r"LET f == Field IN f' = 3 - x /\ y' = 1",
    ] {
        for invariants in ["TypeOK", "TypeOK Below"] {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANTS {invariants}\n");
            folder.agrees_with_core(&module(next), &cfg, "TypeOK", 5)?;
        }
    }
    Ok(())
}

/// In `Init`, `Field = e` assigns the variable that `Field` names, and in an
/// action `Later = e` the one whose prime `Later` is. A second one tests what
/// the first assigned.
#[test]
fn a_definition_assigns_in_init_and_for_a_primed_variable() -> Checked {
    let folder = Folder::new("defined")?;
    let module = |init: &str, next: &str| {
        format!(
            r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES x, y
Field == x
Again == Field
Later == x'
After == Again'
Last == Later
Is(q, e) == q = e
TypeOK == x \in 0..3 /\ y \in 0..3
Init == {init}
Next == {next}
Below == x + y < 5
====
"
        )
    };
    let plain = r"x' = (x + 1) % 4 /\ y' \in {y, x}";
    let start = r"x = 0 /\ y = 0";
    for (init, next) in [
        (r"Field = 0 /\ y = 0", plain),
        (r"Again \in {0, 2} /\ y = Field", plain),
        (r"x \in 0..3 /\ Field = 1 /\ y = 0", plain),
        (r"Field = 1 /\ x = 1 /\ y = 0", plain),
        (r"Is(Again, 0) /\ y = 0", plain),
        (r"(LET f == Field IN f = 0) /\ y = 0", plain),
        (r"(Field = 0 \/ Again = 3) /\ y = 0", plain),
        (start, r"Later = (x + 1) % 4 /\ y' = Later"),
        (start, r"After = (x + 1) % 4 /\ y' \in {y, x}"),
        (start, r"Last \in 0..3 /\ y' = x"),
        (start, r"x' \in 0..3 /\ Later = 3 - x /\ y' = x"),
        (start, r"Is(Last, (x + 1) % 4) /\ y' \in {y, x}"),
        (start, r"(Later = 3 /\ y' = y) \/ (After = 0 /\ y' = 2)"),
    ] {
        for invariants in ["TypeOK", "TypeOK Below"] {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANTS {invariants}\n");
            folder.agrees_with_core(&module(init, next), &cfg, "TypeOK", 5)?;
        }
    }
    Ok(())
}
