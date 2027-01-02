//! Symbolic paths through instances that bind one declaration to different
//! variables: each instance is written out, and every answer is Core's.

use std::fmt::Write as _;
use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-instance-specialization-{name}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        for (module, text) in [
            ("Channel", CHANNEL),
            ("InnerFIFO", INNER_FIFO),
            ("InnerFIFOInstanced", INNER_FIFO_INSTANCED),
            ("Cell", CELL),
        ] {
            std::fs::write(path.join(format!("{module}.tla")), text)?;
        }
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

const CHANNEL: &str = r"---- MODULE Channel ----
EXTENDS Naturals
CONSTANT Data
VARIABLE chan
TypeInvariant == chan \in [val : Data, rdy : {0, 1}, ack : {0, 1}]
Init == /\ TypeInvariant
        /\ chan.ack = chan.rdy
Send(d) == /\ chan.rdy = chan.ack
           /\ chan' = [chan EXCEPT !.val = d, !.rdy = 1 - @]
Rcv == /\ chan.rdy # chan.ack
       /\ chan' = [chan EXCEPT !.ack = 1 - @]
Next == (\E d \in Data : Send(d)) \/ Rcv
====
";

const INNER_FIFO: &str = r"---- MODULE InnerFIFO ----
EXTENDS Naturals, Sequences
CONSTANT Message
VARIABLES in, out, q
InChan == INSTANCE Channel WITH Data <- Message, chan <- in
OutChan == INSTANCE Channel WITH Data <- Message, chan <- out
Init == /\ InChan!Init
        /\ OutChan!Init
        /\ q = << >>
SSend(msg) == /\ InChan!Send(msg)
              /\ UNCHANGED <<out, q>>
BufRcv == /\ InChan!Rcv
          /\ q' = Append(q, in.val)
          /\ UNCHANGED out
BufSend == /\ q # << >>
           /\ OutChan!Send(Head(q))
           /\ q' = Tail(q)
           /\ UNCHANGED in
RRcv == /\ OutChan!Rcv
        /\ UNCHANGED <<in, q>>
Next == \/ \E msg \in Message : SSend(msg)
        \/ BufRcv
        \/ BufSend
        \/ RRcv
Channels == InChan!TypeInvariant /\ OutChan!TypeInvariant
Spec == Init /\ [][Next]_<<in, out, q>>
====
";

/// [`INNER_FIFO`] with its two instances written out by hand.
const INNER_FIFO_INSTANCED: &str = r"---- MODULE InnerFIFOInstanced ----
EXTENDS Naturals, Sequences
CONSTANT Message
VARIABLES in, out, q
InChan_TypeInvariant == in \in [val : Message, rdy : {0, 1}, ack : {0, 1}]
InChan_Init == /\ InChan_TypeInvariant
               /\ in.ack = in.rdy
InChan_Send(d) == /\ in.rdy = in.ack
                  /\ in' = [in EXCEPT !.val = d, !.rdy = 1 - @]
InChan_Rcv == /\ in.rdy # in.ack
              /\ in' = [in EXCEPT !.ack = 1 - @]
OutChan_TypeInvariant == out \in [val : Message, rdy : {0, 1}, ack : {0, 1}]
OutChan_Init == /\ OutChan_TypeInvariant
                /\ out.ack = out.rdy
OutChan_Send(d) == /\ out.rdy = out.ack
                   /\ out' = [out EXCEPT !.val = d, !.rdy = 1 - @]
OutChan_Rcv == /\ out.rdy # out.ack
               /\ out' = [out EXCEPT !.ack = 1 - @]
Init == /\ InChan_Init
        /\ OutChan_Init
        /\ q = << >>
SSend(msg) == /\ InChan_Send(msg)
              /\ UNCHANGED <<out, q>>
BufRcv == /\ InChan_Rcv
          /\ q' = Append(q, in.val)
          /\ UNCHANGED out
BufSend == /\ q # << >>
           /\ OutChan_Send(Head(q))
           /\ q' = Tail(q)
           /\ UNCHANGED in
RRcv == /\ OutChan_Rcv
        /\ UNCHANGED <<in, q>>
Next == \/ \E msg \in Message : SSend(msg)
        \/ BufRcv
        \/ BufSend
        \/ RRcv
Channels == InChan_TypeInvariant /\ OutChan_TypeInvariant
Spec == Init /\ [][Next]_<<in, out, q>>
====
";

/// A root module over `fifo`, with `Short` false once two messages wait.
fn fifo_model(fifo: &str) -> String {
    format!(
        "---- MODULE Model ----\nEXTENDS Naturals, Sequences\nCONSTANT Message\n\
         VARIABLES in, out, q\nINSTANCE {fifo}\nShort == Len(q) < 2\n\
         Delivered == out.val # \"m2\" \\/ out.rdy = out.ack\n====\n"
    )
}

const FIFO_CFG: &str =
    "CONSTANT Message = {\"m1\", \"m2\"}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

#[test]
fn inner_fifo_agrees_with_core_and_with_its_hand_expansion() -> Checked {
    let folder = Folder::new("fifo")?;
    for fifo in ["InnerFIFO", "InnerFIFOInstanced"] {
        let model = fifo_model(fifo);
        for invariants in ["Channels Short", "Channels Delivered"] {
            let cfg = format!("{FIFO_CFG}INVARIANT {invariants}\n");
            folder.agrees_with_core(&model, &cfg, 5)?;
        }
        // The channels stay well typed on every path of five steps, read
        // from `Init` and `Next` or through the specification.
        let by_spec = FIFO_CFG.replace("INIT Init\nNEXT Next\n", "SPECIFICATION Spec\n");
        for base in [FIFO_CFG, by_spec.as_str()] {
            let cfg = format!("{base}INVARIANT Channels\n");
            let (status, row) = folder.check(&model, &cfg, 5)?;
            assert_eq!(status, Status::Success, "{fifo}: {cfg}: {row:?}");
            assert_eq!(text(&row, "verdict"), "bounded-safe");
        }
        let cfg = format!("{by_spec}INVARIANT Channels Short\n");
        folder.agrees_with_core(&model, &cfg, 5)?;
    }
    Ok(())
}

const CELL: &str = r"---- MODULE Cell ----
EXTENDS Naturals
VARIABLE c
Init == c = 0
Inc == c < 2 /\ c' = c + 1
Keep == c' = c
Done == c = 2
CanInc == ENABLED Inc
RECURSIVE Below(_)
Below(n) == IF n = 0 THEN c ELSE Below(n - 1)
====
";

/// Two cells over `a` and `b`, stepped one at a time through primed
/// references in each instance.
const TWO: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLES a, b
A == INSTANCE Cell WITH c <- a
B == INSTANCE Cell WITH c <- b
Init == A!Init /\ B!Init
Next == \/ A!Inc /\ B!Keep
        \/ B!Inc /\ UNCHANGED a
NotBoth == ~(A!Done /\ B!Done)
Bounded == a + b <= 4
Ordered == B!Done => A!Done
CanOrDone == (A!CanInc \/ A!Done) /\ (B!CanInc \/ B!Done)
CanEither == A!CanInc \/ B!CanInc
CanFirst == A!CanInc
Spec == Init /\ [][Next]_<<a, b>>
====
";

#[test]
fn two_instances_with_primed_references_agree_with_core() -> Checked {
    let folder = Folder::new("two")?;
    // Both cells are full after four steps; the sum never passes 4; and `b`
    // can fill before `a`. Each cell has an `ENABLED` of its own.
    for invariant in [
        "NotBoth",
        "Bounded",
        "Ordered",
        "CanOrDone",
        "CanEither",
        "CanFirst",
    ] {
        for roles in ["INIT Init\nNEXT Next", "SPECIFICATION Spec"] {
            let cfg = format!("{roles}\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n");
            // Every behavior stops after four steps.
            folder.agrees_with_core(TWO, &cfg, 4)?;
        }
    }
    Ok(())
}

#[test]
fn what_cannot_be_written_out_is_refused_by_name() -> Checked {
    let folder = Folder::new("refused")?;
    // Each of 1100 definitions reads `c`, so each would be cloned.
    let defs = (0..1100).fold(String::new(), |mut text, i| {
        let _ = writeln!(text, "D{i} == c + {i}");
        text
    });
    let uses = (0..1100)
        .map(|i| format!("D{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let wide = format!(
        "---- MODULE Wide ----\nEXTENDS Naturals\nVARIABLE c\n{defs}Low == {{{uses}}} # {{}}\n====\n"
    );
    std::fs::write(folder.file("Wide.tla"), wide)?;
    let cases = [
        (
            // Multiplication reads the state its operands do.
            "Twice == INSTANCE Cell WITH c <- a * 2\nCan == Twice!CanInc\nINVARIANT_ROLE == Can",
            "instance substitution under ENABLED",
        ),
        (
            "C(k) == INSTANCE Cell WITH c <- k\nSmall == C(a)!Done\nINVARIANT_ROLE == Small",
            "instance binding of c to a local expression",
        ),
        (
            "Small == A!Below(2) < 3\nINVARIANT_ROLE == Small",
            "recursive definition ",
        ),
        (
            "W == INSTANCE Wide WITH c <- a\nINVARIANT_ROLE == W!Low",
            "instance specialization past 1024 definitions",
        ),
    ];
    for (extra, reason) in cases {
        let module = TWO.replace("====\n", &format!("{extra}\n====\n"));
        let cfg = "INIT Init\nNEXT Next\nINVARIANT INVARIANT_ROLE\nCHECK_DEADLOCK FALSE\n";
        let (status, row) = folder.check(&module, cfg, 3)?;
        assert_eq!(status, Status::Unsupported, "{extra}: {row:?}");
        let said = text(&row, "reason");
        assert!(
            said.starts_with(&format!("Dive frontend: {reason}")),
            "{extra}: {said}"
        );
    }
    Ok(())
}

#[test]
fn a_wide_instance_full_of_primes_is_written_out_in_linear_time() -> Checked {
    let folder = Folder::new("primes")?;
    // 1000 definitions of 100 primed conjuncts each: 100,000 primes under
    // one instance. Looking up each written node's prime by a scan of every
    // prime took minutes on this shape.
    let mut inner = String::from("---- MODULE Primes ----\nEXTENDS Naturals\nVARIABLE c\n");
    // Bulleted conjunctions stay flat, so no evaluator recurses deeply.
    for i in 0..1000 {
        let _ = writeln!(inner, "D{i} ==\n  /\\ c' >= 0");
        for k in 0..100 {
            let _ = writeln!(inner, "  /\\ c' # {}", 2000 + 100 * i + k);
        }
    }
    let _ = writeln!(inner, "Step ==\n  /\\ c' = 0");
    for i in 0..1000 {
        let _ = writeln!(inner, "  /\\ D{i}");
    }
    inner.push_str("====\n");
    std::fs::write(folder.file("Primes.tla"), inner)?;
    std::fs::write(
        folder.file("Model.tla"),
        "---- MODULE Model ----\nVARIABLE a\nP == INSTANCE Primes WITH c <- a\n\
         Init == a = 0\nNext == P!Step\n====\n",
    )?;
    std::fs::write(folder.file("Model.cfg"), "INIT Init\nNEXT Next\n")?;
    let started = std::time::Instant::now();
    symbolic::export_file(
        &folder.file("Model.tla"),
        &folder.file("Model.cfg"),
        symbolic::InputFormat::Safety,
        symbolic::Profile::Tlc,
    )?;
    let took = started.elapsed();
    assert!(
        took < std::time::Duration::from_secs(60),
        "export took {took:?}"
    );
    Ok(())
}

/// Instances that bind a variable to an expression, a constant to another,
/// and operators to operators, against the pinned TLC's goldens.
#[test]
fn expression_and_operator_bindings_agree_with_tlc() -> Checked {
    let repository = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for model in [
        "InstanceGeneral",
        "InstanceGeneralViolated",
        "InstanceBinders",
        "InstanceLetFrames",
    ] {
        let directory = repository.join(format!(
            "conformance/corpus/symbolic-instance/specifications/{model}"
        ));
        let golden = std::fs::read_to_string(repository.join(format!(
            "conformance/golden/tlc-2026.10.06.014338/symbolic-instance/specifications/{model}/{model}.cfg.json"
        )))?;
        let golden = serde_json::from_str::<serde_json::Value>(&golden)?;
        let expected = &golden["result"];
        let request = CheckRequest::new(
            directory.join(format!("{model}.tla")),
            directory.join(format!("{model}.cfg")),
            Strategy::Symbolic,
        );
        let mut rows = Vec::new();
        symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let row = rows.pop().ok_or("no row")?;
        if model == "InstanceGeneralViolated" {
            assert_eq!(expected["verdict"], "safety-violation");
            assert_eq!(text(&row, "verdict"), "invariant-violation", "{row:?}");
            assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
        } else {
            assert_eq!(expected["verdict"], "success");
            assert_eq!(text(&row, "verdict"), "success", "{row:?}");
            let states = expected["counts"]["distinct_states"]
                .as_i64()
                .ok_or("count")?;
            assert_eq!(row.get("distinct"), Some(&Json::from(states)), "{row:?}");
        }
    }
    Ok(())
}

#[test]
fn hidden_successors_keep_branch_local_primed_arguments() -> Checked {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance/corpus");
    for (corpus, name, violation) in [
        ("lazy-enabled-cache", "hidden_remove_one", false),
        ("lazy-enabled-cache", "hidden_remove_two", false),
        ("lazy-enabled-cache", "hidden_unchanged", true),
        (
            "lazy-query-lifetimes",
            "delayed_let_remove_two_inverse",
            true,
        ),
        (
            "lazy-query-lifetimes",
            "leading_helper_remove_two_inverse",
            true,
        ),
    ] {
        let dir = root.join(corpus).join("specifications").join(name);
        for strategy in [
            Strategy::Symbolic,
            Strategy::compiled(1),
            Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
        ] {
            let bounded = matches!(strategy, Strategy::SymbolicPath { .. });
            let mut req = CheckRequest::new(
                dir.join("CallbackEnabled.tla"),
                dir.join("CallbackEnabled.cfg"),
                strategy,
            );
            for compat in [false, true] {
                req.compat_tlc = compat;
                let mut rows = Vec::new();
                let result = symbolic::check(&req, &mut |row| rows.push(row.clone()))?;
                let row = rows.pop().ok_or("no row")?;
                let Outcome::Done(status) = result else {
                    return Err(format!("{name}: {result:?}").into());
                };
                if compat {
                    assert_eq!(status, Status::Unsupported, "{name}: {row:?}");
                    assert!(text(&row, "reason").contains("instance substitution under ENABLED"));
                } else if violation {
                    assert_eq!(status, Status::Violation, "{name}: {row:?}");
                    assert_eq!(text(&row, "verdict"), "invariant-violation");
                    assert_eq!(row.get("trace_validated"), Some(&Json::Bool(true)));
                    assert_eq!(ending(&row), "Inv");
                } else {
                    assert_eq!(status, Status::Success, "{name}: {row:?}");
                    if bounded {
                        assert_eq!(text(&row, "verdict"), "bounded-safe");
                    } else {
                        for (key, expected) in [("generated", 2), ("distinct", 1), ("depth", 1)] {
                            assert_eq!(
                                row.get(key)
                                    .and_then(Json::as_int)
                                    .and_then(|v| i64::try_from(v).ok()),
                                Some(expected),
                                "{name}: {row:?}"
                            );
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_deferred_read_still_requires_an_assignment_at_first_use() -> Checked {
    let folder = Folder::new("missing-prime")?;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    for next in [r"Use(x')", r"LET Read == x' IN /\ Read # 0 /\ x' = 1"] {
        let module = format!(
            r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
TypeOK == x \in 0..1
Use(read) == /\ read # 0 /\ x' = 1
Next == {next}
====
"
        );
        let (status, row) = folder.check(&module, cfg, 2)?;
        assert_eq!(status, Status::Unsupported, "{next}: {row:?}");
        assert!(
            text(&row, "reason").contains("before assignment"),
            "{row:?}"
        );
    }
    Ok(())
}

/// Actions of `G` that `ENABLED` reads by another name, as an operator's
/// argument or a `LET` value, and whether the answer is given where the
/// instance keeps `v` and `w` apart. `Part` and the subscript of `<<B>>` prime
/// `w` themselves, which is refused for any binding, and a function of actions
/// is read in a state only.
const PASSED: [(&str, bool); 47] = [
    ("En(Act)", true),
    (r"En(v' = 0 /\ w' = 1)", true),
    ("Twice(Act)", true),
    ("Both(v' = 0, w' = 1)", true),
    ("Set(v, w)", true),
    ("Named(Act)", true),
    ("Chain(Act)", true),
    ("Part(v' = 0)", false),
    ("Step(Act, <<v, w>>)", true),
    ("LET B == Act IN ENABLED B", true),
    (r"LET B == v' = 0 /\ w' = 1 IN ENABLED B", true),
    ("LET B == Act C == B IN ENABLED C", true),
    ("LET B == Act IN LET C == B IN ENABLED C", true),
    (r"LET B == v' = 0 C == w' = 1 IN ENABLED (B /\ C)", true),
    (r"LET B == Act IN ENABLED (B \/ (z0 = 1 /\ B))", true),
    (
        "LET B == Act IN ENABLED (IF z0 = 0 THEN B ELSE FALSE)",
        true,
    ),
    (r"LET f == [i \in 1..2 |-> Act] IN ENABLED f[1]", false),
    ("LET B == Act IN En(B)", true),
    ("LET B == Act IN Twice(B)", true),
    ("LET F(p) == ENABLED p IN F(Act)", true),
    ("LET B == Act F(p) == ENABLED B IN F(0)", true),
    ("LET u == w IN Set(v, u)", true),
    (
        r"LET B == Act IN ENABLED <<B>>_<<v, w>> \/ <<v, w>> = <<0, 1>>",
        false,
    ),
    ("Outer", true),
    (r"Thru(Act1, En) /\ v = v", true),
    (
        r"Thru(LAMBDA p : v' = p /\ w' = 1, LAMBDA A : ENABLED A) /\ v = v",
        true,
    ),
    // A parameter or a name that holds a plain value.
    ("Put(0)", true),
    ("Carry(0)", true),
    ("Carry(z0)", true),
    ("Put(Down[1])", true),
    ("Send(0)", true),
    (r"\E k \in 0..1 : Put(k)", true),
    (r"\A k \in 0..1 : Send(k)", true),
    ("LET k == 0 IN Put(k)", true),
    ("Put(w - w)", true),
    // One that holds a variable or an action.
    ("Pair(w)", false),
    ("LET u == w IN Pair(u)", false),
    ("Mixed(v' = 0)", false),
    // An operator that is passed on with its argument.
    (r"Hold(En, Act) /\ v = v", true),
    (r"Again(En, Act) /\ v = v", true),
    (r"Hold(LAMBDA A : ENABLED A, Act) /\ v = v", true),
    // An `ENABLED` in the action has unknowns of its own.
    (r"En(v' = 0 /\ En(w' = 1))", true),
    (r"En(v' = 0 /\ ENABLED (w' = 1))", false),
    // The argument primes `w` through an operator of its own (#3064). As with
    // `Pair(w)`, the operator it is given to does not read `w` itself.
    ("And1(To(w))", false),
    ("And1(Make(w, 1))", false),
    ("And2(TRUE, To(w))", false),
    ("And2(Make(w, 1), Make(w, 1))", false),
];

/// Instances of `G`, and whether each keeps `v` and `w` apart.
const PASSED_FROM: [(&str, bool); 5] = [
    ("INSTANCE G WITH v <- x, w <- x", false),
    ("INSTANCE G WITH v <- x, w <- 0", false),
    ("INSTANCE G WITH v <- x, w <- K", false),
    ("INSTANCE G WITH v <- x, w <- 1 - x", false),
    ("INSTANCE G WITH v <- x, w <- y", true),
];

/// `Q` holds in every state, so `z` reaches 2 unless `~Q` stops it. TLC
/// still checks the invariants of a state that a constraint drops.
const PASSED_ROLES: [(&str, &str, &str, bool); 14] = [
    ("Init", "Next", "INVARIANT Q", true),
    ("Init", "Next", "INVARIANT NotQ", false),
    ("Init", "Guarded", "INVARIANT Still", false),
    ("Init", "NotGuarded", "INVARIANT Still", true),
    ("Chosen", "Next", "INVARIANT Low", false),
    ("NotChosen", "Next", "INVARIANT Low", true),
    ("Init", "Next", "INVARIANT Still\nCONSTRAINT Q", false),
    ("Init", "Next", "INVARIANT Still\nCONSTRAINT NotQ", true),
    (
        "Init",
        "Next",
        "INVARIANT Still\nACTION_CONSTRAINT Q",
        false,
    ),
    (
        "Init",
        "Next",
        "INVARIANT Still\nACTION_CONSTRAINT NotQ",
        true,
    ),
    ("Init", "Next", "PROPERTY Steps", true),
    ("Init", "Next", "PROPERTY NotSteps", false),
    ("Init", "Next", "PROPERTY Always", true),
    ("Init", "Next", "PROPERTY NotAlways", false),
];

/// The instantiated module, with one form of [`PASSED`] as `Q`.
const PASSED_MODULE: &str = r"---- MODULE G ----
EXTENDS Integers
VARIABLES v, w
Act == v' = 0 /\ w' = 1
En(A) == ENABLED A
Twice(A) == En(A)
Both(A, B) == ENABLED (A /\ B)
Set(p, q) == ENABLED (p' = 0 /\ q' = 1)
Named(A) == LET B == A IN ENABLED B
Chain(A) == LET B == A C == B IN ENABLED C
Part(A) == ENABLED (A /\ w' = 1)
Step(A, s) == ENABLED <<A>>_s \/ s = <<0, 1>>
Outer == LET B == Act IN ENABLED B
Act1(p) == v' = p /\ w' = 1
Thru(F(_), H(_)) == H(F(0))
Hold(F(_), A) == F(A)
Again(F(_), A) == Hold(F, A)
Put(k) == En(v' = k /\ w' = 1)
Carry(k) == Put(k)
Down[n \in Nat] == IF n = 0 THEN 0 ELSE Down[n - 1]
Sent(k) == v' = k /\ w' = 1
Send(k) == En(Sent(k))
Pair(t) == En(v' = 0 /\ t' = 1)
Mixed(A) == En(A /\ w' = 1)
To(q) == q' = 1
Make(q, k) == q' = k
And1(A) == En(v' = 0 /\ A)
And2(A, B) == En(v' = 0 /\ B)
z0 == 0
Q == {form}
====
";

/// Whether `[]Q` is not read yet: `Q` names an action of the instance in a
/// `LET` or a parameter, or has one `ENABLED` in another.
fn unread(form: &str) -> bool {
    form == "Outer"
        || form.contains("/\\ En(")
        || ["LET", "Put", "Carry", "Send", "And1", "And2"]
            .iter()
            .any(|name| form.contains(name))
}

/// `v'` and `w'` are two unknowns of `G`, whatever an instance binds them to,
/// so each `ENABLED` here is true. Written out first, the two are one unknown
/// or `w'` is a constant, and each is false. The answer must be right or a
/// refusal by name, and right where the instance keeps the two apart.
#[test]
fn an_action_passed_to_enabled_keeps_its_own_unknowns() -> Checked {
    let folder = Folder::new("argument")?;
    let mut wrong = Vec::new();
    for (form, answered) in PASSED {
        std::fs::write(folder.file("G.tla"), PASSED_MODULE.replace("{form}", form))?;
        // The level of an operator passed to an operator is not known, so what
        // it gives counts as an action: no invariant, and `[]` of it is no
        // formula.
        let always = if ["Thru", "Hold", "Again"]
            .iter()
            .any(|op| form.starts_with(op))
        {
            ""
        } else {
            "Always == []I!Q\nNotAlways == []~I!Q\n"
        };
        for (instance, apart) in PASSED_FROM {
            let module = format!(
                r"---- MODULE Model ----
EXTENDS Integers
CONSTANT K
VARIABLES x, y, z
I == {instance}
Q == I!Q
NotQ == ~I!Q
Low == x = 0
Still == z < 2
Init == x = 0 /\ y = 0 /\ z = 0
Chosen == x \in 0..1 /\ y = 0 /\ z = 0 /\ (x = 0 \/ I!Q)
NotChosen == x \in 0..1 /\ y = 0 /\ z = 0 /\ (x = 0 \/ ~I!Q)
Next == z' = (z + 1) % 3 /\ UNCHANGED <<x, y>>
Guarded == I!Q /\ Next
NotGuarded == ~I!Q /\ Next
Steps == [][I!Q]_z
NotSteps == [][~I!Q]_z
{always}====
"
            );
            std::fs::write(folder.file("Model.tla"), module)?;
            for (init, next, claims, holds) in PASSED_ROLES {
                let action =
                    next != "Next" || claims.contains("ACTION") || claims.ends_with("Steps");
                if always.is_empty() && !action {
                    continue;
                }
                std::fs::write(
                    folder.file("Model.cfg"),
                    format!(
                        "INIT {init}\nNEXT {next}\n{claims}\nCONSTANT K = 0\nCHECK_DEADLOCK FALSE\n"
                    ),
                )?;
                let mut request = CheckRequest::new(
                    folder.file("Model.tla"),
                    folder.file("Model.cfg"),
                    Strategy::Symbolic,
                );
                let context = format!("{form} {instance} {init} {next} {claims}");
                for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                    request.strategy = strategy;
                    let mut rows = Vec::new();
                    symbolic::check(&request, &mut |row| rows.push(row.clone()))
                        .map_err(|error| format!("{context}: {error:?}"))?;
                    let row = rows.pop().ok_or("no row")?;
                    let verdict = text(&row, "verdict");
                    let right = if holds {
                        verdict == "success"
                    } else {
                        verdict.ends_with("-violation")
                    };
                    let answered = answered && !(unread(form) && claims.ends_with("Always"));
                    if !right && (verdict != "unsupported" || (apart && answered)) {
                        wrong.push(format!("{context} {verdict} {}", text(&row, "reason")));
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}

/// The argument primes `w` through an operator of its own. TLC writes the
/// argument out, and `--compat=tlc` answers as TLC does. The default profile
/// and Core refuse the question.
#[test]
fn an_argument_that_primes_through_its_own_operator_is_pinned_per_profile() -> Checked {
    let folder = Folder::new("argument-pinned")?;
    for form in [
        "And1(To(w))",
        "And1(Make(w, 1))",
        "And2(TRUE, To(w))",
        "And2(Make(w, 1), Make(w, 1))",
    ] {
        std::fs::write(folder.file("G.tla"), PASSED_MODULE.replace("{form}", form))?;
        for (claim, holds) in [("I!Q", true), ("~I!Q", false)] {
            let module = format!(
                r"---- MODULE Model ----
EXTENDS Integers
VARIABLES x, y, z
I == INSTANCE G WITH v <- x, w <- y
Claim == {claim}
Init == x = 0 /\ y = 0 /\ z = 0
Next == z' = (z + 1) % 3 /\ UNCHANGED <<x, y>>
====
"
            );
            std::fs::write(folder.file("Model.tla"), module)?;
            std::fs::write(
                folder.file("Model.cfg"),
                "INIT Init\nNEXT Next\nINVARIANT Claim\nCHECK_DEADLOCK FALSE\n",
            )?;
            for compat_tlc in [false, true] {
                let core = dive_api::check_file(&dive_api::CheckRequest {
                    file: folder.file("Model.tla"),
                    config: Some(folder.file("Model.cfg")),
                    workers: Some(1),
                    compat_tlc,
                    ..dive_api::CheckRequest::default()
                })?;
                assert_eq!(core.exit_code(), 3, "{claim} {form} {compat_tlc}");
                for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                    let mut request = CheckRequest::new(
                        folder.file("Model.tla"),
                        folder.file("Model.cfg"),
                        strategy,
                    );
                    request.compat_tlc = compat_tlc;
                    let mut rows = Vec::new();
                    symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
                    let row = rows.pop().ok_or("no row")?;
                    let expected = match (compat_tlc, holds) {
                        (false, _) => "unsupported",
                        (true, true) => "success",
                        (true, false) => "invariant-violation",
                    };
                    let context = format!("{claim} {form} {compat_tlc}: {row:?}");
                    assert_eq!(text(&row, "verdict"), expected, "{context}");
                    if !compat_tlc {
                        let reason = text(&row, "reason");
                        assert!(
                            reason.contains("instance substitution under ENABLED"),
                            "{context}"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

/// An `ENABLED` inside the action has its own unknowns, so `v'` and `w'` do
/// not meet even where the instance binds both to one variable. In the last
/// three they do.
#[test]
fn an_enabled_inside_an_action_passed_to_enabled_does_not_mix() -> Checked {
    let folder = Folder::new("argument-nested")?;
    for (form, answered) in [
        (r"En(v' = 0 /\ En(w' = 1))", true),
        (r"En(v' = 0 /\ ENABLED (w' = 1))", false),
        (r"En(v' = 0 /\ Twice(w' = 1))", true),
        (r"En(v' = 0 /\ Kept(w' = 1))", false),
        (r"En(v' = 0 /\ Sum(w' = 1, w' = 1))", false),
        (r"En(ENABLED (v' = 0) /\ v' = 0 /\ w' = 1)", false),
    ] {
        std::fs::write(
            folder.file("G.tla"),
            format!(
                r"---- MODULE G ----
EXTENDS Integers
VARIABLES v, w
En(A) == ENABLED A
Twice(A) == En(A)
Kept(A) == A /\ En(A)
Sum(A, B) == En(A) /\ B
Q == {form}
====
"
            ),
        )?;
        std::fs::write(
            folder.file("Model.tla"),
            r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
I == INSTANCE G WITH v <- x, w <- x
Q == I!Q
NotQ == ~I!Q
Init == x = 0
Next == x' = x
====
",
        )?;
        for (claim, holds) in [("Q", true), ("NotQ", false)] {
            std::fs::write(
                folder.file("Model.cfg"),
                format!("INIT Init\nNEXT Next\nINVARIANT {claim}\n"),
            )?;
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let request =
                    CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
                let mut rows = Vec::new();
                symbolic::check(&request, &mut |row| rows.push(row.clone()))
                    .map_err(|error| format!("{form} {claim}: {error:?}"))?;
                let verdict = text(rows.last().ok_or("no row")?, "verdict");
                let right = if holds {
                    "success"
                } else {
                    "invariant-violation"
                };
                assert!(
                    verdict == right || (!answered && verdict == "unsupported"),
                    "{form} {claim}: {verdict}"
                );
            }
        }
    }
    Ok(())
}

/// The root passes `x' = 0` to an operator that passes it on beside `w' = 1`.
/// With `w <- x` it depends on the reading whether the two meet (D-081), so
/// nothing is answered; with `w <- y` they do not.
#[test]
fn an_action_from_outside_is_followed_through_the_operators_it_passes() -> Checked {
    let folder = Folder::new("argument-outside")?;
    std::fs::write(
        folder.file("G.tla"),
        r"---- MODULE G ----
EXTENDS Integers
VARIABLES v, w
Both(A, B) == ENABLED (A /\ B)
Next(A) == Both(A, w' = 1)
Far(A) == Next(A)
Hold(F(_, _), A) == F(A, w' = 1)
Held(A) == Hold(Both, A)
Weak(A, B) == WF_<<v, w>>(A /\ B)
Fair(A) == Weak(A, w' = 1)
====
",
    )?;
    let mut wrong = Vec::new();
    for (target, apart) in [("x", false), ("y", true)] {
        for (claim, kind) in [
            ("I!Next(x' = 0)", "INVARIANT"),
            ("I!Far(x' = 0)", "INVARIANT"),
            ("~I!Next(x' = 0)", "INVARIANT"),
            ("~I!Far(x' = 0)", "INVARIANT"),
            ("[][I!Held(x' = 0)]_y", "PROPERTY"),
            ("I!Fair(x' = 0)", "FAIRNESS"),
        ] {
            std::fs::write(
                folder.file("Model.tla"),
                format!(
                    r"---- MODULE Model ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE G WITH v <- 7, w <- {target}
Q == {claim}
Init == x = 0 /\ y = 0
Next == x' = x /\ y' = 1 - y
Spec == Init /\ [][Next]_<<x, y>>
====
"
                ),
            )?;
            std::fs::write(
                folder.file("Model.cfg"),
                format!(
                    "SPECIFICATION Spec\n{} Q\n",
                    kind.replace("FAIRNESS", "PROPERTY")
                ),
            )?;
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let request =
                    CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
                let mut rows = Vec::new();
                symbolic::check(&request, &mut |row| rows.push(row.clone()))
                    .map_err(|error| format!("{target} {claim}: {error:?}"))?;
                let row = rows.last().ok_or("no row")?;
                let verdict = text(row, "verdict");
                let expected = match (apart, kind) {
                    (false, _) | (true, "FAIRNESS") => "unsupported",
                    (true, _) if claim.starts_with('~') => "invariant-violation",
                    (true, _) => "success",
                };
                if verdict != expected {
                    wrong.push(format!(
                        "{target} {claim} {verdict} {}",
                        text(row, "reason")
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}

/// The behavior states fairness that an instance gives by passing an action to
/// an operator, and the instance binds both variables to `x`. The action is
/// enabled when it is with `v` and `w` apart, so `Act`, which no step takes,
/// leaves no behavior and every claim holds. `Turn` leaves the behaviors that
/// toggle `x` for ever.
#[test]
fn the_behavior_reads_fairness_of_an_action_passed_to_an_operator() -> Checked {
    let folder = Folder::new("argument-fairness")?;
    std::fs::write(
        folder.file("G.tla"),
        r"---- MODULE G ----
EXTENDS Integers
VARIABLES v, w
Act == v' = 0 /\ w' = 1
Turn == v' = 1 - v /\ w' = 1 - w
Weak(A) == WF_<<v, w>>(A)
Strong(A) == SF_<<v, w>>(A)
Far(A) == Weak(A)
WeakAct == Weak(Act)
WeakTurn == Weak(Turn)
StrongAct == Strong(Act)
StrongTurn == Strong(Turn)
FarAct == Far(Act)
FarTurn == Far(Turn)
====
",
    )?;
    let mut wrong = Vec::new();
    for operator in ["Weak", "Strong", "Far"] {
        for (action, claim, right) in [
            ("Act", "[]<>(x = 1)", "success"),
            ("Act", "<>[](x = 0)", "success"),
            ("Turn", "[]<>(x = 1)", "success"),
            ("Turn", "<>[](x = 0)", "liveness-violation"),
        ] {
            std::fs::write(
                folder.file("Model.tla"),
                format!(
                    r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
I == INSTANCE G WITH v <- x, w <- x
Init == x = 0
Next == x' \in 0..1
Spec == Init /\ [][Next]_x /\ I!{operator}{action}
Q == {claim}
====
"
                ),
            )?;
            std::fs::write(folder.file("Model.cfg"), "SPECIFICATION Spec\nPROPERTY Q\n")?;
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let request =
                    CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
                let mut rows = Vec::new();
                symbolic::check(&request, &mut |row| rows.push(row.clone()))
                    .map_err(|error| format!("{operator} {action} {claim}: {error:?}"))?;
                let row = rows.last().ok_or("no row")?;
                let verdict = text(row, "verdict");
                if verdict != right {
                    wrong.push(format!(
                        "{operator} {action} {claim} {verdict} {}",
                        text(row, "reason")
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}

/// The operator primes `x` beside the action it is given. The instance binds
/// `x` to the root's `x` by name, so that one is already the root's variable
/// when `w` is bound to it as well.
#[test]
fn an_action_passed_to_enabled_counts_a_variable_of_the_same_name() -> Checked {
    let folder = Folder::new("argument-name")?;
    std::fs::write(
        folder.file("G.tla"),
        r"---- MODULE G ----
EXTENDS Integers
VARIABLES x, w
Beside(A) == ENABLED (A /\ x' = 1)
Q == Beside(w' = 0)
====
",
    )?;
    for (target, apart) in [("x", false), ("y", true)] {
        std::fs::write(
            folder.file("Model.tla"),
            format!(
                r"---- MODULE Model ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE G WITH w <- {target}
Q == I!Q
NotQ == ~I!Q
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
====
"
            ),
        )?;
        for (claim, right) in [("Q", "success"), ("NotQ", "invariant-violation")] {
            std::fs::write(
                folder.file("Model.cfg"),
                format!("INIT Init\nNEXT Next\nINVARIANT {claim}\nCHECK_DEADLOCK FALSE\n"),
            )?;
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let request =
                    CheckRequest::new(folder.file("Model.tla"), folder.file("Model.cfg"), strategy);
                let mut rows = Vec::new();
                symbolic::check(&request, &mut |row| rows.push(row.clone()))
                    .map_err(|error| format!("{target} {claim}: {error:?}"))?;
                let row = rows.pop().ok_or("no row")?;
                let verdict = text(&row, "verdict");
                let expected = if apart { right } else { "unsupported" };
                assert_eq!(verdict, expected, "{target} {claim} {row:?}");
            }
        }
    }
    Ok(())
}

/// Inside an instance, `w'` under `ENABLED` is an unknown also where the
/// instance binds `w` to a constant. In each row `<<Act>>_w` is enabled in
/// every state, and is not once `w'` is read as that constant. No strategy may
/// answer from the second reading.
#[test]
fn enabled_keeps_a_variable_bound_to_a_constant_free() -> Checked {
    let folder = Folder::new("constant")?;
    std::fs::write(
        folder.file("Mid.tla"),
        "---- MODULE Mid ----\nVARIABLE m\nN == INSTANCE G WITH v <- m, w <- 0\nClaim == N!Claim\n====\n",
    )?;
    let bindings = [
        ("INSTANCE G WITH v <- x, w <- 0", r"w' \in 0..1"),
        ("INSTANCE G WITH v <- x, w <- K", "TRUE"),
        ("INSTANCE G WITH v <- x, w <- K", "w' = 0"),
        ("INSTANCE G WITH v <- x, w <- K + 1", "w' = 0"),
        ("INSTANCE G WITH v <- x, w <- [a |-> 0]", "w' = [a |-> 1]"),
        ("INSTANCE G WITH v <- x, w <- {0}", r"w' = {}"),
        ("INSTANCE G WITH v <- 1, w <- 1", r"w' = 0 /\ v' = 0"),
        ("INSTANCE Mid WITH m <- x", r"w' \in 0..1"),
    ];
    // Under a constraint, whether the one step exists decides `Still`.
    let claims = [
        ("INVARIANT", "~ENABLED <<Act>>_w", false),
        ("INVARIANT", "ENABLED <<Act>>_w", true),
        ("INVARIANT", "ENABLED Act", true),
        ("PROPERTY", "<>[]~ENABLED <<Act>>_w", false),
        ("PROPERTY", "[]<>ENABLED <<Act>>_w", true),
        ("PROPERTY", "WF_w(Act)", false),
        (
            "INVARIANT Still\nACTION_CONSTRAINT",
            "ENABLED <<Act>>_w",
            false,
        ),
        (
            "INVARIANT Still\nACTION_CONSTRAINT",
            "~ENABLED <<Act>>_w",
            true,
        ),
    ];
    for (instance, action) in bindings {
        for (kind, claim, holds) in claims {
            let inner = format!(
                "---- MODULE G ----\nEXTENDS Integers\nVARIABLES v, w\nAct == {action}\nClaim == {claim}\n====\n"
            );
            std::fs::write(folder.file("G.tla"), inner)?;
            let module = format!(
                r"---- MODULE Model ----
EXTENDS Integers
CONSTANT K
VARIABLES x, y
I == {instance}
TypeInvariant == x \in 0..1 /\ y \in 0..1
Still == y = 0
Init == x = 0 /\ y = 0
Next == y' = 1 - y /\ UNCHANGED x
Spec == Init /\ [][Next]_<<x, y>>
Role == I!Claim
====
"
            );
            std::fs::write(folder.file("Model.tla"), module)?;
            std::fs::write(
                folder.file("Model.cfg"),
                format!(
                    "SPECIFICATION Spec\nCONSTANT K = 1\nINVARIANT TypeInvariant\n{kind} Role\nCHECK_DEADLOCK FALSE\n"
                ),
            )?;
            for strategy in [
                Strategy::Symbolic,
                Strategy::compiled(1),
                Strategy::symbolic_path(vec![3], None, PathReceipt::default()),
            ] {
                for compat in [false, true] {
                    let mut request = CheckRequest::new(
                        folder.file("Model.tla"),
                        folder.file("Model.cfg"),
                        strategy.clone(),
                    );
                    request.compat_tlc = compat;
                    let mut rows = Vec::new();
                    let context = format!("{instance} {action} {kind} {claim} compat={compat}");
                    symbolic::check(&request, &mut |row| rows.push(row.clone()))
                        .map_err(|error| format!("{context}: {error:?}"))?;
                    let row = rows.pop().ok_or("no row")?;
                    let verdict = text(&row, "verdict");
                    let right = if holds {
                        ["success", "bounded-safe"].contains(&verdict.as_str())
                    } else {
                        verdict.ends_with("-violation")
                    };
                    assert!(right || verdict == "unsupported", "{context} {row:?}");
                }
            }
        }
    }
    Ok(())
}

/// Actions of `G` in which an operator primes what it is given. Each sets `v'`
/// to 0 and `w'` to 1. `(w + 0 = 1)'` reads `w'` without giving it a value,
/// which the strategies refuse for any binding.
const PRIMED_ARGUMENTS: [(&str, bool); 12] = [
    (r"v' = 0 /\ Put(w, 1)", true),
    (r"Put(v, 0) /\ w' = 1", true),
    (r"Put(v, 0) /\ Put(w, 1)", true),
    (r"v' = 0 /\ Deep(w, 1)", true),
    (r"Deep(v, 0) /\ Deep(w, 1)", true),
    (r"v' = 0 /\ Via(w, 1)", true),
    (r"v' = 0 /\ With(Put, w, 1)", true),
    (r"v' = 0 /\ With(LAMBDA q, k : q' = k, w, 1)", true),
    (r"With(Put, v, 0) /\ With(Deep, w, 1)", true),
    (r"LET u == w IN v' = 0 /\ Put(u, 1)", true),
    (r"LET P(q) == q' = 1 IN v' = 0 /\ P(w)", true),
    (r"v' = 0 /\ Same(w + 0, 1)", false),
];

/// `v'` and `w'` are two unknowns of `G`, so `ENABLED` of each action is true.
/// TLC reads the argument by the bindings of the instance: it is false there
/// unless they keep `v` and `w` apart. An answer must be that of the profile,
/// or a refusal by name.
#[test]
fn an_operator_that_primes_its_argument_keeps_the_unknowns_of_enabled() -> Checked {
    let folder = Folder::new("primed-argument")?;
    let mut wrong = Vec::new();
    for (form, answered) in PRIMED_ARGUMENTS {
        std::fs::write(
            folder.file("G.tla"),
            format!(
                r"---- MODULE G ----
EXTENDS Integers
VARIABLES v, w
En(A) == ENABLED A
Put(q, k) == q' = k
Deep(q, k) == Put(q, k)
Via(q, k) == LET s == q IN s' = k
With(F(_, _), q, k) == F(q, k)
Same(q, k) == (q = k)'
Q == En({form})
====
"
            ),
        )?;
        for (instance, apart) in [
            ("v <- x, w <- x", false),
            ("v <- 7, w <- x", false),
            ("v <- x, w <- 7", false),
            ("v <- x, w <- y", true),
        ] {
            std::fs::write(
                folder.file("Model.tla"),
                format!(
                    r"---- MODULE Model ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE G WITH {instance}
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Q == I!Q
NotQ == ~I!Q
Steps == [][I!Q]_x
NotSteps == [][~I!Q]_x
====
"
                ),
            )?;
            for (claim, positive) in [
                ("INVARIANT Q", true),
                ("INVARIANT NotQ", false),
                ("PROPERTY Steps", true),
                ("PROPERTY NotSteps", false),
            ] {
                std::fs::write(
                    folder.file("Model.cfg"),
                    format!("INIT Init\nNEXT Next\n{claim}\nCHECK_DEADLOCK FALSE\n"),
                )?;
                for (strategy, compat) in [
                    Strategy::Symbolic,
                    Strategy::compiled(1),
                    Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
                ]
                .into_iter()
                .flat_map(|strategy| [(strategy.clone(), false), (strategy, true)])
                {
                    let mut request = CheckRequest::new(
                        folder.file("Model.tla"),
                        folder.file("Model.cfg"),
                        strategy,
                    );
                    request.compat_tlc = compat;
                    let context = format!("{form} {instance} {claim} compat={compat}");
                    let mut rows = Vec::new();
                    symbolic::check(&request, &mut |row| rows.push(row.clone()))
                        .map_err(|error| format!("{context}: {error:?}"))?;
                    let row = rows.pop().ok_or("no row")?;
                    let verdict = text(&row, "verdict");
                    let right = if positive == (apart || !compat) {
                        ["success", "bounded-safe"].contains(&verdict.as_str())
                    } else {
                        verdict.ends_with("-violation")
                    };
                    if !right && ((apart && answered) || verdict != "unsupported") {
                        wrong.push(format!("{context} {verdict} {}", text(&row, "reason")));
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}

/// `Op` is a constant of both modules, and the configuration replaces it by
/// an operator that reads or assigns `h`, which the instance does not know.
/// From `a = 0 /\ h = 0` the action reaches four states and five steps. What
/// no role uses, such as `Fixed` and `Unused`, does not count.
const REPLACED_MODULE: &str = r"---- MODULE Y ----
EXTENDS Integers
CONSTANT Op(_, _, _)
VARIABLE a
ASSUME \A p, q, s : Op(p, q, s) \in BOOLEAN
Go == Op((a + 1) % 3, a, a')
With(d) == LET e == d IN Op(e, a, a')
====
";

/// The verdict, the distinct and generated counts and the reason of a row.
type Replaced = (String, Option<Json>, Option<Json>, String);

/// Checks `claim`, a role and a formula, with both engines in both profiles.
fn replaced(
    folder: &Folder,
    (implementation, next, more): (&str, &str, &str),
    claim: (&str, &str),
) -> Result<Vec<Replaced>, Box<dyn std::error::Error>> {
    std::fs::write(folder.file("Y.tla"), REPLACED_MODULE)?;
    std::fs::write(
        folder.file("Model.tla"),
        format!(
            r"---- MODULE Model ----
EXTENDS Integers
CONSTANT Op(_, _, _)
VARIABLES a, h
Impl(d, o, n) == {implementation}
I == INSTANCE Y
Apply(F(_, _, _)) == F((a + 1) % 3, a, a')
Fixed == Op(1, 2, 0)
Init == a = 0 /\ h = 0
Next == {next}
Spec == Init /\ [][Next]_<<a, h>>{more}
Unused == Spec /\ WF_<<a, h>>(Next)
Claim == {}
====
",
            claim.1
        ),
    )?;
    std::fs::write(
        folder.file("Model.cfg"),
        format!(
            "SPECIFICATION Spec\n{} Claim\nCONSTANT Op <- Impl\nCHECK_DEADLOCK FALSE\n",
            claim.0
        ),
    )?;
    let mut out = Vec::new();
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        for compat in [false, true] {
            let mut request = CheckRequest::new(
                folder.file("Model.tla"),
                folder.file("Model.cfg"),
                strategy.clone(),
            );
            request.compat_tlc = compat;
            let mut rows = Vec::new();
            symbolic::check(&request, &mut |row| rows.push(row.clone()))
                .map_err(|error| format!("{next} {claim:?}: {error:?}"))?;
            let row = rows.pop().ok_or("no row")?;
            out.push((
                text(&row, "verdict"),
                row.get("distinct").cloned(),
                row.get("generated").cloned(),
                text(&row, "reason"),
            ));
        }
    }
    Ok(out)
}

#[test]
fn a_constant_operator_can_be_replaced_by_an_action() -> Checked {
    let folder = Folder::new("replaced-action")?;
    let action = r"n = d /\ h' = o";
    for next in [
        "I!Go",
        "I!With((a + 1) % 3)",
        "Op((a + 1) % 3, a, a')",
        r"\E d \in 0..2 : d = (a + 1) % 3 /\ I!With(d)",
    ] {
        for (claim, holds) in [
            (("INVARIANT", r"h \in 0..2 /\ (a = 2 => h = 1)"), true),
            (("INVARIANT", r"~(h \in 0..2 /\ (a = 2 => h = 1))"), false),
            (("INVARIANT", "h # 2"), false),
            (("PROPERTY", "[][h' = a]_<<a, h>>"), true),
            (("PROPERTY", "[][~(h' = a)]_<<a, h>>"), false),
        ] {
            for (verdict, distinct, generated, reason) in
                replaced(&folder, (action, next, ""), claim)?
            {
                let context = format!("{next} {claim:?} {verdict} {reason}");
                if holds {
                    assert_eq!(verdict, "success", "{context}");
                    assert_eq!(distinct, Some(Json::from(4_i64)), "{context}");
                    assert_eq!(generated, Some(Json::from(5_i64)), "{context}");
                } else {
                    assert!(verdict.ends_with("-violation"), "{context}");
                }
            }
        }
    }
    Ok(())
}

/// What the level checker took for a constant is evaluated once for a run,
/// and an `ENABLED` or a fairness condition has unknowns of its own. Each is
/// refused, for a claim and for its opposite.
#[test]
fn a_replaced_constant_operator_that_reads_a_variable_is_refused_by_name() -> Checked {
    let folder = Folder::new("replaced-refused")?;
    let action = r"n = d /\ h' = o";
    let plain = "a' = (a + 1) % 3 /\\ h' = a";
    for (model, claim) in [
        (("h = d", plain, ""), "Fixed"),
        (("h = d", plain, ""), "Op(1, 2, 0)"),
        ((action, "Apply(Op)", ""), r"h \in 0..2"),
        ((action, "I!Go", ""), "ENABLED I!Go"),
        ((action, "I!Go", r" /\ WF_<<a, h>>(Next)"), r"h \in 0..2"),
    ] {
        for claim in [claim.to_owned(), format!("~({claim})")] {
            for (verdict, _, _, reason) in replaced(&folder, model, ("INVARIANT", &claim))? {
                let context = format!("{model:?} {claim} {verdict} {reason}");
                assert_eq!(verdict, "unsupported", "{context}");
                assert!(reason.contains("Op"), "{context}");
            }
        }
    }
    Ok(())
}

/// Checks a small form of the Examples' `MCNano`. The instance's `Calc` is
/// replaced by `implementation`, which looks up a free hash for a block and
/// stores the block under it. `add` is the instance's action.
fn hashes(
    folder: &Folder,
    (implementation, add, assumed): (&str, &str, &str),
    claim: &str,
    view: bool,
) -> Result<Vec<(bool, Row)>, Box<dyn std::error::Error>> {
    std::fs::write(
        folder.file("Y.tla"),
        format!(
            r"---- MODULE Y ----
EXTENDS Integers
CONSTANTS Hash, Calc(_, _, _), None
VARIABLES last, ledger
ASSUME ~(\A d, o, n : Calc(d, o, n) \in BOOLEAN)
Init == last = None /\ ledger = [k \in Hash |-> 9]
Add(d) == {add}
Next == \E d \in 0..1 : Add(d)
====
"
        ),
    )?;
    std::fs::write(
        folder.file("Model.tla"),
        format!(
            r"---- MODULE Model ----
EXTENDS Integers
CONSTANTS Hash, Calc(_, _, _), None
VARIABLES fn, last, ledger
{assumed}
N == INSTANCE Y
HashOf(b) == IF \E k \in Hash : fn[k] = b
             THEN CHOOSE k \in Hash : fn[k] = b
             ELSE CHOOSE k \in Hash : fn[k] = 9
Impl(b, o, n) == {implementation}
Init == fn = [k \in Hash |-> 9] /\ N!Init
Next == IF \E k \in Hash : fn[k] = 9
        THEN N!Next
        ELSE UNCHANGED <<fn, last, ledger>>
View == <<last, ledger>>
Spec == Init /\ [][Next]_<<fn, last, ledger>>
Claim == {claim}
====
"
        ),
    )?;
    std::fs::write(
        folder.file("Model.cfg"),
        format!(
            "SPECIFICATION Spec\nINVARIANT Claim\n{}CHECK_DEADLOCK FALSE\nCONSTANTS\n  Hash = {{h1, h2, h3}}\n  None = None\n  Calc <- Impl\n",
            if view { "VIEW View\n" } else { "" }
        ),
    )?;
    let mut out = Vec::new();
    for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
        for compat in [false, true] {
            let mut request = CheckRequest::new(
                folder.file("Model.tla"),
                folder.file("Model.cfg"),
                strategy.clone(),
            );
            request.compat_tlc = compat;
            let mut rows = Vec::new();
            symbolic::check(&request, &mut |row| rows.push(row.clone()))
                .map_err(|error| format!("{implementation} {claim}: {error:?}"))?;
            out.push((compat, rows.pop().ok_or("no row")?));
        }
    }
    Ok(out)
}

const STORED: &str = r"\A k \in Hash : ledger[k] = fn[k]";
const ADD: &str = r"Calc(d, last, last') /\ ledger' = [ledger EXCEPT ![last'] = d]";
const LOOKUP: &str = r"LET k == HashOf(b) IN n = k /\ fn' = [fn EXCEPT ![k] = b]";

/// TLC's answers. It stops with exit 75 where `last'` or `fn'` is read before
/// it is assigned, unless the claim fails in the initial state, and the
/// symbolic strategies refuse both.
#[test]
fn a_replaced_action_looks_up_a_hash_and_assigns_it() -> Checked {
    let folder = Folder::new("replaced-hash")?;
    let late = r"ledger' = [ledger EXCEPT ![last'] = d] /\ Calc(d, last, last')";
    let two = r"\E k \in {j \in Hash : fn[j] = 9} : n = k /\ fn' = [fn EXCEPT ![k] = b]";
    let early = r"LET k == HashOf(b) IN n = k /\ fn'[k] = b /\ fn' = [fn EXCEPT ![k] = b]";
    let after = r"LET k == HashOf(b) IN n = k /\ fn' = [fn EXCEPT ![k] = b] /\ fn'[k] = b";
    let order = "intern order";
    let unassigned = "primed state read before assignment";
    for (implementation, add, counts, compat_reason) in [
        (LOOKUP, ADD, Some((7_i64, 15_i64)), Some(order)),
        (after, ADD, Some((7_i64, 15_i64)), Some(order)),
        (two, ADD, Some((55, 103)), None),
        (LOOKUP, late, None, Some(unassigned)),
        (two, late, None, Some(unassigned)),
        (early, ADD, None, Some(order)),
    ] {
        for holds in [true, false] {
            let claim = format!("{}({STORED})", if holds { "" } else { "~" });
            for (compat, row) in hashes(&folder, (implementation, add, ""), &claim, false)? {
                let context = format!("{implementation} {add} {claim} {compat} {row:?}");
                let verdict = text(&row, "verdict");
                let refused = match (compat, counts) {
                    (true, _) => compat_reason,
                    (false, None) => Some(unassigned),
                    (false, Some(_)) => None,
                };
                if let Some(reason) = refused {
                    assert_eq!(verdict, "unsupported", "{context}");
                    assert!(text(&row, "reason").contains(reason), "{context}");
                } else if holds {
                    let (distinct, generated) = counts.ok_or("no counts")?;
                    assert_eq!(verdict, "success", "{context}");
                    assert_eq!(
                        row.get("distinct"),
                        Some(&Json::from(distinct)),
                        "{context}"
                    );
                    assert_eq!(
                        row.get("generated"),
                        Some(&Json::from(generated)),
                        "{context}"
                    );
                } else {
                    assert_eq!(verdict, "invariant-violation", "{context}");
                }
            }
        }
    }
    Ok(())
}

/// `VIEW` does not reduce the symbolic search, so its counts are of concrete
/// states and the row says so.
#[test]
fn a_view_over_a_replaced_action_is_named_as_not_applied() -> Checked {
    let folder = Folder::new("replaced-view")?;
    for (compat, row) in hashes(&folder, (LOOKUP, ADD, ""), STORED, true)? {
        let verdict = text(&row, "verdict");
        if compat {
            assert_eq!(verdict, "unsupported", "{row:?}");
            assert!(text(&row, "reason").contains("VIEW"), "{row:?}");
        } else {
            assert_eq!(verdict, "success", "{row:?}");
            let named = format!("{:?}", row.get("not_applied"));
            assert!(named.contains("VIEW"), "{row:?}");
        }
    }
    Ok(())
}

/// TLC checks the assumptions of the root module and those it extends, and
/// not those of an instance: `Y` assumes the opposite of what holds. The same
/// assumption in the root module has an unbounded quantifier and stops TLC
/// with exit 10, as does its opposite.
#[test]
fn an_assumption_on_a_replaced_operator_is_not_passed_unevaluated() -> Checked {
    let folder = Folder::new("replaced-assumption")?;
    let assumed = r"(\A d, o, n : Calc(d, o, n) \in BOOLEAN)";
    for not in ["", "~"] {
        let assumed = format!("ASSUME {not}{assumed}");
        for (compat, row) in hashes(&folder, (LOOKUP, ADD, &assumed), STORED, false)? {
            let verdict = text(&row, "verdict");
            let reason = text(&row, "reason");
            let stopped = verdict == "assumption-failure" && reason.contains("unbounded");
            assert!(stopped || (compat && verdict == "unsupported"), "{row:?}");
        }
    }
    Ok(())
}
