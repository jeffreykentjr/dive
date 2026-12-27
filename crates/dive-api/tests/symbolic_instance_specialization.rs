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
Spec == Init /\ [][Next]_<<a, b>>
====
";

#[test]
fn two_instances_with_primed_references_agree_with_core() -> Checked {
    let folder = Folder::new("two")?;
    // Both cells are full after four steps; the sum never passes 4; and `b`
    // can fill before `a`.
    for invariant in ["NotBoth", "Bounded", "Ordered"] {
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
            "Can == A!CanInc\nINVARIANT_ROLE == Can",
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
