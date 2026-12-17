//! Symbolic paths through closures and functions on `1..n`, as in
//! Einstein's `FunAsSeq(p, 5, 5)`, which passes a `LET` operator capturing
//! `p` to `MkSeq`: a `LET` operator or `LAMBDA` reads the names of the
//! frame it was written in, and a function on `1..n` is the tuple of its
//! values. Every answer is Core's.

use std::path::PathBuf;

use dive_api::symbolic::{
    self, CheckRequest, Json, Outcome, PathReceipt, Replay, Revision, Row, Status, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path =
            std::env::temp_dir().join(format!("dive-closures-{name}-{}", std::process::id()));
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
        self.check_profile(module, cfg, bound, false)
    }

    fn check_profile(
        &self,
        module: &str,
        cfg: &str,
        bound: u32,
        compat_tlc: bool,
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
        request.compat_tlc = compat_tlc;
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

/// Closures over `p` passed into operators that bind their own `p`, as a
/// parameter or a `LET` value, two calls deep, and wrapped in another `LET`
/// operator: each reads the `p` of the frame it was written in.
const LEXICAL: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..2
Apply(F(_), p) == F(0)
ApplyLet(F(_)) == LET p == 9 IN F(0)
Deep(F(_), p) == Apply(F, p + 1)
Init == x = 0
Next == x' = (x + 1) % 3
Lexical == \A p \in {1, 2} :
             LET G(n) == p + n + x IN
               /\ Apply(G, 5) = p + x
               /\ ApplyLet(G) = p + x
               /\ Deep(G, 6) = p + x
               /\ LET H(n) == G(n) + 1 IN Apply(H, 5) = p + x + 1
Dynamic == \A p \in {1, 2} : LET G(n) == p + n + x IN Apply(G, 5) # p + 2
====
";

/// A lazy `LET` value read through a closure, in the frame that defines
/// it: `d` meets a division by zero at `x = 1` only, so it is read where
/// the closure is called.
const LAZY: &str = r"---- MODULE Model ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..2
Apply(F(_)) == F(0)
Init == x = 0
Next == x' = (x + 1) % 3
Lazy == LET d == 6 \div (x - 1)
            G(n) == d + n
        IN x = 1 \/ Apply(G) = 6 \div (x - 1)
Wrong == LET d == 6 \div (x - 1)
             G(n) == d + n
         IN x = 1 \/ Apply(G) # 6
====
";

/// `@` in a closure is the old value of the update it was written in, and
/// an update inside the closure has its own `@`. A closure applied under
/// another update is refused where it reads `@`: TLC reads the caller's
/// `@` there.
const AT: &str = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..2
Init == x = 0
Next == x' = (x + 1) % 3
f == [i \in 1..2 |-> x + 10 * i]
g == [i \in 1..2 |-> x + i]
Same == [f EXCEPT ![1] = LET G(n) == @ + n IN G(1)][1] = f[1] + 1
Inner == [f EXCEPT ![1] = LET G(n) == [g EXCEPT ![2] = @ + n] IN G(@)[2]][1]
           = g[2] + f[1]
Other == [f EXCEPT ![1] = LET G(n) == @ + n IN [g EXCEPT ![2] = G(@)][2]][1]
           = f[1] + g[2]
====
";

/// Functions on `1..n` are the tuples of their values: the empty one is
/// `<<>>`, `SubSeq` and a set map read them as tuples, and a filter over
/// `[1..n -> S]` ranges over tuples, as Einstein's `Permutation` does.
const TUPLES: &str = r"---- MODULE Model ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..2
Init == x = 0
Next == x' = (x + 1) % 3
MkSeq(N, F(_)) == [i \in 1..N |-> F(i)]
AsSeq(fn, n) == LET elem(i) == fn[i] IN SubSeq(MkSeq(n, elem), 1, n)
Perm(S) == {AsSeq(p, 2) : p \in {p \in [1..2 -> S] : p[2] \in S \ {p[1]}}}
Empty == [i \in 1..0 |-> x] = <<>>
Three == [i \in 1..3 |-> x + i] = <<x + 1, x + 2, x + 3>>
Mapped == Cardinality({[i \in 1..2 |-> v] : v \in {x, x + 1}}) = 2
Perms == Perm({x, x + 1}) = {<<x, x + 1>>, <<x + 1, x>>}
Short == Cardinality(Perm({x, x + 1, 5})) # 6
====
";

fn cfg(invariants: &str) -> String {
    format!("INIT Init\nNEXT Next\nINVARIANT TypeInvariant {invariants}\nCHECK_DEADLOCK FALSE\n")
}

#[test]
fn closures_read_the_frame_they_were_written_in() -> Checked {
    let folder = Folder::new("lexical")?;
    // `Lexical` holds. `Dynamic` fails at `x = 2`, where `Apply(G, 5)` is
    // `p + 2`; a `G` that read the callee's `p` would give `7 + x`.
    for invariants in ["Lexical", "Dynamic"] {
        folder.agrees_with_core(LEXICAL, &cfg(invariants), 5)?;
    }
    Ok(())
}

#[test]
fn a_lazy_let_value_is_read_through_a_closure_in_its_frame() -> Checked {
    let folder = Folder::new("lazy")?;
    // `Wrong` fails at `x = 2`, where `d = 6`; `Lazy` holds.
    for invariants in ["Lazy", "Wrong"] {
        folder.agrees_with_core(LAZY, &cfg(invariants), 5)?;
    }
    Ok(())
}

#[test]
fn a_prime_of_a_closure_over_a_current_state_value_is_refused() -> Checked {
    let folder = Folder::new("stale")?;
    // `G` captures `d`, bound outside the prime to the current `x`.
    let module = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..2
Apply(F(_)) == F(0)
Init == x = 0
Next == /\ x' = (x + 1) % 3
        /\ LET d == x
               G(n) == d + n
           IN Apply(G)' = x'
====
";
    let (status, row) = folder.check(module, &cfg(""), 5)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(
        text(&row, "reason")
            .contains("prime of an operator argument or LET value bound outside it"),
        "{row:?}"
    );
    Ok(())
}

#[test]
fn at_in_a_closure_is_the_update_it_was_written_in() -> Checked {
    let folder = Folder::new("at")?;
    folder.agrees_with_core(AT, &cfg("Same Inner"), 5)?;
    folder.agrees_with_core(AT, &cfg("Other"), 5)?;
    assert_eq!(folder.core()?["verdict"], "success");
    let (status, row) = folder.check_profile(AT, &cfg("Other"), 5, true)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    let reason = text(&row, "reason");
    assert!(reason.contains(AT_HIDDEN), "{row:?}");
    Ok(())
}

/// The refusal of `@` in a closure applied under another update.
const AT_HIDDEN: &str = "@ in a LET operator or LAMBDA applied under another EXCEPT update";

#[test]
fn functions_on_one_to_n_are_tuples() -> Checked {
    let folder = Folder::new("tuples")?;
    // `Short` fails in the initial state: six orderings of three values.
    for invariants in ["Empty Three Mapped Perms", "Short"] {
        folder.agrees_with_core(TUPLES, &cfg(invariants), 5)?;
    }
    Ok(())
}

#[test]
fn a_function_on_another_domain_is_not_a_tuple() -> Checked {
    let folder = Folder::new("gap")?;
    // A function on `{1, 3}` is no tuple: comparing it with one is refused
    // by name, where Core answers FALSE.
    let module = TUPLES.replace("====", "Gap == [i \\in {1, 3} |-> x] # <<x, x>>\n====");
    let (status, row) = folder.check(&module, &cfg("Gap"), 5)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(
        text(&row, "reason").contains("mixed-type equality"),
        "{row:?}"
    );
    Ok(())
}

/// A layout drawn from a filter keeps exactly the candidates its predicate
/// accepts: the rejected ones are no members.
#[test]
fn a_filtered_layout_keeps_the_accepted_candidates() -> Checked {
    let folder = Folder::new("filtered")?;
    let module = r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in {n \in 0..4 : n % 2 = 0}
Init == x = 0
Next == x' = (x + 2) % 6
Small == x < 4
====
";
    // `x` takes 0, 2 and 4; `Small` fails at `x = 4`.
    folder.agrees_with_core(module, &cfg("Small"), 5)?;
    Ok(())
}

/// A filter whose predicate fails or is unspecified on a candidate drops
/// nothing silently: the layout refuses by name, where Core stops with an
/// error.
#[test]
fn a_failing_filter_predicate_is_not_a_rejection() -> Checked {
    let folder = Folder::new("failing")?;
    for (bound, reason, core_errs) in [
        (r"{n \in 0..2 : 6 \div n > 1}", "division by zero", true),
        (
            r#"{v \in {1, "a"} : v = 1}"#,
            "incomparable finite values",
            false,
        ),
    ] {
        let module = format!(
            "---- MODULE Model ----\nEXTENDS Integers\nVARIABLE x\nTypeInvariant == x \\in {bound}\nInit == x = 1\nNext == UNCHANGED x\n====\n"
        );
        let (status, row) = folder.check(&module, &cfg(""), 5)?;
        assert_eq!(status, Status::Unsupported, "{row:?}");
        assert!(text(&row, "reason").contains(reason), "{row:?}");
        if core_errs {
            let core = folder.core()?;
            assert_ne!(core["verdict"], "success", "{core}");
        }
    }
    Ok(())
}
