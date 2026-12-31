//! A check that fails after an operand dive cannot decide (#2922). In
//! `A \/ B` with `A` undecided and `B` failing, the value may be `TRUE` and is
//! never `FALSE`: the replay refutes a trace that needs `FALSE`, and confirms
//! or refutes nothing about one that needs `TRUE`.
use dive_eval::{HostControl, Interrupted, Options};
use dive_model::Recipe;
use dive_trace::{Ending, Session, TraceDoc, Validation};
use serde_json::json;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Too many equalities for dive to try each way TLA+ allows.
const UNDECIDED: &str =
    r#"({<<1>>, {1}, 2, TRUE, {TRUE, "s"}} # {2 : k \in ({<<TRUE, TRUE>>} \ {5, 2})})"#;

/// Expressions of an undecided `A` and a failing `B`, and whether each may be
/// `TRUE` and may be `FALSE`.
const FORMS: &[(&str, bool, bool)] = &[
    (r"A \/ B", true, false),
    ("A => B", true, false),
    ("~A => B", true, false),
    (r"\E i \in 1..2 : IF i = 1 THEN A ELSE B", true, false),
    (r"\A i \in 1..2 : IF i = 1 THEN A ELSE B", false, true),
    (r"~(A \/ B)", false, true),
    (r"(A \/ B) /\ TRUE", true, false),
    (r"(A \/ B) /\ FALSE", false, true),
    (r"A \/ B \/ TRUE", true, false),
    (r"FALSE \/ (A \/ (TRUE /\ B))", true, false),
    (r"IF A \/ B THEN TRUE ELSE FALSE", true, false),
    (r"IF A \/ B THEN FALSE ELSE TRUE", false, true),
    (r"IF A \/ B THEN A ELSE TRUE", true, true),
    (r"(A \/ B) = TRUE", true, false),
    (r"(A \/ B) # TRUE", false, true),
    (r"(A \/ B) <=> FALSE", false, true),
    (r"CASE A \/ B -> FALSE [] OTHER -> TRUE", false, true),
    (r"LET c == A \/ B IN ~c", false, true),
    (r"Or(A, B)", true, false),
    (r"Not(A \/ B)", false, true),
    (r"Use(Or, A, B)", true, false),
    (
        r"(\A i \in 1..2 : IF i = 1 THEN A ELSE B) \/ TRUE",
        true,
        false,
    ),
    (
        r"(\A i \in 1..2 : IF i = 1 THEN A ELSE B) \/ B",
        false,
        false,
    ),
    // The right side is not reached where the left side fails.
    (r"B = Deep(5000)", false, false),
    (r"B # Deep(5000)", false, false),
    (r"B <=> Deep(5000)", false, false),
    (r"Head(<<>>) = Num(5000)", false, false),
    // A part too deep to evaluate adds no value and takes none away.
    (r"(A \/ B) = Deep(5000)", false, false),
    (r"(A \/ B) => Num(5000) = 1", false, false),
    (r"IF A \/ B THEN Deep(5000) ELSE TRUE", false, false),
    (r"A \/ ((A \/ B) = Deep(5000))", true, false),
    (
        r"IF A \/ ((A \/ B) = Deep(5000)) THEN FALSE ELSE TRUE",
        false,
        true,
    ),
    // How the value is used is not followed further.
    (r"{A \/ B} = {TRUE}", false, false),
    (r"[k \in {1} |-> A \/ B][1]", false, false),
    // The failure does not depend on `A`.
    (r"B \/ A", false, false),
    (r"B", false, false),
];

/// Replays `x = 0, 1, 2` with `form` in the place of `ROLE`.
fn replay(form: &str, role: &str) -> Result<Validation, Box<dyn std::error::Error>> {
    Ok(replay_counted(form, role)?.0)
}

/// Counts the times a replay asks whether to go on: its work.
#[derive(Debug, Default)]
struct Work(AtomicUsize);

impl HostControl for Work {
    fn check(&self) -> Result<(), Interrupted> {
        self.0.fetch_add(1, Ordering::Relaxed);
        Ok(())
    }

    fn stopping(&self) -> Result<(), Interrupted> {
        Ok(())
    }
}

/// [`replay`], and its work.
fn replay_counted(
    form: &str,
    role: &str,
) -> Result<(Validation, usize), Box<dyn std::error::Error>> {
    let place = |name: &str, usual: &str, here: &str| {
        if role == name {
            here.to_owned()
        } else {
            usual.to_owned()
        }
    };
    let source = format!(
        r"---- MODULE Late ----
EXTENDS Integers, Sequences
VARIABLE x
A == {UNDECIDED}
B == Head(<<>>) = 1
Or(p, q) == p \/ q
Not(p) == ~p
Use(Op(_, _), p, q) == Op(p, q)
RECURSIVE Deep(_), Num(_), Twice(_, _)
Deep(k) == IF k = 0 THEN TRUE ELSE Deep(k - 1)
Num(k) == IF k = 0 THEN 1 ELSE Num(k - 1)
Twice(k, p) == IF k = 0 THEN p ELSE Twice(k - 1, p) = Twice(k - 1, p)
F == {form}
Init == x = 0 /\ {init}
Next == x' = x + 1 /\ {next}
Con == {constraint}
ActionCon == {action_constraint}
Before == {before}
Inv == {claimed}
Prop == [][{property}]_x
====
",
        init = place("init", "TRUE", "F"),
        next = place("next", "TRUE", r"(x > 0 \/ F)"),
        constraint = place("constraint", "TRUE", r"(x > 0 \/ F)"),
        action_constraint = place("action constraint", "TRUE", r"(x > 0 \/ F)"),
        before = place("before", "TRUE", r"(x > 0 \/ F)"),
        claimed = place("claimed", "x < 2", r"(x < 2 \/ F)"),
        property = place("property", "x < 1", r"(x < 1 \/ F)"),
    );
    let analysis = dive_sema::analyze_source("Late.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let (lines, ending) = if role == "property" {
        ("PROPERTY Prop", Ending::Property("Prop".into()))
    } else {
        (
            "CONSTRAINT Con\nACTION_CONSTRAINT ActionCon\nINVARIANT Before\nINVARIANT Inv",
            Ending::Invariant("Inv".into()),
        )
    };
    let config = dive_config::parse(&format!("INIT Init\nNEXT Next\n{lines}\n"))
        .into_config()
        .ok_or("config")?;
    let recipe = Recipe::new(
        Arc::new(dive_ir::lower(&analysis)?),
        config,
        Options::dive(),
        true,
    );
    let doc = TraceDoc::behavior((0..3).map(|x| json!({ "x": x })).collect())?.with_ending(ending);
    let work = Arc::new(Work::default());
    let control = work.clone();
    // As `dive` does: 400 levels of evaluation need a large stack.
    let read = std::thread::Builder::new()
        .stack_size(1 << 29)
        .spawn(move || {
            Session::new(recipe, None)
                .read_controlled(&doc, control)
                .map(|(report, _)| report.validation)
                .map_err(|error| error.to_string())
        })?
        .join()
        .map_err(|_| "the replay panicked")??;
    Ok((read, work.0.load(Ordering::Relaxed)))
}

#[test]
fn only_a_value_the_check_may_have_keeps_a_trace_from_being_refuted() -> TestResult {
    let mut wrong = Vec::new();
    for role in [
        "init",
        "next",
        "constraint",
        "action constraint",
        "before",
        "claimed",
        "property",
    ] {
        assert_eq!(
            replay("TRUE", role)? == Validation::Valid,
            !matches!(role, "claimed" | "property")
        );
        assert_eq!(
            replay("FALSE", role)? == Validation::Valid,
            matches!(role, "claimed" | "property")
        );
        for &(form, yes, no) in FORMS {
            let possible = match role {
                // An `Init` that fails is never refuted, whatever fails in it.
                "init" => true,
                "claimed" | "property" => no,
                _ => yes,
            };
            let read = replay(form, role)?;
            let right = match read {
                Validation::Unsupported(_) => possible,
                Validation::Invalid(_) => !possible,
                _ => false,
            };
            if !right {
                wrong.push(format!("{role}, {form}: {read:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}

/// A part that takes too long adds no value and takes none away.
#[test]
fn a_look_after_a_failure_ends() -> TestResult {
    for (form, undecided) in [
        (r"(A \/ B) = (\A n \in 1..20000000 : n > 0)", false),
        (r"A \/ ((A \/ B) = (\A n \in 1..20000000 : n > 0))", true),
        (r"Twice(8, A \/ B)", false),
        (r"Twice(8, B)", false),
    ] {
        let read = replay(form, "constraint")?;
        let right = match read {
            Validation::Unsupported(_) => undecided,
            Validation::Invalid(_) => !undecided,
            _ => false,
        };
        assert!(right, "{form}: {read:?}");
    }
    Ok(())
}

/// What the look after a failure evaluates is not the work of the replay,
/// which would otherwise stop at its limit before it confirms an error.
#[test]
fn a_look_after_a_failure_is_not_work_of_the_replay() -> TestResult {
    for role in ["constraint", "claimed"] {
        let (_, plain) = replay_counted(r"A \/ B", role)?;
        let (_, long) = replay_counted(r"(A \/ B) = (\A n \in 1..300000 : n > 0)", role)?;
        assert!(long <= plain + 4, "{role}: {long} and {plain}");
    }
    Ok(())
}
