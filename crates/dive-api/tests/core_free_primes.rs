//! `ENABLED <<A>>_v` where `A` leaves a variable that `v` reads without a
//! primed value (issue #1895). TLC stops with an error. The default profile
//! decides it when `v` is that variable, a parameterless definition of it, or
//! a tuple with it as a component, and refuses by name otherwise;
//! `--compat=tlc` refuses by name.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::fmt::Write as _;
use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};
use serde_json::Value;

struct Spec {
    dir: PathBuf,
    file: PathBuf,
}

impl Drop for Spec {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// `B` reads `h` but leaves `h'` free; it is taken on the step from
/// (x = 1, h = 2), so every fairness form below holds while `[]<>(x = 2)`
/// fails.
fn spec(tag: &str, fairness: &str) -> Spec {
    let dir = std::env::temp_dir().join(format!("dive-free-primes-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("FreePrimes.tla");
    let module = format!(
        "---- MODULE FreePrimes ----
EXTENDS Integers
VARIABLES x, h
vars == <<x, h>>
Id(a) == a
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3
B == x = 1 /\\ x' = 0 /\\ h = 2
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Prop == {fairness} => []<>(x = 2)
====
"
    );
    std::fs::write(&file, module).expect("module");
    std::fs::write(
        dir.join("FreePrimes.cfg"),
        "SPECIFICATION Spec\nPROPERTY Prop\n",
    )
    .expect("cfg");
    Spec { dir, file }
}

/// A module named `name` with `text` as its body and `cfg` as its
/// configuration.
fn module(tag: &str, name: &str, text: &str, cfg: &str) -> Spec {
    let dir = std::env::temp_dir().join(format!("dive-free-primes-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join(format!("{name}.tla"));
    std::fs::write(&file, format!("---- MODULE {name} ----\n{text}====\n")).expect("module");
    std::fs::write(file.with_extension("cfg"), cfg).expect("cfg");
    Spec { dir, file }
}

/// The `enabled-free-primes` corpus's `EnInv`: literal `ENABLED` in an
/// invariant or an action constraint, where `B` leaves `h'` free.
const EN_INV: &str = "EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3
B == x = 1 /\\ x' = 0
InvMod == x = 0 \\/ ENABLED <<B>>_<<h % 1>>
InvPend == x = 0 \\/ ENABLED (<<B>>_h /\\ h' = h)
ActC == ENABLED <<B>>_h \\/ x = 0
";

/// TLC's error for a subscript variable the action leaves free, in every
/// placement of `ENABLED`.
const TLC_MESSAGE: &str = "The action formula A appearing in a WF_v(A) or SF_v(A) operator \
                           does not specify the primed value of the variable h occurring in \
                           the state formula v.";

/// `B` leaves `h'` free; the subscripts reach `h` through a `LET` value, an
/// operator applied to arguments, or a `LET` operator.
const EN_SHAPES: &str = "EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3
B == x = 1 /\\ x' = 0
Id(a) == a
Sub(a) == <<h, a>>
E1 == LET v == h IN ENABLED <<B>>_v
E2 == ENABLED <<B>>_(Id(h))
E3 == ENABLED <<B>>_(Sub(1))
E4 == LET v == <<h, x>> IN ENABLED <<B>>_v
E5 == LET S(a) == <<a, h>> IN ENABLED <<B>>_(S(x))
";

fn run(s: &Spec, compat_tlc: bool, workers: usize) -> Value {
    let req = CheckRequest {
        config: Some(s.file.with_extension("cfg")),
        file: s.file.clone(),
        compat_tlc,
        workers: Some(workers),
        seed: Some(0),
        ..CheckRequest::default()
    };
    check_file(&req).expect("check runs").to_json()
}

fn assert_validated(s: &Spec, compat_tlc: bool, d: &Value) {
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
    let trace = TraceDoc::from_json(&d["counterexample"]["trace"]).expect("trace document");
    let model = SpecModel::load(
        &s.file,
        &s.file.with_extension("cfg"),
        &TraceOptions {
            compat_tlc,
            ..TraceOptions::default()
        },
    )
    .expect("independent model");
    assert_eq!(
        model.try_validate(&trace).expect("validation").validation,
        Validation::Valid,
        "{d}"
    );
}

fn assert_refused(d: &Value) {
    assert_eq!(d["verdict"], "unsupported", "{d}");
    let text = d.to_string();
    assert!(
        text.contains("leaves a primed variable that v reads unspecified"),
        "{d}"
    );
}

/// The `--compat=tlc` refusal of a fairness `ENABLED`, whose wording does
/// not claim anything about the subscript's shape.
fn assert_refused_compat(d: &Value) {
    assert_refused(d);
    let text = d.to_string();
    assert!(
        text.contains("--compat=tlc: TLC reports an error here"),
        "{d}"
    );
    assert!(!text.contains("v is not that variable"), "{d}");
}

#[test]
fn a_free_variable_subscript_is_decided_in_the_default_profile() {
    for (tag, fairness) in [
        ("wf", "WF_h(B)"),
        ("sf", "SF_h(B)"),
        ("vars", "WF_vars(B)"),
        ("tuple", "SF_<<x, h>>(B)"),
        ("param", "WF_<<x, Id(h)>>(B)"),
    ] {
        let s = spec(tag, fairness);
        for workers in [1, 4] {
            let d = run(&s, false, workers);
            assert_eq!(d["verdict"], "liveness-violation", "{tag}: {d}");
            assert_eq!(d["property"], "Prop", "{tag}: {d}");
            assert_validated(&s, false, &d);
            assert_refused_compat(&run(&s, true, workers));
        }
    }
}

#[test]
fn a_subscript_that_only_computes_from_a_free_variable_is_refused() {
    for (tag, fairness) in [("mod", "WF_<<h % 1>>(B)"), ("record", "WF_[a |-> h](B)")] {
        let s = spec(tag, fairness);
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                assert_refused(&run(&s, compat_tlc, workers));
            }
        }
    }
}

/// Where `B` leaves `h'` free and the subscript fails on something else, the
/// failure is reported as itself, not as the free-primes refusal: `B` sets
/// `x' = 0`, so `IF x = 0 THEN 1 \div 0 ELSE 1` divides by zero on the
/// successor without reading `h`.
#[test]
fn another_error_in_the_subscript_is_reported_as_itself() {
    let s = spec("div", "WF_<<x, IF x = 0 THEN 1 \\div 0 ELSE 1>>(B)");
    for compat_tlc in [false, true] {
        let d = run(&s, compat_tlc, 1);
        let text = d.to_string();
        assert!(
            !text.contains("leaves a primed variable that v reads unspecified"),
            "{d}"
        );
        assert!(text.contains("TLC_MODULE_DIVISION_BY_ZERO"), "{d}");
    }
}

/// A literal `ENABLED` in an invariant or an action constraint raises TLC's
/// own error under `--compat=tlc`: the WF/SF message TLC prints in every
/// placement, exit 76 for an invariant and exit 75 inside TLC's
/// `RuntimeException` for an action constraint.
#[test]
fn literal_enabled_in_a_safety_check_keeps_tlcs_error_under_compat() {
    for (cfg, exit) in [
        ("INVARIANT InvMod", 76),
        ("INVARIANT InvPend", 76),
        ("ACTION_CONSTRAINT ActC", 75),
    ] {
        let s = module(
            &format!("compat-{}", cfg.replace(' ', "-")),
            "EnInv",
            EN_INV,
            &format!("INIT Init\nNEXT Next\n{cfg}\n"),
        );
        for workers in [1, 4] {
            let d = run(&s, true, workers);
            assert_eq!(d["verdict"], "evaluation-error", "{cfg}: {d}");
            assert_eq!(d["tlc"]["exit_status"], exit, "{cfg}: {d}");
            let message = d["message"].as_str().expect("message");
            assert_ne!(d["cause"]["code"], 2280, "{cfg}: {d}");
            assert!(message.contains(TLC_MESSAGE), "{cfg}: {d}");
        }
    }
}

/// In the default profile a literal `ENABLED` in a safety check is decided
/// by the same rule as a fairness one: `ActC` holds on every step, since
/// `ENABLED <<B>>_h` is TRUE wherever `B` is enabled, while the subscript
/// `<<h % 1>>` and a pending conjunct that reads `h'` are refused by name.
#[test]
fn literal_enabled_in_a_safety_check_is_decided_in_the_default_profile() {
    for (cfg, decided) in [
        ("INVARIANT InvMod", false),
        ("INVARIANT InvPend", false),
        ("ACTION_CONSTRAINT ActC", true),
    ] {
        let s = module(
            &format!("default-{}", cfg.replace(' ', "-")),
            "EnInv",
            EN_INV,
            &format!("INIT Init\nNEXT Next\n{cfg}\n"),
        );
        for workers in [1, 4] {
            let d = run(&s, false, workers);
            if decided {
                assert_eq!(d["verdict"], "success", "{cfg}: {d}");
                assert_eq!(d["statistics"]["distinct"], 6, "{cfg}: {d}");
            } else {
                assert_refused(&d);
            }
        }
    }
}

/// A literal `ENABLED <<B>>_g` in a state predicate of a temporal property:
/// `B` leaves `g'` free, so it is TRUE at (x = 1, h = 2) although `g` never
/// changes, and `[](~ENABLED <<B>>_g)` is violated there. Core and the
/// independent trace validator decide it alike.
#[test]
fn literal_enabled_in_a_temporal_state_predicate_is_decided() {
    let s = module(
        "pd",
        "EnPred",
        "EXTENDS Integers
VARIABLES x, h, g
vars == <<x, h, g>>
Init == x = 0 /\\ h = 0 /\\ g = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3 /\\ g' = g
B == x = 1 /\\ x' = 0 /\\ h = 2
Spec == Init /\\ [][Next]_vars
PD == [](~ENABLED <<B>>_g)
",
        "SPECIFICATION Spec\nPROPERTY PD\n",
    );
    for workers in [1, 4] {
        let d = run(&s, false, workers);
        assert_eq!(d["verdict"], "invariant-violation", "{d}");
        assert_eq!(d["property"], "PD", "{d}");
        let states = d["counterexample"]["states"].as_array().expect("states");
        let last = &states.last().expect("a state")["values"];
        assert_eq!((&last["x"], &last["h"]), (&1.into(), &2.into()), "{d}");
        assert_validated(&s, false, &d);
        let compat = run(&s, true, workers);
        assert_eq!(compat["verdict"], "evaluation-error", "{compat}");
        assert_eq!(compat["tlc"]["exit_status"], 76, "{compat}");
        assert!(
            compat.to_string().contains("variable g occurring"),
            "{compat}"
        );
    }
}

/// Core and the independent validator decide the same subscript shapes:
/// a `LET` value, an operator applied to arguments and a `LET` operator are
/// followed to `h` (#1902). `~E` is violated at (x = 1, h = 1) with a trace
/// the validator reproduces, `E` holds on every state, and as a `Next`
/// guard `~E` deadlocks there. Under `--compat=tlc` each stops with TLC's
/// error.
#[test]
fn subscripts_through_let_and_operator_arguments_are_decided_alike() {
    for name in ["E1", "E2", "E3", "E4", "E5"] {
        let cases = [
            (
                "violated",
                "INIT Init\nNEXT Next\nINVARIANT Inv\n".to_string(),
                format!("Inv == x = 0 \\/ ~{name}\n"),
            ),
            (
                "holds",
                "INIT Init\nNEXT Next\nINVARIANT Inv\n".to_string(),
                format!("Inv == x = 0 \\/ {name}\n"),
            ),
            (
                "deadlock",
                "INIT Init\nNEXT Guarded\n".to_string(),
                format!("Guarded == (x = 0 \\/ ~{name}) /\\ Next\n"),
            ),
        ];
        for (kind, cfg, extra) in cases {
            let s = module(
                &format!("shape-{name}-{kind}"),
                "EnShapes",
                &format!("{EN_SHAPES}{extra}"),
                &cfg,
            );
            for workers in [1, 4] {
                let d = run(&s, false, workers);
                match kind {
                    "violated" => {
                        assert_eq!(d["verdict"], "invariant-violation", "{name}: {d}");
                        assert_validated(&s, false, &d);
                    }
                    "holds" => {
                        assert_eq!(d["verdict"], "success", "{name}: {d}");
                        assert_eq!(d["statistics"]["distinct"], 6, "{name}: {d}");
                    }
                    _ => {
                        assert_eq!(d["verdict"], "deadlock", "{name}: {d}");
                        assert_validated(&s, false, &d);
                    }
                }
                let compat = run(&s, true, workers);
                assert_eq!(
                    compat["verdict"], "evaluation-error",
                    "{name} {kind}: {compat}"
                );
                assert!(
                    compat.to_string().contains("WF_v(A) or SF_v(A)"),
                    "{name} {kind}: {compat}"
                );
            }
        }
    }
}

/// `x = 0 \/ ~E` for the subscript `sub`, with `defs` before it, in a module
/// that also has `Inner` beside it for `INSTANCE`.
fn shape_spec(tag: &str, defs: &str, sub: &str) -> Spec {
    let s = module(
        tag,
        "EnRound",
        &format!(
            "EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3
B == x = 1 /\\ x' = 0
{defs}
Inv == x = 0 \\/ ~ENABLED <<B>>_({sub})
"
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    std::fs::write(
        s.dir.join("Inner.tla"),
        "---- MODULE Inner ----\nVARIABLES y, z\nY == y\nYT == <<y, z>>\n====\n",
    )
    .expect("Inner");
    s
}

/// Core decides a free-prime subscript only where the validator's walk
/// does: through `INSTANCE` substitutions, a `LET` inside the subscript, a
/// `RECURSIVE` operator with a tuple body and a chain of 64 definitions,
/// the violation at (x = 1, h = 1) is reported and its trace validates; a
/// chain of 65 definitions, past the shared depth, is refused by both.
#[test]
fn core_decides_exactly_the_shapes_the_validator_walks() {
    let chain = |n: usize| {
        let mut defs = format!("E{n} == h\n");
        for i in (1..n).rev() {
            writeln!(defs, "E{i} == E{}", i + 1).expect("write");
        }
        defs
    };
    let instance = "I == INSTANCE Inner WITH y <- h, z <- x\n\
                    K(c) == INSTANCE Inner WITH y <- c, z <- x\nIY == I!Y\n";
    let decided = [
        ("inst-iy", instance.to_string(), "IY"),
        ("inst-y", instance.to_string(), "I!Y"),
        ("inst-yt", instance.to_string(), "I!YT"),
        ("inst-k", instance.to_string(), "K(h)!Y"),
        ("let-in", String::new(), "LET v == h IN v"),
        ("let-let", String::new(), "LET v == h IN LET w == v IN w"),
        ("let-id", "Id(a) == a\n".to_string(), "LET v == Id(h) IN v"),
        ("id-let", "Id(a) == a\n".to_string(), "Id(LET q == h IN q)"),
        (
            "recursive",
            "RECURSIVE R(_)\nR(n) == <<h, n>>\n".to_string(),
            "R(0)",
        ),
        ("chain-64", chain(64), "E1"),
    ];
    for (tag, defs, sub) in decided {
        let s = shape_spec(&format!("round-{tag}"), &defs, sub);
        for workers in [1, 4] {
            let d = run(&s, false, workers);
            assert_eq!(d["verdict"], "invariant-violation", "{tag}: {d}");
            assert_validated(&s, false, &d);
        }
    }
    let s = shape_spec("round-chain-65", &chain(65), "E1");
    for workers in [1, 4] {
        assert_refused(&run(&s, false, workers));
    }
}

/// An operator argument applied in the subscript, `<<B>>_(G(h))` inside
/// `F(G(_))`, is followed into the argument's body: Core decides it, and the
/// violation's trace validates.
#[test]
fn an_operator_argument_applied_in_the_subscript_is_decided() {
    let s = module(
        "oparg",
        "EnOpArg",
        "EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3
B == x = 1 /\\ x' = 0
Id(a) == a
F(G(_)) == x = 0 \\/ ~ENABLED <<B>>_(G(h))
Inv == F(Id)
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for workers in [1, 4] {
        let d = run(&s, false, workers);
        assert_eq!(d["verdict"], "invariant-violation", "{d}");
        assert_validated(&s, false, &d);
    }
}

/// A constant the cfg binds to a definition (`C <- D`) is constant-level:
/// binding it to a state-level `D == h` is a model error before any check,
/// so such a constant never puts a free primed variable in a subscript.
#[test]
fn a_constant_bound_to_a_state_level_definition_is_a_model_error() {
    let s = module(
        "constdef",
        "EnConstDef",
        "EXTENDS Integers
CONSTANT C
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == x' = 1 - x /\\ h' = (h + 1) % 3
B == x = 1 /\\ x' = 0
D == h
Inv == x = 0 \\/ ~ENABLED <<B>>_C
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT C <- D\n",
    );
    for workers in [1, 4] {
        let d = run(&s, false, workers);
        assert_eq!(d["verdict"], "model-error", "{d}");
        assert!(
            d["message"]
                .as_str()
                .is_some_and(|m| m.contains("substitutes constant C with non-constant D")),
            "{d}"
        );
    }
}

/// A substitution with a primed right-hand side (`INSTANCE Inner WITH
/// y <- h'`) is a level error (SANY 4245), so neither Core's nor the
/// validator's subscript walk ever meets one.
#[test]
fn a_substitution_with_a_primed_right_hand_side_is_a_level_error() {
    let s = shape_spec(
        "subst-primed",
        "I == INSTANCE Inner WITH y <- h', z <- x\n",
        "I!Y",
    );
    for workers in [1, 4] {
        let d = run(&s, false, workers);
        assert!(d["counterexample"].is_null(), "{d}");
        let diagnostics = d["diagnostics"].as_array().expect("diagnostics");
        assert!(diagnostics.iter().any(|g| g["sany_code"] == 4245), "{d}");
    }
}

/// Fairness in a module whose variable an `INSTANCE` renames, as an
/// assumption and as a property (#2504). The goldens of the
/// `instance-renamed-fairness` corpus are TLC's.
#[test]
fn renamed_instance_fairness_matches_tlc() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/instance-renamed-fairness/specifications/RenamedFairness");
    let file = dir.join("RenamedFairness.tla");
    for (config, verdict) in [
        ("Weak", "liveness-violation"),
        ("Strong", "liveness-violation"),
        ("Pair", "liveness-violation"),
        ("Violated", "liveness-violation"),
        ("Holds", "success"),
    ] {
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let report = check_file(&CheckRequest {
                    config: Some(dir.join(format!("{config}.cfg"))),
                    file: file.clone(),
                    compat_tlc,
                    workers: Some(workers),
                    ..CheckRequest::default()
                })
                .expect("check runs")
                .to_json();
                assert_eq!(report["verdict"], verdict, "{config}: {report}");
                assert_eq!(report["statistics"]["generated"], 2, "{config}");
                assert_eq!(report["statistics"]["distinct"], 1, "{config}");
            }
        }
    }
}

/// A `LET` value passed as an action or a state argument to an operator with
/// an `ENABLED`, in an instance that swaps two variables and in one that does
/// not (#2524). The goldens of the `instance-renamed-fairness` corpus are
/// TLC's.
#[test]
fn let_values_passed_into_enabled_match_tlc() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/instance-renamed-fairness/specifications/LetArgument");
    for module in ["LetArgument", "LetArgumentSame"] {
        for property in ["Action", "State", "Both", "Nested", "Direct", "Never"] {
            for compat_tlc in [false, true] {
                for workers in [1, 4] {
                    let report = check_file(&CheckRequest {
                        config: Some(dir.join(format!("{module}{property}.cfg"))),
                        file: dir.join(format!("{module}.tla")),
                        compat_tlc,
                        workers: Some(workers),
                        ..CheckRequest::default()
                    })
                    .expect("check runs")
                    .to_json();
                    let verdict = if property == "Never" {
                        "success"
                    } else {
                        "liveness-violation"
                    };
                    assert_eq!(report["verdict"], verdict, "{module} {property}: {report}");
                    assert_eq!(report["statistics"]["generated"], 2, "{module} {property}");
                    assert_eq!(report["statistics"]["distinct"], 1, "{module} {property}");
                }
            }
        }
    }
}

/// An action, or a variable, passed to an operator that reads it under
/// `ENABLED`, in a module whose variable an `INSTANCE` renames (D-081). The default profile gives the
/// answer of the same module without the renaming; `--compat=tlc` gives TLC's.
#[test]
fn renamed_instance_enabled_argument_names_the_instance_variable() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/instance-enabled-argument/specifications/EnabledArgument");
    for (module, config, default, compat) in [
        ("Renamed", "RenamedPassed", "liveness-violation", "success"),
        (
            "Renamed",
            "RenamedNotPassed",
            "success",
            "liveness-violation",
        ),
        (
            "Renamed",
            "RenamedDirect",
            "liveness-violation",
            "liveness-violation",
        ),
        (
            "SameName",
            "SameNamePassed",
            "liveness-violation",
            "liveness-violation",
        ),
        ("SameName", "SameNameNotPassed", "success", "success"),
        ("Renamed", "RenamedNamed", "liveness-violation", "success"),
        (
            "Renamed",
            "RenamedNotNamed",
            "success",
            "liveness-violation",
        ),
        (
            "SameName",
            "SameNameNamed",
            "liveness-violation",
            "liveness-violation",
        ),
        ("SameName", "SameNameNotNamed", "success", "success"),
    ] {
        for (compat_tlc, verdict) in [(false, default), (true, compat)] {
            for workers in [1, 4] {
                let report = check_file(&CheckRequest {
                    config: Some(dir.join(format!("{config}.cfg"))),
                    file: dir.join(format!("{module}.tla")),
                    compat_tlc,
                    workers: Some(workers),
                    ..CheckRequest::default()
                })
                .expect("check runs")
                .to_json();
                assert_eq!(report["verdict"], verdict, "{config}: {report}");
                assert_eq!(report["statistics"]["generated"], 2, "{config}");
                assert_eq!(report["statistics"]["distinct"], 1, "{config}");
            }
        }
    }
}

/// An action passed as an operator to an instance that renames the variable,
/// from the module outside it, as an argument of the property's own
/// application, next to a primed variable of the instance. The default
/// profile refuses it by name, as it refuses an action passed as an
/// expression (D-081).
#[test]
fn a_primed_argument_from_outside_a_renamed_instance_is_refused() {
    for (tag, argument) in [
        ("lambda", "CanOp(LAMBDA e: x' = e)"),
        ("operator", "CanOp(Is)"),
        ("action", "Can(x' = 1)"),
        ("subscript", "Moves(x' = 1 - x)"),
    ] {
        let s = module(
            tag,
            "Outside",
            &format!(
                "EXTENDS Naturals
VARIABLE x
---- MODULE Inner ----
VARIABLE v
Can(A) == ENABLED (v' = 0 /\\ A)
CanOp(F(_)) == ENABLED (v' = 0 /\\ F(1))
Moves(A) == ENABLED <<A>>_v
====
I == INSTANCE Inner WITH v <- x
Is(e) == x' = e
Init == x = 0
Next == UNCHANGED x
P == []<>(I!{argument})
"
            ),
            "INIT Init
NEXT Next
PROPERTY P
",
        );
        for workers in [1, 4] {
            let d = run(&s, false, workers);
            assert_eq!(d["verdict"], "unsupported", "{argument}: {d}");
            assert!(
                d.to_string().contains("outside that INSTANCE"),
                "{argument}: {d}"
            );
        }
    }
}

/// The definitions of [`a_named_action_of_a_renamed_instance_is_refused_under_compat`].
const NAMED: &str = "EXTENDS Naturals
VARIABLE x
---- MODULE Innermost ----
EXTENDS Naturals
VARIABLE u
Zero == u' = 0
====
---- MODULE Inner ----
EXTENDS Naturals
VARIABLE v
Can(A) == ENABLED (v' = 1 - v /\\ A)
InLet(A) == LET D == v' = 1 - v /\\ A IN ENABLED D
Own == InLet(v' = v)
Local(A) == LET D == v' = 1 - v /\\ A IN LET E(B) == ENABLED (D /\\ B) IN E(TRUE)
Held(F(_)) == LET D == F(0) IN ENABLED (v' = 1 - v /\\ D)
OwnHeld == Held(LAMBDA h : v' = v)
Passed == LET D == v' = v IN Can(D)
Fair(A) == LET D == v' = 1 - v /\\ A IN WF_v(D)
State == LET s == v IN ENABLED (s' = 0 /\\ v' = 1)
Subscript == LET s == v IN ENABLED <<v' = v>>_s
Beside(F(_)) == ENABLED (v' = 1 /\\ F(0))
Lambda == LET D == v' = 0 IN Beside(LAMBDA h : D)
LambdaState == LET s == v IN Beside(LAMBDA h : s' = h)
Further(F(_)) == Beside(F)
LambdaFurther == LET s == v IN Further(LAMBDA h : s' = h)
Now == LET s == v IN ENABLED (v' = 1 - s)
Once == LET D == v' = 1 IN ENABLED D
TwoValues == LET D == v' = 1 IN LET E == v' = 0 IN ENABLED (D /\\ E)
OnceBeside == LET D == v' = 1 IN ENABLED (D /\\ v' = 0)
NameBeside(p) == LET D == p' = 0 IN ENABLED (D /\\ v' = 1)
OfName == NameBeside(v)
Chain == LET s == v IN LET D == s' = 0 IN ENABLED (D /\\ v' = 1)
BesideLet(p) == LET s == v IN ENABLED (p' = 0 /\\ s' = 1)
NameAndLet == BesideLet(v)
TwoLets == LET s == v IN LET t == v IN ENABLED <<s' = 1 - s>>_t
N(p) == INSTANCE Innermost WITH u <- p
Applied(F(_)) == ENABLED F(0)
Nested == LET s == v IN ENABLED (N(s)!Zero /\\ v' = 1)
PassedNested == LET s == v IN Applied(LAMBDA h : N(s)!Zero /\\ v' = 1)
HalfNested == LET s == v IN Beside(LAMBDA h : N(s)!Zero)
Names(p, q) == ENABLED (p' = 0 /\\ q' = 1)
Called == LET s == v IN Names(s, v)
Read(p) == ENABLED (v' = 1 - p)
CalledNow == LET s == v IN Read(s)
Arguments == Names(v, v)
====
I == INSTANCE Inner WITH v <- BOUND
Init == x = 0
Next == x' = 1 - x
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
P == PROPERTY
";

/// An action, or a variable that is primed, that a `LET` names around an
/// `ENABLED`, in an instance that renames the variable. TLC finds the first
/// violated and the second to hold, and stops with an error where `v` is bound
/// to an expression. Core would answer otherwise, so it refuses by name under
/// `--compat=tlc`. `WF` of such an action, one passed as an argument, a value
/// read only in the current state, and an action that primes no variable the
/// question primes too, where `v` is bound to a variable, have TLC's answer
/// (D-081).
#[test]
fn a_named_action_of_a_renamed_instance_is_refused_under_compat() {
    for (tag, bound, property, verdict) in [
        ("holds", "x", "[]<>I!InLet(x' = x)", "unsupported"),
        ("fails", "x", "[]<>~I!InLet(x' = x)", "unsupported"),
        ("own", "x", "[]<>I!Own", "unsupported"),
        ("expression", "1 - x", "[]<>I!InLet(x' = x)", "unsupported"),
        ("inner", "x", "[]<>I!Local(x' = x)", "unsupported"),
        ("held", "x", "[]<>I!OwnHeld", "unsupported"),
        ("not-held", "x", "[]<>~I!OwnHeld", "unsupported"),
        ("argument", "x", "[]<>I!Can(x' = x)", "success"),
        (
            "not-argument",
            "x",
            "[]<>~I!Can(x' = x)",
            "liveness-violation",
        ),
        ("passed", "x", "[]<>I!Passed", "success"),
        ("not-passed", "x", "[]<>~I!Passed", "liveness-violation"),
        ("fair", "x", "I!Fair(x' = 1 - x)", "success"),
        ("state", "x", "[]<>I!State", "unsupported"),
        ("not-state", "x", "[]<>~I!State", "unsupported"),
        ("subscript", "x", "[]<>I!Subscript", "unsupported"),
        ("not-subscript", "x", "[]<>~I!Subscript", "unsupported"),
        ("lambda", "x", "[]<>I!Lambda", "unsupported"),
        ("not-lambda", "x", "[]<>~I!Lambda", "unsupported"),
        ("lambda-state", "x", "[]<>I!LambdaState", "unsupported"),
        ("not-lambda-state", "x", "[]<>~I!LambdaState", "unsupported"),
        ("lambda-further", "x", "[]<>I!LambdaFurther", "unsupported"),
        (
            "not-lambda-further",
            "x",
            "[]<>~I!LambdaFurther",
            "unsupported",
        ),
        ("once", "x", "[]<>I!Once", "success"),
        ("not-once", "x", "[]<>~I!Once", "liveness-violation"),
        ("once-expression", "1 - x", "[]<>I!Once", "unsupported"),
        ("once-constant", "0", "[]<>I!Once", "unsupported"),
        ("two-values", "x", "[]<>I!TwoValues", "liveness-violation"),
        ("not-two-values", "x", "[]<>~I!TwoValues", "success"),
        ("once-beside", "x", "[]<>I!OnceBeside", "unsupported"),
        ("not-once-beside", "x", "[]<>~I!OnceBeside", "unsupported"),
        ("of-name", "x", "[]<>I!OfName", "success"),
        ("chain", "x", "[]<>I!Chain", "unsupported"),
        ("not-chain", "x", "[]<>~I!Chain", "unsupported"),
        ("name-and-let", "x", "[]<>I!NameAndLet", "unsupported"),
        ("not-name-and-let", "x", "[]<>~I!NameAndLet", "unsupported"),
        ("two-lets", "x", "[]<>I!TwoLets", "unsupported"),
        ("not-two-lets", "x", "[]<>~I!TwoLets", "unsupported"),
        ("nested", "x", "[]<>I!Nested", "unsupported"),
        ("not-nested", "x", "[]<>~I!Nested", "unsupported"),
        ("passed-nested", "x", "[]<>I!PassedNested", "unsupported"),
        (
            "not-passed-nested",
            "x",
            "[]<>~I!PassedNested",
            "unsupported",
        ),
        ("half-nested", "x", "[]<>I!HalfNested", "unsupported"),
        ("not-half-nested", "x", "[]<>~I!HalfNested", "unsupported"),
        (
            "passed-nested-constant",
            "0",
            "[]<>I!PassedNested",
            "unsupported",
        ),
        ("nested-constant", "0", "[]<>I!Nested", "unsupported"),
        ("state-constant", "0", "[]<>I!State", "unsupported"),
        ("called", "x", "[]<>I!Called", "liveness-violation"),
        ("not-called", "x", "[]<>~I!Called", "success"),
        ("called-now", "x", "[]<>I!CalledNow", "success"),
        (
            "not-called-now",
            "x",
            "[]<>~I!CalledNow",
            "liveness-violation",
        ),
        ("arguments", "x", "[]<>I!Arguments", "liveness-violation"),
        ("not-arguments", "x", "[]<>~I!Arguments", "success"),
        ("now", "x", "[]<>I!Now", "success"),
        ("not-now", "x", "[]<>~I!Now", "liveness-violation"),
    ] {
        let s = module(
            tag,
            "Named",
            &NAMED.replace("BOUND", bound).replace("PROPERTY", property),
            "SPECIFICATION Spec
PROPERTY P
",
        );
        for workers in [1, 4] {
            let d = run(&s, true, workers);
            assert_eq!(d["verdict"], verdict, "{tag}: {d}");
            assert_eq!(
                d.to_string().contains("the next state through a LET name"),
                verdict == "unsupported",
                "{tag}: {d}"
            );
        }
    }
}

/// The same action where the instance's `ENABLED` has no primed variable of
/// its own: TLC's answer, in both profiles.
#[test]
fn an_action_alone_in_the_enabled_of_a_renamed_instance_is_decided() {
    for (tag, instance) in [
        ("plain", "I == INSTANCE Inner WITH v <- x\nE == I"),
        ("parameter", "I(p) == INSTANCE Inner WITH v <- p\nE == I(x)"),
    ] {
        for (name, action, enabled) in [
            ("step", "x' = 1 - x", true),
            ("clash", "x' = 0 /\\ x' = 1", false),
        ] {
            for (property, holds) in [("[]<>E", enabled), ("[]<>(~E)", !enabled)] {
                let tag = format!("{tag}-{name}-{holds}");
                let s = module(
                    &tag,
                    "Alone",
                    &format!(
                        "EXTENDS Naturals
VARIABLE x
---- MODULE Inner ----
VARIABLE v
Can(A) == ENABLED (v = v /\\ A)
====
{instance}!Can({action})
Init == x = 0
Next == UNCHANGED x
P == {property}
"
                    ),
                    "INIT Init\nNEXT Next\nPROPERTY P\n",
                );
                for compat in [false, true] {
                    for workers in [1, 4] {
                        let d = run(&s, compat, workers);
                        let verdict = if holds {
                            "success"
                        } else {
                            "liveness-violation"
                        };
                        assert_eq!(d["verdict"], verdict, "{tag}: {d}");
                    }
                }
            }
        }
    }
}

/// Captured primed terms in a module whose variables an `INSTANCE` renames
/// (D-081).
const RENAMED_TERMS: &str = "EXTENDS Naturals
VARIABLES x, y
---- MODULE Inner ----
EXTENDS Naturals
VARIABLES v, w
Dm == v' \\in 0..2 /\\ w' \\in 0..2
Moves(e) == ENABLED (Dm /\\ v' # e)
Eq(e) == ENABLED (Dm /\\ v' = e)
Both(e) == ENABLED (Dm /\\ w' = e /\\ v' # e)
Late(e) == ENABLED (v' \\in 0..2 /\\ v' # e /\\ w' = 0)
Fwd(e) == Moves(e)
Act(e) == Dm /\\ v' # e
Ang(e) == ENABLED <<Dm /\\ v' # e>>_<<v, w>>
Weak(G(_)) == WF_v(v' = 0 /\\ w' = w /\\ G(0))
Strong(G(_)) == SF_v(v' = 0 /\\ w' = w /\\ G(0))
Zero(A) == v' = 0 /\\ w' = w /\\ A
====
I == INSTANCE Inner WITH v <- x, w <- y
Init == x = 1 /\\ y = 0
Next == UNCHANGED <<x, y>>
";

fn renamed_terms(tag: &str, formula: &str, property: &str, cfg: &str) -> Spec {
    let text = RENAMED_TERMS.replace("/\\ A\n", &format!("/\\ A\nF == {formula}\n"));
    module(tag, "Terms", &format!("{text}P == {property}\n"), cfg)
}

#[test]
fn check_and_validate_read_a_captured_primed_term_for_each_candidate() {
    use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
    for (at, (formula, enabled)) in [
        ("Moves(v')", false),
        ("Moves(w')", true),
        ("Eq((v' + 1) % 3)", false),
        ("Both(v')", false),
        ("Late(v')", false),
        ("Fwd(v')", false),
        ("Ang(v')", false),
        ("Moves(IF v' = 0 THEN 0 ELSE v')", false),
        ("LET z == v' IN Moves(z)", false),
        ("LET z == v' IN ENABLED (Dm /\\ v' # z)", false),
        ("ENABLED (LET z == v' IN Dm /\\ v' # z)", false),
        ("ENABLED (Dm /\\ LET z == v' IN v' # z)", false),
        ("ENABLED Act(v')", false),
    ]
    .into_iter()
    .enumerate()
    {
        for (negated, property) in [(false, "[]<>I!F"), (true, "[]<>(~I!F)")] {
            let s = renamed_terms(
                &format!("term-{at}-{negated}"),
                formula,
                property,
                "INIT Init\nNEXT Next\nPROPERTY P\n",
            );
            for workers in [1, 4] {
                let d = run(&s, false, workers);
                let holds = enabled != negated;
                let verdict = if holds {
                    "success"
                } else {
                    "liveness-violation"
                };
                assert_eq!(d["verdict"], verdict, "{property} of {formula}: {d}");
                if !holds {
                    assert_validated(&s, false, &d);
                }
            }
            let invariant = if negated { "~I!F" } else { "I!F" };
            let s = renamed_terms(
                &format!("term-inv-{at}-{negated}"),
                formula,
                invariant,
                "INIT Init\nNEXT Next\nINVARIANT P\n",
            );
            let doc = TraceDoc::from_json(&serde_json::json!({
                "format": "dive-trace", "version": 1, "variables": ["x", "y"],
                "states": [{"values": {"x": 1, "y": 0}}],
                "ending": {"kind": "invariant", "name": "P"},
            }))
            .expect("trace document");
            let model = SpecModel::load(
                &s.file,
                &s.file.with_extension("cfg"),
                &TraceOptions::default(),
            )
            .expect("model");
            let report = model.try_validate(&doc).expect("validation");
            let valid = report.validation == Validation::Valid;
            assert_eq!(valid, enabled == negated, "{invariant} of {formula}");
        }
    }
}

/// `WF` and `SF` of an action that no step satisfies hold, and of one that is
/// enabled and never taken fail, also when the instance captures a part of
/// the action. TLC agrees on what is captured outside the action. It keeps
/// the first value of a `v'` captured inside, takes the action to be enabled
/// and reports a violation, as `--compat=tlc` does.
#[test]
fn fairness_on_a_captured_action_in_a_renamed_instance_is_decided() {
    let mut rows = Vec::new();
    for (fair, passed) in [("WF_v", "Weak"), ("SF_v", "Strong")] {
        for (value, holds) in [(1, true), (0, false)] {
            for formula in [
                format!("{fair}(Zero(v' = {value}))"),
                format!("LET a == v' = {value} IN {fair}(Zero(a))"),
                format!("LET a(z) == v' = {value} IN {fair}(Zero(a(0)))"),
                format!("{passed}(LAMBDA z : v' = {value})"),
            ] {
                rows.push((formula, holds, holds));
            }
        }
        rows.push((
            format!("LET a == v' IN {fair}(v' \\in 0..2 /\\ w' = w /\\ v' # a)"),
            true,
            true,
        ));
        for action in ["Act(v')", "LET z == v' IN Dm /\\ v' # z"] {
            rows.push((format!("{fair}({action})"), true, false));
        }
    }
    for (at, (formula, holds, tlc)) in rows.into_iter().enumerate() {
        for (negated, property) in [(false, "I!F"), (true, "~I!F")] {
            let s = renamed_terms(
                &format!("fair-{at}-{negated}"),
                &formula,
                property,
                "INIT Init\nNEXT Next\nPROPERTY P\n",
            );
            for (compat_tlc, holds) in [(false, holds), (true, tlc)] {
                let d = run(&s, compat_tlc, 1);
                let success = holds != negated;
                let verdict = if success {
                    "success"
                } else {
                    "liveness-violation"
                };
                assert_eq!(
                    d["verdict"], verdict,
                    "{property} {formula} {compat_tlc}: {d}"
                );
                if !success {
                    assert_validated(&s, compat_tlc, &d);
                }
            }
        }
    }
}
