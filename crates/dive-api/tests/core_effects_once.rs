//! An operator with an effect (`TLCSet`, `RandomElement`) in an expression
//! beside an equality TLA+ leaves unspecified happens exactly once, or the
//! check is refused (ADR 0172). A register that misses the effect, or has it
//! twice, would let a violated invariant pass.
#![allow(clippy::expect_used, clippy::panic, reason = "test fixtures")]

use dive_api::trace::{Ending, SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, check_file};
use dive_ir::Effects;
use serde_json::{Value, json};

/// The module and the configuration of the checks.
fn model(definitions: &str, lines: &str, inv: &str) -> (String, String) {
    (
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, TLC\nCONSTANT a\nVARIABLE x\n\
             RECURSIVE Rec(_)\n\
             Rec(n) == IF n = 0 THEN IF TLCSet(1, TLCGet(1) + 1) THEN {{}} ELSE {{}} ELSE Rec(n - 1)\n\
             {definitions}\n\
             Init == x = 0\nNext == x < 1 /\\ x' = x + 1\nInv == {inv}\n====\n"
        ),
        format!(
            "CONSTANT a = A_1\n{lines}\nINIT Init\nNEXT Next\nINVARIANT Inv\n\
             CHECK_DEADLOCK FALSE\n"
        ),
    )
}

/// What the replay says of a violation of `inv` at `x = 0`.
fn replay(definitions: &str, lines: &str, inv: &str) -> Validation {
    let (module, cfg) = model(definitions, lines, inv);
    let spec = SpecModel::from_source("M.tla", &module, &cfg, &TraceOptions::default())
        .expect("model binds");
    let mut trace = TraceDoc::behavior(vec![json!({"x": 0})]).expect("trace");
    trace.ending = Some(Ending::Invariant("Inv".into()));
    spec.validate(&trace).validation
}

/// Whether the bound model marks `Inv` as acting ([`Effects::ACTS`]).
/// Whatever acts is impure too ([`Effects::IMPURE`]).
fn acts(definitions: &str, lines: &str, inv: &str) -> bool {
    let (module, cfg) = model(definitions, lines, inv);
    let analysis = dive_sema::analyze_source("M.tla", &module, &dive_sema::Options::default());
    let ir = std::sync::Arc::new(dive_ir::lower(&analysis).expect("lowered"));
    let cfg = dive_config::parse(&cfg).into_config().expect("config");
    let bound = dive_model::bind(ir, &cfg, &dive_model::BindOptions::default())
        .unwrap_or_else(|f| panic!("{f:?}"));
    let defs = bound.ir.defs().iter().map(|def| (&def.name, def.effects));
    let acting: Vec<_> = defs
        .filter(|(_, effects)| effects.contains(Effects::ACTS))
        .collect();
    for (name, effects) in &acting {
        assert!(effects.contains(Effects::IMPURE), "{name}: {effects:?}");
    }
    for node in bound.ir.nodes() {
        assert!(
            !node.effects.contains(Effects::ACTS) || node.effects.contains(Effects::IMPURE),
            "{node:?}"
        );
    }
    acting.iter().any(|(name, _)| name.as_str() == "Inv")
}

/// The verdict on the invariant `inv`, and its message. `a` is a typed model
/// value.
fn check(inv: &str) -> (String, String) {
    check_with("", "", inv)
}

/// [`check`] with more definitions and more lines in the configuration.
fn check_with(definitions: &str, lines: &str, inv: &str) -> (String, String) {
    static CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let call = CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("dive-effects-once-{}-{call}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("M.tla");
    let (module, cfg) = model(definitions, lines, inv);
    std::fs::write(&file, module).expect("spec");
    let config = file.with_extension("cfg");
    std::fs::write(&config, cfg).expect("cfg");
    let report = check_file(&CheckRequest {
        file,
        config: Some(config),
        workers: Some(1),
        seed: Some(0),
        fp: Some(0),
        ..CheckRequest::default()
    })
    .expect("check runs")
    .to_json();
    let _ = std::fs::remove_dir_all(&dir);
    let text = |v: &Value| v.as_str().unwrap_or_default().to_owned();
    (text(&report["verdict"]), report.to_string())
}

/// `claim` between a reset of register 1 and a test that it was raised
/// `count` times.
fn counted(claim: &str, count: u32) -> String {
    format!("(TLCSet(1, 0) /\\ ({claim}) \\in BOOLEAN /\\ TLCGet(1) = {count})")
}

fn raising(set: &str) -> String {
    format!("(IF TLCSet(1, TLCGet(1) + 1) THEN {set} ELSE {{}})")
}

#[test]
fn the_set_of_a_membership_test_is_evaluated_once() {
    for claim in [
        format!(r"{{TRUE, 1}} \in {}", raising("{}")),
        format!(r"{{TRUE, 1}} \notin {}", raising("{}")),
        format!(r"{{a, 1}} \in {}", raising("{}")),
        format!(r"{{a, 1}} \notin {}", raising("{}")),
        format!(r"{{TRUE, 1}} \in {}", raising("{{}} \\cup {{3, 4}}")),
        r"{TRUE, 1} \in Rec(1)".to_owned(),
    ] {
        let (verdict, report) = check(&counted(&claim, 1));
        assert_eq!(verdict, "success", "{claim}: {report}");
        // dive refuses a run with a register that does not end in success.
        for wrong in [
            format!("~{}", counted(&claim, 1)),
            counted(&claim, 0),
            counted(&claim, 2),
        ] {
            let (verdict, report) = check(&wrong);
            assert_eq!(verdict, "unsupported", "{wrong}: {report}");
        }
    }
}

/// An effect before an open comparison happens once whatever TLA+ leaves open.
#[test]
fn an_effect_before_an_open_operand_happens_once() {
    let raise = "TLCSet(1, TLCGet(1) + 1)";
    for claim in [
        format!("(IF {raise} THEN 1 = TRUE ELSE FALSE) \\/ TRUE"),
        format!("({raise} /\\ 1 = TRUE) \\/ TRUE"),
    ] {
        let (verdict, report) = check(&counted(&claim, 1));
        assert_eq!(verdict, "success", "{claim}: {report}");
        for wrong in [counted(&claim, 0), counted(&claim, 2)] {
            let (verdict, report) = check(&wrong);
            assert_eq!(verdict, "unsupported", "{wrong}: {report}");
        }
    }
    // Here it depends on the reading whether the effect happens.
    let (verdict, report) = check(&format!("(IF 1 = TRUE THEN {raise} ELSE FALSE) \\/ TRUE"));
    assert_eq!(verdict, "unsupported", "{report}");
}

/// Wherever the set of an effect stands, no wrong count passes.
#[test]
fn an_effect_beside_an_open_equality_never_gives_a_wrong_count() {
    for claim in [
        format!("Cardinality({}) > 0", raising("{TRUE, 1}")),
        format!("Cardinality({}) = 2", raising("{a, 1}")),
        format!("{{TRUE, 1}} = {}", raising("{TRUE}")),
        format!("{} # {{TRUE, \"s\"}}", raising("{1, 2}")),
        format!("{{TRUE, 1}} \\subseteq {}", raising("{TRUE, 2}")),
        format!("{{TRUE, 1}} \\in {}", raising("{{TRUE, 2}}")),
        format!(
            "{{TRUE, 1}} \\in {} \\cup {{{{2}}}}",
            raising("{{TRUE, 1}}")
        ),
        format!("{{TRUE, 1}} \\in {{{}, TRUE}}", raising("{TRUE, 1}")),
        format!("\\E y \\in {} : y = {{TRUE, 1}}", raising("{{TRUE, 1}}")),
        format!(
            "LET s == {} IN TRUE \\in s /\\ Cardinality(s) > 1",
            raising("{TRUE, 1}")
        ),
    ] {
        for wrong in [
            format!("~{}", counted(&claim, 1)),
            counted(&claim, 0),
            counted(&claim, 2),
        ] {
            let (verdict, report) = check(&wrong);
            assert_eq!(verdict, "unsupported", "{wrong}: {report}");
        }
    }
}

/// Whether TLC reaches an operand after an open one is not known.
#[test]
fn an_effect_after_an_open_operand_is_refused_by_name() {
    for (op, effect) in [
        ("TLC!TLCSet", "TLCSet(1, 1)"),
        ("TLC!PrintT", "PrintT(x)"),
        ("TLC!RandomElement", "RandomElement({TRUE})"),
    ] {
        for claim in [
            format!("({{TRUE, 1}} = {{TRUE}}) \\/ {effect}"),
            format!("({{TRUE, 1}} # {{TRUE}}) => {effect}"),
        ] {
            let (verdict, report) = check(&claim);
            assert_eq!(verdict, "unsupported", "{claim}: {report}");
            assert!(report.contains(op), "{claim}: {report}");
        }
        // The body has the effect for one value and is open for the other. TLC
        // stops at the open one.
        let claim = format!("\\E y \\in {{1, 2}} : IF y = 1 THEN 1 = TRUE ELSE {effect}");
        for claim in [format!("~({claim})"), claim] {
            let (verdict, report) = check(&claim);
            assert!(
                ["unsupported", "evaluation-error"].contains(&verdict.as_str()),
                "{claim}: {report}"
            );
        }
    }
    // Reading a register changes nothing.
    let (verdict, report) = check("TLCSet(1, 7) /\\ (({TRUE, 1} = {TRUE}) \\/ TLCGet(1) = 7)");
    assert_eq!(verdict, "success", "{report}");
}

const REPLACED: &str = "CONSTANTS K <- Acts\nF <- ActsOn\nOwn <- Acts\nToString <- ActsOn";

/// Definitions with the body `body` that [`REPLACED`] gives to other names.
fn replacing(body: &str) -> String {
    format!(
        "CONSTANTS K, F(_)\nOwn == {{}}\nActs == {body}\nActsOn(v) == {body}\n\
         Through(v) == F(v)"
    )
}

/// The configuration gives a constant, an operator of the module or a standard
/// operator a definition with an effect. The module shows no effect where the
/// name is used; the check and the replay see it all the same.
#[test]
fn an_effect_behind_a_replaced_name_is_seen() {
    let (definitions, lines) = (replacing, REPLACED);

    // `K` takes its value at start-up, where the register is not set yet.
    let raised = definitions(&raising("{}")).replace("K, ", "");
    let without_k = lines.replace("K <- Acts\n", "");
    for name in ["F(x)", "Own", "ToString(x)", "Through(x)"] {
        for claim in [
            format!(r"{{TRUE, 1}} \in {name}"),
            format!(r"{{a, 1}} \notin {name}"),
        ] {
            let (verdict, report) = check_with(&raised, &without_k, &counted(&claim, 1));
            assert_eq!(verdict, "success", "{claim}: {report}");
            for wrong in [counted(&claim, 0), counted(&claim, 2)] {
                let (verdict, report) = check_with(&raised, &without_k, &wrong);
                assert_eq!(verdict, "unsupported", "{wrong}: {report}");
            }
        }
    }

    // An answer that needs the effect once: the replay confirms it.
    let printing = definitions("(IF PrintT(1) THEN {} ELSE {})");
    for name in ["K", "F(x)", "Own", "ToString(x)", "Through(x)"] {
        let claim = format!(r"x > 5 \/ {{TRUE, 1}} \in {name}");
        let (verdict, report) = check_with(&printing, lines, &claim);
        assert_eq!(verdict, "invariant-violation", "{claim}: {report}");
        let validation = replay(&printing, lines, &claim);
        assert_eq!(validation, Validation::Valid, "{claim}");
        let claim = format!("~({claim})");
        let (verdict, report) = check_with(&printing, lines, &claim);
        assert_eq!(verdict, "success", "{claim}: {report}");
        let validation = replay(&printing, lines, &claim);
        assert!(matches!(validation, Validation::Invalid(_)), "{claim}");
    }

    // Whether the effect happens at all is open: both refuse by name.
    for (op, effect) in [
        ("TLC!TLCSet", "TLCSet(1, 1)"),
        ("TLC!PrintT", "PrintT(1)"),
        ("TLC!RandomElement", "RandomElement({TRUE})"),
    ] {
        let acting = definitions(effect);
        for name in ["K", "F(x)", "Own", "ToString(x)", "Through(x)"] {
            for claim in [
                format!("x > 5 \\/ ({{TRUE, 1}} = {{TRUE}}) \\/ {name}"),
                format!("x > 5 \\/ (({{TRUE, 1}} # {{TRUE}}) => {name})"),
            ] {
                let (verdict, report) = check_with(&acting, lines, &claim);
                assert_eq!(verdict, "unsupported", "{op}, {claim}: {report}");
                assert!(report.contains(op), "{op}, {claim}: {report}");
                let validation = replay(&acting, lines, &claim);
                assert!(
                    matches!(&validation, Validation::Unsupported(why) if why.contains(op)),
                    "{op}, {claim}: {validation:?}"
                );
            }
        }
    }
}

/// Before an open equality the effect of such a name happens once, and the
/// other operand decides. After one, whether it happens is open.
#[test]
fn a_replaced_name_acts_once_before_an_open_equality() {
    let (definitions, lines) = (replacing, REPLACED);
    for effect in ["TLCSet(1, 1)", "PrintT(1)", "RandomElement({TRUE})"] {
        let acting = definitions(effect);
        for name in [effect, "K", "F(x)", "Own", "ToString(x)", "Through(x)"] {
            let claim = format!("x > 5 \\/ {name}");
            assert!(acts(&acting, lines, &claim), "{effect}, {claim}");
        }
        assert!(!acts(&acting, lines, "x < 5"), "{effect}");
        for name in [effect, "F(x)", "Own", "ToString(x)", "Through(x)"] {
            for claim in [
                format!("({name} /\\ {{TRUE, 1}} = {{TRUE}}) \\/ x < 5"),
                format!("({name} => {{TRUE, 1}} # {{TRUE}}) \\/ x < 5"),
            ] {
                let (verdict, report) = check_with(&acting, lines, &claim);
                let validation = replay(&acting, lines, &claim);
                // The search takes no draw in an invariant.
                let answer = if effect.starts_with("Random") {
                    "unsupported"
                } else {
                    "success"
                };
                assert_eq!(verdict, answer, "{effect}, {claim}: {report}");
                assert!(
                    matches!(validation, Validation::Invalid(_)),
                    "{effect}, {claim}: {validation:?}"
                );
            }
            for claim in [
                format!("({{TRUE, 1}} = {{TRUE}} /\\ {name}) \\/ x < 5"),
                format!("({{TRUE, 1}} = {{TRUE}} => {name}) \\/ x < 5"),
            ] {
                let (verdict, report) = check_with(&acting, lines, &claim);
                assert_eq!(verdict, "unsupported", "{effect}, {claim}: {report}");
                let validation = replay(&acting, lines, &claim);
                assert!(
                    matches!(validation, Validation::Unsupported(_)),
                    "{effect}, {claim}: {validation:?}"
                );
            }
        }
    }
    // `K` takes its value at start-up, where the register is not set yet.
    let raised = definitions("TLCSet(1, TLCGet(1) + 1)").replace("K, ", "");
    let without_k = lines.replace("K <- Acts\n", "");
    for name in ["F(x)", "Own", "ToString(x)", "Through(x)"] {
        let claim = format!("({name} /\\ {{TRUE, 1}} = {{TRUE}}) \\/ TRUE");
        let (verdict, report) = check_with(&raised, &without_k, &counted(&claim, 1));
        assert_eq!(verdict, "success", "{claim}: {report}");
        for wrong in [counted(&claim, 0), counted(&claim, 2)] {
            let (verdict, report) = check_with(&raised, &without_k, &wrong);
            assert_eq!(verdict, "unsupported", "{wrong}: {report}");
        }
    }
}
