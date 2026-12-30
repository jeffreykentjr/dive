//! D-016: a model value that a `SYMMETRY` permutes is found wherever an
//! expression can hold it. Each case names `p2` in one place of one kind of
//! expression. Its twin holds the whole set `P` there and depends on nothing.
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test fixtures are fixed"
)]

use std::collections::BTreeSet;
use std::sync::Arc;

use dive_ir::Expr;
use dive_model::symmetry::{Limits, Mode};
use dive_model::{BindOptions, bind};

/// The name of every kind of expression. It names each one, so that a new
/// kind does not compile until [`KINDS`] and the cases know it.
fn kind(e: &Expr) -> &'static str {
    match e {
        Expr::Bool(_) => "Bool",
        Expr::Num(_) => "Num",
        Expr::Decimal { .. } => "Decimal",
        Expr::Str(_) => "Str",
        Expr::Var { .. } => "Var",
        Expr::Const(_) => "Const",
        Expr::Local(_) => "Local",
        Expr::SubstRef { .. } => "SubstRef",
        Expr::Def(_) => "Def",
        Expr::Apply { .. } => "Apply",
        Expr::Builtin { .. } => "Builtin",
        Expr::Junction { .. } => "Junction",
        Expr::Not(_) => "Not",
        Expr::Implies(..) => "Implies",
        Expr::Equiv(..) => "Equiv",
        Expr::If { .. } => "If",
        Expr::Case { .. } => "Case",
        Expr::Quant { .. } => "Quant",
        Expr::SetFilter { .. } => "SetFilter",
        Expr::SetMap { .. } => "SetMap",
        Expr::FcnCons { .. } => "FcnCons",
        Expr::RecFcn { .. } => "RecFcn",
        Expr::SetEnum(_) => "SetEnum",
        Expr::Tuple(_) => "Tuple",
        Expr::Record(_) => "Record",
        Expr::RecordSet(_) => "RecordSet",
        Expr::FcnSet { .. } => "FcnSet",
        Expr::Cartesian(_) => "Cartesian",
        Expr::FcnApply { .. } => "FcnApply",
        Expr::RecordSelect { .. } => "RecordSelect",
        Expr::Except { .. } => "Except",
        Expr::ExceptAt => "ExceptAt",
        Expr::Let { .. } => "Let",
        Expr::Subst { .. } => "Subst",
        Expr::Selected(_) => "Selected",
        Expr::Label { .. } => "Label",
        Expr::Prime(_) => "Prime",
        Expr::Unchanged(_) => "Unchanged",
        Expr::StepBox { .. } => "StepBox",
        Expr::StepAngle { .. } => "StepAngle",
        Expr::Enabled(_) => "Enabled",
        Expr::Cdot(..) => "Cdot",
        Expr::Always(_) => "Always",
        Expr::Eventually(_) => "Eventually",
        Expr::LeadsTo(..) => "LeadsTo",
        Expr::WhilePlus(..) => "WhilePlus",
        Expr::Wf { .. } => "Wf",
        Expr::Sf { .. } => "Sf",
        Expr::TemporalQuant { .. } => "TemporalQuant",
        Expr::Unbound(_) => "Unbound",
        Expr::Unevaluable(_) => "Unevaluable",
    }
}

/// The kinds that hold an expression, a definition or a constant, and so may
/// hold a named value.
const KINDS: &[&str] = &[
    "Const",
    "Local",
    "SubstRef",
    "Def",
    "Apply",
    "Builtin",
    "Junction",
    "Not",
    "Implies",
    "Equiv",
    "If",
    "Case",
    "Quant",
    "SetFilter",
    "SetMap",
    "FcnCons",
    "RecFcn",
    "SetEnum",
    "Tuple",
    "Record",
    "RecordSet",
    "FcnSet",
    "Cartesian",
    "FcnApply",
    "RecordSelect",
    "Except",
    "Let",
    "Subst",
    "Selected",
    "Label",
    "Prime",
    "Unchanged",
    "StepBox",
    "StepAngle",
    "Enabled",
    "Cdot",
    "Always",
    "Eventually",
    "LeadsTo",
    "WhilePlus",
    "Wf",
    "Sf",
    "TemporalQuant",
];

const HEAD: &str = "EXTENDS Naturals, FiniteSets, Sequences, TLC\n\
     CONSTANTS P, p1, p2, C, F(_)\nVARIABLE s\n\
     Sym == Permutations(P)\nInit == s = {}\nNext == s' = s\n\
     With(G(_), x) == G(x)\nTwo(x, y) == x = y\nFlag(x) == TRUE\n\
     Replaced(x) == x = {}\n";

/// `(kind, definitions, formula)`; `@@` stands for the named value.
const CASES: &[(&str, &str, &str)] = &[
    ("Const", "", "s # @@"),
    ("Local", "", "\\E x \\in {@@} : x = s"),
    ("Local", "", "LET t == @@ IN s = t"),
    ("Def", "D == @@", "s # D"),
    ("Def", "D == @@\nE == D", "s # E"),
    ("Def", "D == {s, @@}", "D = {}"),
    ("Apply", "D(x) == x = @@", "D(s)"),
    ("Apply", "", "Two(@@, s)"),
    ("Apply", "", "Two(s, @@)"),
    ("Apply", "D(x) == x = @@", "With(D, s)"),
    ("Apply", "", "With(LAMBDA x : x = @@, s)"),
    ("Apply", "", "With(LAMBDA x : LET t == @@ IN x = t, s)"),
    (
        "Apply",
        "RECURSIVE D(_)\nD(n) == IF n = 0 THEN s = @@ ELSE D(n - 1)",
        "D(2)",
    ),
    ("Apply", "", "Cardinality({s, @@}) = 1"),
    ("Apply", "", "Len(<<s, @@>>) = 1"),
    ("Apply", "", "(@@ :> 1) = s"),
    ("Builtin", "", "s \\in @@"),
    ("Builtin", "", "@@ \\subseteq s"),
    ("Builtin", "", "s \\cup @@ = s"),
    ("Builtin", "", "s = DOMAIN @@"),
    ("Builtin", "", "s \\in SUBSET @@"),
    ("Builtin", "", "s = UNION @@"),
    ("Junction", "", "s = {} /\\ (s = @@)"),
    ("Junction", "", "(s = @@) \\/ s = {}"),
    ("Junction", "", "/\\ s = {}\n       /\\ (s = @@)"),
    ("Not", "", "~ (s = @@)"),
    ("Implies", "", "(s = @@) => s = {}"),
    ("Implies", "", "s = {} => (s = @@)"),
    ("Equiv", "", "(s = @@) <=> s = {}"),
    ("Equiv", "", "s = {} <=> (s = @@)"),
    ("If", "", "IF (s = @@) THEN TRUE ELSE FALSE"),
    ("If", "", "s = IF s = {} THEN @@ ELSE s"),
    ("If", "", "s = IF s = {} THEN s ELSE @@"),
    ("Case", "", "CASE (s = @@) -> TRUE [] OTHER -> FALSE"),
    ("Case", "", "s = CASE s = {} -> @@ [] OTHER -> s"),
    ("Case", "", "s = CASE s = {} -> s [] s # {} -> @@"),
    ("Case", "", "s = CASE s = {} -> s [] OTHER -> @@"),
    ("Quant", "", "\\E x \\in @@ : x \\in s"),
    ("Quant", "", "\\A x \\in s : x # @@"),
    ("Quant", "", "\\A x \\in s, y \\in @@ : x # y"),
    ("Quant", "", "\\E <<x, y>> \\in @@ : x = y"),
    ("Quant", "", "s = CHOOSE x \\in @@ : x = s"),
    ("Quant", "", "s = CHOOSE x \\in s : x = @@"),
    ("SetFilter", "", "s = {x \\in @@ : x \\in s}"),
    ("SetFilter", "", "s = {x \\in s : x # @@}"),
    ("SetMap", "", "s = {<<x, @@>> : x \\in s}"),
    ("SetMap", "", "s = {x : x \\in @@}"),
    ("SetMap", "", "s = {<<x, y>> : x \\in s, y \\in @@}"),
    ("FcnCons", "", "s = [x \\in @@ |-> x]"),
    ("FcnCons", "", "s = [x \\in s |-> @@]"),
    (
        "RecFcn",
        "f[x \\in {1, 2}] == IF x = 1 THEN @@ ELSE f[1]",
        "s = f[2]",
    ),
    (
        "RecFcn",
        "f[x \\in {@@}] == IF x = 1 THEN x ELSE f[x]",
        "s = f[2]",
    ),
    ("SetEnum", "", "s = {@@}"),
    ("SetEnum", "", "s = {1, s, @@}"),
    ("Tuple", "", "s = <<s, @@>>"),
    ("Record", "", "s = [a |-> 1, b |-> @@]"),
    ("RecordSet", "", "s \\in [a : s, b : @@]"),
    ("FcnSet", "", "s \\in [@@ -> s]"),
    ("FcnSet", "", "s \\in [s -> @@]"),
    ("Cartesian", "", "s \\in s \\X @@"),
    ("FcnApply", "", "s[@@] = 1"),
    ("FcnApply", "", "@@[s] = 1"),
    ("FcnApply", "", "s[1, @@] = 1"),
    ("RecordSelect", "", "@@.a = s"),
    ("Except", "", "s = [@@ EXCEPT ![1] = 2]"),
    ("Except", "", "s = [s EXCEPT ![@@] = 2]"),
    ("Except", "", "s = [s EXCEPT ![1][@@] = 2]"),
    ("Except", "", "s = [s EXCEPT ![1] = @@]"),
    ("Except", "", "s = [s EXCEPT ![1] = 2, !.a = {@, @@}]"),
    ("Let", "", "LET t == 1 IN s = @@"),
    ("Let", "", "LET t == @@ IN s = t"),
    ("Let", "", "LET t == {@@} IN s \\in t"),
    ("Let", "", "LET t == @@ u == {t} IN s \\in u"),
    ("Let", "", "LET t == @@ IN LET u == {t} IN s \\in u"),
    ("Let", "", "LET t(x) == x = @@ IN t(s)"),
    ("Let", "", "LET t == @@ u(x) == x = t IN u(s)"),
    ("Let", "", "LET t == @@ IN With(LAMBDA x : x = t, s)"),
    ("Let", "", "LET t == @@ IN Two(t, s)"),
    ("Let", "", "\\A x \\in s : LET t == @@ IN x # t"),
    (
        "Let",
        "",
        "CASE s = {} -> TRUE [] OTHER -> LET t == @@ IN s = t",
    ),
    (
        "Let",
        "",
        "LET RECURSIVE t(_) t(n) == IF n = 0 THEN s = @@ ELSE t(n - 1) IN t(1)",
    ),
    (
        "Let",
        "",
        "LET t[x \\in {1, 2}] == IF x = 1 THEN @@ ELSE t[1] IN s = t[2]",
    ),
    ("Let", "D == LET t == @@ IN t", "s # D"),
    ("Let", "D == @@", "LET t == D IN s # t"),
    ("Let", "", "LET I == INSTANCE Inner WITH c <- @@ IN I!Is(s)"),
    ("Let", "", "LET I == INSTANCE Inner WITH c <- @@ IN I!Same"),
    ("SubstRef", "I == INSTANCE Inner WITH c <- @@", "I!Is(s)"),
    ("Subst", "I == INSTANCE Inner WITH c <- @@", "I!Same"),
    ("Subst", "I(x) == INSTANCE Inner WITH c <- x", "I(@@)!Same"),
    (
        "Subst",
        "D(x) == x = @@\nI == INSTANCE Inner WITH c <- 1, O <- D",
        "I!Uses",
    ),
    ("Selected", "D == s = {} /\\ s # @@", "D!2"),
    ("Label", "", "lab :: s = @@"),
    ("Prime", "", "[][s = @@']_s"),
    ("Unchanged", "", "[][UNCHANGED <<s, @@>>]_s"),
    ("StepBox", "", "[][s' = @@]_s"),
    ("StepBox", "", "[][s' = s]_<<s, @@>>"),
    ("StepAngle", "", "<><<s' = @@>>_s"),
    ("StepAngle", "", "<><<s' = s>>_<<s, @@>>"),
    ("Enabled", "", "ENABLED (s' = @@)"),
    ("Cdot", "", "[][(s' = @@) \\cdot (s' = s)]_s"),
    ("Cdot", "", "[][(s' = s) \\cdot (s' = @@)]_s"),
    ("Always", "", "[](s = @@)"),
    ("Eventually", "", "<>(s = @@)"),
    ("LeadsTo", "", "(s = @@) ~> (s = {})"),
    ("LeadsTo", "", "(s = {}) ~> (s = @@)"),
    ("WhilePlus", "", "(s = @@) -+-> (s = {})"),
    ("WhilePlus", "", "(s = {}) -+-> (s = @@)"),
    ("Wf", "", "WF_s(s' = @@)"),
    ("Wf", "", "WF_<<s, @@>>(s' = s)"),
    ("Sf", "", "SF_s(s' = @@)"),
    ("Sf", "", "SF_<<s, @@>>(s' = s)"),
];

/// Cases whose twin counts as a dependence as well: the walk does not judge
/// them at all.
const UNKNOWN: &[(&str, &str, &str)] = &[
    ("Quant", "", "\\E x : x = s"),
    ("Quant", "", "s = CHOOSE x : x \\notin s"),
    ("Subst", "I == INSTANCE Inner WITH c <- P", "I!Unused = s"),
    ("TemporalQuant", "", "\\EE x : [](x = s)"),
    ("Apply", "", "RandomElement(P) = s"),
    ("Apply", "", "TLCGet(1) = s"),
];

const INNER: &str = "---- MODULE Inner ----\nCONSTANTS c, O(_)\nVARIABLE s\n\
     Is(x) == x = c\nSame == s = c\nUses == O(s)\nUnused == CHOOSE n : n \\notin c\n====\n";

struct Checked {
    reason: Option<String>,
    kinds: BTreeSet<&'static str>,
}

fn check(defs: &str, formula: &str, constants: &str) -> Checked {
    // An instance without a value for `O` takes the module's own.
    let source =
        format!("---- MODULE M ----\n{HEAD}O(x) == TRUE\n{defs}\nProp == {formula}\n====\n");
    let dir = std::env::temp_dir().join(format!(
        "dive-symmetry-kinds-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("M.tla"), &source).unwrap();
    std::fs::write(dir.join("Inner.tla"), INNER).unwrap();
    let options = dive_sema::Options {
        search: dive_sema::SearchPath {
            library_paths: vec![dir.clone()],
            ..dive_sema::SearchPath::default()
        },
        ..dive_sema::Options::default()
    };
    let analysis = dive_sema::analyze_source("M.tla", &source, &options);
    std::fs::remove_dir_all(&dir).unwrap();
    let ir = Arc::new(dive_ir::lower(&analysis).unwrap_or_else(|e| panic!("{source}\n{e:?}")));
    let kinds = ir.nodes().iter().map(|n| kind(&n.expr)).collect();
    let cfg = dive_config::parse(&format!(
        "CONSTANTS P = {{p1, p2}} p1 = p1 p2 = p2 {constants}\n\
         INIT Init\nNEXT Next\nSYMMETRY Sym\nPROPERTY Prop\n"
    ))
    .into_config()
    .unwrap();
    let model = bind(ir, &cfg, &BindOptions::dive()).unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    let prepared = model
        .prepare_symmetry(&cfg, Mode::Checked, Limits::default())
        .unwrap()
        .unwrap();
    Checked {
        reason: model.symmetry_dependence(&prepared.reduction.unwrap()),
        kinds,
    }
}

const PLAIN: &str = "C = 1 F <- Flag";

#[test]
fn a_named_value_is_found_in_every_kind_of_expression() {
    let mut wrong = Vec::new();
    let mut left: BTreeSet<&str> = KINDS.iter().copied().collect();
    for (name, defs, formula) in CASES {
        let put = |value: &str| {
            check(
                &defs.replace("@@", value),
                &formula.replace("@@", value),
                PLAIN,
            )
        };
        let named = put("p2");
        if !named.kinds.contains(name) {
            wrong.push(format!(
                "{name}: `{defs}` `{formula}` has no such expression"
            ));
        }
        left.remove(name);
        if !named.reason.as_deref().is_some_and(|r| r.contains("p2")) {
            wrong.push(format!("{name}: `{defs}` `{formula}`: {:?}", named.reason));
        }
        // The twin shows that the named value is what was found.
        let twin = put("P");
        if twin.reason.is_some() {
            wrong.push(format!(
                "{name}: twin of `{defs}` `{formula}`: {:?}",
                twin.reason
            ));
        }
    }
    for (name, defs, formula) in UNKNOWN {
        let checked = check(defs, formula, PLAIN);
        left.remove(name);
        if checked.reason.is_none() {
            wrong.push(format!("{name}: `{formula}` counts as symmetric"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(left.is_empty(), "no case for {left:?}");
}

#[test]
fn a_named_value_is_found_in_what_the_configuration_gives() {
    let named = "Named(x) == x = p2\nHeld == p2\nWhole(x) == x = P";
    for (formula, constants, found) in [
        ("s # C", "C = p2 F <- Flag", true),
        ("s # C", "C = {1, p2} F <- Flag", true),
        ("s # C", "C = {p1, p2} F <- Flag", false),
        ("s # C", "C <- Held F <- Flag", true),
        ("F(s)", "C = 1 F <- Named", true),
        ("F(s)", "C = 1 F <- Whole", false),
        ("With(F, s)", "C = 1 F <- Named", true),
        ("Replaced(s)", "C = 1 F <- Flag Replaced <- Named", true),
        ("Replaced(s)", "C = 1 F <- Flag Replaced <- Whole", false),
        ("LET t == C IN s # t", "C = p2 F <- Flag", true),
    ] {
        let reason = check(named, formula, constants).reason;
        assert_eq!(
            reason.is_some(),
            found,
            "{formula} with {constants}: {reason:?}"
        );
    }
}

#[test]
fn a_choice_kept_in_a_constant_definition_is_judged_by_its_value() {
    for (defs, found) in [
        ("D == CHOOSE x \\in P : TRUE", true),
        ("D == LET t == CHOOSE x \\in P : TRUE IN t", true),
        ("D == LET t(S) == CHOOSE x \\in S : TRUE IN {t(P)}", true),
        ("D == LET t == [x \\in P |-> ToString(x)] IN t", true),
        ("D == LET t == CHOOSE x \\in {P} : TRUE IN t", false),
        ("D == LET t == CHOOSE x \\in 1..3 : x > 1 IN t", false),
    ] {
        let reason = check(defs, "s # D", PLAIN).reason;
        assert_eq!(reason.is_some(), found, "{defs}: {reason:?}");
    }
}
