//! Core and the evaluator that validates its counterexamples agree on which
//! expressions have a value under every reading ([`dive_ir::certain`]).

use std::collections::BTreeSet;

use dive_eval::St;
use dive_ir::certain::{Constant, Form, Kind, Names, form};
use dive_ir::{BuiltinOp, DefId, Expr, ExprId, Ir, OpRef, StdOp};

use crate::core_modes::Native;
use crate::trace::{SpecModel, TraceOptions};

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

/// `t = TRUE`, `n = 1`, `s = {1, 2}` and `r = <<1, "a">>`.
const VALUES: [(&str, &str); 4] = [
    ("t", "TRUE"),
    ("n", "1"),
    ("s", "{1, 2}"),
    ("r", r#"<<1, "a">>"#),
];

struct Question {
    model: SpecModel,
    state: Vec<dive_value::Value>,
}

#[derive(Clone, Copy, PartialEq)]
enum First {
    Core,
    Evaluator,
}

impl Question {
    /// Asks about the definition `E`, declared in `declared`.
    fn new(declared: &str, config: &str) -> Result<Self> {
        let values = VALUES
            .map(|(name, value)| format!("Value_{name} == {value}"))
            .join("\n");
        let source = format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets, TLC, Bags\nVARIABLES t, n, s, r\n{values}\n{declared}\nInit == t = TRUE /\\ n = 1 /\\ s = {{1, 2}} /\\ r = <<1, \"a\">>\nNext == UNCHANGED <<t, n, s, r>>\nInv == {{E}} = {{n}}\n====\n"
        );
        let config = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{config}\n");
        let model = SpecModel::from_source("M.tla", &source, &config, &TraceOptions::default())
            .map_err(|error| format!("{declared}: {error:?}"))?;
        let state = VALUES
            .iter()
            .map(|(name, _)| {
                let def = lookup(&model, &format!("Value_{name}"))?;
                Ok(model.model().evaluator.eval_def(def, &St::constant())?)
            })
            .collect::<Result<_>>()?;
        Ok(Self { model, state })
    }

    fn ir(&self) -> &Ir {
        &self.model.model().ir
    }

    fn body(&self) -> Result<ExprId> {
        Ok(self.ir().def(lookup(&self.model, "E")?).body)
    }

    fn evaluator(&self) -> Result<Option<Kind>> {
        let state = St::state(self.state.iter().cloned().map(Some).collect());
        let def = lookup(&self.model, "E")?;
        Ok(self.model.model().evaluator.certain_kind(def, &state)?)
    }

    fn core(&self) -> Result<Option<Kind>> {
        let budget = dive_runtime::budget::Budget::unlimited();
        let mut native = Native::prepare(self.model.model(), &budget)
            .map_err(|_| "Core did not prepare the model")?;
        // `{E}` in the invariant `{E} = {n}`.
        let inv = self.ir().def(lookup(&self.model, "Inv")?).body;
        let Expr::Builtin { args, .. } = self.ir().expr(inv) else {
            return Err("the invariant is no equality".into());
        };
        native.kept_kind(args[0], &self.state, self.model.model())
    }

    /// The answers of Core and of the evaluator.
    fn answers(&self, first: First) -> Result<(Option<Kind>, Option<Kind>)> {
        if first == First::Core {
            let core = self.core()?;
            Ok((core, self.evaluator()?))
        } else {
            let evaluator = self.evaluator()?;
            Ok((self.core()?, evaluator))
        }
    }
}

fn lookup(model: &SpecModel, name: &str) -> Result<DefId> {
    let ir = &model.model().ir;
    match ir.lookup(ir.root(), name) {
        Some(dive_ir::Symbol::Def(def)) => Ok(def),
        _ => Err(format!("no definition {name}").into()),
    }
}

/// Asks in both orders, each time of a new model.
fn ask(declared: &str, config: &str) -> Result<(Option<Kind>, Option<Kind>)> {
    let mut answers = Vec::new();
    for first in [First::Core, First::Evaluator] {
        let question = Question::new(declared, config)?;
        let answer = question
            .answers(first)
            .map_err(|error| format!("{declared}: {error}"))?;
        // A second question gets the answer of the first.
        assert_eq!(question.answers(first)?, answer, "{declared}");
        answers.push(answer);
    }
    assert_eq!(answers[0], answers[1], "{declared}: the order matters");
    Ok(answers[0])
}

/// The name of an expression's form. A new form of a state expression is
/// listed in [`FORMS`] and gets a row in [`ROWS`].
fn name(expr: &Expr) -> &'static str {
    match expr {
        Expr::Bool(_) => "Bool",
        Expr::Num(_) => "Num",
        Expr::Decimal { .. } => "Decimal",
        Expr::Str(_) => "Str",
        Expr::Var { .. } => "Var",
        Expr::Const(_) => "Const",
        Expr::Local(_) => "Local",
        Expr::SubstRef { .. } => "SubstRef",
        Expr::Def(_) => "Def",
        Expr::Apply { callee, .. } => match callee {
            OpRef::Def(_) => "Apply Def",
            OpRef::Std(_) => "Apply Std",
            OpRef::Param(_) => "Apply Param",
            OpRef::Builtin(_) => "Apply Builtin",
            OpRef::Const(_) => "Apply Const",
            OpRef::Subst(_) => "Apply Subst",
            OpRef::Unbound(_) => "Apply Unbound",
        },
        Expr::Builtin { op, .. } => match op {
            BuiltinOp::Eq => "Eq",
            BuiltinOp::Neq => "Neq",
            BuiltinOp::In => "In",
            BuiltinOp::NotIn => "NotIn",
            BuiltinOp::Subseteq => "Subseteq",
            BuiltinOp::Cup => "Cup",
            BuiltinOp::Cap => "Cap",
            BuiltinOp::SetMinus => "SetMinus",
            BuiltinOp::PowerSet => "PowerSet",
            BuiltinOp::BigUnion => "BigUnion",
            BuiltinOp::Domain => "Domain",
            BuiltinOp::Boolean => "Boolean",
            BuiltinOp::String => "String",
            // Operators that lowering gives a form of their own.
            BuiltinOp::Times
            | BuiltinOp::Not
            | BuiltinOp::And
            | BuiltinOp::Or
            | BuiltinOp::Implies
            | BuiltinOp::Equiv
            | BuiltinOp::Prime
            | BuiltinOp::Enabled
            | BuiltinOp::Unchanged
            | BuiltinOp::Cdot
            | BuiltinOp::Always
            | BuiltinOp::Eventually
            | BuiltinOp::LeadsTo
            | BuiltinOp::WhilePlus => "operator as a value",
        },
        Expr::Junction { .. } => "Junction",
        Expr::Not(_) => "Not",
        Expr::Implies(..) => "Implies",
        Expr::Equiv(..) => "Equiv",
        Expr::If { .. } => "If",
        Expr::Case { other: None, .. } => "Case without OTHER",
        Expr::Case { .. } => "Case",
        Expr::Quant { kind, .. } => match kind {
            dive_ir::QuantKind::Exists => "Exists",
            dive_ir::QuantKind::Forall => "Forall",
            dive_ir::QuantKind::Choose => "Choose",
        },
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

/// The forms a state expression can have.
const FORMS: &[&str] = &[
    "Bool",
    "Num",
    "Str",
    "Var",
    "Const",
    "Local",
    "SubstRef",
    "Def",
    "Apply Def",
    "Apply Std",
    "Apply Param",
    "Eq",
    "Neq",
    "In",
    "NotIn",
    "Subseteq",
    "Cup",
    "Cap",
    "SetMinus",
    "PowerSet",
    "BigUnion",
    "Domain",
    "Boolean",
    "Junction",
    "Not",
    "Implies",
    "Equiv",
    "If",
    "Case without OTHER",
    "Case",
    "Exists",
    "Forall",
    "Choose",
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
    "ExceptAt",
    "Let",
    "Subst",
    "Selected",
    "Label",
    "Enabled",
];

const BOOL: Option<Kind> = Some(Kind::Bool);
const INT: Option<Kind> = Some(Kind::Int);
const INTS: Option<Kind> = Some(Kind::Ints);
const LIST: Option<Kind> = Some(Kind::List);
const SET: Option<Kind> = Some(Kind::Set);
const COMPOSED: Option<Kind> = Some(Kind::Composed);
const ATOM: Option<Kind> = Some(Kind::Atom);
const OTHER: Option<Kind> = Some(Kind::Other);

/// What `E` may use.
const DECLARED: &str = "CONSTANTS C, G\nD == n + 1\nOp(a) == a > 1\nTwice(H(_), a) == H(H(a))\nInc(a) == a + n\nRECURSIVE Down(_)\nDown(a) == IF a = 0 THEN n ELSE Down(a - 1)\nParts == n = 1 /\\ t\nGD == {1, 2}\n---- MODULE Inner ----\nCONSTANT K\nHolds == K = 1\n====\nI == INSTANCE Inner WITH K <- n";
const CONFIG: &str = "CONSTANT C = 2\nCONSTANT G <- GD";

/// Expressions with their answer.
const ROWS: &[(&str, Option<Kind>)] = &[
    ("TRUE", BOOL),
    ("3", INT),
    (r#""a""#, ATOM),
    ("t", BOOL),
    ("n", INT),
    ("s", INTS),
    ("r", ATOM),
    ("C", INT),
    ("G", INTS),
    ("D", INT),
    ("Op(n)", BOOL),
    ("Op(t)", None),
    ("Twice(Inc, n)", INT),
    ("Down(n)", None),
    ("I!Holds", None),
    (r#"n = "a""#, BOOL),
    (r#"n # "a""#, BOOL),
    (r"n \in s", BOOL),
    (r"n \in n", None),
    (r"n \in Nat", BOOL),
    (r"r \in Seq(s)", BOOL),
    (r"n \notin s", BOOL),
    (r"s \subseteq Nat", BOOL),
    (r"Nat \subseteq s", None),
    (r"s \cup {n}", INTS),
    (r#"s \cup {n, "a"}"#, LIST),
    (r"s \cup n", None),
    (r"s \cap Nat", INTS),
    (r"Nat \ s", SET),
    (r"s \ Nat", INTS),
    (r"(SUBSET Nat) \cup s", COMPOSED),
    ("SUBSET s", LIST),
    ("UNION {s}", None),
    ("DOMAIN r", None),
    ("BOOLEAN", LIST),
    (r"n = 1 /\ t", BOOL),
    (r"n = 1 \/ t", BOOL),
    (r"n = 1 \/ n", None),
    ("~t", BOOL),
    ("~n", None),
    ("t => n = 1", BOOL),
    ("t <=> n = 1", BOOL),
    ("IF t THEN n ELSE 2", INT),
    ("IF n THEN n ELSE 2", None),
    ("IF t THEN n ELSE r", None),
    ("CASE t -> n", None),
    ("CASE t -> n [] OTHER -> 2", INT),
    ("CASE n -> n [] OTHER -> 2", None),
    (r"\E k \in s : k > n", BOOL),
    (r"\A k \in s : \A j \in {k} : j > n", BOOL),
    (r"\A k \in s, j \in {n} : j > k", BOOL),
    (r"\A k \in {n, t} : k > n", None),
    (r"\A <<k, j>> \in s \X s : j > k", None),
    (r"CHOOSE k \in s : k > n", None),
    (r"{k \in s : k > n}", INTS),
    (r"{k \in Nat : k > n}", None),
    (r"{k \in s : k}", None),
    (r"{k + n : k \in s}", INTS),
    (r"{<<k, n>> : k \in s}", LIST),
    (r"[k \in s |-> k]", None),
    (r"LET f[k \in s] == k IN f[n]", None),
    (r#"{n, "a"}"#, LIST),
    ("{n, 3}", INTS),
    ("<<n, t>>", ATOM),
    ("<<n, Nat>>", OTHER),
    ("[a |-> n]", ATOM),
    ("[a : s]", LIST),
    ("[a : s, b : Nat]", COMPOSED),
    ("[s -> s]", LIST),
    ("[s -> Nat]", COMPOSED),
    (r"s \X s", LIST),
    ("r[n]", None),
    ("[a |-> n, b |-> t].b", BOOL),
    ("[a |-> n, b |-> r[1]].a", None),
    ("[r EXCEPT ![1] = n]", None),
    ("[r EXCEPT ![1] = @]", None),
    ("LET z == n IN z + 1", INT),
    (r"LET z == n > 0 q == z IN q /\ z", BOOL),
    ("LET z(a) == a > n IN z(n)", BOOL),
    ("Parts!1", BOOL),
    ("lab :: n = 1", BOOL),
    ("ENABLED (n' = n)", None),
    ("n + 1", INT),
    ("n - 1", INT),
    ("n * 2", INT),
    ("-n", INT),
    ("n < 2", BOOL),
    ("n <= 2", BOOL),
    ("n > 2", BOOL),
    ("n >= 2", BOOL),
    ("n > t", None),
    ("n..2", INTS),
    (r"-1 \in {k \in ((SUBSET (1..5)) \cap {9}) : k # {}}", BOOL),
    ("Seq(s)", COMPOSED),
    ("Seq({Seq(s)})", COMPOSED),
    ("Cardinality(s)", INT),
    ("Cardinality(Nat)", None),
    ("ToString(n)", OTHER),
    (r"n \div 2", None),
    (r"n % 2", None),
    ("Len(r)", None),
    ("Head(r)", None),
    (r"TLCGet(1) = n", None),
];

/// Expressions that read no variable. Where the form proves nothing, their
/// value decides.
const CONSTANT_ROWS: &[(&str, Option<Kind>)] = &[
    ("9 \\div 4", INT),
    ("2^3 = 8", BOOL),
    ("9 \\div 0", None),
    ("C \\div 2", INT),
    ("Head(<<C>>)", INT),
    ("Head(<<>>)", None),
    (r"UNION {G}", INTS),
    (r"CHOOSE k \in G : k > 1", INT),
    (r"CHOOSE k \in G : k > 2", None),
    (r"[k \in G |-> k][2]", INT),
    (r"[k \in G |-> k][3]", None),
    ("CASE C = 2 -> 1", INT),
    ("CASE C = 3 -> 1", None),
    (r"Len(<<C, C>>)", INT),
    ("Print(1, 2)", None),
    ("TLCGet(1)", None),
    ("RandomElement({1})", None),
    // More work than a constant part may take.
    (r"Cardinality({k \in 1..100000 : k > 1})", INT),
    (r"UNION {{k \in 1..100000 : k \div 2 > 1}}", None),
];

#[test]
fn both_engines_know_the_same_forms() -> Result {
    let mut seen = BTreeSet::new();
    let mut wrong = Vec::new();
    for &(text, expected) in ROWS.iter().chain(CONSTANT_ROWS) {
        let declared = format!("{DECLARED}\nE == {text}");
        let (core, evaluator) = match ask(&declared, CONFIG) {
            Ok(answers) => answers,
            Err(error) => {
                wrong.push(format!("{text}: {error}"));
                continue;
            }
        };
        if (core, evaluator) != (expected, expected) {
            wrong.push(format!(
                "{text}: Core {core:?}, evaluator {evaluator:?}, expected {expected:?}"
            ));
        }
        let question = Question::new(&declared, CONFIG)?;
        let ir = question.ir();
        for node in ir.nodes() {
            seen.insert(name(&node.expr));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let missing: Vec<_> = FORMS.iter().filter(|form| !seen.contains(*form)).collect();
    assert!(missing.is_empty(), "no row has the form {missing:?}");
    Ok(())
}

/// Nothing is replaced by the configuration.
struct Plain;

impl Names for Plain {
    fn redirect(&self, def: DefId) -> DefId {
        def
    }

    fn is_value(&self, _: DefId) -> bool {
        false
    }

    fn replaces(&self, _: StdOp) -> bool {
        false
    }

    fn exact(&self) -> bool {
        true
    }
}

/// A form that no state expression of Core can have proves nothing.
#[test]
fn an_action_or_temporal_formula_proves_nothing() -> Result {
    let source = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 1\nNext == n' = n\nA == [Next]_n\nB == <<Next>>_n\nC == UNCHANGED n\nD == Next \\cdot Next\nF == []Init\nG == <>Init\nH == Init ~> Init\nJ == F -+-> G\nK == WF_n(Next)\nL == SF_n(Next)\nM1 == (n + 1)'\nT == STRING\n====\n";
    let model = SpecModel::from_source(
        "M.tla",
        source,
        "INIT Init\nNEXT Next\n",
        &TraceOptions::default(),
    )?;
    for def in ["A", "B", "C", "D", "F", "G", "H", "J", "K", "L", "M1", "T"] {
        let ir = &model.model().ir;
        let body = ir.def(lookup(&model, def)?).body;
        assert!(!FORMS.contains(&name(ir.expr(body))), "{def}");
        assert_eq!(form(ir, &Plain, body), Form::MayFail, "{def}");
    }
    Ok(())
}

/// One expression with two meanings: the constant of an instance.
#[test]
fn a_part_of_an_instance_has_the_meaning_of_its_instance() -> Result {
    let declared = |e: &str| {
        format!(
            "---- MODULE Inner ----\nEXTENDS Integers\nCONSTANT K\nPart == 7 \\div K\nFixed == 7 \\div 2\n====\nOne == INSTANCE Inner WITH K <- 1\nNone == INSTANCE Inner WITH K <- 0\nE == {e}"
        )
    };
    for e in [
        "<<One!Part, None!Part>>",
        "<<None!Part, One!Part>>",
        "None!Part",
        "One!Part",
    ] {
        assert_eq!(ask(&declared(e), "")?, (None, None), "{e}");
    }
    Ok(())
}

/// One expression with two meanings: what the configuration gives a name.
#[test]
fn a_part_has_the_meaning_the_configuration_gives_its_names() -> Result {
    let declared = "CONSTANT K\nN == 0\nZero == 0\nTwo == 2\nReads == n\nMore == N + 1\nBy == 7 \\div K\nByN == 7 \\div N\n";
    for (e, config, expected) in [
        ("By", "CONSTANT K = 2", INT),
        ("By", "CONSTANT K = 0", None),
        ("By", "CONSTANT K <- Two", INT),
        ("By", "CONSTANT K <- Zero", None),
        ("ByN", "CONSTANT K = 2", None),
        ("ByN", "CONSTANT K = 2\nN = 2", INT),
        ("ByN", "CONSTANT K = 2\nN <- Two", INT),
        ("ByN", "CONSTANT K = 0\nN <- K", None),
        ("More", "CONSTANT K = 2", INT),
        // The replacement reads a variable, so `N + 1` is no constant part.
        ("More", "CONSTANT K = 2\nN <- Reads", INT),
    ] {
        let declared = format!("{declared}E == {e}");
        assert_eq!(
            ask(&declared, config)?,
            (expected, expected),
            "{e} {config}"
        );
    }
    Ok(())
}

/// One expression with two meanings: the parameter of an operator. The use
/// `F(5)` is a constant part of its own; the body is none.
#[test]
fn a_part_with_a_parameter_is_no_constant_part() -> Result {
    for (e, expected) in [
        ("F(5)", INT),
        ("F(0)", None),
        ("<<F(5), F(0)>>", None),
        ("<<F(0), F(5)>>", None),
        ("<<F(5), F(5)>>", ATOM),
        ("n + F(5)", INT),
        ("n + F(0)", None),
        ("n + F(n)", None),
        ("LET Q(a) == n + F(a) IN Q(5)", None),
        ("LET z == F(5) IN n + z", INT),
        ("LET Q(a) == n + a IN Q(F(5))", INT),
        ("LET Q(a) == n + a IN Q(F(0))", None),
        (r"{F(k) : k \in {0, 5}}", None),
        ("LET Q(a) == F(a) IN Q(0)", None),
        ("LET Q(a) == F(a) IN Q(5)", INT),
    ] {
        let declared = format!("F(a) == 7 \\div a\nE == {e}");
        assert_eq!(ask(&declared, "")?, (expected, expected), "{e}");
    }
    let question = Question::new("F(a) == 7 \\div a\nE == F(5)", "")?;
    let body = question.ir().def(lookup(&question.model, "F")?).body;
    let evaluator = &question.model.model().evaluator;
    assert_eq!(evaluator.constant_part(body), Constant::No);
    assert_eq!(
        evaluator.constant_part(question.body()?),
        Constant::Is(Kind::Int)
    );
    Ok(())
}

/// What a run already computed, and a limit of the run, change no answer.
#[test]
fn an_answer_does_not_depend_on_what_ran_before() -> Result {
    // `Uses` takes more work than a constant part may, unless `Big` is known.
    let declared = "Big == {k \\in 1..100000 : k \\div 2 > 1}\nUses == UNION {Big}\nE == n";
    let part = |question: &Question| -> Result<Constant> {
        let uses = question.ir().def(lookup(&question.model, "Uses")?).body;
        Ok(question.model.model().evaluator.constant_part(uses))
    };
    let cold = part(&Question::new(declared, "")?)?;
    assert_eq!(cold, Constant::MayFail);
    let warm = Question::new(declared, "")?;
    let evaluator = &warm.model.model().evaluator;
    for name in ["Big", "Uses"] {
        evaluator.eval_def(lookup(&warm.model, name)?, &St::constant())?;
    }
    assert_eq!(part(&warm)?, cold);
    let limited = Question::new("Uses == 9 \\div 4\nE == n", "")?;
    let evaluator = &limited.model.model().evaluator;
    let stopped = evaluator.host_control(Some(std::sync::Arc::new(Stopped)))?;
    let answer = part(&limited)?;
    drop(stopped);
    assert_eq!(answer, Constant::Is(Kind::Int));
    assert_eq!(part(&limited)?, answer);
    Ok(())
}

/// Both engines stop at the same depth.
#[test]
fn a_deep_expression_is_followed_to_one_limit() -> Result {
    for (depth, expected) in [
        (1, BOOL),
        (100, BOOL),
        (128, BOOL),
        (129, None),
        (200, None),
    ] {
        let declared = format!("E == {}t", "~ ".repeat(depth));
        assert_eq!(ask(&declared, "")?, (expected, expected), "{depth}");
    }
    Ok(())
}

/// The result of `work`, which must end within a minute.
fn in_time<T: Send + 'static>(work: impl FnOnce() -> T + Send + 'static) -> Result<T> {
    let (send, receive) = std::sync::mpsc::channel();
    std::thread::spawn(move || send.send(work()));
    Ok(receive.recv_timeout(std::time::Duration::from_mins(1))?)
}

/// A part that asks for itself, or for another one that asks for it, has an
/// answer.
#[test]
fn a_part_that_asks_for_itself_ends() -> Result {
    let recursive = "RECURSIVE Loop(_)\nLoop(a) == 7 \\div Loop(a)\nRECURSIVE Even(_), Odd(_)\nEven(a) == IF a = 0 THEN TRUE ELSE Odd(a - 1)\nOdd(a) == IF a = 0 THEN FALSE ELSE Even(a - 1)\n";
    let replaced =
        "N == 1\nK == 2\nSame == N\nSelf == 7 \\div N\nToK == 7 \\div K\nToN == 7 \\div N\n";
    for (declared, config) in [
        (format!("{recursive}E == Loop(1)"), ""),
        (format!("{recursive}E == Even(4)"), ""),
        (format!("{replaced}E == N"), "CONSTANT N <- Same"),
        (format!("{replaced}E == N"), "CONSTANT N <- Self"),
        (
            format!("{replaced}E == <<N, K>>"),
            "CONSTANT N <- ToK\nK <- ToN",
        ),
    ] {
        let name = format!("{declared} {config}");
        let answers = in_time(move || {
            let question = Question::new(&declared, config).map_err(|error| error.to_string())?;
            let evaluator = &question.model.model().evaluator;
            let parts: Vec<_> = (0..question.ir().nodes().len())
                .filter_map(|e| u32::try_from(e).ok())
                .map(|e| evaluator.constant_part(ExprId(e)))
                .collect();
            let kind = question.evaluator().map_err(|error| error.to_string())?;
            Ok::<_, String>((parts, kind))
        })??;
        assert!(
            !answers.0.is_empty() && answers.1.is_none(),
            "{name}: {answers:?}"
        );
    }
    Ok(())
}

/// Eight threads that ask one evaluator for the same parts at once, each
/// starting at another one, get the answers that one thread gets.
#[test]
fn threads_that_ask_at_once_get_one_answer() -> Result {
    let declared = "F(a) == 7 \\div a\nA == UNION {{F(2)}, {9 \\div 4}}\nB == <<A, F(0)>>\nC == UNION {{k \\in 1..100000 : k \\div 2 > 1}}\nE == <<A, B, C, F(3)>>";
    let ask_all = |evaluator: &dive_eval::Evaluator, count: usize, first: usize| {
        let mut answers = vec![None; count];
        for at in (first..count).chain(0..first) {
            let e = ExprId(u32::try_from(at).unwrap_or(u32::MAX));
            answers[at] = Some(evaluator.constant_part(e));
        }
        answers
    };
    let single = Question::new(declared, "")?;
    let count = single.ir().nodes().len();
    let expected = ask_all(&single.model.model().evaluator, count, 0);
    for _ in 0..20 {
        let evaluator = Question::new(declared, "")?.model.model().evaluator.clone();
        let start = std::sync::Arc::new(std::sync::Barrier::new(8));
        let (send, receive) = std::sync::mpsc::channel();
        for thread in 0..8 {
            let (evaluator, start, send) = (evaluator.clone(), start.clone(), send.clone());
            std::thread::spawn(move || {
                start.wait();
                // Half of them start at the same part.
                let first = if thread % 2 == 0 {
                    0
                } else {
                    thread * count / 8
                };
                send.send(ask_all(&evaluator, count, first))
            });
        }
        for _ in 0..8 {
            let answers = receive.recv_timeout(std::time::Duration::from_mins(1))?;
            assert_eq!(answers, expected);
        }
    }
    Ok(())
}

#[derive(Debug)]
struct Stopped;

impl dive_eval::HostControl for Stopped {
    fn check(&self) -> std::result::Result<(), dive_eval::Interrupted> {
        Err(dive_eval::Interrupted::new(1))
    }
}
