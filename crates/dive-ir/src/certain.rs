//! Which expressions have a value under every reading of an open equality.
//!
//! TLA+ leaves some equalities open, as `"a" = 1`. An engine evaluates an
//! expression under the readings of those it met, and one reading may stand
//! for others that are not run, as one of `"a" \in Nat` does for `"a" = 5`. An
//! expression that gave values in the readings that were run may still fail in
//! one that was not, unless its form rules that out.
//!
//! This module holds what is known about each form, for every evaluator.
//! [`form`] answers for one level: which operands the form has and by which
//! [`Rule`] their kinds give the kind of the value. The evaluator goes from an
//! expression to its operands itself, and says what a stored value is. Only
//! what is proven counts; everything else is [`Form::MayFail`].

use crate::{Arg, Bound, BuiltinOp, DefId, Expr, ExprId, Ir, OpRef, QuantKind, StdOp};

/// What a value is under every reading.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    /// `TRUE` or `FALSE`.
    Bool,
    /// An integer.
    Int,
    /// A finite set whose elements can be listed.
    List,
    /// Such a set of integers.
    Ints,
    /// Another set. It is asked only whether it holds a value.
    Set,
    /// `SUBSET`, `\X`, `Seq` or a set of functions or records, made of sets of
    /// which one cannot be listed. Asking it reads the value asked.
    Composed,
    /// A string, a model value, or a function or record that holds only
    /// such values, Booleans, integers and sets that can be listed.
    Atom,
    /// Another value, or one of several kinds.
    Other,
}

impl Kind {
    /// Whether the elements can be listed.
    #[must_use]
    pub fn lists(self) -> bool {
        matches!(self, Self::List | Self::Ints)
    }

    fn is_set(self) -> bool {
        self.lists() || self == Self::Set
    }

    /// The kind of an element.
    fn element(self) -> Self {
        if self == Self::Ints {
            Self::Int
        } else {
            Self::Other
        }
    }

    /// The kind of a set listed with elements of the kinds `elements`.
    #[must_use]
    pub fn listing(elements: &[Self]) -> Self {
        if elements.iter().all(|&element| element == Self::Int) {
            Self::Ints
        } else {
            Self::List
        }
    }

    /// The kind of `SUBSET`, `\X` or a set of functions or records made of
    /// `parts`.
    #[must_use]
    pub fn composed(parts: &[Self]) -> Option<Self> {
        if parts.iter().all(|part| part.lists()) {
            Some(Self::List)
        } else {
            parts
                .iter()
                .all(|part| part.is_set())
                .then_some(Self::Composed)
        }
    }

    /// Whether every question about the value has an answer: it is no set
    /// that cannot be listed.
    fn plain(self) -> bool {
        matches!(self, Self::Bool | Self::Int | Self::Atom) || self.lists()
    }

    /// The kind of a function or record with the values `parts`.
    #[must_use]
    pub fn holding(parts: &[Self]) -> Self {
        if parts.iter().all(|part| part.plain()) {
            Self::Atom
        } else {
            Self::Other
        }
    }

    /// Whether asking a set of this kind for a value of the kind `element`
    /// gives an answer. `SUBSET Nat` cannot be asked for `Int`, and an element
    /// of `{1, Int}` may be that.
    fn answers(self, element: Self) -> bool {
        self.is_set() || self == Self::Composed && element.plain()
    }

    /// The kind of a value that has the one kind or the other.
    #[must_use]
    pub fn either(self, other: Self) -> Option<Self> {
        let loose = |kind| matches!(kind, Self::Atom | Self::Other);
        if self == other {
            Some(self)
        } else {
            (loose(self) && loose(other)).then_some(Self::Other)
        }
    }

    /// The kind of `\cup`, `\cap` or `\` of two sets. A set that cannot be
    /// listed is asked for membership only.
    fn of_op(op: SetOp, a: Self, b: Self) -> Option<Self> {
        let known = |kind: Self| kind.is_set() || kind == Self::Composed;
        if op == SetOp::Cup && known(a) && known(b) && !(a.is_set() && b.is_set()) {
            return Some(Self::Composed);
        }
        if !a.is_set() || !b.is_set() {
            return None;
        }
        Some(match op {
            SetOp::Cup if a == b => a,
            SetOp::Cup if a.lists() && b.lists() => Self::List,
            SetOp::Cap | SetOp::Minus if a.lists() => a,
            SetOp::Cap => b,
            SetOp::Cup | SetOp::Minus => Self::Set,
        })
    }
}

/// An operator on two sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SetOp {
    /// `\cup`.
    Cup,
    /// `\cap`.
    Cap,
    /// `\`.
    Minus,
}

/// How the kinds of the operands give the kind of the value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// Booleans give a Boolean.
    Logic,
    /// `IF` and `CASE` with `OTHER`: so many tests, then the values.
    Choice(usize),
    /// Any values give a Boolean.
    Equality,
    /// An element and a set.
    Member,
    /// `\subseteq`.
    Subset,
    /// Integers give a Boolean.
    Order,
    /// Integers give an integer.
    Arithmetic,
    /// Integers give a set of integers.
    Range,
    /// `\cup`, `\cap` or `\`.
    Sets(SetOp),
    /// `SUBSET`, `\X`, `[S -> T]` or `[a : S]`.
    Composed,
    /// `Seq`.
    Sequences,
    /// `Cardinality`.
    Size,
    /// `ToString`.
    Text,
    /// A set written out.
    Listing,
    /// A tuple or record.
    Holding,
}

impl Rule {
    /// The kind of the value for operands of the kinds `parts`; `None` where
    /// it may fail.
    #[must_use]
    pub fn value(self, parts: &[Kind]) -> Option<Kind> {
        let all = |kind: Kind| parts.iter().all(|&part| part == kind);
        match self {
            Self::Logic => all(Kind::Bool).then_some(Kind::Bool),
            Self::Choice(tests) => {
                let (tests, values) = parts.split_at_checked(tests)?;
                if tests.iter().any(|&test| test != Kind::Bool) {
                    return None;
                }
                let (&first, rest) = values.split_first()?;
                rest.iter().try_fold(first, |kind, &next| kind.either(next))
            }
            Self::Equality => Some(Kind::Bool),
            Self::Member => {
                let &[element, set] = parts else { return None };
                set.answers(element).then_some(Kind::Bool)
            }
            Self::Subset => {
                let &[a, b] = parts else { return None };
                (a.lists() && b.is_set()).then_some(Kind::Bool)
            }
            Self::Order => all(Kind::Int).then_some(Kind::Bool),
            Self::Arithmetic => all(Kind::Int).then_some(Kind::Int),
            Self::Range => all(Kind::Int).then_some(Kind::Ints),
            Self::Sets(op) => {
                let &[a, b] = parts else { return None };
                Kind::of_op(op, a, b)
            }
            Self::Composed => Kind::composed(parts),
            Self::Sequences => Kind::composed(parts).map(|_| Kind::Composed),
            Self::Size => parts.iter().all(|part| part.lists()).then_some(Kind::Int),
            // The text of a value may depend on the reading.
            Self::Text => Some(Kind::Other),
            Self::Listing => Some(Kind::listing(parts)),
            Self::Holding => Some(Kind::holding(parts)),
        }
    }
}

/// A form with a body for each element of its domains.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Binder {
    /// `\E` or `\A`.
    Quantifier,
    /// `{x \in S : P}`.
    Filter,
    /// `{e : x \in S}`.
    Map,
}

impl Binder {
    /// The kind of an element of a domain of the kind `domain`; `None` where
    /// going through it may fail. A filter is asked for single elements, so
    /// its domain need not be one that can be listed.
    #[must_use]
    pub fn element(self, domain: Kind) -> Option<Kind> {
        let fits = match self {
            Self::Quantifier | Self::Map => domain.lists(),
            Self::Filter => domain.is_set() || domain == Kind::Composed,
        };
        fits.then(|| domain.element())
    }

    /// The kind of the value for the kinds of its domains and its body.
    #[must_use]
    pub fn value(self, domains: &[Kind], body: Kind) -> Option<Kind> {
        match self {
            Self::Quantifier => (body == Kind::Bool).then_some(Kind::Bool),
            Self::Filter => (body == Kind::Bool)
                .then(|| domains.first().copied())
                .flatten(),
            Self::Map => Some(Kind::listing(&[body])),
        }
    }
}

/// What is known of one level of an expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Form<'a> {
    /// It may fail, or nothing is proven about it.
    MayFail,
    /// The value of what it stands for: the body of a definition, a `LET` or a
    /// label, or what a name is bound to.
    Same,
    /// The value of a variable in a state.
    Read,
    /// A literal of this kind.
    Is(Kind),
    /// A rule over the operands.
    Of(Rule, Vec<ExprId>),
    /// A body for each element of the domains.
    Each(Binder, &'a [Bound], ExprId),
    /// A field of a record written out: the record, and the position of the
    /// field in it.
    Field(ExprId, usize),
}

/// What the configuration of a run says about names.
pub trait Names {
    /// The definition a use of `def` evaluates (`Op <- D`).
    fn redirect(&self, def: DefId) -> DefId;
    /// Whether the configuration gives `def` a value (`Op = v`).
    fn is_value(&self, def: DefId) -> bool;
    /// Whether the configuration replaces a standard operator.
    fn replaces(&self, op: StdOp) -> bool;
    /// Whether integers have no largest one.
    fn exact(&self) -> bool;
}

/// What is known of the expression `e`, one level deep. Every form is named,
/// so that a new one compiles only once it is decided here.
#[must_use]
#[allow(clippy::too_many_lines, reason = "one arm per expression form")]
pub fn form<'a>(ir: &'a Ir, names: &impl Names, e: ExprId) -> Form<'a> {
    let of = |rule, parts: &[ExprId]| Form::Of(rule, parts.to_vec());
    match ir.expr(e) {
        Expr::Bool(_) => Form::Is(Kind::Bool),
        Expr::Num(digits) if names.exact() || digits.parse::<i32>().is_ok() => Form::Is(Kind::Int),
        Expr::Str(_) => Form::Is(Kind::Atom),
        Expr::Var { .. } => Form::Read,
        Expr::Const(_)
        | Expr::Local(_)
        | Expr::Let { .. }
        | Expr::Selected(_)
        | Expr::Label { .. } => Form::Same,
        Expr::Def(d) => applied(ir, names, *d, &[]),
        Expr::Apply { callee, args } => match callee {
            OpRef::Def(d) => applied(ir, names, *d, args),
            OpRef::Std(op) => standard(names, *op, args),
            // The operator passed as the argument, applied here.
            OpRef::Param(_) => Form::Same,
            OpRef::Builtin(_) | OpRef::Const(_) | OpRef::Subst(_) | OpRef::Unbound(_) => {
                Form::MayFail
            }
        },
        Expr::Builtin { op, args } => match op {
            BuiltinOp::Boolean => Form::Is(Kind::List),
            BuiltinOp::Eq | BuiltinOp::Neq => of(Rule::Equality, args),
            BuiltinOp::In | BuiltinOp::NotIn => of(Rule::Member, args),
            BuiltinOp::Subseteq => of(Rule::Subset, args),
            BuiltinOp::Cup => of(Rule::Sets(SetOp::Cup), args),
            BuiltinOp::Cap => of(Rule::Sets(SetOp::Cap), args),
            BuiltinOp::SetMinus => of(Rule::Sets(SetOp::Minus), args),
            BuiltinOp::PowerSet => of(Rule::Composed, args),
            BuiltinOp::Not
            | BuiltinOp::And
            | BuiltinOp::Or
            | BuiltinOp::Implies
            | BuiltinOp::Equiv => of(Rule::Logic, args),
            BuiltinOp::BigUnion
            | BuiltinOp::Domain
            | BuiltinOp::Times
            | BuiltinOp::String
            | BuiltinOp::Prime
            | BuiltinOp::Enabled
            | BuiltinOp::Unchanged
            | BuiltinOp::Cdot
            | BuiltinOp::Always
            | BuiltinOp::Eventually
            | BuiltinOp::LeadsTo
            | BuiltinOp::WhilePlus => Form::MayFail,
        },
        Expr::Junction { items, .. } => of(Rule::Logic, items),
        Expr::Not(a) => of(Rule::Logic, &[*a]),
        Expr::Implies(a, b) | Expr::Equiv(a, b) => of(Rule::Logic, &[*a, *b]),
        Expr::If { cond, then, other } => of(Rule::Choice(1), &[*cond, *then, *other]),
        Expr::Case {
            arms,
            other: Some(other),
        } => {
            let mut parts: Vec<ExprId> = arms.iter().map(|arm| arm.guard).collect();
            parts.extend(arms.iter().map(|arm| arm.value));
            parts.push(*other);
            Form::Of(Rule::Choice(arms.len()), parts)
        }
        Expr::Quant {
            kind: QuantKind::Exists | QuantKind::Forall,
            bounds,
            body,
        } => each(Binder::Quantifier, bounds, *body),
        Expr::SetFilter { bound, pred } => each(Binder::Filter, std::slice::from_ref(bound), *pred),
        Expr::SetMap { expr, bounds } => each(Binder::Map, bounds, *expr),
        Expr::SetEnum(items) => of(Rule::Listing, items),
        Expr::Tuple(items) => of(Rule::Holding, items),
        Expr::Record(fields) => Form::Of(
            Rule::Holding,
            fields.iter().map(|field| field.value).collect(),
        ),
        Expr::RecordSet(fields) => Form::Of(
            Rule::Composed,
            fields.iter().map(|field| field.value).collect(),
        ),
        Expr::FcnSet { domain, range } => of(Rule::Composed, &[*domain, *range]),
        Expr::Cartesian(items) => of(Rule::Composed, items),
        Expr::RecordSelect { record, field } => match ir.expr(*record) {
            Expr::Record(fields) => fields
                .iter()
                .position(|part| part.name == *field)
                .map_or(Form::MayFail, |at| Form::Field(*record, at)),
            _ => Form::MayFail,
        },
        // `Subst` and `SubstRef`: a name of an instance has another meaning in
        // each of them.
        Expr::Subst { .. }
        | Expr::SubstRef { .. }
        | Expr::Num(_)
        | Expr::Decimal { .. }
        | Expr::Case { other: None, .. }
        | Expr::Quant {
            kind: QuantKind::Choose,
            ..
        }
        | Expr::FcnCons { .. }
        | Expr::RecFcn { .. }
        | Expr::FcnApply { .. }
        | Expr::Except { .. }
        | Expr::ExceptAt
        | Expr::Prime(_)
        | Expr::Unchanged(_)
        | Expr::StepBox { .. }
        | Expr::StepAngle { .. }
        | Expr::Enabled(_)
        | Expr::Cdot(..)
        | Expr::Always(_)
        | Expr::Eventually(_)
        | Expr::LeadsTo(..)
        | Expr::WhilePlus(..)
        | Expr::Wf { .. }
        | Expr::Sf { .. }
        | Expr::TemporalQuant { .. }
        | Expr::Unbound(_)
        | Expr::Unevaluable(_) => Form::MayFail,
    }
}

/// Which expressions give a Boolean under every reading if the error of an
/// open operand says that the operand does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PassesOn {
    /// Nothing follows from the operand, as in `CHOOSE`, whose value is an
    /// element and no answer of its body.
    No,
    /// A connective or a quantifier of such operands, or another name for the
    /// operand.
    Yes,
    /// The operator that the callee stands for decides: one with a definition
    /// does.
    Callee,
}

/// Whether `e` is a form that passes on what an open operand's error says.
/// Every form is named, so that a new one compiles only once it is decided
/// here.
#[must_use]
pub fn passes_on(ir: &Ir, names: &impl Names, e: ExprId) -> PassesOn {
    let defined = |def: DefId| {
        if ir.def(names.redirect(def)).std.is_none() {
            PassesOn::Yes
        } else {
            PassesOn::No
        }
    };
    match ir.expr(e) {
        Expr::Junction { .. }
        | Expr::Not(_)
        | Expr::Implies(..)
        | Expr::Equiv(..)
        | Expr::If { .. }
        | Expr::Case { .. }
        | Expr::Quant {
            kind: QuantKind::Exists | QuantKind::Forall,
            ..
        }
        | Expr::Local(_)
        | Expr::Let { .. }
        | Expr::Subst { .. }
        | Expr::SubstRef { .. }
        | Expr::Label { .. }
        | Expr::Selected(_) => PassesOn::Yes,
        Expr::Def(def) => defined(*def),
        Expr::Apply { callee, .. } => match callee {
            OpRef::Def(def) => defined(*def),
            OpRef::Param(_) | OpRef::Const(_) | OpRef::Subst(_) => PassesOn::Callee,
            OpRef::Std(_) | OpRef::Builtin(_) | OpRef::Unbound(_) => PassesOn::No,
        },
        Expr::Quant {
            kind: QuantKind::Choose,
            ..
        }
        | Expr::Bool(_)
        | Expr::Num(_)
        | Expr::Decimal { .. }
        | Expr::Str(_)
        | Expr::Var { .. }
        | Expr::Const(_)
        | Expr::Builtin { .. }
        | Expr::SetFilter { .. }
        | Expr::SetMap { .. }
        | Expr::SetEnum(_)
        | Expr::Tuple(_)
        | Expr::Record(_)
        | Expr::RecordSet(_)
        | Expr::FcnSet { .. }
        | Expr::Cartesian(_)
        | Expr::RecordSelect { .. }
        | Expr::FcnCons { .. }
        | Expr::RecFcn { .. }
        | Expr::FcnApply { .. }
        | Expr::Except { .. }
        | Expr::ExceptAt
        | Expr::Prime(_)
        | Expr::Unchanged(_)
        | Expr::StepBox { .. }
        | Expr::StepAngle { .. }
        | Expr::Enabled(_)
        | Expr::Cdot(..)
        | Expr::Always(_)
        | Expr::Eventually(_)
        | Expr::LeadsTo(..)
        | Expr::WhilePlus(..)
        | Expr::Wf { .. }
        | Expr::Sf { .. }
        | Expr::TemporalQuant { .. }
        | Expr::Unbound(_)
        | Expr::Unevaluable(_) => PassesOn::No,
    }
}

fn each(binder: Binder, bounds: &[Bound], body: ExprId) -> Form<'_> {
    if bounds
        .iter()
        .any(|bound| bound.tuple || bound.domain.is_none())
    {
        Form::MayFail
    } else {
        Form::Each(binder, bounds, body)
    }
}

/// A use of the definition `def`.
fn applied<'a>(ir: &Ir, names: &impl Names, def: DefId, args: &[Arg]) -> Form<'a> {
    let target = names.redirect(def);
    let def = ir.def(target);
    if names.is_value(target) {
        return if args.is_empty() {
            Form::Same
        } else {
            Form::MayFail
        };
    }
    if let Some(op) = def.std {
        return standard(names, op, args);
    }
    if def.recursive || def.params.len() != args.len() {
        return Form::MayFail;
    }
    match def.scope {
        crate::DefScope::TopLevel
        | crate::DefScope::Local { .. }
        | crate::DefScope::Inline { .. } => Form::Same,
        crate::DefScope::LetValue { .. } => Form::MayFail,
    }
}

/// A standard operator.
#[allow(clippy::too_many_lines, reason = "one name per operator")]
fn standard<'a>(names: &impl Names, op: StdOp, args: &[Arg]) -> Form<'a> {
    use StdOp as S;
    if names.replaces(op) {
        return Form::MayFail;
    }
    let mut parts = Vec::with_capacity(args.len());
    for arg in args {
        let Arg::Expr { expr, .. } = arg else {
            return Form::MayFail;
        };
        parts.push(*expr);
    }
    let rule = match op {
        S::IntegersNat | S::IntegersInt | S::NaturalsNat => return Form::Is(Kind::Set),
        S::FiniteSetsCardinality => Rule::Size,
        S::TlcToString => Rule::Text,
        S::SequencesSeq => Rule::Sequences,
        S::IntegersDotDot | S::NaturalsDotDot => Rule::Range,
        S::IntegersPlus
        | S::IntegersMinus
        | S::IntegersTimes
        | S::IntegersNeg
        | S::NaturalsPlus
        | S::NaturalsMinus
        | S::NaturalsTimes => {
            // An integer that has a largest value can overflow.
            if !names.exact() {
                return Form::MayFail;
            }
            Rule::Arithmetic
        }
        S::IntegersLt
        | S::IntegersLeq
        | S::IntegersGt
        | S::IntegersGeq
        | S::NaturalsLt
        | S::NaturalsLeq
        | S::NaturalsGt
        | S::NaturalsGeq => Rule::Order,
        S::AnySetANY
        | S::BagsEmptyBag
        | S::BagsIsABag
        | S::BagsBagCardinality
        | S::BagsBagIn
        | S::BagsCopiesIn
        | S::BagsBagCup
        | S::BagsBagDiff
        | S::BagsBagUnion
        | S::BagsSqSubseteq
        | S::BagsBagOfAll
        | S::BagsBagToSet
        | S::BagsSetToBag
        | S::FiniteSetsIsFiniteSet
        | S::IntegersDiv
        | S::IntegersMod
        | S::IntegersExpt
        | S::JsonToJson
        | S::JsonToJsonArray
        | S::JsonToJsonObject
        | S::JsonNdJsonDeserialize
        | S::JsonJsonDeserialize
        | S::JsonNdJsonSerialize
        | S::IoUtilsSerialize
        | S::JsonJsonSerialize
        | S::NaturalsDiv
        | S::NaturalsMod
        | S::NaturalsExpt
        | S::RandomizationRandomSubset
        | S::RandomizationRandomSetOfSubsets
        | S::RandomizationRandomSubsetSet
        | S::SequencesLen
        | S::SequencesHead
        | S::SequencesTail
        | S::SequencesCons
        | S::SequencesAppend
        | S::SequencesConcat
        | S::SequencesSelectInSeq
        | S::SequencesSubSeq
        | S::SequencesSelectSeq
        | S::SequencesInsert
        | S::StringsSTRING
        | S::TlcPrint
        | S::TlcPrintT
        | S::TlcAssert
        | S::TlcJavaTime
        | S::TlcMakeFcn
        | S::TlcCombineFcn
        | S::TlcSortSeq
        | S::TlcPermutations
        | S::TlcRandomElement
        | S::TlcAny
        | S::TlcTLCEval
        | S::TlcExtAssertError
        | S::TlcExtPickSuccessor
        | S::TlcExtToTrace
        | S::TlcExtCounterExample
        | S::TlcExtTrace
        | S::TlcExtTLCDefer
        | S::TlcExtTLCNoOp
        | S::TlcExtTLCModelValue
        | S::TlcExtTLCCache
        | S::TlcExtTLCFP
        | S::TlcExtTLCEvalDefinition
        | S::TlcExtTLCGetOrDefault
        | S::TlcTLCGet
        | S::TlcTLCSet
        | S::TransitiveClosureWarshall
        | S::JsonTraceTLCState
        | S::PossibleCounts
        | S::TlcTraceTLCTraceSerialize
        | S::TlcTraceTLCTraceDeserialize
        | S::TlcTraceTLCState
        | S::BagsExtFoldBag
        | S::BitsAnd
        | S::BitwiseAnd
        | S::BitwiseOr
        | S::BitwiseXor
        | S::BitwiseNot
        | S::BitwiseShiftR
        | S::CsvCSVWriteRecord
        | S::CsvCSVWrite
        | S::CsvCSVRead
        | S::CsvCSVRecords
        | S::CombinatoricsFactorial
        | S::CombinatoricsChoose
        | S::DyadicRationalsReduce
        | S::FiniteSetsExtQuantify
        | S::FiniteSetsExtKSubset
        | S::FiniteSetsExtFoldSet
        | S::FunctionsIsInjective
        | S::FunctionsAntiFunction
        | S::FunctionsFoldFunction
        | S::FunctionsFoldFunctionOnSet
        | S::GraphVizDotDiGraph
        | S::GraphsSimplePath
        | S::GraphsAreConnectedIn
        | S::GraphsIsStronglyConnected
        | S::IoUtilsIODeserialize
        | S::IoUtilsIOSerialize
        | S::IoUtilsDeserialize
        | S::IoUtilsAtoi
        | S::IoUtilsIOEnv
        | S::IoUtilsIOExec
        | S::IoUtilsIOEnvExec
        | S::IoUtilsIOExecTemplate
        | S::IoUtilsIOEnvExecTemplate
        | S::SvgSVGElemToString
        | S::SvgNodeOfRingNetwork
        | S::SvgNodesOfDirectedMultiGraph
        | S::SvgPointOnLine
        | S::SequencesExtSetToSeq
        | S::SequencesExtSetToSeqs
        | S::SequencesExtContains
        | S::SequencesExtLongestCommonPrefix
        | S::SequencesExtFoldSeq
        | S::SequencesExtFoldLeft
        | S::SequencesExtFoldRight
        | S::SequencesExtFoldLeftDomain
        | S::SequencesExtFoldRightDomain
        | S::SequencesExtReplaceFirstSubSeq
        | S::SequencesExtReplaceAllSubSeqs
        | S::SequencesExtIsPrefix
        | S::SequencesExtSelectInSeq
        | S::SequencesExtSelectInSubSeq
        | S::SequencesExtSelectLastInSeq
        | S::SequencesExtSelectLastInSubSeq
        | S::SequencesExtRemoveFirst
        | S::SequencesExtRemoveFirstMatch
        | S::SequencesExtSuffixes
        | S::SequencesExtAllSubSeqs
        | S::StatisticsChiSquare
        | S::UndirectedGraphsSimplePath
        | S::UndirectedGraphsAreConnectedIn
        | S::UndirectedGraphsConnectedComponents
        | S::VectorClocksCausalOrder => return Form::MayFail,
    };
    Form::Of(rule, parts)
}

/// How deep operands are followed.
const DEPTH: u32 = 128;

/// How many forms are followed.
const STEPS: usize = 4096;

/// How many stored values are read. Every reading has gone through them before.
const VALUES: usize = 1 << 22;

/// How deep a stored value is read.
pub const VALUE_DEPTH: u32 = 128;

/// What following one expression may still cost. Every evaluator counts alike,
/// so that all of them stop at the same place.
#[derive(Clone, Debug)]
pub struct Limits {
    depth: u32,
    steps: usize,
    values: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            depth: DEPTH,
            steps: STEPS,
            values: VALUES,
        }
    }
}

impl Limits {
    /// Goes one level deeper, for a form with operands; `None` at a limit,
    /// where the whole question ends.
    pub fn enter(&mut self) -> Option<()> {
        self.steps = self.steps.checked_sub(1)?;
        self.depth = self.depth.checked_sub(1)?;
        Some(())
    }

    /// Leaves the form entered last.
    pub fn leave(&mut self) {
        self.depth += 1;
    }

    /// Counts the `n` elements of a stored set or function; `None` at the
    /// limit.
    pub fn read(&mut self, n: usize) -> Option<()> {
        self.values = self.values.checked_sub(n)?;
        Some(())
    }
}

/// What is known of a part that reads no variable and no name bound outside.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constant {
    /// It is not such a part.
    No,
    /// It is, and it may fail.
    MayFail,
    /// It is, and it has a value of this kind.
    Is(Kind),
}
