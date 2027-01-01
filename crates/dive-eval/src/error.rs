//! Evaluation errors with TLC's error classes and message texts.
//!
//! An [`EvalError`] is a value, never a panic. It carries:
//! - its [`ErrorClass`]: an evaluation error TLC also raises, an explicit
//!   refusal of a feature dive does not implement exactly, a resource limit,
//!   or an internal bug;
//! - for evaluation errors, TLC's error code ([`Ec`]) and TLC's message text,
//!   byte for byte. Messages that TLC builds from a semantic node's
//!   `toString()` contain the node's location string, as TLC prints it;
//! - the IR node it was raised at, when known.
//!
//! TLC reports an error in one of two shapes (`util.Assert`, `tlc2.output.MP`):
//! a `GENERAL` (1000) error is printed as its bare message; any other code is
//! printed as a nested `-tool` message with its code. [`EvalError::tool_text`]
//! renders both, so the harness can compare dive's report with TLC's
//! transcript.

use std::fmt;

use dive_ir::ExprId;
use dive_value::{ErrorKind, ValueError};

/// A TLC error code (`tlc2.output.EC`) that evaluation can raise.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Ec {
    /// `GENERAL` (1000): `Assert.fail` with a plain message.
    General,
    /// `TLC_EXPECTED_VALUE` (2215).
    ExpectedValue,
    /// `TLC_MODULE_APPLY_EMPTY_SEQ` (2184).
    ApplyEmptySeq,
    /// `TLC_MODULE_ONE_ARGUMENT_ERROR` (2283).
    OneArgumentError,
    /// `TLC_MODULE_ARGUMENT_ERROR` (2169).
    ArgumentError,
    /// `TLC_MODULE_ARGUMENT_ERROR_AN` (2266).
    ArgumentErrorAn,
    /// `TLC_MODULE_EVALUATING` (2182).
    ModuleEvaluating,
    /// `TLC_MODULE_ARGUMENT_NOT_IN_DOMAIN` (2183).
    ArgumentNotInDomain,
    /// `TLC_MODULE_COMPUTING_CARDINALITY` (2181).
    ComputingCardinality,
    /// `TLC_VALUE_ASSERT_FAILED` (2132).
    AssertFailed,
    /// `TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR` (2280).
    UndefinedOrNoOperator,
    /// `TLC_ENCOUNTERED_FORMULA_IN_PREDICATE` (2261).
    FormulaInPredicate,
    /// `TLC_MODULE_DIVISION_BY_ZERO` (2179).
    DivisionByZero,
    /// `TLC_MODULE_OVERFLOW` (2178).
    Overflow,
    /// `TLC_MODULE_NULL_POWER_NULL` (2180).
    NullPowerNull,
    /// `TLC_INTEGER_TOO_BIG` (2265).
    IntegerTooBig,
    /// `TLC_MODULE_CHECK_MEMBER_OF` (2158).
    CheckMemberOf,
    /// `TLC_MODULE_COMPARE_VALUE` (2155).
    CompareValue,
    /// `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE` (2154).
    JavaMethodOverride,
    /// `TLC_CANT_HANDLE_REAL_NUMBERS` (2244).
    CantHandleReal,
    /// `TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE` (2148).
    NotCompletelySpecifiedLive,
    /// `TLC_ARGUMENT_MISMATCH` (2170).
    ArgumentMismatch,
    /// `TLC_MODULE_APPLYING_TO_WRONG_VALUE` (2176).
    ApplyingToWrongValue,
    /// `TLC_EXPECTED_EXPRESSION_IN_COMPUTING` (2247): the successor
    /// generator met a non-boolean where it expected a predicate.
    ExpectedExpressionInComputing,
    /// `TLC_EXPECTED_EXPRESSION_IN_COMPUTING2` (2248): the same for a
    /// function application.
    ExpectedExpressionInComputing2,
    /// `TLC_ENABLED_WRONG_FORMULA` (2260).
    EnabledWrongFormula,
    /// `TLC_MODULE_TLCGET_UNDEFINED` (2145).
    TlcGetUndefined,
    /// `TLC_MODULE_BAG_UNION1` (2177).
    BagUnion1,
}

impl Ec {
    /// The numeric code.
    #[must_use]
    pub const fn code(self) -> u32 {
        match self {
            Self::General => 1000,
            Self::ExpectedValue => 2215,
            Self::ApplyEmptySeq => 2184,
            Self::OneArgumentError => 2283,
            Self::ArgumentError => 2169,
            Self::ArgumentErrorAn => 2266,
            Self::ModuleEvaluating => 2182,
            Self::ArgumentNotInDomain => 2183,
            Self::ComputingCardinality => 2181,
            Self::AssertFailed => 2132,
            Self::UndefinedOrNoOperator => 2280,
            Self::FormulaInPredicate => 2261,
            Self::DivisionByZero => 2179,
            Self::Overflow => 2178,
            Self::NullPowerNull => 2180,
            Self::IntegerTooBig => 2265,
            Self::CheckMemberOf => 2158,
            Self::CompareValue => 2155,
            Self::JavaMethodOverride => 2154,
            Self::CantHandleReal => 2244,
            Self::NotCompletelySpecifiedLive => 2148,
            Self::ArgumentMismatch => 2170,
            Self::ApplyingToWrongValue => 2176,
            Self::ExpectedExpressionInComputing => 2247,
            Self::ExpectedExpressionInComputing2 => 2248,
            Self::EnabledWrongFormula => 2260,
            Self::TlcGetUndefined => 2145,
            Self::BagUnion1 => 2177,
        }
    }

    /// The `EC` constant's name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::General => "GENERAL",
            Self::ExpectedValue => "TLC_EXPECTED_VALUE",
            Self::ApplyEmptySeq => "TLC_MODULE_APPLY_EMPTY_SEQ",
            Self::OneArgumentError => "TLC_MODULE_ONE_ARGUMENT_ERROR",
            Self::ArgumentError => "TLC_MODULE_ARGUMENT_ERROR",
            Self::ArgumentErrorAn => "TLC_MODULE_ARGUMENT_ERROR_AN",
            Self::ModuleEvaluating => "TLC_MODULE_EVALUATING",
            Self::ArgumentNotInDomain => "TLC_MODULE_ARGUMENT_NOT_IN_DOMAIN",
            Self::ComputingCardinality => "TLC_MODULE_COMPUTING_CARDINALITY",
            Self::AssertFailed => "TLC_VALUE_ASSERT_FAILED",
            Self::UndefinedOrNoOperator => "TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR",
            Self::FormulaInPredicate => "TLC_ENCOUNTERED_FORMULA_IN_PREDICATE",
            Self::DivisionByZero => "TLC_MODULE_DIVISION_BY_ZERO",
            Self::Overflow => "TLC_MODULE_OVERFLOW",
            Self::NullPowerNull => "TLC_MODULE_NULL_POWER_NULL",
            Self::IntegerTooBig => "TLC_INTEGER_TOO_BIG",
            Self::CheckMemberOf => "TLC_MODULE_CHECK_MEMBER_OF",
            Self::CompareValue => "TLC_MODULE_COMPARE_VALUE",
            Self::JavaMethodOverride => "TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE",
            Self::CantHandleReal => "TLC_CANT_HANDLE_REAL_NUMBERS",
            Self::NotCompletelySpecifiedLive => "TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE",
            Self::ArgumentMismatch => "TLC_ARGUMENT_MISMATCH",
            Self::ApplyingToWrongValue => "TLC_MODULE_APPLYING_TO_WRONG_VALUE",
            Self::ExpectedExpressionInComputing => "TLC_EXPECTED_EXPRESSION_IN_COMPUTING",
            Self::ExpectedExpressionInComputing2 => "TLC_EXPECTED_EXPRESSION_IN_COMPUTING2",
            Self::EnabledWrongFormula => "TLC_ENABLED_WRONG_FORMULA",
            Self::TlcGetUndefined => "TLC_MODULE_TLCGET_UNDEFINED",
            Self::BagUnion1 => "TLC_MODULE_BAG_UNION1",
        }
    }

    fn from_code(code: u32) -> Self {
        match code {
            2215 => Self::ExpectedValue,
            2184 => Self::ApplyEmptySeq,
            2283 => Self::OneArgumentError,
            2169 => Self::ArgumentError,
            2266 => Self::ArgumentErrorAn,
            2182 => Self::ModuleEvaluating,
            2183 => Self::ArgumentNotInDomain,
            2181 => Self::ComputingCardinality,
            2132 => Self::AssertFailed,
            2280 => Self::UndefinedOrNoOperator,
            2261 => Self::FormulaInPredicate,
            2179 => Self::DivisionByZero,
            2178 => Self::Overflow,
            2180 => Self::NullPowerNull,
            2265 => Self::IntegerTooBig,
            2158 => Self::CheckMemberOf,
            2155 => Self::CompareValue,
            2154 => Self::JavaMethodOverride,
            2244 => Self::CantHandleReal,
            2148 => Self::NotCompletelySpecifiedLive,
            2170 => Self::ArgumentMismatch,
            2176 => Self::ApplyingToWrongValue,
            2247 => Self::ExpectedExpressionInComputing,
            2248 => Self::ExpectedExpressionInComputing2,
            2260 => Self::EnabledWrongFormula,
            2145 => Self::TlcGetUndefined,
            2177 => Self::BagUnion1,
            _ => Self::General,
        }
    }

    /// The code for a numeric TLC code (`GENERAL` for one evaluation does
    /// not raise).
    pub(crate) fn from_tlc_code(code: u32) -> Self {
        Self::from_code(code)
    }
}

/// What kind of failure an [`EvalError`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ErrorClass {
    /// A cooperative host interruption, classified by the driver, never a
    /// specification failure or an arbitrary resource refusal.
    Interrupted,
    /// An evaluation error that TLC raises in the same situation, with TLC's
    /// code and message.
    Eval,
    /// dive does not implement the construct exactly and refuses it. The
    /// message names the feature (charter soundness rule: never approximate).
    Unsupported,
    /// A resource limit: evaluation depth, value nesting, or a dive-only size
    /// limit. TLC's counterpart is a JVM `StackOverflowError` or
    /// `OutOfMemoryError`, which the harness never treats as an oracle fact.
    ResourceLimit,
    /// An internal invariant was violated: a bug in dive.
    Bug,
}

/// Actual evaluator exception constructor, retained across typed value transport.
/// This is not evidence that diagnostic replay executed or reached this error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExceptionKind {
    /// A module's explicit TLC `EvalException`.
    EvalException,
    /// The evaluator's explicit tool/runtime exception.
    ToolRuntime,
}

/// The value method that actually caught an evaluation failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueMethod {
    /// `FcnLambdaValue.toFcnRcd`, while computing the function's body.
    FunctionMaterialize,
    /// An actual `TupleValue.equals` catch.
    TupleEquals,
    /// An actual `RecordValue.equals` catch.
    RecordEquals,
}

/// Receiver construction provenance retained by a value-method catch.
/// Its fields can only be supplied by the evaluator's actual receiver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValueMethodFailure {
    method: ValueMethod,
    constructor: ExprId,
    source: Option<ExprId>,
}

impl ValueMethodFailure {
    /// The method that caught the error.
    #[must_use]
    pub fn method(self) -> ValueMethod {
        self.method
    }

    /// The receiver's constructor in this evaluator's IR.
    #[must_use]
    pub fn constructor(self) -> ExprId {
        self.constructor
    }

    /// The source attached when the diagnostic tool constructed the receiver.
    #[must_use]
    pub fn source(self) -> Option<ExprId> {
        self.source
    }
}

/// The refusals a caller may retry another way. Typed, so that an unrelated
/// refusal with the same text never authorizes a retry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refusal {
    /// A static-analysis binder, which is no runtime value.
    AnalysisOnly,
    /// A stored function: a selected field may be asked for without the
    /// functions stored beside it.
    StoredFunction,
    /// Not a refusal to retry: see [`EvalError::failing`].
    Failure,
    /// Not a refusal to retry: see [`EvalError::unproven`].
    PossibleFailure,
    /// Not a refusal to retry: see [`EvalError::boolean`].
    Boolean,
    /// Not a refusal to retry: see [`EvalError::valued`].
    Value,
    /// Any other error.
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Inner {
    class: ErrorClass,
    ec: Ec,
    message: String,
    /// TLC's text, where [`Self::message`] says it in the terms of the
    /// specification.
    tlc: Option<String>,
    origin: Option<ExprId>,
    /// The node inside `origin` whose evaluation failed, where a library
    /// operator wrapped the error of its argument.
    innermost: Option<ExprId>,
    /// Whether TLC raises this as an `EvalException` (not wrapped by a Java
    /// override) rather than as a `TLCRuntimeException`.
    eval_exception: bool,
    exception_kind: Option<ExceptionKind>,
    refusal: Refusal,
    /// Only the evaluation stack guard sets this. As its error unwinds,
    /// retain which lazy arguments actually demanded the stack.
    depth_path: Option<Vec<(dive_ir::DefId, ExprId)>>,
    interruption: Option<crate::host::Interrupted>,
    /// Original typed cause of a built-in Java-override wrapper. Rendered
    /// message text, including apparent tool frames, grants no provenance.
    override_cause: Option<(dive_ir::StdOp, Ec)>,
    value_method: Option<ValueMethodFailure>,
    receiver: Option<dive_value::ReceiverFailure>,
    /// See [`EvalError::is_in_lazy_elements`].
    lazy_elements: bool,
    /// See [`EvalError::is_not_enumerable`].
    not_enumerable: bool,
    /// See [`EvalError::opened_by`].
    opened: Option<EvalError>,
    /// See [`EvalError::cause`].
    cause: Option<dive_value::Cause>,
}

const ANALYSIS_ONLY: &str = "analysis-only binder has no runtime value";

/// An evaluation error: its class, TLC's code and message, and the node it was
/// raised at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalError(Box<Inner>);

impl EvalError {
    fn make(class: ErrorClass, ec: Ec, message: String, eval_exception: bool) -> Self {
        Self(Box::new(Inner {
            class,
            ec,
            message,
            tlc: None,
            origin: None,
            innermost: None,
            eval_exception,
            exception_kind: None,
            refusal: Refusal::Other,
            depth_path: None,
            interruption: None,
            override_cause: None,
            value_method: None,
            receiver: None,
            lazy_elements: false,
            not_enumerable: false,
            opened: None,
            cause: None,
        }))
    }

    /// A `GENERAL` evaluation error with TLC's message, as `Assert.fail(msg)`
    /// raises it.
    #[must_use]
    pub fn general(message: impl Into<String>) -> Self {
        let mut error = Self::make(ErrorClass::Eval, Ec::General, message.into(), false);
        error.0.exception_kind = Some(ExceptionKind::ToolRuntime);
        error
    }

    /// [`Self::general`] for a set TLC cannot enumerate.
    pub(crate) fn unenumerable(message: impl Into<String>) -> Self {
        let mut error = Self::general(message);
        error.0.not_enumerable = true;
        error
    }

    /// Whether this is TLC's failure to enumerate a set, whatever its text
    /// quotes from the specification.
    ///
    /// ```
    /// use dive_eval::EvalError;
    /// assert!(!EvalError::general("Nat is not enumerable").is_not_enumerable());
    /// ```
    #[must_use]
    pub fn is_not_enumerable(&self) -> bool {
        self.0.not_enumerable
    }

    /// An evaluation error with a specific code, as `Assert.fail(EC, params)`
    /// raises it (a `TLCRuntimeException`).
    #[must_use]
    pub fn coded(ec: Ec, message: impl Into<String>) -> Self {
        let mut error = Self::make(ErrorClass::Eval, ec, message.into(), false);
        error.0.exception_kind = Some(ExceptionKind::ToolRuntime);
        error
    }

    /// `TLC_EXPECTED_VALUE`: the value at `place` is not a Boolean.
    ///
    /// ```
    /// use dive_eval::EvalError;
    /// let error = EvalError::not_boolean("line 3, col 8 to line 3, col 10 of module M");
    /// assert!(error.message().starts_with("Expected TRUE or FALSE, but found another value."));
    /// ```
    #[must_use]
    pub fn not_boolean(place: impl std::fmt::Display) -> Self {
        Self::coded(
            Ec::ExpectedValue,
            format!("Expected TRUE or FALSE, but found another value. {place}"),
        )
        .with_tlc_text(format!(
            "TLC expected a boolean value, but did not find one. {place}"
        ))
    }

    /// The expression at `place`, met while computing `what`, is not a
    /// Boolean. TLC prints its value in some cases (`found`).
    pub(crate) fn not_boolean_in(what: &str, found: Option<&str>, place: &str) -> Self {
        let (ec, is, tlc) = match found {
            Some(value) => (
                Ec::ExpectedExpressionInComputing,
                format!("but instead it is {value}."),
                format!("but instead found {value}."),
            ),
            None => (
                Ec::ExpectedExpressionInComputing2,
                "but it is not.".to_owned(),
                "but didn't find one.".to_owned(),
            ),
        };
        Self::coded(
            ec,
            format!("In computing {what}, an expression should be TRUE or FALSE,\n{is}\n{place}"),
        )
        .with_tlc_text(format!(
            "In computing {what}, TLC expected a boolean expression,\n{tlc}\n{place}"
        ))
    }

    /// [`Self::not_boolean_in`] for `Init`, which TLC raises as `GENERAL`.
    pub(crate) fn not_boolean_in_init(found: &str, place: &str) -> Self {
        let mut error = Self::not_boolean_in("initial states", Some(found), place);
        error.0.ec = Ec::General;
        error
    }

    /// An evaluation error raised by a module as an `EvalException`: a Java
    /// override passes it through unwrapped.
    #[must_use]
    pub fn eval_exception(ec: Ec, message: impl Into<String>) -> Self {
        let mut error = Self::make(ErrorClass::Eval, ec, message.into(), true);
        error.0.exception_kind = Some(ExceptionKind::EvalException);
        error
    }

    /// Observed constructor provenance. Unclassified value-method errors have
    /// no such authority, even if their code or message resembles a tool error.
    #[must_use]
    pub fn exception_kind(&self) -> Option<ExceptionKind> {
        self.0.exception_kind
    }

    /// The actual value-method catch, independent of numeric codes or text.
    #[must_use]
    pub fn value_method(&self) -> Option<ValueMethodFailure> {
        self.0.value_method
    }

    pub(crate) fn qualify_receiver(mut self, owner: Option<&dive_value::ReceiverDomain>) -> Self {
        let Some(failure) = self.0.receiver.take() else {
            return self;
        };
        let Some((node, diagnostic)) = owner.and_then(|owner| owner.recover(failure)) else {
            return self;
        };
        let method = match failure.method() {
            dive_value::ReceiverMethod::TupleEquals => ValueMethod::TupleEquals,
            dive_value::ReceiverMethod::RecordEquals => ValueMethod::RecordEquals,
        };
        self.in_value_method(method, ExprId(node), diagnostic.then_some(ExprId(node)))
    }

    pub(crate) fn in_value_method(
        mut self,
        method: ValueMethod,
        constructor: ExprId,
        source: Option<ExprId>,
    ) -> Self {
        // Unsupported operations, host stops and internal errors are never
        // promoted to a TLC exception by a receiver's source location.
        if self.is_eval()
            && self
                .0
                .value_method
                .is_none_or(|failure| failure.source.is_none())
        {
            self.0.value_method = Some(ValueMethodFailure {
                method,
                constructor,
                source,
            });
        }
        self
    }

    /// Constructs the actual native wrapper without recovering its cause from
    /// presentation text. Only the evaluator's native dispatch uses this path.
    pub(crate) fn wrapped_override(operator: dive_ir::StdOp, tlc: String, cause: &Self) -> Self {
        let mut error = Self::failed_operator(operator, tlc, cause);
        error.0.override_cause = Some((operator, cause.ec()));
        error.0.lazy_elements = cause.0.lazy_elements;
        error.0.not_enumerable = cause.0.not_enumerable;
        error.0.cause = cause.0.cause;
        error
    }

    /// The failure `cause` of a library operator, for which TLC says `tlc`: it
    /// names the operator's Java method.
    pub(crate) fn failed_operator(operator: dive_ir::StdOp, tlc: String, cause: &Self) -> Self {
        Self::coded(
            Ec::JavaMethodOverride,
            format!(
                "Evaluating {} failed.\n{}",
                operator_name(operator),
                cause.message()
            ),
        )
        .with_tlc_text(tlc)
        .inside(cause)
    }

    /// This error, raised where `cause` was.
    fn inside(mut self, cause: &Self) -> Self {
        self.0.innermost = cause.innermost();
        self
    }

    /// This error, for which TLC says `text`.
    pub(crate) fn with_tlc_text(mut self, text: String) -> Self {
        self.0.tlc = Some(text);
        self
    }

    /// This error of an open comparison, standing for the failure of a later
    /// conjunct (D-062): no other operand decides past it, as none decides
    /// past that failure.
    pub(crate) fn failing(mut self) -> Self {
        self.0.refusal = Refusal::Failure;
        self
    }

    /// This error of an open expression, which gives a Boolean under every
    /// reading if `boolean`. A connective of such operands and of operands
    /// with a value gives one too.
    pub(crate) fn boolean(mut self, boolean: bool) -> Self {
        match self.0.refusal {
            Refusal::Other | Refusal::Value if boolean => self.0.refusal = Refusal::Boolean,
            Refusal::Boolean | Refusal::Value if !boolean => self.0.refusal = Refusal::Other,
            _ => {}
        }
        self
    }

    /// Whether the open expression gives a Boolean under every reading.
    pub(crate) fn is_boolean(&self) -> bool {
        self.0.refusal == Refusal::Boolean
    }

    /// This error of an open expression that gives a value under every reading,
    /// always a Boolean if `boolean`.
    pub(crate) fn valued(self, boolean: bool) -> Self {
        let mut error = self.boolean(boolean);
        if !boolean && error.0.refusal == Refusal::Other {
            error.0.refusal = Refusal::Value;
        }
        error
    }

    /// This error of an expression that must give a Boolean: it stands for a
    /// failure if a reading may give another value.
    pub(crate) fn must_be_boolean(self) -> Self {
        if self.0.refusal == Refusal::Value {
            self.failing()
        } else {
            self
        }
    }

    /// This error of one part of an expression, which says nothing about the
    /// parts that were not evaluated.
    pub(crate) fn of_part(self) -> Self {
        self.boolean(false)
    }

    /// This undecided refusal of a result that combines `first` with other
    /// open comparisons.
    pub(crate) fn opened_by(mut self, first: Self) -> Self {
        self.0.opened = Some(first.first_opened());
        self
    }

    /// The error of the first open comparison that this error combines, else
    /// this error.
    pub(crate) fn first_opened(mut self) -> Self {
        self.0.opened.take().unwrap_or(self)
    }

    /// Whether this error stands for a later conjunct's failure
    /// ([`Self::failing`]) or for a possible one ([`Self::unproven`]).
    pub(crate) fn is_failing(&self) -> bool {
        matches!(self.0.refusal, Refusal::Failure | Refusal::PossibleFailure)
    }

    /// This error of an open expression that may fail under a reading, as
    /// nothing proves that it does not. No other operand decides past it.
    pub(crate) fn unproven(mut self) -> Self {
        self.0.refusal = Refusal::PossibleFailure;
        self
    }

    /// Whether this is the error of a possible failure ([`Self::unproven`]).
    pub(crate) fn is_unproven(&self) -> bool {
        self.0.refusal == Refusal::PossibleFailure
    }

    /// This error where another operand may decide. A possible failure is then
    /// a refusal: the whole may have a value.
    pub(crate) fn beside_others(self) -> Self {
        if self.is_unproven() {
            crate::eq3::undecided_after(&self).unproven()
        } else {
            self
        }
    }

    /// This error, made by the rule `cause`.
    ///
    /// ```
    /// use dive_eval::EvalError;
    /// use dive_value::Cause;
    /// let e = EvalError::general("no order").caused_by(Cause::NoOrder);
    /// assert_eq!(e.cause(), Some(Cause::NoOrder));
    /// assert_eq!(EvalError::general("no order").cause(), None);
    /// ```
    #[must_use]
    pub fn caused_by(mut self, cause: dive_value::Cause) -> Self {
        self.0.cause = Some(cause);
        self
    }

    /// The rule that made this error, whatever its text says. A library
    /// operator's wrapper keeps it.
    #[must_use]
    pub fn cause(&self) -> Option<dive_value::Cause> {
        self.0.cause
    }

    /// The original operator and error code retained by native wrapping.
    ///
    /// An error made with [`Self::coded`] has no such provenance, even when
    /// its message contains the same method text and nested tool frames.
    ///
    /// ```
    /// use dive_eval::{Ec, EvalError};
    /// let error = EvalError::coded(Ec::JavaMethodOverride, "nested tool text");
    /// assert_eq!(error.override_cause(), None);
    /// ```
    #[must_use]
    pub fn override_cause(&self) -> Option<(dive_ir::StdOp, Ec)> {
        self.0.override_cause
    }

    /// An explicit refusal: dive does not implement `feature` exactly.
    #[must_use]
    pub fn unsupported(feature: impl Into<String>) -> Self {
        let feature = feature.into();
        Self::make(ErrorClass::Unsupported, Ec::General, feature, false)
    }

    /// The refusal raised when evaluation forces a static-analysis binder,
    /// which has no runtime value. See [`Self::is_analysis_only`].
    #[must_use]
    pub fn analysis_only() -> Self {
        let mut error = Self::unsupported(ANALYSIS_ONLY);
        error.0.refusal = Refusal::AnalysisOnly;
        error
    }

    /// The refusal of a function stored inside another value that cannot be
    /// computed there, where TLC would leave it uncomputed.
    pub(crate) fn stored_function(cause: &str) -> Self {
        let mut error = Self::unsupported(format!(
            "a lazily evaluated function (TLC's FcnLambdaValue) stored inside another value, which TLC would not compute here (computing it fails: {cause})"
        ));
        error.0.refusal = Refusal::StoredFunction;
        error
    }

    /// Whether this is the [`Self::stored_function`] refusal.
    pub(crate) fn is_stored_function(&self) -> bool {
        self.0.refusal == Refusal::StoredFunction
    }

    /// Records whether the error is one of [`Self::is_in_lazy_elements`].
    pub(crate) fn in_lazy_elements(mut self, raised: bool) -> Self {
        self.0.lazy_elements = raised && self.is_eval();
        self
    }

    /// Whether the error comes from comparing the elements of a lazy set
    /// (`S \cap T`, `S \cup T`, `S \ T`, `UNION S` or a filter), or of a value
    /// that holds one. TLC computes those elements only where it needs them, so
    /// it may not raise the error at all.
    #[must_use]
    pub fn is_in_lazy_elements(&self) -> bool {
        self.0.lazy_elements
    }

    /// Whether this is the [`Self::analysis_only`] refusal: the evaluated
    /// expression depends on a static-analysis binder. Planners use it to
    /// keep such an argument lazy instead of freezing a value.
    #[must_use]
    pub fn is_analysis_only(&self) -> bool {
        self.0.refusal == Refusal::AnalysisOnly
    }

    /// Cooperative host control flow. The driver retains the stop evidence.
    #[must_use]
    pub fn interrupted(interruption: crate::host::Interrupted) -> Self {
        let mut error = Self::make(
            ErrorClass::Interrupted,
            Ec::General,
            "host interrupted evaluation".into(),
            false,
        );
        error.0.interruption = Some(interruption);
        error
    }

    /// The typed host interruption, including its opaque driver identity.
    #[must_use]
    pub fn interruption(&self) -> Option<crate::host::Interrupted> {
        self.0.interruption
    }

    /// A resource limit.
    #[must_use]
    pub fn resource_limit(message: impl Into<String>) -> Self {
        Self::make(
            ErrorClass::ResourceLimit,
            Ec::General,
            message.into(),
            false,
        )
    }

    pub(crate) fn depth_limit(message: String) -> Self {
        let mut error = Self::resource_limit(message);
        error.0.depth_path = Some(Vec::new());
        error
    }

    pub(crate) fn forcing(mut self, caller: dive_ir::DefId, arg: ExprId) -> Self {
        if let Some(path) = &mut self.0.depth_path {
            path.push((caller, arg));
        }
        self
    }

    pub(crate) fn depth_path(&self) -> Option<&[(dive_ir::DefId, ExprId)]> {
        self.0.depth_path.as_deref()
    }

    /// An internal error (a bug in dive), with enough context to reproduce it.
    #[must_use]
    pub fn bug(message: impl Into<String>) -> Self {
        Self::make(ErrorClass::Bug, Ec::General, message.into(), false)
    }

    /// Attaches the node the error was raised at, unless one is already set.
    #[must_use]
    pub fn at(mut self, origin: ExprId) -> Self {
        if self.0.origin.is_none() {
            self.0.origin = Some(origin);
        }
        self
    }

    /// The class.
    #[must_use]
    pub fn class(&self) -> ErrorClass {
        self.0.class
    }

    /// TLC's error code (meaningful for [`ErrorClass::Eval`]).
    #[must_use]
    pub fn ec(&self) -> Ec {
        self.0.ec
    }

    /// The message: the text for an evaluation error, the feature for a
    /// refusal. It is TLC's text, except where that names a Java method, a Java
    /// class, a nested `-tool` message or what TLC expected
    /// ([`Self::tlc_text`]).
    #[must_use]
    pub fn message(&self) -> &str {
        &self.0.message
    }

    /// The text TLC prints for this error with `-tool`, for a comparison with
    /// its output. A report prints [`Self::message`].
    #[must_use]
    pub fn tlc_text(&self) -> &str {
        self.0.tlc.as_ref().unwrap_or(&self.0.message)
    }

    /// The node the error was raised at.
    #[must_use]
    pub fn origin(&self) -> Option<ExprId> {
        self.0.origin
    }

    /// The innermost node known to have failed: [`Self::origin`], or a node
    /// inside it when a library operator failed on an argument it evaluated.
    #[must_use]
    pub fn innermost(&self) -> Option<ExprId> {
        self.0.innermost.or(self.0.origin)
    }

    /// Whether this is an evaluation error TLC also raises.
    #[must_use]
    pub fn is_eval(&self) -> bool {
        self.0.class == ErrorClass::Eval
    }

    /// Whether this is the refusal of `ENABLED <<A>>_v` where `A` leaves a
    /// primed variable that `v` reads free and the subscript's shape does not
    /// decide it (#1895, D-060).
    #[must_use]
    pub fn is_free_primes(&self) -> bool {
        self.0.class == ErrorClass::Unsupported && self.0.message.starts_with(FREE_PRIMES)
    }

    /// Whether this is a refusal of `ENABLED` in an instance that renames
    /// variables (D-081).
    #[must_use]
    pub fn is_renamed_enabled(&self) -> bool {
        self.0.class == ErrorClass::Unsupported && self.0.message.contains(RENAMED_ENABLED)
    }

    /// The default profile's refusal of `ENABLED <<A>>_v` with a free primed
    /// variable `v` reads, at the subscript's location.
    #[must_use]
    pub(crate) fn free_primes(location: &str) -> Self {
        Self::unsupported(format!(
            "{FREE_PRIMES}, and v is not that variable or a tuple containing it ({location})"
        ))
    }

    /// The `--compat=tlc` refusal of a fairness or temporal
    /// `ENABLED <<A>>_v` with a free primed variable `v` reads, where TLC
    /// stops with its WF/SF-specific error.
    #[must_use]
    pub(crate) fn free_primes_compat(location: &str) -> Self {
        Self::unsupported(format!(
            "{FREE_PRIMES} (--compat=tlc: TLC reports an error here) ({location})"
        ))
    }

    /// The identifier a `TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR` error names.
    pub(crate) fn undefined_identifier(&self) -> Option<&str> {
        if self.0.ec != Ec::UndefinedOrNoOperator {
            return None;
        }
        let rest = self.0.message.strip_prefix(UNDEFINED_PREFIX)?;
        rest.find(UNDEFINED_SUFFIX).map(|end| &rest[..end])
    }

    /// Whether this is the refusal at dive's own enumeration cap (#1684): an
    /// implementation limit, which a caller that re-evaluates later (as the
    /// binder does for a failed start-up evaluation) may treat like an
    /// evaluation error rather than as final.
    #[must_use]
    pub fn is_enumeration_cap(&self) -> bool {
        self.0.class == ErrorClass::Unsupported
            && (self.0.message.starts_with(ENUMERATION_CAP)
                || self.0.message.starts_with(MEMORY_CAP)
                || self.0.message.starts_with(PAST_SET_LIMIT))
    }

    /// This evaluation error of a filter's predicate on an element after the
    /// first 1,000,000 of the set. TLC stops at that size, and the core may
    /// answer without the element (D-082), so it decides nothing: it is a
    /// refusal that keeps the error.
    #[must_use]
    pub(crate) fn past_set_limit(mut self) -> Self {
        if self.is_eval() {
            self.0.class = ErrorClass::Unsupported;
            self.0.message.insert_str(0, PAST_SET_LIMIT);
            if let Some(tlc) = &mut self.0.tlc {
                tlc.insert_str(0, PAST_SET_LIMIT);
            }
        }
        self
    }

    /// This error and its rendered `message` as an `ASSUME` reports them:
    /// with the evaluation error that a refusal for an element past TLC's set
    /// limit keeps. TLC ends an `ASSUME` with an error at that limit too.
    #[must_use]
    pub fn in_assumption(&self, message: String) -> (Self, String) {
        let mut error = self.clone();
        let Some(kept) = self.0.message.strip_prefix(PAST_SET_LIMIT) else {
            return (error, message);
        };
        kept.clone_into(&mut error.0.message);
        if let Some(tlc) = &mut error.0.tlc
            && let Some(kept) = tlc.strip_prefix(PAST_SET_LIMIT).map(str::to_owned)
        {
            *tlc = kept;
        }
        error.0.class = ErrorClass::Eval;
        (error, message.replacen(PAST_SET_LIMIT, "", 1))
    }

    /// Whether TLC raises this error as an `EvalException` rather than as a
    /// `TLCRuntimeException` (`Assert.fail`). Some of TLC's messages depend
    /// on it (`SpecProcessor.processConstantDefns`).
    #[must_use]
    pub fn is_eval_exception(&self) -> bool {
        self.0.eval_exception
    }

    /// This error of the condition of a filter TLC keeps lazy, in a test
    /// whether a value is an element: `SetPredValue.member` raises a general
    /// error in place of an `EvalException`. The text keeps the cause.
    pub(crate) fn in_membership(&self) -> Self {
        let say = |cause: &str| {
            format!(
                "Cannot decide if a value is an element of a set {{x \\in S : P}}, because P fails for it:\n{cause}"
            )
        };
        let mut error = Self::general(say(&self.0.message));
        error.0.tlc = self.0.tlc.as_deref().map(say);
        match self.0.origin {
            Some(origin) => error.at(origin),
            None => error,
        }
    }

    /// Whether a Java override would pass the error through unchanged
    /// (TLC's `EvalException`), rather than wrapping it in
    /// `TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE`.
    #[must_use]
    pub(crate) fn passes_override(&self) -> bool {
        // An `unspecified-value` error is about the operator's argument, not
        // a failure of the operator's Java method (ADR 0172).
        self.0.eval_exception
            || self.0.class != ErrorClass::Eval
            || self.0.message.starts_with("unspecified-value: ")
    }

    /// The error as TLC prints it nested in another `-tool` message: the bare
    /// message for `GENERAL`, or the message wrapped in its own
    /// `@!@!@STARTMSG code:0 @!@!@` block. For a comparison with TLC's output,
    /// never for a report.
    #[must_use]
    pub fn tool_text(&self) -> String {
        match self.0.ec {
            Ec::General => self.tlc_text().to_owned(),
            ec => format!(
                "@!@!@STARTMSG {}:0 @!@!@\n{}\n@!@!@ENDMSG {} @!@!@",
                ec.code(),
                self.tlc_text(),
                ec.code()
            ),
        }
    }
}

/// `op` as a specification writes it.
pub(crate) fn operator_name(op: dive_ir::StdOp) -> &'static str {
    match op.name() {
        "-." => "-",
        name => name,
    }
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0.class {
            ErrorClass::Eval => write!(
                f,
                "{} ({}): {}",
                self.0.ec.name(),
                self.0.ec.code(),
                self.0.message
            ),
            ErrorClass::Interrupted => write!(f, "evaluation interrupted by its host"),
            ErrorClass::Unsupported => write!(f, "unsupported: {}", self.0.message),
            ErrorClass::ResourceLimit => write!(f, "resource limit: {}", self.0.message),
            ErrorClass::Bug => write!(f, "internal error: {}", self.0.message),
        }
    }
}

impl std::error::Error for EvalError {}

#[derive(Debug)]
struct Stashed {
    receipt: Option<u32>,
    error: EvalError,
}

thread_local! {
    /// A deferred provider's error, recovered only by the matching transport.
    static STASH: std::cell::RefCell<Option<Stashed>> = const { std::cell::RefCell::new(None) };
}

// Process uniqueness is necessary: a ValueError can cross a worker boundary.
// Zero marks exhausted identity space, never a receipt. Interruption and actual
// evaluator exceptions take this cold path; successful evaluation does not.
static NEXT_RECEIPT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(1);

fn receipt(counter: &std::sync::atomic::AtomicU32) -> Option<u32> {
    use std::sync::atomic::Ordering;
    counter
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
            (next != 0).then(|| next.checked_add(1).unwrap_or(0))
        })
        .ok()
}

/// Passes an evaluation error through `dive-value` (which only knows
/// [`ValueError`]), so that [`EvalError::from`] can recover it intact.
pub(crate) fn stash(error: EvalError) -> ValueError {
    stash_with_counter(error, &NEXT_RECEIPT)
}

fn stash_with_counter(error: EvalError, counter: &std::sync::atomic::AtomicU32) -> ValueError {
    let (error, receipt) = if matches!(error.class(), ErrorClass::Interrupted | ErrorClass::Eval) {
        match receipt(counter) {
            Some(receipt) => (error, Some(receipt)),
            None => (
                EvalError::bug("deferred evaluator receipt identity space exhausted"),
                None,
            ),
        }
    } else {
        (error, None)
    };
    let kind = match (error.class(), error.ec(), receipt) {
        (ErrorClass::Interrupted, _, Some(receipt)) => ErrorKind::Interrupted { receipt },
        (_, _, Some(receipt)) => ErrorKind::DeferredError { receipt },
        (ErrorClass::Eval, Ec::General, _) => ErrorKind::NotEnumerable,
        (ErrorClass::Eval, _, _) => ErrorKind::Argument,
        _ => ErrorKind::DiveLimit,
    };
    let value_error = ValueError::new(kind, error.message().to_owned());
    STASH.with(|stash| *stash.borrow_mut() = Some(Stashed { receipt, error }));
    value_error
}

/// The refusal for dive's enumeration cap: `message`, the set and its size,
/// on one line after the name of the limit.
/// How every refusal at dive's enumeration cap begins.
const ENUMERATION_CAP: &str = "a set larger than dive's enumeration limit of ";

/// How every refusal of a set for its memory begins.
const MEMORY_CAP: &str = "a set too large for the memory limit: ";

/// How a refusal for an error past TLC's set limit begins
/// ([`EvalError::past_set_limit`]).
const PAST_SET_LIMIT: &str =
    "a filter of more than 1000000 elements whose predicate fails on a later one: ";

/// The text around the name in `TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`.
pub(crate) const UNDEFINED_PREFIX: &str = "In evaluation, the identifier ";
pub(crate) const UNDEFINED_SUFFIX: &str = " is either undefined or not an operator.\n";

const RENAMED_ENABLED: &str = "INSTANCE that renames variables";
const FREE_PRIMES: &str =
    "ENABLED <<A>>_v where A leaves a primed variable that v reads unspecified";

fn enumeration_cap(error: &ValueError) -> String {
    let message = error
        .message()
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    if error.is_memory_cap() {
        return format!("{MEMORY_CAP}{message}");
    }
    format!(
        "{ENUMERATION_CAP}{} elements: {message}",
        dive_value::MAX_ENUMERATION
    )
}

impl From<ValueError> for EvalError {
    fn from(error: ValueError) -> Self {
        let receiver = error.receiver_failure();
        let mut raised = Self::from_value_error(&error);
        raised.0.receiver = receiver;
        raised
    }
}

impl EvalError {
    fn from_value_error(error: &ValueError) -> Self {
        if error.kind() == ErrorKind::Unsupported {
            return Self::unsupported(error.message().to_owned());
        }
        // dive's enumeration cap is an implementation limit, never a TLA+
        // verdict: it refuses by name wherever it is reached (#1684).
        if error.is_enumeration_cap() {
            return Self::unsupported(enumeration_cap(error));
        }
        if let ErrorKind::Interrupted { receipt } | ErrorKind::DeferredError { receipt } =
            error.kind()
        {
            let interruption = matches!(error.kind(), ErrorKind::Interrupted { .. });
            return STASH
                .with(|stash| {
                    let mut stash = stash.borrow_mut();
                    if stash.as_ref().is_some_and(|pending| {
                        pending.receipt == Some(receipt)
                            && if interruption {
                                pending.error.class() == ErrorClass::Interrupted
                            } else {
                                pending.error.class() == ErrorClass::Eval
                            }
                    }) {
                        stash.take().map(|pending| pending.error)
                    } else {
                        None
                    }
                })
                .unwrap_or_else(|| {
                    Self::bug("value-layer error has no matching typed evaluator receipt")
                });
        }
        let recovered = STASH.with(|stash| {
            let mut stash = stash.borrow_mut();
            // An ordinary value error cannot consume a pending interruption,
            // even when its text happens to equal the provider's message.
            if stash
                .as_ref()
                .is_some_and(|pending| pending.receipt.is_some())
            {
                return None;
            }
            stash.take().map(|pending| pending.error)
        });
        if let Some(stashed) = recovered
            && stashed.message() == error.message()
        {
            return stashed;
        }
        match error.kind() {
            ErrorKind::DiveLimit => Self::resource_limit(error.message().to_owned()),
            kind => {
                let ec = Ec::from_code(kind.tlc_code());
                // Preserve the existing TLC module/override wrapping contract.
                let eval_exception = ec != Ec::General
                    && !error
                        .message()
                        .starts_with("Overflow when computing the number of elements");
                let mut raised = Self::make(
                    ErrorClass::Eval,
                    ec,
                    error.message().to_owned(),
                    eval_exception,
                );
                // This typed integer operation is Naturals/Integers.Divide's
                // actual EvalException, not a code/message-based projection
                // of an arbitrary value method's replay behavior.
                if kind == ErrorKind::DivisionByZero {
                    raised.0.exception_kind = Some(ExceptionKind::EvalException);
                }
                raised
            }
        }
    }
}

/// Result alias for evaluation.
pub type Result<T, E = EvalError> = std::result::Result<T, E>;

#[cfg(test)]
#[allow(clippy::expect_used, reason = "typed interruption transport controls")]
mod interruption_transport {
    use super::*;
    use crate::Interrupted;

    #[test]
    fn only_the_depth_guard_can_request_a_lazy_argument_retry() {
        let d = dive_ir::DefId(1);
        let expr = ExprId(2);
        let depth = EvalError::depth_limit("evaluation nested too deeply".into());
        let other = EvalError::resource_limit(depth.message());
        let stop = EvalError::interrupted(Interrupted::new(9));
        assert_eq!(depth.forcing(d, expr).depth_path(), Some(&[(d, expr)][..]));
        assert_eq!(other.forcing(d, expr).depth_path(), None);
        let stopped = stop.forcing(d, expr);
        assert_eq!(stopped.depth_path(), None);
        assert_eq!(stopped.interruption(), Some(Interrupted::new(9)));
    }

    #[test]
    fn generic_exception_provenance_requires_typed_transport_not_message_resemblance() {
        let actual = EvalError::general("same presentation");
        assert_eq!(actual.exception_kind(), Some(ExceptionKind::ToolRuntime));
        let transported = stash(actual.clone());
        let ordinary = ValueError::new(ErrorKind::NotEnumerable, actual.message());
        assert_eq!(EvalError::from(ordinary).exception_kind(), None);
        assert_eq!(EvalError::from(transported), actual);
        let module = EvalError::eval_exception(Ec::AssertFailed, "actual assertion");
        assert_eq!(
            EvalError::from(stash(module)).exception_kind(),
            Some(ExceptionKind::EvalException)
        );
    }

    #[test]
    fn stale_receipts_and_ordinary_errors_do_not_consume_another_interruption() {
        let stale = stash(EvalError::interrupted(Interrupted::new(10)));
        let current = stash(EvalError::interrupted(Interrupted::new(20)));
        assert_ne!(stale.kind(), current.kind());
        assert_eq!(EvalError::from(stale).class(), ErrorClass::Bug);
        let ordinary = ValueError::new(ErrorKind::Argument, "host interrupted evaluation");
        assert_eq!(EvalError::from(ordinary).class(), ErrorClass::Eval);
        let duplicate = current.clone();
        let recovered = EvalError::from(current);
        assert_eq!(recovered.interruption(), Some(Interrupted::new(20)));
        assert_eq!(EvalError::from(duplicate).class(), ErrorClass::Bug);
    }

    #[test]
    fn transport_to_another_thread_fails_closed_without_consuming_either_owner() {
        let original = stash(EvalError::interrupted(Interrupted::new(10)));
        let moved = original.clone();
        std::thread::spawn(move || {
            let local = stash(EvalError::interrupted(Interrupted::new(20)));
            assert_ne!(moved.kind(), local.kind());
            assert_eq!(EvalError::from(moved).class(), ErrorClass::Bug);
            assert_eq!(
                EvalError::from(local).interruption(),
                Some(Interrupted::new(20))
            );
        })
        .join()
        .expect("worker");
        assert_eq!(
            EvalError::from(original).interruption(),
            Some(Interrupted::new(10))
        );
    }

    #[test]
    fn receipt_ids_never_wrap_or_reuse_and_transport_layout_stays_small() {
        let counter = std::sync::atomic::AtomicU32::new(u32::MAX - 1);
        assert_eq!(receipt(&counter), Some(u32::MAX - 1));
        assert_eq!(receipt(&counter), Some(u32::MAX));
        assert_eq!(receipt(&counter), None);
        assert_eq!(receipt(&counter), None);
        let exhausted = stash_with_counter(EvalError::interrupted(Interrupted::new(10)), &counter);
        assert_eq!(EvalError::from(exhausted).class(), ErrorClass::Bug);
        #[cfg(target_pointer_width = "64")]
        {
            // Receiver diagnostics live in the rare boxed error payload;
            // successful Result slots shrink rather than carrying those facts.
            assert_eq!(std::mem::size_of::<ValueError>(), 16);
            assert_eq!(std::mem::size_of::<ErrorKind>(), 8);
        }
    }
}

#[cfg(test)]
mod native_cause_transport {
    use super::*;
    use dive_ir::StdOp;

    fn wrapped() -> EvalError {
        EvalError::wrapped_override(
            StdOp::FiniteSetsCardinality,
            "original wrapper text".to_owned(),
            &EvalError::coded(Ec::Overflow, "original size overflow"),
        )
    }

    #[test]
    fn native_origin_survives_clone_and_real_receipt_but_not_rendered_forgery() {
        let original = wrapped().at(ExprId(7));
        assert_eq!(
            original.clone().override_cause(),
            Some((StdOp::FiniteSetsCardinality, Ec::Overflow))
        );
        let forged = EvalError::coded(Ec::JavaMethodOverride, original.message());
        assert_eq!(forged.override_cause(), None);
        let transported = stash(original.clone());
        assert!(matches!(
            transported.kind(),
            ErrorKind::DeferredError { .. }
        ));
        let text_forgery = ValueError::new(ErrorKind::Argument, original.message());
        assert_eq!(EvalError::from(text_forgery).override_cause(), None);
        let duplicate = transported.clone();
        assert_eq!(EvalError::from(transported), original);
        assert_eq!(EvalError::from(duplicate).class(), ErrorClass::Bug);
    }

    #[test]
    fn native_receipts_do_not_cross_threads_or_exhaust_into_a_verdict()
    -> Result<(), Box<dyn std::error::Error>> {
        let value = stash(wrapped());
        let moved = value.clone();
        std::thread::spawn(move || {
            assert_eq!(EvalError::from(moved).class(), ErrorClass::Bug);
        })
        .join()
        .map_err(|_| "worker failed")?;
        assert!(EvalError::from(value).override_cause().is_some());
        let exhausted = std::sync::atomic::AtomicU32::new(0);
        assert_eq!(
            EvalError::from(stash_with_counter(wrapped(), &exhausted)).class(),
            ErrorClass::Bug
        );
        Ok(())
    }
}
