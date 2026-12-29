//! The input document of the symbolic safety engine.
//!
//! [`SymbolicInput`] is one bound finite safety question: the lowered
//! specification, the values of its constants, and the expressions the
//! configuration names as `INIT`, `NEXT`, `INVARIANT` and `CONSTRAINT`.
//! `dive_api::symbolic::export` builds it from an analyzed specification and a
//! model configuration, and re-exports these types at the same paths.
//!
//! The JSON form (`serde`) is the interchange format. Object keys are written
//! in sorted order. The format is private to one checkout and may change
//! before dive 0.3.

use std::collections::BTreeMap;
use std::sync::Arc;

use serde::{Deserialize, Serialize};

pub use dive_ir::{DefId, ExprId, Ir};

/// Which document to build. The JSON form is the document's `format` string.
///
/// ```
/// use dive_symbolic::input::InputFormat;
///
/// assert_eq!(
///     serde_json::to_string(&InputFormat::Safety)?,
///     "\"dive-symbolic-input-v3\""
/// );
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum InputFormat {
    /// Invariants and deadlock of a fully bound model.
    #[serde(rename = "dive-symbolic-input-v3")]
    Safety,
    /// The orbit-proof question: constants may stay unbound and the
    /// configured `[][A]_v` properties are exported as
    /// [`SymbolicInput::step_properties`].
    #[serde(rename = "dive-orbit-proof-input-v2")]
    OrbitProof,
}

/// The semantic profile of a check: TLC's (`--compat=tlc`) or dive's
/// default. The JSON form is `"tlc"` or `"dive"`, the spelling of Core's
/// `options.profile`.
///
/// ```
/// use dive_symbolic::input::Profile;
///
/// assert_eq!(serde_json::to_string(&Profile::Tlc)?, "\"tlc\"");
/// assert_eq!(serde_json::to_string(&Profile::Default)?, "\"dive\"");
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Profile {
    /// TLC's profile.
    #[serde(rename = "tlc")]
    Tlc,
    /// dive's default profile.
    #[serde(rename = "dive")]
    Default,
}

impl Profile {
    /// The JSON spelling, `"tlc"` or `"dive"`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tlc => "tlc",
            Self::Default => "dive",
        }
    }
}

/// A configured name and the expression it denotes, written `[name, expr]`.
///
/// ```
/// use dive_symbolic::input::{ExprId, NamedExpr};
///
/// let named = NamedExpr { name: "TypeOK".into(), expr: ExprId(7) };
/// assert_eq!(serde_json::to_string(&named)?, "[\"TypeOK\",7]");
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(from = "(String, ExprId)", into = "(String, ExprId)")]
pub struct NamedExpr {
    /// The name. An unnamed `ASSUME` has the empty name.
    pub name: String,
    /// The expression in [`SymbolicInput::ir`].
    pub expr: ExprId,
}

impl From<(String, ExprId)> for NamedExpr {
    fn from((name, expr): (String, ExprId)) -> Self {
        Self { name, expr }
    }
}

impl From<NamedExpr> for (String, ExprId) {
    fn from(named: NamedExpr) -> Self {
        (named.name, named.expr)
    }
}

/// The name of the invariant that evaluates a `VIEW`. No definition can
/// have it, and no report shows it.
pub const VIEW_OBLIGATION: &str = "the VIEW expression";

/// The value of one declared constant.
///
/// ```
/// use dive_symbolic::input::Constant;
///
/// let unbound: Constant = serde_json::from_str("{\"unbound\":\"N\"}")?;
/// assert_eq!(unbound, Constant::Unbound { unbound: "N".into() });
/// let set: Constant = serde_json::from_str("{\"set\":[1,2]}")?;
/// assert!(matches!(set, Constant::Value(_)));
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Constant {
    /// The configuration leaves the constant unassigned
    /// ([`InputFormat::OrbitProof`] only).
    Unbound {
        /// The constant's name.
        unbound: String,
    },
    /// The assigned value, in the trace value form (`{"set": [...]}`,
    /// `{"model": "a"}` and so on).
    Value(serde_json::Value),
}

/// The configured `SYMMETRY` as explicit permutations of model values.
///
/// ```
/// use dive_symbolic::input::Symmetry;
///
/// let swap = Symmetry { atoms: vec!["a".into(), "b".into()], maps: vec![vec![1, 0]] };
/// assert_eq!(
///     serde_json::to_string(&swap)?,
///     "{\"atoms\":[\"a\",\"b\"],\"maps\":[[1,0]]}"
/// );
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Symmetry {
    /// The model values the permutations move.
    pub atoms: Vec<String>,
    /// Every non-identity permutation of the group: `maps[k][i]` is the
    /// index in `atoms` of the image of `atoms[i]`.
    pub maps: Vec<Vec<usize>>,
}

/// One bound finite safety question for the symbolic engine.
///
/// Expression and definition ids index [`SymbolicInput::ir`]. Every role is a
/// plain definition body: the exporter refuses roles that capture
/// substitutions or bound parameters.
///
/// ```
/// use std::sync::Arc;
/// use dive_symbolic::input::{InputFormat, SymbolicInput};
///
/// let analysis = dive_sema::analyze_source(
///     "Flag.tla",
///     "---- MODULE Flag ----\nVARIABLE on\nInit == on = FALSE\nNext == on' = ~on\n====\n",
///     &dive_sema::Options::default(),
/// );
/// let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
/// let body = |name: &str| ir.root_def(name).map(|def| ir.def(def).body);
/// let input = SymbolicInput {
///     assumptions: Vec::new(),
///     check_deadlock: true,
///     constants: Vec::new(),
///     action_constraints: Vec::new(),
///     constraints: Vec::new(),
///     explicit_deadlock: false,
///     format: InputFormat::Safety,
///     init: body("Init").ok_or("Init")?,
///     invariants: Vec::new(),
///     next: body("Next").ok_or("Next")?,
///     overrides: Default::default(),
///     profile: dive_symbolic::input::Profile::Tlc,
///     specification: None,
///     init_properties: Vec::new(),
///     step_properties: None,
///     symmetry: None,
///     temporal: Vec::new(),
///     ir,
/// };
/// let json = serde_json::to_string(&input)?;
/// assert!(json.starts_with("{\"assumptions\":[]"));
/// assert_eq!(serde_json::from_str::<SymbolicInput>(&json)?, input);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicInput {
    /// The `ACTION_CONSTRAINT`s. A step one of them rejects is generated
    /// and its successor is checked, and the search does not go on from it.
    /// The bit-level exhaustive and bounded searches apply them without
    /// symmetry. Rechecks with them search afresh.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub action_constraints: Vec<ExprId>,
    /// The `ASSUME`s of the bound model, in declaration order.
    pub assumptions: Vec<NamedExpr>,
    /// Whether deadlock is checked, after defaults.
    pub check_deadlock: bool,
    /// One entry per declared constant, in [`Ir::consts`] order.
    pub constants: Vec<Constant>,
    /// The `CONSTRAINT` predicates.
    pub constraints: Vec<ExprId>,
    /// Whether the configuration itself says `CHECK_DEADLOCK TRUE`.
    pub explicit_deadlock: bool,
    /// Which document this is.
    pub format: InputFormat,
    /// The initial predicate.
    pub init: ExprId,
    /// The `INVARIANT`s, in configuration order.
    pub invariants: Vec<NamedExpr>,
    /// The lowered specification, standard modules included.
    #[serde(with = "sorted_ir")]
    pub ir: Arc<Ir>,
    /// The next-state action.
    pub next: ExprId,
    /// Definitions the configuration replaces by a value, in the trace value
    /// form. JSON keys are the decimal definition ids.
    #[serde(with = "overrides")]
    pub overrides: BTreeMap<DefId, serde_json::Value>,
    /// The profile the model was bound in, and the one its counterexamples
    /// replay in. Required: a document without it is refused.
    pub profile: Profile,
    /// The `SPECIFICATION` name, when the configuration uses one.
    pub specification: Option<String>,
    /// The state predicates of the configured properties that every initial
    /// state satisfies: the `Init` of a specification used as a property.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub init_properties: Vec<NamedExpr>,
    /// The configured `[][A]_v` properties as step predicates
    /// ([`InputFormat::OrbitProof`] only).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step_properties: Option<Vec<NamedExpr>>,
    /// The configured `SYMMETRY`, when there is one.
    pub symmetry: Option<Symmetry>,
    /// The temporal properties, planned by the caller.
    #[serde(skip)]
    pub temporal: Vec<crate::temporal::Property>,
}

impl SymbolicInput {
    /// A rejected step still generates a state whose invariants must be
    /// checked. A route that only reads accepted actions cannot use it.
    pub(crate) fn require_unconstrained_actions(&self) -> Result<(), crate::Error> {
        crate::error::require(
            self.action_constraints.is_empty(),
            "ACTION_CONSTRAINT outside an exhaustive symbolic, compiled or symbolic-path search without symmetry",
        )
    }
}

/// The `serde` form of a shared [`Ir`]: object keys in sorted order, the
/// form the Python worker reads. Use it with `#[serde(with = ...)]` on an
/// `Arc<Ir>` field of a document that must serialize as
/// [`SymbolicInput::ir`] does.
pub mod sorted_ir {
    use super::{Arc, Ir};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    /// Writes `ir` with sorted object keys.
    ///
    /// # Errors
    ///
    /// The serializer's error.
    pub fn serialize<S: Serializer>(ir: &Arc<Ir>, serializer: S) -> Result<S::Ok, S::Error> {
        serde_json::to_value(&**ir)
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }

    /// Reads an `Ir`.
    ///
    /// # Errors
    ///
    /// The deserializer's error.
    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Arc<Ir>, D::Error> {
        Ir::deserialize(deserializer).map(Arc::new)
    }
}

/// Writes the overrides as an object keyed by decimal definition id, in the
/// string order of those keys.
mod overrides {
    use super::{BTreeMap, DefId};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub(super) fn serialize<S: Serializer>(
        overrides: &BTreeMap<DefId, serde_json::Value>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        overrides
            .iter()
            .map(|(id, value)| (id.0.to_string(), value))
            .collect::<BTreeMap<_, _>>()
            .serialize(serializer)
    }

    pub(super) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<BTreeMap<DefId, serde_json::Value>, D::Error> {
        BTreeMap::<String, serde_json::Value>::deserialize(deserializer)?
            .into_iter()
            .map(|(key, value)| {
                let id = key.parse().map_err(|_| {
                    serde::de::Error::custom(format!("override key {key:?} is not a definition id"))
                })?;
                Ok((DefId(id), value))
            })
            .collect()
    }
}
