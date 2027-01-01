//! Counterexample transports: dive's format (versions 1 through 11) and TLC's JSON.
//!
//! # dive's format
//!
//! ```json
//! {
//!   "format": "dive-trace",
//!   "version": 1,
//!   "variables": ["big", "small"],
//!   "states": [
//!     {"action": null, "values": {"big": 0, "small": 0}},
//!     {"action": {"name": "FillBigJug", "location": "line 68, col 18 to line 69, col 34 of module DieHard"},
//!      "values": {"big": 5, "small": 0}}
//!   ],
//!   "ending": {"kind": "invariant", "name": "NotSolved"}
//! }
//! ```
//!
//! - `variables` lists the specification's variables. Every state assigns
//!   exactly these, in dive's value JSON ([`crate::value_json`]).
//! - `states[k].action` labels the step into state `k`: `null` for the
//!   initial state, and optional elsewhere. `name` is the action's name as
//!   TLC prints it, without parameters; `location` is informative.
//! - `ending` says what the trace claims ([`Ending`]):
//!
//!   | `kind` | Fields | Claim |
//!   |---|---|---|
//!   | `invariant` | `name` | the invariant is false in the last state |
//!   | `property` | `name` | the action property is false on the last step (or, for a one-state trace, the implied initial predicate is false in it) |
//!   | `deadlock` | | the last state has no successor |
//!   | `behavior` | | nothing beyond being a behavior of the specification (implementation traces) |
//!   | `lasso` | `back_to` | the last state's successor is state `back_to` (0-based); a liveness counterexample |
//!   | `stuttering` | | the behavior stutters forever after the last state |
//!   | `assertion`, `error` | `ec` (`error`, optional) | evaluating a check of the last state, or expanding it, fails: with a false `Assert`, or with the error class `ec` |
//!   | `invariant-error` | `name`, `ec` | evaluating the named invariant on the last state raises the given underlying error |
//!   | `bad-prefix` | `name` | every infinite extension of the trace violates the named temporal property (a finite refutation) |
//!   | `terminal` | | a behavior that stops at a state with no successor, with deadlock checking off (not a violation) |
//!
//! The format version is the lowest one that can express the document:
//!
//! | Version | Adds |
//! |---|---|
//! | 1 | every ending kind above except `invariant-error` |
//! | 2 | the `invariant-error` ending |
//! | 3 | a terminal partial candidate, separate from the complete state rows |
//! | 4 | ordered errors on the candidate side of a step |
//! | 5 | errors in temporal-source rows after `Next` |
//! | 6 | errors in a source-final `VIEW` evaluation |
//! | 7 | the `bad-prefix` ending |
//! | 8 | the `terminal` ending |
//! | 9 | an error of a temporal property on an initial state |
//! | 10 | a lasso that closes on a shifted state |
//! | 11 | an error of a named place in the last state |
//! | 12 | `unevaluated` properties |
//!
//! Readers accept every version above and reject a version-1 document that uses
//! the `invariant-error` ending. Unknown versions and ending kinds are
//! rejected, never guessed.
//!
//! `invariant-error.ec` is the underlying evaluation cause. The enclosing
//! check report retains TLC's deciding class, normally
//! `TLC_INVARIANT_EVALUATION_FAILED` (2111), or a separately qualified
//! diagnostic replay's class; replacing the cause with a wrapper is invalid. Validation
//! requires the named invariant to raise exactly that cause, with all
//! earlier states and earlier configured invariants passing.
//!
//! - `length` (optional) is the claimed number of states; it must match.
//! - `properties` lists all temporal properties violated by a lasso or
//!   stuttering word. Older documents without names remain unsupported for
//!   liveness validation. An enclosing report's names must agree with these.
//! - `unevaluated` (optional, beside `properties`) lists the temporal
//!   properties that the producer could not evaluate on the word. The document
//!   says nothing about them; `properties` is complete for all others. The
//!   validator evaluates a listed property where it can and notes the answer.
//! - `ending_draws` (optional, with a `deadlock` ending) lists what the
//!   random operators drew while `Next` was evaluated on the last state and
//!   found no successor: one list per action of `Next`, in the model's
//!   action order, each in the order its calls were made. The validator
//!   gives an action's values, in order, to the places of the specification
//!   its own evaluation of that action draws at, one value per place, and
//!   only when the operator can return it.
//! - `run` (optional, written by simulation) records the producing run's
//!   `TLCGet("config")` simulation fields ([`SimulationRun`]), so the
//!   validator evaluates `ASSUME`s under the same record.
//!
//! `dive check --output json` embeds this object as `counterexample.trace`;
//! [`TraceDoc::from_json`] accepts the object itself, a document that
//! carries it as `counterexample`, or `dive check`'s report or its
//! `counterexample` object.
//!
//! # TLC's format
//!
//! TLC's `-dumpTrace json` document (`{"vars": [...], "counterexample":
//! {"state": [[1, {...}], ...], "action": [[[1, {...}], {"name": ...}, [2,
//! {...}]], ...]}}`) is read too. It carries no ending, so one must be
//! given ([`TraceDoc::with_ending`]), and its values are in TLC's lossy form,
//! which [`crate::tlc`] interprets against the model.

use serde_json::{Map, Value as J, json};

/// The format name in [`TraceDoc::to_json`].
pub const FORMAT: &str = "dive-trace";

/// The base format version, still written for every ending kind that needs
/// nothing newer.
pub const VERSION: u64 = 1;

/// The format version required by named invariant-error endings.
pub const INVARIANT_ERROR_VERSION: u64 = 2;

/// Version for a terminal partial candidate separate from complete prefix rows.
pub const PARTIAL_STATE_VERSION: u64 = 3;

/// Version for an ordered candidate-side error with independent wrapper replay.
pub const CANDIDATE_ERROR_VERSION: u64 = 4;

/// Version for an independently replayed post-Next temporal-source-row error.
pub const TEMPORAL_SOURCE_ERROR_VERSION: u64 = 5;

/// Version for a source-final VIEW demand with independently reconstructed keys.
pub const VIEW_SOURCE_ERROR_VERSION: u64 = 6;

/// Version for a finite refutation of a temporal property (`bad-prefix`).
pub const BAD_PREFIX_VERSION: u64 = 7;

/// Version for a behavior that stops at a state with no successor
/// (`terminal`).
pub const TERMINAL_VERSION: u64 = 8;

/// Version for a temporal property's state predicate that raises an error on
/// an initial state (`initial-temporal-error`, #1716).
pub const INITIAL_TEMPORAL_ERROR_VERSION: u64 = 9;

/// Version for a lasso that closes on a shifted state (`shift`).
pub const SHIFT_VERSION: u64 = 10;

/// Version for an error of a named place in the last state
/// ([`Ending::EvaluationError`]).
pub const EVALUATION_ERROR_VERSION: u64 = 11;

/// Version for a periodic word with temporal properties that the producer did
/// not evaluate ([`TraceDoc::unevaluated`]).
pub const UNEVALUATED_VERSION: u64 = 12;

/// The closing state of a lasso whose loop prepends to every log
/// ([`TraceDoc::shift`]).
///
/// The variable is a function whose values are sequences. Let `q` be the
/// longest common prefix of all its sequences in the loop's states (from
/// `back_to` to the last). The last state's successor is the `back_to` state
/// with `prefix` inserted after `q` in every sequence, so the behavior runs
/// the loop with `prefix` repeated once more on each pass.
#[derive(Clone, Debug, PartialEq)]
pub struct Shift {
    /// The variable whose sequences grow.
    pub variable: String,
    /// The sequence each pass inserts, in the document's JSON form.
    pub prefix: J,
}

/// What a trace claims about its end.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Ending {
    /// The named invariant is false in the last state.
    Invariant(String),
    /// The named action property is false on the last step; for a
    /// one-state trace, the named implied initial predicate is false in it.
    Property(String),
    /// The last state has no successor.
    Deadlock,
    /// No violation: the trace is a behavior of the specification.
    Behavior,
    /// No violation: a behavior that stops at its last state, which has no
    /// successor, while the model does not check for deadlock. In a
    /// simulation sample, no successor satisfies every constraint (TLC's
    /// simulator ends such a trace before its depth).
    Terminal,
    /// A liveness counterexample that loops back to state `back_to`
    /// (0-based).
    Lasso {
        /// The state the last state's successor equals.
        back_to: usize,
    },
    /// A liveness counterexample that stutters after the last state.
    Stuttering,
    /// A finite refutation of the named configured temporal property: no
    /// infinite extension of the trace satisfies it, so every behavior that
    /// starts with these states violates it. Every state and step must also
    /// pass the safety checks, as for an invariant ending.
    BadPrefix(String),
    /// An assertion fails while the last state is checked or expanded.
    Assertion,
    /// An evaluation error while the last state is checked or expanded.
    Error {
        /// TLC's error class, if known (`EC` name).
        ec: Option<String>,
    },
    /// The named invariant fails to evaluate in the last state. Earlier
    /// invariants and earlier states must pass. `ec` names the underlying
    /// error, not TLC's `TLC_INVARIANT_EVALUATION_FAILED` wrapper.
    InvariantError {
        /// The configured invariant name.
        name: String,
        /// The underlying evaluation error's `EC` name.
        ec: String,
    },
    /// A source-state demand error, checked only by a fresh source-bound session.
    /// Its descriptor requests independent replay, never grants authority.
    TemporalStateError {
        /// The expected TLC evaluation error class.
        ec: String,
        /// Untrusted stage and original inner source context.
        endpoint: crate::TemporalStateEndpoint,
    },
    /// TLC's tableau check of a successor of the last state raises this
    /// error after `Next` generated all of them. Only fresh source-bound
    /// replay of the successors can establish it.
    TableauSuccessorError {
        /// The underlying evaluation error class.
        ec: String,
        /// Untrusted original source context.
        endpoint: crate::TableauSuccessorEndpoint,
    },
    /// A post-Next row error with independently reconstructed primary lifecycle.
    TemporalSourceError {
        /// Untrusted underlying row-error class, distinct from outer wrappers.
        ec: String,
        /// Original row-error source only; fresh replay supplies all authority.
        endpoint: crate::TemporalSourceEndpoint,
    },
    /// Evaluating one place in the last state raises this error. The claim
    /// needs no order: it holds whatever else the search meets first.
    EvaluationError {
        /// The error's class (`EC` name).
        ec: String,
        /// Untrusted place and source of the error.
        endpoint: crate::ErrorEndpoint,
    },
    /// Next raises this underlying error before emitting any successor.
    /// Only fresh source-bound replay can establish the original context.
    NextStateError {
        /// The underlying evaluation error class, never a replay wrapper.
        ec: String,
        /// Untrusted original source context.
        endpoint: crate::NextStateEndpoint,
    },
    /// A generated final candidate raises an independently replayed error.
    CandidateStateError {
        /// Underlying primary error, distinct from the deciding wrapper.
        ec: String,
        /// Untrusted actual site, original source and both wrapper identities.
        endpoint: crate::CandidateStateEndpoint,
    },
    /// A VIEW demand fails on an independently generated candidate; the last
    /// complete row is its source, never the absent failing candidate.
    ViewSourceError {
        /// Underlying primary error, distinct from the diagnostic wrapper.
        ec: String,
        /// Untrusted original source and both exception identities.
        endpoint: crate::ViewSourceEndpoint,
    },
    /// An actual incomplete Next candidate, separately replayed from its prefix.
    PartialNext {
        /// Untrusted source context and assigned/unassigned bindings.
        endpoint: crate::PartialNextEndpoint,
    },
    /// An actual partial Init candidate, with no complete prefix state.
    PartialInit {
        /// Untrusted observed bindings/source, requiring fresh Init generation.
        endpoint: crate::PartialStateEndpoint,
    },
    /// The trace's one state is an initial state on which a temporal
    /// property `<>S` raises this error in `S`, before any successor is
    /// computed. The validator finds the first such error itself.
    InitialTemporalError {
        /// The error's class (`EC` name), not TLC's `GENERAL` wrapper.
        ec: String,
        /// Untrusted original source context of the error.
        endpoint: crate::TemporalStateEndpoint,
    },
}

impl Ending {
    /// The JSON form.
    #[must_use]
    pub fn to_json(&self) -> J {
        match self {
            Self::Invariant(n) => json!({"kind": "invariant", "name": n}),
            Self::Property(n) => json!({"kind": "property", "name": n}),
            Self::Deadlock => json!({"kind": "deadlock"}),
            Self::Behavior => json!({"kind": "behavior"}),
            Self::Terminal => json!({"kind": "terminal"}),
            Self::Lasso { back_to } => json!({"kind": "lasso", "back_to": back_to}),
            Self::Stuttering => json!({"kind": "stuttering"}),
            Self::BadPrefix(n) => json!({"kind": "bad-prefix", "name": n}),
            Self::Assertion => json!({"kind": "assertion"}),
            Self::Error { ec } => json!({"kind": "error", "ec": ec}),
            Self::InvariantError { name, ec } => {
                json!({"kind": "invariant-error", "name": name, "ec": ec})
            }
            Self::TemporalStateError { ec, endpoint } => {
                json!({"kind":"error", "ec":ec, "endpoint":endpoint.to_json()})
            }
            Self::TemporalSourceError { ec, endpoint } => {
                json!({"kind":"error", "ec":ec, "endpoint":endpoint.to_json()})
            }
            Self::TableauSuccessorError { ec, endpoint } => {
                json!({"kind":"error", "ec":ec, "endpoint":endpoint.to_json()})
            }
            Self::ViewSourceError { ec, endpoint } => {
                json!({"kind":"error", "ec":ec, "endpoint":endpoint.to_json()})
            }
            Self::CandidateStateError { ec, endpoint } => {
                json!({"kind":"error", "ec":ec, "endpoint":endpoint.to_json()})
            }
            Self::NextStateError { ec, endpoint } => {
                json!({"kind":"error", "ec":ec, "endpoint":endpoint.to_json()})
            }
            Self::EvaluationError { ec, endpoint } => {
                json!({"kind":"error", "ec":ec, "endpoint":endpoint.to_json()})
            }
            Self::PartialNext { endpoint } => {
                json!({"kind":"partial-state", "ec":"TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT", "endpoint":endpoint.to_json()})
            }
            Self::PartialInit { endpoint } => {
                json!({"kind":"partial-state","ec":"TLC_INITIAL_STATE","endpoint":endpoint.to_json()})
            }
            Self::InitialTemporalError { ec, endpoint } => {
                json!({"kind":"error", "ec":ec, "endpoint":endpoint.to_initial_json()})
            }
        }
    }

    /// Reads the JSON form.
    ///
    /// # Errors
    /// For an unknown kind or a missing field.
    #[allow(
        clippy::too_many_lines,
        reason = "closed endpoint variants are decoded together without fallback"
    )]
    pub fn from_json(j: &J) -> Result<Self, String> {
        let kind = j
            .get("kind")
            .and_then(J::as_str)
            .ok_or("an ending needs a `kind`")?;
        if j.get("endpoint").is_some() {
            let object = j.as_object().ok_or("ending must be an object")?;
            if kind == "partial-state" {
                if object.len() != 3 {
                    return Err("partial Next ending needs its exact incomplete-state class".into());
                }
                let endpoint = crate::PartialStateEndpoint::from_json(&j["endpoint"])?;
                return match (endpoint.initial(), j["ec"].as_str()) {
                    (false, Some("TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT")) => {
                        Ok(Self::PartialNext { endpoint })
                    }
                    (true, Some("TLC_INITIAL_STATE")) => Ok(Self::PartialInit { endpoint }),
                    _ => Err("partial terminal phase and error class disagree".into()),
                };
            }
            if kind != "error" || object.len() != 3 || !object.contains_key("ec") {
                return Err("endpoint requires an exact error ending".into());
            }
            if j["endpoint"]["stage"] == "temporal-source-row" {
                return Ok(Self::TemporalSourceError {
                    ec: j["ec"]
                        .as_str()
                        .filter(|ec| !ec.is_empty())
                        .ok_or("temporal source endpoint needs an underlying error class")?
                        .to_owned(),
                    endpoint: crate::TemporalSourceEndpoint::from_json(&j["endpoint"])?,
                });
            }
            if j["endpoint"]["stage"] == "tableau-successor" {
                return Ok(Self::TableauSuccessorError {
                    ec: j["ec"]
                        .as_str()
                        .filter(|ec| {
                            matches!(*ec, "TLC_MODULE_DIVISION_BY_ZERO" | "TLC_MODULE_EVALUATING")
                        })
                        .ok_or("unsupported tableau endpoint error class")?
                        .to_owned(),
                    endpoint: crate::TableauSuccessorEndpoint::from_json(&j["endpoint"])?,
                });
            }
            if j["endpoint"]["stage"] == crate::endpoint::INITIAL_STAGE {
                return Ok(Self::InitialTemporalError {
                    ec: j["ec"]
                        .as_str()
                        .filter(|ec| !ec.is_empty())
                        .ok_or("an initial temporal error needs its class")?
                        .to_owned(),
                    endpoint: crate::TemporalStateEndpoint::from_initial_json(&j["endpoint"])?,
                });
            }
            if j["endpoint"]["stage"] == "view-source-terminal" {
                return Ok(Self::ViewSourceError {
                    ec: j["ec"]
                        .as_str()
                        .filter(|ec| !ec.is_empty())
                        .ok_or("VIEW endpoint needs an underlying error class")?
                        .to_owned(),
                    endpoint: crate::ViewSourceEndpoint::from_json(&j["endpoint"])?,
                });
            }
            if j["endpoint"]["stage"] == "candidate-ordered-terminal" {
                return Ok(Self::CandidateStateError {
                    ec: j["ec"]
                        .as_str()
                        .filter(|ec| !ec.is_empty())
                        .ok_or("candidate endpoint needs an underlying error class")?
                        .to_owned(),
                    endpoint: crate::CandidateStateEndpoint::from_json(&j["endpoint"])?,
                });
            }
            if j["endpoint"]["stage"] == crate::endpoint::EVALUATION_STAGE {
                return Ok(Self::EvaluationError {
                    ec: j["ec"]
                        .as_str()
                        .filter(|ec| !ec.is_empty())
                        .ok_or("an evaluation error needs its class")?
                        .to_owned(),
                    endpoint: crate::ErrorEndpoint::from_json(&j["endpoint"])?,
                });
            }
            if matches!(
                j["endpoint"]["stage"].as_str(),
                Some("next-before-successor" | "next-ordered-terminal")
            ) {
                return Ok(Self::NextStateError {
                    ec: j["ec"]
                        .as_str()
                        .filter(|ec| !ec.is_empty())
                        .ok_or("a Next endpoint needs an underlying error class")?
                        .to_owned(),
                    endpoint: crate::NextStateEndpoint::from_json(&j["endpoint"])?,
                });
            }
            let ec = j["ec"]
                .as_str()
                .filter(|ec| matches!(*ec, "TLC_MODULE_DIVISION_BY_ZERO" | "TLC_MODULE_EVALUATING"))
                .ok_or("unsupported temporal endpoint error class")?
                .to_owned();
            return Ok(Self::TemporalStateError {
                ec,
                endpoint: crate::TemporalStateEndpoint::from_json(&j["endpoint"])?,
            });
        }
        let name = || {
            j.get("name")
                .and_then(J::as_str)
                .map(str::to_owned)
                .ok_or_else(|| format!("a `{kind}` ending needs a `name`"))
        };
        Ok(match kind {
            "invariant" => Self::Invariant(name()?),
            "property" => Self::Property(name()?),
            "deadlock" => Self::Deadlock,
            "behavior" => Self::Behavior,
            "terminal" => Self::Terminal,
            "lasso" => Self::Lasso {
                back_to: j
                    .get("back_to")
                    .and_then(J::as_u64)
                    .and_then(|n| usize::try_from(n).ok())
                    .ok_or("a `lasso` ending needs `back_to`")?,
            },
            "stuttering" => Self::Stuttering,
            "bad-prefix" => Self::BadPrefix(name()?),
            "assertion" => Self::Assertion,
            "error" => Self::Error {
                ec: j.get("ec").and_then(J::as_str).map(str::to_owned),
            },
            "invariant-error" => Self::InvariantError {
                name: name()?,
                ec: j
                    .get("ec")
                    .and_then(J::as_str)
                    .filter(|ec| !ec.is_empty())
                    .ok_or("an invariant-error ending needs an underlying `ec`")?
                    .to_owned(),
            },
            other => return Err(format!("unknown ending kind `{other}`")),
        })
    }

    /// The ending of a TLC counterexample reported with error class `class`
    /// (TLC's `EC` name) and violated property `property`. A temporal
    /// property violation needs the trace's loop, which TLC reports
    /// separately: `back_to` is the state its lasso returns to (0-based), or
    /// `None` for stuttering.
    #[must_use]
    pub fn from_tlc(class: &str, property: Option<&str>, back_to: Option<usize>) -> Option<Self> {
        let named = || property.map(str::to_owned);
        Some(match class {
            "TLC_INVARIANT_VIOLATED_INITIAL" | "TLC_INVARIANT_VIOLATED_BEHAVIOR" => {
                Self::Invariant(named()?)
            }
            "TLC_PROPERTY_VIOLATED_INITIAL" | "TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR" => {
                Self::Property(named()?)
            }
            "TLC_DEADLOCK_REACHED" => Self::Deadlock,
            "TLC_TEMPORAL_PROPERTY_VIOLATED" => match back_to {
                Some(back_to) => Self::Lasso { back_to },
                None => Self::Stuttering,
            },
            "TLC_VALUE_ASSERT_FAILED" => Self::Assertion,
            other => Self::Error {
                ec: Some(other.to_owned()),
            },
        })
    }

    /// Parses the command-line form: `invariant:NAME`, `property:NAME`,
    /// `deadlock`, `behavior`, `terminal`, `lasso:K`, `stuttering`, `bad-prefix:NAME`,
    /// `assertion`, `error[:EC]`.
    ///
    /// # Errors
    /// For anything else.
    pub fn parse(text: &str) -> Result<Self, String> {
        let (kind, arg) = match text.split_once(':') {
            Some((k, a)) => (k, Some(a)),
            None => (text, None),
        };
        let mut j = json!({ "kind": kind });
        if let Some(a) = arg {
            match kind {
                "lasso" => {
                    j["back_to"] = J::from(
                        a.parse::<u64>()
                            .map_err(|_| format!("`{a}` is not a state index"))?,
                    );
                }
                "error" => j["ec"] = J::from(a),
                _ => j["name"] = J::from(a),
            }
        }
        Self::from_json(&j)
    }
}

/// The label of a step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    /// The action's name, without parameters.
    pub name: String,
    /// Its location, as given.
    pub location: Option<String>,
}

/// Which format a document was read from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Source {
    /// dive's format.
    Dive,
    /// TLC's `-dumpTrace json`: values are in TLC's lossy form.
    Tlc,
}

/// A counterexample as data, before its values are read against a model.
#[derive(Clone, Debug, PartialEq)]
pub struct TraceDoc {
    /// The variables, as listed by the document.
    pub variables: Vec<String>,
    /// Each state's values by variable name, in the document's JSON form.
    pub states: Vec<Map<String, J>>,
    /// The label of the step into each state (`labels[0]` is `None`).
    pub labels: Vec<Option<Label>>,
    /// What the trace claims, if the document says.
    pub ending: Option<Ending>,
    /// Which of the model's checks that share the ending's name the claim
    /// is about, from 1 in the order they are checked (`"occurrence"` in the
    /// ending, for example `{"kind": "invariant", "name": "Inv",
    /// "occurrence": 2}`). Two instances of one module give their invariants
    /// one name. Without it the claim is about the name only: the first
    /// check that fails at the end has it.
    pub occurrence: Option<usize>,
    /// The claimed number of states, if the document says.
    pub length: Option<usize>,
    /// The format.
    pub source: Source,
    /// All temporal properties claimed to be false on this periodic word.
    /// Empty for other endings, or for an older unnamed liveness document.
    pub properties: Vec<String>,
    /// Temporal properties the producer could not evaluate on this periodic
    /// word (`"unevaluated"`, version [`UNEVALUATED_VERSION`]): a part of them
    /// has no value there, or the run reached a limit. The document makes no
    /// claim about them. Every other property that is false on the word is in
    /// [`Self::properties`], which must name at least one.
    pub unevaluated: Vec<String>,
    /// The producer closes loops only on concrete state equality, never on a
    /// `VIEW` or symmetric image (`"closure": "concrete"`, set by simulation).
    /// It carries no trust: the validator still checks the closing step on
    /// the concrete states, and only then admits a periodic word under `VIEW`
    /// or `SYMMETRY`. Readers that ignore it keep refusing such words.
    pub concrete_closure: bool,
    /// The word's loop closes on the `VIEW` (`"closure": "view"`): the last
    /// state is the actual successor of the one before it, has the `VIEW`
    /// value of the state the lasso loops to, and is not itself part of the
    /// loop. The validator checks that step concretely, and proves the loop
    /// repeats forever from that successor by checking each step of the loop
    /// with the data the `VIEW` drops hidden ([`dive_eval::hidden`]).
    pub view_closure: bool,
    /// The lasso closes on a shifted state (`"shift"`, [`Shift`]); version
    /// [`SHIFT_VERSION`] and a `lasso` ending only. It carries no trust: the
    /// validator checks the closing step and proves, for every repetition of
    /// the prefix, that the loop's steps, constraints and temporal leaves
    /// keep their values.
    pub shift: Option<Shift>,
    /// Simulation produced the word (`"search": "simulation"`), so a check
    /// reads `TLCGet("level")` at state `k` (numbered from 0) as `k + 1`, as
    /// TLC's simulator does, and no breadth-first discovery level is proved
    /// for an invariant or action-property violation. It makes no step
    /// valid: the word is still checked state by state, and a violation is
    /// confirmed only at those levels. Model-checking words leave it unset
    /// and keep the level proof.
    pub simulation: bool,
    /// The simulation trace's 1-based number in the run's seeded sequence
    /// (`"trace_number"`), which `TLCGet("diameter")` reads after the first
    /// state's checks (D-057). Like [`Self::draws`] it makes no step valid;
    /// without it, a check that reads `TLCGet("diameter")` there is refused.
    pub trace_number: Option<u64>,
    /// Members simulation drew for the existentials of the step into each
    /// state (`"witnesses"` on a state, D-040), in dive's JSON form: empty,
    /// or one list per state. They carry no trust: the validator tries them
    /// only to prove a `\E` over an infinite set true, after checking each is
    /// a member of the set; with none that proves it, the `\E` stays
    /// unsupported.
    pub witnesses: Vec<Vec<J>>,
    /// Values `RandomElement` and the `Randomization` operators drew for
    /// the step into each state, in the order drawn (`"draws"` on a state;
    /// for the first state, Init's draws), in dive's JSON form: empty, or one
    /// list per state. Simulation records them (ADR 0162 §8). They carry no
    /// trust: the validator uses a recorded value as an operator's result
    /// only after checking it against its own evaluation of the operator's
    /// arguments (a member of the set for `RandomElement`), and never
    /// concludes from them that a step is invalid.
    pub draws: Vec<Vec<J>>,
    /// Values the constant definitions and `ASSUME`s drew at start-up, in
    /// the order drawn (`"startup_draws"`). Like [`Self::draws`], they only
    /// guide the validator's choice among the members of each set.
    pub startup_draws: Vec<J>,
    /// Values the random operators drew while `Next` was evaluated on the
    /// last state of a deadlock and found no successor (`"ending_draws"`):
    /// empty, or one list per action of `Next` in the model's action order,
    /// each in the order its calls were made. They carry no trust. The
    /// validator generates the last state's successors once and gives an
    /// action's values, in order, to the places of the specification that
    /// action draws at: one value per place, the same on every branch, and
    /// only when its own evaluation shows the operator can return it. The
    /// deadlock is confirmed when every call had such a value, no value is
    /// left over and no successor was generated.
    pub ending_draws: Vec<Vec<J>>,
    /// The producing simulation's `TLCGet("config")` settings (`"run"`):
    /// the validator evaluates the specification's `ASSUME`s and definitions
    /// under the same record. Like the seed it is a run input, not evidence:
    /// it never makes a step valid. `None` for a model-checking trace and
    /// for a run that never read the record.
    pub run: Option<SimulationRun>,
    /// The producing run's `JavaTime` (`"java_time"`, D-054): the validator
    /// evaluates `TLC!JavaTime` as this value. Like the seed it is a run
    /// input, not evidence. `None` refuses `JavaTime` by name.
    pub java_time: Option<u32>,
}

/// A simulation's `TLCGet("config")` fields that a validator cannot derive
/// from the specification and its seed ([`TraceDoc::run`]).
///
/// ```json
/// "run": {"mode": "simulate", "traces": 3, "depth": 100, "aril": 0, "worker": 1}
/// ```
///
/// `mode` is `"simulate"` or `"generate"`; `traces` is `null` when the
/// producing run did not know its total.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimulationRun {
    /// The simulation fields.
    pub simulation: dive_eval::SimulationConfig,
    /// The worker count the record reports.
    pub workers: i64,
}

impl SimulationRun {
    fn to_json(&self) -> J {
        json!({
            "mode": self.simulation.mode_name(),
            "traces": self.simulation.traces,
            "depth": self.simulation.depth,
            "aril": self.simulation.aril,
            "worker": self.workers,
        })
    }

    fn from_json(j: &J) -> Result<Self, String> {
        let int = |key: &str| {
            j.get(key)
                .and_then(J::as_i64)
                .ok_or_else(|| format!("`run.{key}` must be an integer"))
        };
        let generate = match j.get("mode").and_then(J::as_str) {
            Some("simulate") => false,
            Some("generate") => true,
            _ => return Err("`run.mode` must be \"simulate\" or \"generate\"".to_owned()),
        };
        let traces = match j.get("traces") {
            None | Some(J::Null) => None,
            Some(_) => Some(int("traces")?),
        };
        Ok(Self {
            simulation: dive_eval::SimulationConfig {
                generate,
                traces,
                depth: int("depth")?,
                aril: int("aril")?,
            },
            workers: int("worker")?,
        })
    }
}

/// Each state's list under `key` (`"witnesses"`, `"draws"`): empty when no
/// state has one.
fn state_lists(states: &[J], key: &str) -> Result<Vec<Vec<J>>, String> {
    let mut lists = Vec::new();
    for (k, s) in states.iter().enumerate() {
        match s.get(key) {
            None | Some(J::Null) => {}
            Some(J::Array(values)) => {
                lists.resize(states.len(), Vec::new());
                lists[k].clone_from(values);
            }
            Some(_) => return Err(format!("state {k}: `{key}` must be a list")),
        }
    }
    Ok(lists)
}

/// Checks that a document's ending is one its version permits.
fn check_ending_version(version: Option<u64>, ending: Option<&Ending>) -> Result<(), String> {
    if version == Some(VERSION) && matches!(ending, Some(Ending::InvariantError { .. })) {
        return Err("`invariant-error` requires dive-trace version 2".to_owned());
    }
    if matches!(
        ending,
        Some(Ending::PartialNext { .. } | Ending::PartialInit { .. })
    ) && version != Some(PARTIAL_STATE_VERSION)
    {
        return Err("a partial terminal candidate requires dive-trace version 3".into());
    }
    if version == Some(PARTIAL_STATE_VERSION)
        && !matches!(
            ending,
            Some(Ending::PartialNext { .. } | Ending::PartialInit { .. })
        )
    {
        return Err("dive-trace version 3 requires a partial terminal candidate".into());
    }
    if matches!(ending, Some(Ending::CandidateStateError { .. }))
        != (version == Some(CANDIDATE_ERROR_VERSION))
    {
        return Err("an ordered candidate error requires exactly dive-trace version 4".into());
    }
    if matches!(ending, Some(Ending::ViewSourceError { .. }))
        != (version == Some(VIEW_SOURCE_ERROR_VERSION))
    {
        return Err("a VIEW source error requires exactly dive-trace version 6".into());
    }
    if matches!(ending, Some(Ending::TemporalSourceError { .. }))
        != (version == Some(TEMPORAL_SOURCE_ERROR_VERSION))
    {
        return Err("a temporal source-row error requires exactly dive-trace version 5".into());
    }
    if matches!(ending, Some(Ending::BadPrefix(_))) != (version == Some(BAD_PREFIX_VERSION)) {
        return Err("a bad-prefix ending requires exactly dive-trace version 7".into());
    }
    if matches!(ending, Some(Ending::Terminal)) != (version == Some(TERMINAL_VERSION)) {
        return Err("a terminal ending requires exactly dive-trace version 8".into());
    }
    if matches!(ending, Some(Ending::InitialTemporalError { .. }))
        != (version == Some(INITIAL_TEMPORAL_ERROR_VERSION))
    {
        return Err("an initial temporal error requires exactly dive-trace version 9".into());
    }
    if matches!(ending, Some(Ending::EvaluationError { .. }))
        != (version == Some(EVALUATION_ERROR_VERSION))
    {
        return Err("an evaluation error requires exactly dive-trace version 11".into());
    }
    Ok(())
}

impl TraceDoc {
    /// Logical word length, including a separate terminal partial candidate.
    #[must_use]
    pub fn logical_length(&self) -> usize {
        self.states.len().saturating_add(usize::from(matches!(
            self.ending,
            Some(Ending::PartialNext { .. } | Ending::PartialInit { .. })
        )))
    }
    /// A behavior in dive's format, from states given as JSON objects
    /// (variable name to value, in dive's JSON form), with no labels. The
    /// ending is [`Ending::Behavior`]: use it to check an implementation's
    /// trace.
    ///
    /// # Errors
    /// If a state is not a JSON object.
    pub fn behavior(states: Vec<J>) -> Result<Self, String> {
        let mut out = Vec::with_capacity(states.len());
        for (k, s) in states.into_iter().enumerate() {
            match s {
                J::Object(m) => out.push(m),
                _ => return Err(format!("state {k} is not a JSON object")),
            }
        }
        let variables = out
            .first()
            .map(|m| m.keys().cloned().collect())
            .unwrap_or_default();
        let n = out.len();
        Ok(Self {
            variables,
            states: out,
            labels: vec![None; n],
            ending: Some(Ending::Behavior),
            length: None,
            source: Source::Dive,
            properties: Vec::new(),
            occurrence: None,
            concrete_closure: false,
            shift: None,
            trace_number: None,
            view_closure: false,
            unevaluated: Vec::new(),
            simulation: false,
            witnesses: Vec::new(),
            draws: Vec::new(),
            startup_draws: Vec::new(),
            ending_draws: Vec::new(),
            run: None,
            java_time: None,
        })
    }

    /// This document with its ending replaced.
    #[must_use]
    pub fn with_ending(mut self, ending: Ending) -> Self {
        // The number belongs to the claim it was given with.
        if self.ending.as_ref() != Some(&ending) {
            self.occurrence = None;
        }
        self.ending = Some(ending);
        self
    }

    /// This document with [`Self::occurrence`] replaced.
    #[must_use]
    pub const fn with_occurrence(mut self, occurrence: Option<usize>) -> Self {
        self.occurrence = occurrence;
        self
    }

    /// Records `values` as witnesses of the existentials of the step into
    /// state `state` ([`Self::witnesses`]). Out of range does nothing.
    #[must_use]
    pub fn with_witnesses(mut self, state: usize, values: Vec<J>) -> Self {
        if state < self.states.len() && !values.is_empty() {
            self.witnesses.resize(self.states.len(), Vec::new());
            self.witnesses[state] = values;
        }
        self
    }

    /// Records `values` as the draws of the step into state `state`
    /// ([`Self::draws`]). Out of range does nothing.
    ///
    /// ```
    /// use dive_trace::TraceDoc;
    /// use serde_json::json;
    /// let doc = TraceDoc::behavior(vec![json!({"x": 0}), json!({"x": 7})])?
    ///     .with_draws(1, vec![json!(7)]);
    /// assert_eq!(doc.to_json()["states"][1]["draws"], json!([7]));
    /// # Ok::<(), String>(())
    /// ```
    #[must_use]
    pub fn with_draws(mut self, state: usize, values: Vec<J>) -> Self {
        if state < self.states.len() && !values.is_empty() {
            self.draws.resize(self.states.len(), Vec::new());
            self.draws[state] = values;
        }
        self
    }

    /// Records the producing simulation's settings ([`Self::run`]).
    #[must_use]
    pub fn with_run(mut self, run: SimulationRun) -> Self {
        self.run = Some(run);
        self
    }

    /// Records the producing run's `JavaTime` ([`Self::java_time`]).
    ///
    /// ```
    /// use dive_trace::TraceDoc;
    /// use serde_json::json;
    /// let doc = TraceDoc::behavior(vec![json!({"x": 0})])?.with_java_time(Some(5));
    /// assert_eq!(doc.to_json()["java_time"], json!(5));
    /// assert_eq!(TraceDoc::from_json(&doc.to_json())?.java_time, Some(5));
    /// # Ok::<(), String>(())
    /// ```
    #[must_use]
    pub fn with_java_time(mut self, java_time: Option<u32>) -> Self {
        self.java_time = java_time;
        self
    }

    /// Records `values` as the start-up draws ([`Self::startup_draws`]).
    #[must_use]
    pub fn with_startup_draws(mut self, values: Vec<J>) -> Self {
        self.startup_draws = values;
        self
    }

    /// Records `values` as the draws of the last state's expansion, one
    /// list per action ([`Self::ending_draws`]).
    ///
    /// ```
    /// use dive_trace::{Ending, TraceDoc};
    /// use serde_json::json;
    /// let doc = TraceDoc::behavior(vec![json!({"x": 0})])?
    ///     .with_ending(Ending::Deadlock)
    ///     .with_ending_draws(vec![vec![json!(1)]]);
    /// assert_eq!(doc.to_json()["ending_draws"], json!([[1]]));
    /// # Ok::<(), String>(())
    /// ```
    #[must_use]
    pub fn with_ending_draws(mut self, values: Vec<Vec<J>>) -> Self {
        self.ending_draws = values;
        self
    }

    /// Declares that the word's loop closes on concrete state equality
    /// ([`Self::concrete_closure`]).
    #[must_use]
    pub const fn with_concrete_closure(mut self) -> Self {
        self.concrete_closure = true;
        self
    }

    /// Declares that the lasso closes on a shifted state ([`Self::shift`]).
    #[must_use]
    pub fn with_shift(mut self, shift: Shift) -> Self {
        self.shift = Some(shift);
        self
    }

    /// Declares that simulation produced the word ([`Self::simulation`]).
    #[must_use]
    pub const fn with_simulation(mut self) -> Self {
        self.simulation = true;
        self
    }

    /// Records the simulation trace's number ([`Self::trace_number`]).
    #[must_use]
    pub const fn with_trace_number(mut self, number: u64) -> Self {
        self.trace_number = Some(number);
        self
    }

    /// Names every temporal property this periodic word claims to violate.
    /// Validation checks the names, their truth values and completeness.
    #[must_use]
    pub fn with_properties(mut self, properties: Vec<String>) -> Self {
        self.properties = properties;
        self
    }

    /// Reads a document in dive's format (or one that carries it as
    /// `counterexample`, `trace` or `document`, as a simulation report's
    /// trace entry does), or in TLC's `-dumpTrace json` format.
    ///
    /// # Errors
    /// A message naming what is malformed.
    pub fn from_json(j: &J) -> Result<Self, String> {
        if j.get("format").and_then(J::as_str) == Some(FORMAT) {
            return Self::from_dive(j);
        }
        if let Some(witness) = j.get("error_witness")
            && witness.get("format").and_then(J::as_str) == Some(FORMAT)
        {
            let doc = Self::from_dive(witness)?;
            let counterexample = j
                .get("counterexample")
                .is_some_and(|value| !value.is_null());
            return match doc.ending {
                Some(Ending::PartialInit { .. }) if counterexample => Err(
                    "a report cannot carry both a formal counterexample and an Init error witness"
                        .into(),
                ),
                // The report is about this error. A counterexample beside an
                // `InitialTemporalError` is the state that ended the search.
                Some(Ending::PartialInit { .. } | Ending::InitialTemporalError { .. }) => Ok(doc),
                _ => Err("error_witness requires an error on an initial state".into()),
            };
        }
        // `dive check --output json`'s counterexample object carries the
        // document as `trace`; accept the object or the whole report. A
        // simulation report's trace entry, and a `--trace-dir` file, carry
        // it as `document`.
        for t in [
            j.get("trace"),
            j.get("document"),
            j.get("counterexample").and_then(|c| c.get("trace")),
        ]
        .into_iter()
        .flatten()
        {
            if t.get("format").and_then(J::as_str) == Some(FORMAT) {
                let mut doc = Self::from_dive(t)?;
                let outer = j.get("counterexample").unwrap_or(j);
                if let Some(names) = outer.get("properties") {
                    let names =
                        strings(Some(names)).ok_or("`properties` must be a list of names")?;
                    let outer_set: std::collections::BTreeSet<_> = names.iter().collect();
                    if outer_set.len() != names.len() {
                        return Err("enclosing report repeats a temporal property name".into());
                    }
                    if doc.properties.is_empty() {
                        doc.properties = names;
                    } else if doc.properties != names {
                        return Err("enclosing report and trace disagree on `properties`".into());
                    }
                }
                return Ok(doc);
            }
        }
        if let Some(c) = j.get("counterexample") {
            if c.get("format").and_then(J::as_str) == Some(FORMAT) {
                return Self::from_dive(c);
            }
            if j.get("vars").is_some() {
                return Self::from_tlc(j);
            }
        }
        Err(format!(
            "not a trace: expected a `{FORMAT}` document or TLC's -dumpTrace json document"
        ))
    }

    /// Reads [`TraceDoc::from_json`] from text.
    ///
    /// # Errors
    /// For invalid JSON or a malformed document.
    pub fn parse(text: &str) -> Result<Self, String> {
        let j: J = serde_json::from_str(text).map_err(|e| format!("invalid JSON: {e}"))?;
        Self::from_json(&j)
    }

    fn from_dive(j: &J) -> Result<Self, String> {
        let version = known_version(j)?;
        let variables = strings(j.get("variables")).ok_or("`variables` must be a list of names")?;
        let states_j = j
            .get("states")
            .and_then(J::as_array)
            .ok_or("`states` must be a list")?;
        let mut states = Vec::with_capacity(states_j.len());
        let mut labels = Vec::with_capacity(states_j.len());
        let witnesses = state_lists(states_j, "witnesses")?;
        let draws = state_lists(states_j, "draws")?;
        let startup_draws = match j.get("startup_draws") {
            None | Some(J::Null) => Vec::new(),
            Some(J::Array(values)) => values.clone(),
            Some(_) => return Err("`startup_draws` must be a list".to_owned()),
        };
        let ending_draws = match j.get("ending_draws") {
            None | Some(J::Null) => Vec::new(),
            Some(J::Array(actions)) => actions
                .iter()
                .map(|action| action.as_array().cloned())
                .collect::<Option<Vec<_>>>()
                .ok_or("`ending_draws` must be a list of lists, one per action")?,
            Some(_) => return Err("`ending_draws` must be a list".to_owned()),
        };
        for (k, s) in states_j.iter().enumerate() {
            let values = s
                .get("values")
                .and_then(J::as_object)
                .ok_or_else(|| format!("state {k} has no `values` object"))?;
            states.push(values.clone());
            labels.push(match s.get("action") {
                None | Some(J::Null) => None,
                Some(a) => Some(Label {
                    name: a
                        .get("name")
                        .and_then(J::as_str)
                        .ok_or_else(|| format!("state {k}: an action needs a `name`"))?
                        .to_owned(),
                    location: a.get("location").and_then(J::as_str).map(str::to_owned),
                }),
            });
        }
        let ending = match j.get("ending") {
            None | Some(J::Null) => None,
            Some(e) => Some(Ending::from_json(e)?),
        };
        let occurrence = occurrence_claim(j, ending.as_ref())?;
        check_ending_version(version, ending.as_ref())?;
        let shift = shift_claim(j, version, ending.as_ref())?;
        let length = match j.get("length") {
            None | Some(J::Null) => None,
            Some(l) => Some(
                l.as_u64()
                    .and_then(|n| usize::try_from(n).ok())
                    .ok_or("`length` must be a count")?,
            ),
        };
        let trace_number = trace_number_claim(j)?;
        let run = run_claim(j, trace_number)?;
        Ok(Self {
            variables,
            states,
            labels,
            ending,
            occurrence,
            length,
            source: Source::Dive,
            properties: property_names(j)?,
            concrete_closure: closure_claim(j)? == Some(Closure::Concrete),
            view_closure: closure_claim(j)? == Some(Closure::View),
            unevaluated: unevaluated_names(j, version)?,
            shift,
            trace_number,
            simulation: search_claim(j)?,
            witnesses,
            draws,
            startup_draws,
            ending_draws,
            run,
            java_time: java_time_claim(j)?,
        })
    }

    #[allow(
        clippy::too_many_lines,
        reason = "one pass over TLC's document, field by field"
    )]
    fn from_tlc(j: &J) -> Result<Self, String> {
        let variables = strings(j.get("vars")).ok_or("`vars` must be a list of names")?;
        let cex = &j["counterexample"];
        let states = tlc_states(cex)?;
        let mut labels = vec![None; states.len()];
        let actions = cex
            .get("action")
            .and_then(J::as_array)
            .map(Vec::as_slice)
            .unwrap_or_default();
        let count = states.len();
        let state_at = |end: &J, at: usize| {
            matches!(end.as_array().map(Vec::as_slice),
                Some([J::Number(i), J::Object(m)])
                    if i.as_u64() == Some(at as u64 + 1) && states.get(at) == Some(m))
        };
        for (k, a) in actions.iter().enumerate() {
            let Some([from, label, to]) = a.as_array().map(Vec::as_slice) else {
                return Err(format!(
                    "`counterexample.action[{k}]` is not [from, label, to]"
                ));
            };
            if k + 1 == count {
                // A liveness counterexample's loop: from the last state back
                // to a listed one (itself, for stuttering). The ending
                // carries it; it must still connect listed states.
                let back = to
                    .get(0)
                    .and_then(J::as_u64)
                    .and_then(|i| usize::try_from(i).ok())
                    .filter(|&i| i >= 1 && i <= count);
                if !state_at(from, k) || !back.is_some_and(|i| state_at(to, i - 1)) {
                    return Err(format!(
                        "`counterexample.action[{k}]` is not a loop from the last state to a listed one"
                    ));
                }
                continue;
            }
            // TLC repeats the states around each step; they must be the
            // listed ones, or the document contradicts itself.
            for (end, at) in [(from, k), (to, k + 1)] {
                if !state_at(end, at) {
                    return Err(format!(
                        "`counterexample.action[{k}]` does not connect states {} and {}",
                        k + 1,
                        k + 2
                    ));
                }
            }
            labels[k + 1] = Some(Label {
                name: label
                    .get("name")
                    .and_then(J::as_str)
                    .ok_or_else(|| format!("`counterexample.action[{k}]` has no name"))?
                    .to_owned(),
                location: label.get("location").map(|l| match l {
                    J::Object(m) => format!(
                        "line {}, col {} to line {}, col {} of module {}",
                        m.get("beginLine").unwrap_or(&J::Null),
                        m.get("beginColumn").unwrap_or(&J::Null),
                        m.get("endLine").unwrap_or(&J::Null),
                        m.get("endColumn").unwrap_or(&J::Null),
                        m.get("module").and_then(J::as_str).unwrap_or("?"),
                    ),
                    other => other.to_string(),
                }),
            });
        }
        if !actions.is_empty() && actions.len() + 1 != count && actions.len() != count {
            return Err(format!(
                "{} states but {} steps",
                states.len(),
                actions.len()
            ));
        }
        Ok(Self {
            variables,
            states,
            labels,
            ending: None,
            length: None,
            source: Source::Tlc,
            properties: Vec::new(),
            occurrence: None,
            concrete_closure: false,
            shift: None,
            trace_number: None,
            view_closure: false,
            unevaluated: Vec::new(),
            simulation: false,
            witnesses: Vec::new(),
            draws: Vec::new(),
            startup_draws: Vec::new(),
            ending_draws: Vec::new(),
            run: None,
            java_time: None,
        })
    }

    /// Writes the document in dive's format. A document read from TLC's
    /// format keeps TLC's lossy values.
    #[must_use]
    pub fn to_json(&self) -> J {
        let states: Vec<J> = self
            .states
            .iter()
            .zip(&self.labels)
            .enumerate()
            .map(|(k, (s, l))| {
                state_json(
                    s,
                    l.as_ref(),
                    self.witnesses.get(k).map_or(&[][..], Vec::as_slice),
                    self.draws.get(k).map_or(&[][..], Vec::as_slice),
                )
            })
            .collect();
        self.envelope(J::Array(states))
    }

    /// The document object around `states`.
    pub(crate) fn envelope(&self, states: J) -> J {
        let version = if matches!(
            self.ending,
            Some(Ending::PartialNext { .. } | Ending::PartialInit { .. })
        ) {
            PARTIAL_STATE_VERSION
        } else if matches!(self.ending, Some(Ending::CandidateStateError { .. })) {
            CANDIDATE_ERROR_VERSION
        } else if matches!(self.ending, Some(Ending::ViewSourceError { .. })) {
            VIEW_SOURCE_ERROR_VERSION
        } else if matches!(self.ending, Some(Ending::TemporalSourceError { .. })) {
            TEMPORAL_SOURCE_ERROR_VERSION
        } else if matches!(self.ending, Some(Ending::InvariantError { .. })) {
            INVARIANT_ERROR_VERSION
        } else if matches!(self.ending, Some(Ending::BadPrefix(_))) {
            BAD_PREFIX_VERSION
        } else if matches!(self.ending, Some(Ending::Terminal)) {
            TERMINAL_VERSION
        } else if matches!(self.ending, Some(Ending::InitialTemporalError { .. })) {
            INITIAL_TEMPORAL_ERROR_VERSION
        } else if matches!(self.ending, Some(Ending::EvaluationError { .. })) {
            EVALUATION_ERROR_VERSION
        } else if !self.unevaluated.is_empty() {
            UNEVALUATED_VERSION
        } else if self.shift.is_some() {
            SHIFT_VERSION
        } else {
            VERSION
        };
        let mut j = json!({
            "format": FORMAT,
            "version": version,
            "variables": self.variables,
            "ending": self.ending.as_ref().map(Ending::to_json),
        });
        if let (Some(_), Some(n)) = (&self.ending, self.occurrence) {
            j["ending"]["occurrence"] = J::from(n);
        }
        j["states"] = states;
        if let Some(n) = self.length {
            j["length"] = J::from(n);
        }
        if !self.properties.is_empty() {
            j["properties"] = J::from(self.properties.clone());
        }
        if !self.unevaluated.is_empty() {
            j["unevaluated"] = J::from(self.unevaluated.clone());
        }
        if self.concrete_closure {
            j["closure"] = J::from("concrete");
        } else if self.view_closure {
            j["closure"] = J::from("view");
        }
        if let Some(shift) = &self.shift {
            j["shift"] = json!({"variable": shift.variable, "prefix": shift.prefix});
        }
        if self.simulation {
            j["search"] = J::from("simulation");
        }
        if let Some(number) = self.trace_number {
            j["trace_number"] = J::from(number);
        }
        if !self.startup_draws.is_empty() {
            j["startup_draws"] = J::Array(self.startup_draws.clone());
        }
        if !self.ending_draws.is_empty() {
            j["ending_draws"] = json!(self.ending_draws);
        }
        if let Some(run) = &self.run {
            j["run"] = run.to_json();
        }
        if let Some(time) = self.java_time {
            j["java_time"] = J::from(time);
        }
        j
    }
}

/// One state of a document in dive's JSON form, as [`TraceDoc::to_json`]
/// writes it.
pub(crate) fn state_json(
    values: &Map<String, J>,
    label: Option<&Label>,
    witnesses: &[J],
    draws: &[J],
) -> J {
    let mut state = json!({
        "action": label.map(|l| json!({"name": l.name, "location": l.location})),
        "values": values,
    });
    if !witnesses.is_empty() {
        state["witnesses"] = J::Array(witnesses.to_vec());
    }
    if !draws.is_empty() {
        state["draws"] = J::Array(draws.to_vec());
    }
    state
}

/// A document's version, which this build must know.
fn known_version(j: &J) -> Result<Option<u64>, String> {
    let version = j.get("version").and_then(J::as_u64);
    if !matches!(
        version,
        Some(
            VERSION
                | INVARIANT_ERROR_VERSION
                | PARTIAL_STATE_VERSION
                | CANDIDATE_ERROR_VERSION
                | TEMPORAL_SOURCE_ERROR_VERSION
                | VIEW_SOURCE_ERROR_VERSION
                | BAD_PREFIX_VERSION
                | TERMINAL_VERSION
                | INITIAL_TEMPORAL_ERROR_VERSION
                | SHIFT_VERSION
                | EVALUATION_ERROR_VERSION
                | UNEVALUATED_VERSION
        )
    ) {
        return Err(format!(
            "unsupported {FORMAT} version {version:?}; this build reads versions {VERSION}, {INVARIANT_ERROR_VERSION}, {PARTIAL_STATE_VERSION}, {CANDIDATE_ERROR_VERSION}, {TEMPORAL_SOURCE_ERROR_VERSION}, {VIEW_SOURCE_ERROR_VERSION}, {BAD_PREFIX_VERSION}, {TERMINAL_VERSION}, {INITIAL_TEMPORAL_ERROR_VERSION}, {SHIFT_VERSION}, {EVALUATION_ERROR_VERSION} and {UNEVALUATED_VERSION}"
        ));
    }
    Ok(version)
}

/// A document's `properties`: absent (none), or a list of names.
fn property_names(j: &J) -> Result<Vec<String>, String> {
    match j.get("properties") {
        None => Ok(Vec::new()),
        Some(names) => {
            strings(Some(names)).ok_or_else(|| "`properties` must be a list of names".into())
        }
    }
}

/// A document's `unevaluated` names, which are exactly what
/// [`UNEVALUATED_VERSION`] adds.
fn unevaluated_names(j: &J, version: Option<u64>) -> Result<Vec<String>, String> {
    let names = match j.get("unevaluated") {
        None | Some(J::Null) => Vec::new(),
        Some(names) => strings(Some(names)).ok_or("`unevaluated` must be a list of names")?,
    };
    if names.is_empty() == (version == Some(UNEVALUATED_VERSION)) {
        return Err("`unevaluated` names require exactly dive-trace version 12".into());
    }
    if !names.is_empty() && property_names(j)?.is_empty() {
        return Err("`unevaluated` names need `properties` that the word violates".into());
    }
    Ok(names)
}

/// The ending's `occurrence`: a count from 1, for an ending that names an
/// invariant or a property.
fn occurrence_claim(j: &J, ending: Option<&Ending>) -> Result<Option<usize>, String> {
    let n = match j.get("ending").and_then(|e| e.get("occurrence")) {
        None | Some(J::Null) => return Ok(None),
        Some(n) => n,
    };
    if !matches!(
        ending,
        Some(Ending::Invariant(_) | Ending::Property(_) | Ending::InvariantError { .. })
    ) {
        return Err(
            "`ending.occurrence` needs an ending that names an invariant or a property".into(),
        );
    }
    n.as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .filter(|n| *n > 0)
        .map(Some)
        .ok_or_else(|| "`ending.occurrence` must be a count from 1".into())
}

/// The document's shift claim, which needs exactly version
/// [`SHIFT_VERSION`] and a `lasso` ending.
fn shift_claim(
    j: &J,
    version: Option<u64>,
    ending: Option<&Ending>,
) -> Result<Option<Shift>, String> {
    let shift = shift_field(j)?;
    // A document with unevaluated properties can close on a shifted state too.
    let permitted =
        version == Some(SHIFT_VERSION) || (shift.is_some() && version == Some(UNEVALUATED_VERSION));
    if shift.is_some() != permitted {
        return Err("a shifted lasso requires exactly dive-trace version 10".into());
    }
    if shift.is_some() && !matches!(ending, Some(Ending::Lasso { .. })) {
        return Err("`shift` needs a `lasso` ending".into());
    }
    Ok(shift)
}

fn shift_field(j: &J) -> Result<Option<Shift>, String> {
    match j.get("shift") {
        None | Some(J::Null) => Ok(None),
        Some(shift) => {
            let variable = shift
                .get("variable")
                .and_then(J::as_str)
                .ok_or("`shift` needs a `variable` name")?
                .to_owned();
            let prefix = shift
                .get("prefix")
                .filter(|p| !p.is_null())
                .ok_or("`shift` needs a `prefix`")?
                .clone();
            Ok(Some(Shift { variable, prefix }))
        }
    }
}

/// How a periodic word's loop closes, when the document says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Closure {
    Concrete,
    View,
}

fn closure_claim(j: &J) -> Result<Option<Closure>, String> {
    match j.get("closure") {
        None | Some(J::Null) => Ok(None),
        Some(J::String(closure)) if closure == "concrete" => Ok(Some(Closure::Concrete)),
        Some(J::String(closure)) if closure == "view" => Ok(Some(Closure::View)),
        Some(other) => Err(format!(
            "`closure` must be \"concrete\" or \"view\", not {other}"
        )),
    }
}

/// The document's recorded `java_time`, if any.
fn java_time_claim(j: &J) -> Result<Option<u32>, String> {
    match j.get("java_time") {
        None | Some(J::Null) => Ok(None),
        Some(time) => time
            .as_u64()
            .and_then(|t| u32::try_from(t).ok())
            .filter(|t| *t <= dive_eval::JAVA_TIME_MAX)
            .map(Some)
            .ok_or_else(|| "`java_time` must be an integer in 0..=2147483647".to_owned()),
    }
}

/// The `"run"` record of a sampled trace, which a recorded trace number
/// must fit: it names one of the run's traces.
fn run_claim(j: &J, trace_number: Option<u64>) -> Result<Option<SimulationRun>, String> {
    let run = match j.get("run") {
        None | Some(J::Null) => return Ok(None),
        Some(run) => SimulationRun::from_json(run)?,
    };
    if let (Some(number), Some(traces)) = (
        trace_number,
        run.simulation.traces.filter(|&traces| traces >= 0),
    ) && !i64::try_from(number).is_ok_and(|number| number <= traces)
    {
        return Err(format!(
            "`trace_number` {number} is beyond the run's {traces} traces"
        ));
    }
    Ok(Some(run))
}

/// The `"trace_number"` of a simulation trace ([`TraceDoc::trace_number`]).
fn trace_number_claim(j: &J) -> Result<Option<u64>, String> {
    match j.get("trace_number") {
        None | Some(J::Null) => Ok(None),
        Some(number) => number
            .as_u64()
            .filter(|&n| n > 0)
            .map(Some)
            .ok_or_else(|| "`trace_number` must be a positive count".to_owned()),
    }
}

fn search_claim(j: &J) -> Result<bool, String> {
    match j.get("search") {
        None | Some(J::Null) => Ok(false),
        Some(J::String(search)) if search == "simulation" => Ok(true),
        Some(other) => Err(format!("`search` must be \"simulation\", not {other}")),
    }
}

fn strings(j: Option<&J>) -> Option<Vec<String>> {
    j?.as_array()?
        .iter()
        .map(|v| v.as_str().map(str::to_owned))
        .collect()
}

/// The states of a TLC `-dumpTrace json` counterexample, in order.
fn tlc_states(cex: &J) -> Result<Vec<Map<String, J>>, String> {
    let state_j = cex
        .get("state")
        .and_then(J::as_array)
        .ok_or("`counterexample.state` must be a list")?;
    let mut states = Vec::with_capacity(state_j.len());
    for (k, s) in state_j.iter().enumerate() {
        match s.as_array().map(Vec::as_slice) {
            Some([J::Number(n), J::Object(m)]) if n.as_u64() == Some(k as u64 + 1) => {
                states.push(m.clone());
            }
            _ => {
                return Err(format!(
                    "`counterexample.state[{k}]` is not [{}, {{...}}]",
                    k + 1
                ));
            }
        }
    }
    Ok(states)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_tlc_dump_trace_json() -> Result<(), String> {
        let text = r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"Next","location":{"beginLine":9,"beginColumn":9,"endLine":9,"endColumn":18,"module":"M"}},[2,{"x":1}]]],"state":[[1,{"x":0}],[2,{"x":1}]]},"vars":["x"]}"#;
        let d = TraceDoc::parse(text)?;
        assert_eq!(d.source, Source::Tlc);
        assert_eq!(d.states.len(), 2);
        assert_eq!(d.labels[0], None);
        let l = d.labels[1].clone().ok_or("label")?;
        assert_eq!(l.name, "Next");
        assert_eq!(
            l.location.as_deref(),
            Some("line 9, col 9 to line 9, col 18 of module M")
        );
        Ok(())
    }

    #[test]
    fn rejects_a_tlc_document_whose_steps_do_not_connect() {
        let text = r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"Next"},[2,{"x":5}]]],"state":[[1,{"x":0}],[2,{"x":1}]]},"vars":["x"]}"#;
        assert!(TraceDoc::parse(text).is_err());
    }

    #[test]
    fn dive_format_round_trips() -> Result<(), String> {
        let text = r#"{"format":"dive-trace","version":1,"variables":["x"],
            "states":[{"action":null,"values":{"x":0}},{"action":{"name":"A","location":null},"values":{"x":1}}],
            "ending":{"kind":"invariant","name":"Inv"},"length":2}"#;
        let d = TraceDoc::parse(text)?;
        assert_eq!(d.ending, Some(Ending::Invariant("Inv".to_owned())));
        assert_eq!(TraceDoc::from_json(&d.to_json())?, d);
        // Embedded in a `dive check --output json` document.
        let wrapped = json!({"schema_version": 1, "counterexample": d.to_json()});
        assert_eq!(TraceDoc::from_json(&wrapped)?, d);
        Ok(())
    }

    #[test]
    fn bad_prefix_round_trips_only_as_version_seven() -> Result<(), String> {
        let d = TraceDoc::behavior(vec![json!({"x": 0})])?
            .with_ending(Ending::BadPrefix("Safe".into()));
        let j = d.to_json();
        assert_eq!(j["version"], BAD_PREFIX_VERSION);
        assert_eq!(TraceDoc::from_json(&j)?, d);
        let mut old = j.clone();
        old["version"] = J::from(VERSION);
        assert!(TraceDoc::from_json(&old).is_err());
        let mut other = TraceDoc::behavior(vec![json!({"x": 0})])?.to_json();
        other["version"] = J::from(BAD_PREFIX_VERSION);
        assert!(TraceDoc::from_json(&other).is_err());
        Ok(())
    }

    #[test]
    fn terminal_round_trips_only_as_version_eight() -> Result<(), String> {
        let d = TraceDoc::behavior(vec![json!({"x": 0})])?.with_ending(Ending::Terminal);
        let j = d.to_json();
        assert_eq!(j["version"], TERMINAL_VERSION);
        assert_eq!(j["ending"], json!({"kind": "terminal"}));
        assert_eq!(TraceDoc::from_json(&j)?, d);
        let mut old = j.clone();
        old["version"] = J::from(VERSION);
        assert!(TraceDoc::from_json(&old).is_err());
        let mut other = TraceDoc::behavior(vec![json!({"x": 0})])?.to_json();
        other["version"] = J::from(TERMINAL_VERSION);
        assert!(TraceDoc::from_json(&other).is_err());
        assert_eq!(Ending::parse("terminal")?, Ending::Terminal);
        Ok(())
    }

    #[test]
    fn parses_command_line_endings() -> Result<(), String> {
        assert_eq!(
            Ending::parse("invariant:Inv")?,
            Ending::Invariant("Inv".into())
        );
        assert_eq!(Ending::parse("deadlock")?, Ending::Deadlock);
        assert_eq!(Ending::parse("lasso:2")?, Ending::Lasso { back_to: 2 });
        assert_eq!(
            Ending::parse("bad-prefix:Safe")?,
            Ending::BadPrefix("Safe".into())
        );
        assert!(Ending::parse("invariant").is_err());
        assert!(Ending::parse("nonsense").is_err());
        Ok(())
    }
}
