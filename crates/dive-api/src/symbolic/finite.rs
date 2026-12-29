//! Finite induction: enumerate a concrete finite predicate and certify its
//! source obligations.
//!
//! A [`FiniteQuestion`] is a bound model with pure `INIT`, `NEXT`,
//! `INVARIANT` and `CONSTRAINT` roles. [`FiniteQuestion::cover`] closes the
//! initial states under every action and reports the predicate it found;
//! the other methods check a predicate somebody else supplies. Every report
//! is a typed document whose JSON form the symbolic worker reads.
//!
//! The enumeration recurses with the evaluator: run it on a thread with a
//! deep stack when the specification nests deeply.
//!
//! # Example
//!
//! ```
//! use dive_api::symbolic::finite::FiniteQuestion;
//!
//! let analysis = dive_api::dive_sema::analyze_source(
//!     "Flag.tla",
//!     "---- MODULE Flag ----\n\
//!      VARIABLE on\n\
//!      Init == on = FALSE\n\
//!      Next == on' = ~on\n\
//!      TypeOK == on \\in BOOLEAN\n\
//!      ====\n",
//!     &dive_api::dive_sema::Options::default(),
//! );
//! let question = FiniteQuestion::bind(&analysis, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?;
//! let cover = question.cover()?;
//! assert_eq!(cover.expanded, 2);
//! assert_eq!(cover.targets, ["TypeOK"]);
//! # Ok::<(), dive_api::symbolic::ExportError>(())
//! ```

use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;

use dive_eval::next::{Action, Flow, StateVals};
use dive_eval::{ConstBinding, St};
use dive_ir::actions::ActionName;
use dive_ir::{DefId, Expr, ExprId, Ir, OpRef, StdOp};
use dive_model::{BindOptions, Model, Named};
use dive_trace::value_json::{from_json, to_json};
use dive_value::Value as TlaValue;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use dive_symbolic::CancelHook;

use super::{
    ExportError, Revision, candidate, failed, internal, io, limit, rejected, sorted_ir, unsupported,
};

const MAX_STATES: usize = 100_000;
const MAX_GENERATED: u64 = 5_000_000;
/// The limit reported when the cancel hook asks the question to stop.
const INTERRUPTED: &str = "finite induction interrupted";

/// Whether `cancel` asks to stop.
fn canceled(cancel: Option<&CancelHook>) -> Result<(), ExportError> {
    if cancel.is_some_and(|hook| hook()) {
        return Err(limit(INTERRUPTED));
    }
    Ok(())
}

fn lower(analysis: &dive_sema::Analysis) -> Result<Arc<Ir>, ExportError> {
    if !analysis.accepted() {
        return Err(rejected(format!(
            "rejected source: {}",
            crate::analyze::rejection_summary(analysis)
        )));
    }
    Ok(Arc::new(
        dive_ir::lower(analysis).map_err(|error| rejected(format!("{error:?}")))?,
    ))
}

fn load(
    ir: Arc<Ir>,
    text: &str,
    no_deadlock: bool,
    cancel: super::admission::Cancel<'_>,
) -> Result<Model, ExportError> {
    let cfg = dive_config::parse_with(text, dive_config::Options::dive())
        .into_config()
        .ok_or_else(|| rejected("invalid finite safety configuration"))?;
    let refused = [
        ("SYMMETRY", cfg.symmetry.is_some()),
        ("VIEW", cfg.view.is_some()),
        ("ALIAS", cfg.alias.is_some()),
        ("ACTION_CONSTRAINT", !cfg.action_constraints.is_empty()),
        ("PROPERTY", !cfg.properties.is_empty()),
        ("POSTCONDITION", !cfg.postconditions.is_empty()),
        ("PERIODIC", cfg.periodic.is_some()),
        ("RL_REWARD", cfg.rl_reward.is_some()),
        ("POSSIBLE", !cfg.possible.is_empty()),
    ];
    if let Some((feature, _)) = refused.into_iter().find(|(_, present)| *present) {
        return Err(unsupported(format!(
            "{feature} is unsupported in finite induction"
        )));
    }
    if cfg.constants.iter().any(|entry| {
        !matches!(
            entry,
            dive_config::ConstantEntry::Assignment { args, module: None, .. } if args.is_empty()
        )
    }) {
        return Err(unsupported(
            "finite induction requires unscoped value constant assignments",
        ));
    }
    let options = BindOptions {
        no_deadlock,
        ..BindOptions::dive()
    };
    let model = super::admission::bind_reachable(ir, &cfg, &options, cancel)?;
    if let Some(reason) = model.unsupported.first() {
        return Err(unsupported(reason.feature.clone()));
    }
    if let Some(stateful) = model.stateful_checking() {
        return Err(unsupported(format!(
            "{stateful} is unsupported in finite induction"
        )));
    }
    // Only the safety part of a `SPECIFICATION` is checked, as by TLC. A
    // boxed action beyond `[][Next]_vars` would restrict the steps.
    if !model.action_constraints.is_empty() {
        return Err(unsupported(
            "ACTION_CONSTRAINT is unsupported in finite induction",
        ));
    }
    if let Some(message) = assumption_failure(&model)? {
        return Err(failed(format!("{ASSUMPTION}{message}")));
    }
    if !model.output.is_empty() || dive_runtime::admission::effectful(&model) {
        return Err(unsupported(
            "finite induction requires pure bound definitions and no startup diagnostics",
        ));
    }
    if let Some(operator) = representation_observer(&model) {
        return Err(unsupported(format!(
            "finite induction refuses representation-sensitive {}",
            operator.qualified_name()
        )));
    }
    if model.invariants.is_empty() || model.init_actions.is_empty() || model.actions.is_empty() {
        return Err(unsupported(
            "finite induction requires bound INIT, NEXT and INVARIANT roles",
        ));
    }
    Ok(model)
}

/// The failure of a cover that reaches a state without successors while
/// deadlock is checked.
pub(super) const DEADLOCK: &str = "deadlock at an admitted prestate";

/// The start of the failure a false or unevaluable `ASSUME` ends a load
/// with.
pub(super) const ASSUMPTION: &str = "assumption failure: ";

/// What Core says of the first `ASSUME` that is not `TRUE`; TLC ends a
/// false one and one that fails to evaluate alike. A limit of dive or a
/// missing feature is a refusal: it says nothing about the assumption.
fn assumption_failure(model: &Model) -> Result<Option<String>, ExportError> {
    match model.check_assumptions() {
        dive_eval::AssumptionOutcome::AllTrue => Ok(None),
        dive_eval::AssumptionOutcome::Error { error, message, .. }
            if error.class() != dive_eval::ErrorClass::Eval =>
        {
            Err(unsupported(message))
        }
        dive_eval::AssumptionOutcome::False { message, .. }
        | dive_eval::AssumptionOutcome::Error { message, .. } => Ok(Some(message)),
    }
}

/// [`assumption_failure`] of the model a module and a configuration on disk
/// bind to in `profile`, for a route whose own engine does not evaluate
/// `ASSUME`.
pub(super) fn failed_assumption(
    revision: &Revision,
    profile: dive_symbolic::Profile,
    cancel: super::admission::Cancel<'_>,
) -> Result<Option<String>, ExportError> {
    let (module, config) = (&revision.module, &revision.config);
    let analysis = dive_sema::analyze_file(module, &super::search_options(revision))
        .map_err(|error| io(module, &error))?;
    let text = revision.config_text().map_err(|error| io(config, &error))?;
    let (reading, binding) = super::profile_options(profile);
    let cfg = dive_config::parse_with(&text, reading)
        .into_config()
        .ok_or_else(|| rejected("invalid model configuration"))?;
    let model =
        super::admission::bind_with_policy(true, lower(&analysis)?, &cfg, &binding, cancel)?;
    assumption_failure(&model)
}

fn representation_observer(model: &Model) -> Option<StdOp> {
    let ir = &model.ir;
    let roots: Vec<_> = ir
        .defs()
        .iter()
        .enumerate()
        .filter(|(_, def)| !ir.module(def.module).standard)
        .filter_map(|(index, _)| u32::try_from(index).ok().map(DefId))
        .collect();
    let reachable = ir.reachable_defs(&roots);
    let observes = |op| {
        matches!(
            op,
            StdOp::TlcToString
                | StdOp::JsonToJson
                | StdOp::JsonToJsonArray
                | StdOp::JsonToJsonObject
                | StdOp::FiniteSetsIsFiniteSet
                | StdOp::FunctionsIsInjective
        )
    };

    let mut pending = Vec::new();
    for (definition, used) in ir.defs().iter().zip(reachable) {
        if used {
            if let Some(op) = definition.std {
                if observes(op) {
                    return Some(op);
                }
            } else {
                pending.push(definition.body);
            }
        }
    }
    let mut visited = HashSet::new();
    while let Some(expr) = pending.pop() {
        if !visited.insert(expr) {
            continue;
        }
        let expr = ir.expr(expr);
        if let Some(op) = expr.op_refs().into_iter().find_map(|op| match op {
            OpRef::Std(operator) if observes(*operator) => Some(*operator),
            _ => None,
        }) {
            return Some(op);
        }
        if let Expr::Def(id) = expr
            && let Some(op) = ir.def(*id).std.filter(|op| observes(*op))
        {
            return Some(op);
        }
        expr.for_each_child(|child| pending.push(child));
    }
    None
}

fn variables(model: &Model) -> Vec<String> {
    model
        .ir
        .vars()
        .iter()
        .map(|decl| model.ir.decl(*decl).name.clone())
        .collect()
}

fn action_manifest(model: &Model, action: &Action) -> Result<ActionManifest, ExportError> {
    let ActionName::Def(id) = action.name() else {
        return Err(unsupported("an action has no resolved definition name"));
    };
    let ctx = model.evaluator.options().ctx;
    let bindings = action
        .params()
        .iter()
        .map(|(name, value)| Ok((name.clone(), to_json(value, ctx).map_err(unsupported)?)))
        .collect::<Result<Vec<_>, ExportError>>()?;
    Ok(ActionManifest {
        bindings,
        label: action.label().to_owned(),
        name: model.ir.def(id).name.clone(),
    })
}

fn state_json(model: &Model, row: &StateVals) -> Result<Vec<Value>, ExportError> {
    let ctx = model.evaluator.options().ctx;
    row.iter()
        .map(|slot| {
            let value = slot.as_ref().ok_or_else(|| internal("incomplete state"))?;
            to_json(value, ctx).map_err(unsupported)
        })
        .collect()
}

fn decode(model: &Model, row: &Value) -> Result<StateVals, ExportError> {
    let ctx = model.evaluator.options().ctx;
    let values = row
        .as_array()
        .ok_or_else(|| candidate("expected a finite predicate row"))?;
    if values.len() != model.ir.vars().len() {
        return Err(candidate("wrong width in finite predicate"));
    }
    values
        .iter()
        .map(|v| from_json(v, &model.names, ctx).map(Some).map_err(candidate))
        .collect()
}

fn satisfies(model: &Model, propositions: &[Named], row: &StateVals) -> Result<(), ExportError> {
    let state = St::state(Arc::clone(row));
    for proposition in propositions {
        if !model
            .eval_boolean(&proposition.pred, &state)
            .map_err(|error| failed(format!("{error:?}")))?
        {
            return Err(ExportError::Violated {
                message: format!("false predicate {}", proposition.name),
            });
        }
    }
    Ok(())
}

fn admitted(model: &Model, row: &StateVals) -> Result<bool, ExportError> {
    let state = St::state(Arc::clone(row));
    for constraint in &model.constraints {
        if !model
            .eval_boolean(&constraint.pred, &state)
            .map_err(|error| failed(format!("{error:?}")))?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

#[derive(Default)]
struct Coverage {
    cancel: Option<CancelHook>,
    generated: u64,
    initial: u64,
    outside: u64,
    expansions: usize,
    action: Vec<(u64, u64)>,
}

impl Coverage {
    fn emit(&mut self) -> Result<(), ExportError> {
        self.generated += 1;
        if self.generated > MAX_GENERATED {
            return Err(limit("finite induction generated-state limit"));
        }
        canceled(self.cancel.as_ref())
    }
}

struct Candidate {
    rows: Vec<StateVals>,
    members: HashSet<StateVals>,
    fixed: bool,
    retained_boundary: Option<HashSet<StateVals>>,
}

impl Candidate {
    fn new(
        model: &Model,
        rows: Option<Vec<StateVals>>,
        retain_boundary: bool,
    ) -> Result<Self, ExportError> {
        let mut candidate = Self {
            rows: Vec::new(),
            members: HashSet::new(),
            fixed: rows.is_some(),
            retained_boundary: retain_boundary.then(HashSet::new),
        };
        if let Some(rows) = rows {
            if rows.is_empty() || rows.len() > MAX_STATES {
                return Err(super::candidate("invalid number of finite predicate rows"));
            }
            for row in rows {
                if !admitted(model, &row)? || !candidate.members.insert(Arc::clone(&row)) {
                    return Err(super::candidate(
                        "ineligible or duplicate finite predicate row",
                    ));
                }
                satisfies(model, &model.invariants, &row)
                    .map_err(|reason| reason.prefixed("target implication: "))?;
                candidate.rows.push(row);
            }
        }
        Ok(candidate)
    }

    fn retain_boundary(&mut self, row: StateVals) -> Result<(), ExportError> {
        if let Some(boundary) = &mut self.retained_boundary {
            boundary.insert(row);
            if boundary.len() > MAX_STATES {
                return Err(limit("finite induction boundary row limit"));
            }
        }
        Ok(())
    }

    fn require_or_extend(&mut self, row: StateVals, reason: &str) -> Result<(), ExportError> {
        if self.fixed {
            if !self.members.contains(&row) {
                return Err(failed(reason));
            }
        } else if self.members.insert(Arc::clone(&row)) {
            if self.rows.len() == MAX_STATES {
                return Err(limit("finite induction state limit"));
            }
            self.rows.push(row);
        }
        Ok(())
    }
}

fn initial(
    model: &Model,
    candidate: &mut Candidate,
    coverage: &mut Coverage,
) -> Result<(), ExportError> {
    let mut failure: Result<(), ExportError> = Ok(());
    model
        .evaluator
        .init_states(&model.init_actions, &mut |edge| {
            failure = (|| {
                coverage.emit()?;
                coverage.initial += 1;
                let row: StateVals = edge.state.into();
                if !edge.complete() {
                    return Err(failed("incomplete Init"));
                }
                satisfies(model, &model.invariants, &row)?;
                if admitted(model, &row)? {
                    candidate.require_or_extend(row, "Init inclusion")?;
                } else {
                    candidate.retain_boundary(row)?;
                }
                Ok(())
            })();
            if failure.is_ok() {
                Flow::Continue
            } else {
                Flow::Stop
            }
        })
        .map_err(|error| failed(format!("Init generation: {error:?}")))?;
    failure?;
    if coverage.initial == 0 || candidate.rows.is_empty() {
        return Err(failed("empty finite initial question"));
    }
    Ok(())
}

fn exact_cover(
    model: &Model,
    rows: Option<Vec<StateVals>>,
    packed: bool,
    cancel: Option<&CancelHook>,
) -> Result<FiniteCover, ExportError> {
    let mut coverage = Coverage {
        cancel: cancel.cloned(),
        action: vec![(0, 0); model.actions.len()],
        ..Coverage::default()
    };
    let mut candidate = Candidate::new(model, rows, packed)?;
    initial(model, &mut candidate, &mut coverage)?;
    while let Some(source) = candidate.rows.get(coverage.expansions).cloned() {
        canceled(cancel)?;
        let mut ordinal = 0;
        for (index, action) in model.actions.iter().enumerate() {
            let mut failure: Result<(), ExportError> = Ok(());
            let outcome = model
                .evaluator
                .next_states(action, &source, ordinal, &mut |edge| {
                    failure = (|| {
                        coverage.emit()?;
                        coverage.action[index].0 += 1;
                        let row: StateVals = edge.state.into();
                        if !edge.complete() {
                            return Err(failed("incomplete successor"));
                        }
                        // The claimed safety statement includes generated boundary states.
                        satisfies(model, &model.invariants, &row)
                            .map_err(|reason| reason.prefixed("target successor: "))?;
                        if !admitted(model, &row)? {
                            coverage.outside += 1;
                            coverage.action[index].1 += 1;
                            return candidate.retain_boundary(row);
                        }
                        candidate.require_or_extend(row, "action closure")
                    })();
                    if failure.is_ok() {
                        Flow::Continue
                    } else {
                        Flow::Stop
                    }
                })
                .map_err(|error| failed(format!("{}: {error:?}", action.label())))?;
            failure.map_err(|error| error.prefixed(&format!("{}: ", action.label())))?;
            ordinal += outcome.emitted;
        }
        if ordinal == 0 && model.settings.check_deadlock {
            return Err(ExportError::Violated {
                message: DEADLOCK.into(),
            });
        }
        coverage.expansions += 1;
    }
    if !model.take_output().is_empty() {
        return Err(unsupported("finite induction produced diagnostics"));
    }
    let actions = model
        .actions
        .iter()
        .zip(coverage.action)
        .map(|(action, (generated, outside))| {
            let manifest = action_manifest(model, action)?;
            Ok(ActionCoverage {
                bindings: manifest.bindings,
                generated,
                label: manifest.label,
                name: manifest.name,
                outside,
            })
        })
        .collect::<Result<Vec<_>, ExportError>>()?;
    let states = if candidate.fixed || packed {
        None
    } else {
        Some(
            candidate
                .rows
                .iter()
                .map(|row| state_json(model, row))
                .collect::<Result<Vec<_>, _>>()?,
        )
    };
    Ok(FiniteCover {
        actions,
        binding: None,
        boundary: Boundary::CheckTargetBeforeFilter,
        constraints: names(&model.constraints),
        expanded: coverage.expansions,
        generated: coverage.generated,
        initial_generated: coverage.initial,
        outside: coverage.outside,
        producer_targets: None,
        states,
        table: candidate
            .retained_boundary
            .as_ref()
            .map(|boundary| encode_table(model, &candidate.rows, boundary))
            .transpose()?,
        targets: names(&model.invariants),
        variables: variables(model),
    })
}

fn names(roles: &[Named]) -> Vec<String> {
    roles.iter().map(|role| role.name.clone()).collect()
}

type Column = HashMap<TlaValue, usize>;

fn encode_codes(
    rows: &[StateVals],
    columns: &mut [Column],
) -> Result<Vec<Vec<usize>>, ExportError> {
    rows.iter()
        .map(|row| {
            row.iter()
                .zip(columns.iter_mut())
                .map(|(value, column)| {
                    let value = value
                        .as_ref()
                        .ok_or_else(|| internal("incomplete retained value"))?;
                    let next = column.len();
                    Ok(*column.entry(value.clone()).or_insert(next))
                })
                .collect()
        })
        .collect()
}

#[allow(
    clippy::mutable_key_type,
    reason = "semantic value keys are immutable; only their memoized hashes change"
)]
fn encode_table(
    model: &Model,
    inside: &[StateVals],
    outside: &HashSet<StateVals>,
) -> Result<Table, ExportError> {
    let mut boundary: Vec<_> = outside.iter().cloned().collect();
    let ctx = model.evaluator.options().ctx;
    // A stable encoding must exclude HashSet iteration order.
    boundary.sort_by(|left, right| {
        for (left, right) in left.iter().zip(right.iter()) {
            let order = match (left, right) {
                (Some(left), Some(right)) => left.cmp_with(right, ctx.order),
                _ => left.is_some().cmp(&right.is_some()),
            };
            if order != std::cmp::Ordering::Equal {
                return order;
            }
        }
        std::cmp::Ordering::Equal
    });
    let mut columns = vec![HashMap::new(); model.ir.vars().len()];
    let inside = encode_codes(inside, &mut columns)?;
    let boundary = encode_codes(&boundary, &mut columns)?;
    let mut dictionaries = Vec::new();
    for column in columns {
        let mut ordered = vec![Value::Null; column.len()];
        for (value, index) in column {
            ordered[index] = to_json(&value, ctx).map_err(unsupported)?;
        }
        dictionaries.push(ordered);
    }
    Ok(Table {
        boundary,
        columns: dictionaries,
        inside,
    })
}

fn decode_table(
    model: &Model,
    table: &Value,
    boundary: bool,
) -> Result<Vec<StateVals>, ExportError> {
    let ctx = model.evaluator.options().ctx;
    let values = table["columns"]
        .as_array()
        .ok_or_else(|| candidate("missing finite predicate columns"))?;
    if values.len() != model.ir.vars().len() {
        return Err(candidate("wrong number of finite predicate columns"));
    }
    let columns = values
        .iter()
        .map(|column| {
            let values = column
                .as_array()
                .ok_or_else(|| candidate("invalid finite predicate column"))?;
            if values.len() > 2 * MAX_STATES {
                return Err(limit("finite predicate column limit"));
            }
            values
                .iter()
                .map(|value| from_json(value, &model.names, ctx).map_err(candidate))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, ExportError>>()?;
    let raw = table[if boundary { "boundary" } else { "inside" }]
        .as_array()
        .ok_or_else(|| candidate("missing finite predicate rows"))?;
    if raw.len() > MAX_STATES {
        return Err(limit("finite predicate row limit"));
    }
    raw.iter()
        .map(|code| {
            let code = code
                .as_array()
                .ok_or_else(|| candidate("expected finite predicate code"))?;
            if code.len() != columns.len() {
                return Err(candidate("wrong width in finite predicate code"));
            }
            code.iter()
                .zip(&columns)
                .map(|(value, dictionary)| {
                    let index = value.as_u64().and_then(|index| usize::try_from(index).ok());
                    index
                        .and_then(|index| dictionary.get(index))
                        .cloned()
                        .map(Some)
                        .ok_or_else(|| candidate("invalid finite predicate index"))
                })
                .collect()
        })
        .collect()
}

fn bound_question(model: &Model) -> Result<BoundQuestion, ExportError> {
    let ctx = model.evaluator.options().ctx;
    let constants = model
        .ir
        .consts()
        .iter()
        .map(|decl| {
            let decl = model.ir.decl(*decl);
            let id = decl
                .constant
                .ok_or_else(|| internal("expected constant declaration"))?;
            let Some(ConstBinding::Value(value)) = model.evaluator.constant_binding(id) else {
                return Err(unsupported("expected bound constant value"));
            };
            to_json(&value, ctx).map_err(unsupported)
        })
        .collect::<Result<Vec<_>, ExportError>>()?;
    let mut value_overrides = Vec::new();
    for (index, _) in model.ir.defs().iter().enumerate() {
        let id = DefId(u32::try_from(index).map_err(|error| internal(error.to_string()))?);
        if model.evaluator.redirected(id) != id {
            return Err(unsupported(
                "operator redirection is unsupported in finite induction",
            ));
        }
        if let Some(value) = model.evaluator.value_override(id) {
            value_overrides.push((id, to_json(&value, ctx).map_err(unsupported)?));
        }
    }
    let pred = |pred: &dive_model::Pred| ScopedExpr {
        expr: pred.expr,
        scope: pred.scope.def(),
    };
    let actions = model
        .actions
        .iter()
        .map(|action| action_manifest(model, action))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(BoundQuestion {
        init: model.init.iter().map(|init| pred(&init.pred)).collect(),
        next: model.next.as_ref().map(pred),
        actions,
        boundary: Boundary::CheckTargetBeforeFilter,
        constants,
        constraints: model
            .constraints
            .iter()
            .map(|role| (role.name.clone(), pred(&role.pred)))
            .collect(),
        deadlock: model.settings.check_deadlock,
        ir: Arc::clone(&model.ir),
        profile: Profile::Dive,
        value_overrides,
        variables: variables(model),
    })
}

fn target_checks(
    model: &Model,
    table: &Value,
    cancel: Option<&CancelHook>,
) -> Result<usize, ExportError> {
    let (inside, boundary) = (
        decode_table(model, table, false)?,
        decode_table(model, table, true)?,
    );
    if inside.is_empty() {
        return Err(candidate("empty finite predicate"));
    }
    for row in inside.iter().chain(&boundary) {
        canceled(cancel)?;
        satisfies(model, &model.invariants, row)?;
    }
    if !model.take_output().is_empty() {
        return Err(unsupported("finite target evaluation produced diagnostics"));
    }
    Ok(model.invariants.len())
}

fn target_manifest(model: &Model) -> Vec<Target> {
    model
        .invariants
        .iter()
        .map(|role| Target {
            expr: role.pred.expr,
            name: role.name.clone(),
            scope: role.pred.scope.def(),
            source_tokens: model.ir.human_readable_image(role.pred.expr),
        })
        .collect()
}

/// How target invariants meet the state constraints: a generated state is
/// checked against the targets before the constraints filter it.
///
/// ```
/// use dive_api::symbolic::finite::Boundary;
///
/// assert_eq!(
///     serde_json::to_string(&Boundary::CheckTargetBeforeFilter)?,
///     "\"check-target-before-filter\""
/// );
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Boundary {
    /// Targets hold on every generated state, admitted or not.
    #[serde(rename = "check-target-before-filter")]
    CheckTargetBeforeFilter,
}

/// The binding profile a question was bound under.
///
/// ```
/// use dive_api::symbolic::finite::Profile;
///
/// assert_eq!(serde_json::to_string(&Profile::Dive)?, "\"dive\"");
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Profile {
    /// dive's default profile.
    #[serde(rename = "dive")]
    Dive,
}

/// An expression and the definition whose scope it is read in, written
/// `[expr, scope]`.
///
/// ```
/// use dive_api::symbolic::finite::ScopedExpr;
/// use dive_api::symbolic::{DefId, ExprId};
///
/// let role = ScopedExpr { expr: ExprId(41), scope: DefId(12) };
/// assert_eq!(serde_json::to_string(&role)?, "[41,12]");
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(from = "(ExprId, DefId)", into = "(ExprId, DefId)")]
pub struct ScopedExpr {
    /// The expression.
    pub expr: ExprId,
    /// The definition that owns its frame.
    pub scope: DefId,
}

impl From<(ExprId, DefId)> for ScopedExpr {
    fn from((expr, scope): (ExprId, DefId)) -> Self {
        Self { expr, scope }
    }
}

impl From<ScopedExpr> for (ExprId, DefId) {
    fn from(role: ScopedExpr) -> Self {
        (role.expr, role.scope)
    }
}

/// One action instance of the split next-state relation.
///
/// ```
/// use dive_api::symbolic::finite::ActionManifest;
///
/// let action: ActionManifest = serde_json::from_str(
///     r#"{"bindings":[["p",{"model":"a"}]],"label":"<Step(a)>","name":"Step"}"#,
/// )?;
/// assert_eq!(action.bindings[0].0, "p");
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActionManifest {
    /// The values of the action's bound parameters, in the trace value form.
    pub bindings: Vec<(String, Value)>,
    /// The action's label, as traces print it.
    pub label: String,
    /// The name of the action's definition.
    pub name: String,
}

/// An action instance with the number of successors it generated.
///
/// ```
/// use dive_api::symbolic::finite::ActionCoverage;
///
/// let action: ActionCoverage = serde_json::from_str(
///     r#"{"bindings":[],"generated":4,"label":"<Reset>","name":"Reset","outside":1}"#,
/// )?;
/// assert_eq!((action.generated, action.outside), (4, 1));
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActionCoverage {
    /// The values of the action's bound parameters, in the trace value form.
    pub bindings: Vec<(String, Value)>,
    /// Successors generated from predicate states.
    pub generated: u64,
    /// The action's label, as traces print it.
    pub label: String,
    /// The name of the action's definition.
    pub name: String,
    /// Generated successors that the state constraints exclude.
    pub outside: u64,
}

/// A finite predicate as dictionary-coded rows.
///
/// ```
/// use dive_api::symbolic::finite::Table;
///
/// let table: Table = serde_json::from_str(
///     r#"{"boundary":[[1]],"columns":[[false,true]],"inside":[[0]]}"#,
/// )?;
/// assert_eq!(table.columns[0][table.inside[0][0]], false);
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Table {
    /// The generated states the constraints exclude, in value order.
    pub boundary: Vec<Vec<usize>>,
    /// Per state variable, the distinct values in order of first use, in the
    /// trace value form.
    pub columns: Vec<Vec<Value>>,
    /// The predicate's states, in discovery order. A row holds one index
    /// into each column.
    pub inside: Vec<Vec<usize>>,
}

/// The bound question a report answers.
///
/// ```
/// use dive_api::symbolic::finite::FiniteQuestion;
///
/// let analysis = dive_api::dive_sema::analyze_source(
///     "Flag.tla",
///     "---- MODULE Flag ----\nVARIABLE on\nInit == on = FALSE\nNext == on' = ~on\n\
///      TypeOK == on \\in BOOLEAN\n====\n",
///     &dive_api::dive_sema::Options::default(),
/// );
/// let question = FiniteQuestion::bind(&analysis, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?;
/// let binding = question.produce()?.binding.ok_or("no binding")?;
/// assert_eq!(binding.variables, ["on"]);
/// assert!(binding.deadlock);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundQuestion {
    /// The initial predicates.
    #[serde(rename = "Init")]
    pub init: Vec<ScopedExpr>,
    /// The next-state action.
    #[serde(rename = "Next")]
    pub next: Option<ScopedExpr>,
    /// The action instances `Next` splits into.
    pub actions: Vec<ActionManifest>,
    /// How targets meet the constraints.
    pub boundary: Boundary,
    /// The value of each declared constant, in the trace value form.
    pub constants: Vec<Value>,
    /// The `CONSTRAINT` predicates by name.
    pub constraints: Vec<(String, ScopedExpr)>,
    /// Whether deadlock is checked.
    pub deadlock: bool,
    /// The lowered specification.
    #[serde(with = "sorted_ir")]
    pub ir: Arc<Ir>,
    /// The binding profile.
    pub profile: Profile,
    /// Definitions the configuration replaces by a value.
    pub value_overrides: Vec<(DefId, Value)>,
    /// The state variables, in declaration order.
    pub variables: Vec<String>,
}

/// One target invariant as the producer bound it.
///
/// ```
/// use dive_api::symbolic::finite::Target;
///
/// let target: Target = serde_json::from_str(
///     r#"{"expr":79,"name":"TypeOK","scope":16,"source_tokens":"x\\inS"}"#,
/// )?;
/// assert_eq!(target.name, "TypeOK");
/// # Ok::<(), serde_json::Error>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Target {
    /// The invariant's expression.
    pub expr: ExprId,
    /// The configured name.
    pub name: String,
    /// The definition that owns the expression's frame.
    pub scope: DefId,
    /// The source tokens of the expression without whitespace, when the
    /// source is available.
    pub source_tokens: Option<String>,
}

/// The report of one exact cover: a predicate that contains the initial
/// states, is closed under every action and implies the targets.
///
/// ```
/// use dive_api::symbolic::finite::FiniteQuestion;
///
/// let analysis = dive_api::dive_sema::analyze_source(
///     "Flag.tla",
///     "---- MODULE Flag ----\nVARIABLE on\nInit == on = FALSE\nNext == on' = ~on\n\
///      TypeOK == on \\in BOOLEAN\n====\n",
///     &dive_api::dive_sema::Options::default(),
/// );
/// let question = FiniteQuestion::bind(&analysis, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?;
/// let cover = question.cover()?;
/// assert_eq!(cover.generated, 3);
/// assert_eq!(cover.states.map(|rows| rows.len()), Some(2));
/// assert!(cover.table.is_none() && cover.binding.is_none());
/// # Ok::<(), dive_api::symbolic::ExportError>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiniteCover {
    /// Per action instance, what it generated.
    pub actions: Vec<ActionCoverage>,
    /// The bound question, in the certificate modes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub binding: Option<BoundQuestion>,
    /// How targets meet the constraints.
    pub boundary: Boundary,
    /// The names of the `CONSTRAINT` predicates.
    pub constraints: Vec<String>,
    /// Predicate states whose successors were generated.
    pub expanded: usize,
    /// States generated, initial states included.
    pub generated: u64,
    /// Initial states generated.
    pub initial_generated: u64,
    /// Generated successors that the constraints exclude.
    pub outside: u64,
    /// The targets as bound, in the certificate modes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub producer_targets: Option<Vec<Target>>,
    /// The predicate found, one row of values per state, when it was
    /// computed and not coded as a table.
    pub states: Option<Vec<Vec<Value>>>,
    /// The predicate and its boundary as a coded table, when retained.
    pub table: Option<Table>,
    /// The names of the target invariants.
    pub targets: Vec<String>,
    /// The state variables, in declaration order.
    pub variables: Vec<String>,
}

/// The report of [`FiniteQuestion::targets`].
///
/// ```
/// use dive_api::symbolic::finite::FiniteQuestion;
///
/// let analysis = dive_api::dive_sema::analyze_source(
///     "Flag.tla",
///     "---- MODULE Flag ----\nVARIABLE on\nInit == on = FALSE\nNext == on' = ~on\n\
///      TypeOK == on \\in BOOLEAN\n====\n",
///     &dive_api::dive_sema::Options::default(),
/// );
/// let question = FiniteQuestion::bind(&analysis, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?;
/// let table = serde_json::to_value(question.produce()?.table)?;
/// assert_eq!(question.targets(&table)?.checked, 1);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetChecks {
    /// The bound question.
    pub binding: BoundQuestion,
    /// The number of target invariants evaluated on every row.
    pub checked: usize,
    /// The targets as bound.
    pub producer_targets: Vec<Target>,
}

/// A bound finite-induction question.
///
/// ```
/// use dive_api::symbolic::finite::FiniteQuestion;
///
/// let analysis = dive_api::dive_sema::analyze_source(
///     "Flag.tla",
///     "---- MODULE Flag ----\nVARIABLE on\nInit == on = FALSE\nNext == on' = ~on\n\
///      TypeOK == on \\in BOOLEAN\n====\n",
///     &dive_api::dive_sema::Options::default(),
/// );
/// let question = FiniteQuestion::bind(&analysis, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?;
/// let produced = question.produce()?;
/// let table = serde_json::to_value(&produced.table)?;
/// let checked = question.check(&table)?;
/// assert_eq!(checked.generated, produced.generated);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct FiniteQuestion {
    model: Model,
    cancel: Option<CancelHook>,
}

impl std::fmt::Debug for FiniteQuestion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FiniteQuestion")
            .field("variables", &variables(&self.model))
            .finish_non_exhaustive()
    }
}

impl FiniteQuestion {
    /// Binds an analyzed specification to the text of a model configuration.
    ///
    /// # Errors
    ///
    /// The input is rejected, or the model uses something finite induction
    /// does not admit: `SYMMETRY`, `VIEW`, `ACTION_CONSTRAINT`, properties,
    /// effectful or representation-sensitive operators, or a missing `INIT`,
    /// `NEXT` or `INVARIANT`. A false `ASSUME` is [`ExportError::Failed`].
    pub fn bind(analysis: &dive_sema::Analysis, config: &str) -> Result<Self, ExportError> {
        let model = load(lower(analysis)?, config, false, None)?;
        Ok(Self {
            model,
            cancel: None,
        })
    }

    /// Reads a module and a model configuration from disk and binds them, as
    /// [`FiniteQuestion::bind`] does.
    ///
    /// # Errors
    ///
    /// A file cannot be read, or [`FiniteQuestion::bind`] refuses the model.
    pub fn load(module: &Path, config: &Path) -> Result<Self, ExportError> {
        Self::load_revision(&Revision::new(module, config))
    }

    /// [`load`](Self::load) for a [`Revision`], with its module search
    /// directories.
    ///
    /// # Errors
    ///
    /// As [`load`](Self::load).
    pub fn load_revision(revision: &Revision) -> Result<Self, ExportError> {
        Self::load_for_check(revision, None)
    }

    pub(super) fn load_for_check(
        revision: &Revision,
        cancel: super::admission::Cancel<'_>,
    ) -> Result<Self, ExportError> {
        let (module, config) = (&revision.module, &revision.config);
        let analysis = dive_sema::analyze_file(module, &super::search_options(revision))
            .map_err(|error| io(module, &error))?;
        let ir = lower(&analysis)?;
        let text = revision.config_text().map_err(|error| io(config, &error))?;
        let model = load(ir, &text, revision.no_deadlock, cancel)?;
        Ok(Self {
            model,
            cancel: None,
        })
    }

    /// The question with `cancel` polled while it enumerates states: once
    /// the hook answers `true`, every check ends with the limit
    /// `finite induction interrupted`.
    ///
    /// ```
    /// use std::sync::Arc;
    /// use dive_api::symbolic::{ExportError, finite::FiniteQuestion};
    ///
    /// let analysis = dive_api::dive_sema::analyze_source(
    ///     "Flag.tla",
    ///     "---- MODULE Flag ----\nVARIABLE on\nInit == on = FALSE\nNext == on' = ~on\n\
    ///      TypeOK == on \\in BOOLEAN\n====\n",
    ///     &dive_api::dive_sema::Options::default(),
    /// );
    /// let question = FiniteQuestion::bind(&analysis, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")?
    ///     .with_cancel(Arc::new(|| true));
    /// let Err(ExportError::Limit { message }) = question.produce() else {
    ///     return Err("expected the interrupt".into());
    /// };
    /// assert_eq!(message, "finite induction interrupted");
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[must_use]
    pub fn with_cancel(mut self, cancel: CancelHook) -> Self {
        self.cancel = Some(cancel);
        self
    }

    fn certified(&self, mut cover: FiniteCover) -> Result<FiniteCover, ExportError> {
        cover.binding = Some(bound_question(&self.model)?);
        cover.producer_targets = Some(target_manifest(&self.model));
        Ok(cover)
    }

    /// Computes the least predicate that contains the admitted initial
    /// states and is closed under every action, and reports its states.
    ///
    /// # Errors
    ///
    /// A target invariant is false on a generated state, an admitted state
    /// deadlocks while deadlock is checked, or a size limit is reached.
    pub fn cover(&self) -> Result<FiniteCover, ExportError> {
        exact_cover(&self.model, None, false, self.cancel.as_ref())
    }

    /// Checks that `rows`, a JSON array with one array of values per state,
    /// is an exact cover.
    ///
    /// # Errors
    ///
    /// As [`FiniteQuestion::cover`]; also when `rows` is malformed, is not
    /// closed, or leaves out an initial state.
    pub fn cover_rows(&self, rows: &Value) -> Result<FiniteCover, ExportError> {
        let rows = rows
            .as_array()
            .ok_or_else(|| candidate("expected finite predicate rows"))?;
        let rows = rows
            .iter()
            .map(|row| decode(&self.model, row))
            .collect::<Result<Vec<_>, _>>()?;
        exact_cover(&self.model, Some(rows), false, self.cancel.as_ref())
    }

    /// Computes the cover as [`FiniteQuestion::cover`] does and reports it as
    /// a coded [`Table`] with the bound question and targets.
    ///
    /// # Errors
    ///
    /// As [`FiniteQuestion::cover`].
    pub fn produce(&self) -> Result<FiniteCover, ExportError> {
        self.certified(exact_cover(&self.model, None, true, self.cancel.as_ref())?)
    }

    /// Checks that the `inside` rows of `table`, the JSON form of a
    /// [`Table`], are an exact cover.
    ///
    /// # Errors
    ///
    /// As [`FiniteQuestion::cover_rows`].
    pub fn check(&self, table: &Value) -> Result<FiniteCover, ExportError> {
        let rows = decode_table(&self.model, table, false)?;
        self.certified(exact_cover(
            &self.model,
            Some(rows),
            false,
            self.cancel.as_ref(),
        )?)
    }

    /// Checks `table` as [`FiniteQuestion::check`] does and reports the
    /// re-derived table, boundary included.
    ///
    /// # Errors
    ///
    /// As [`FiniteQuestion::cover_rows`].
    pub fn freeze(&self, table: &Value) -> Result<FiniteCover, ExportError> {
        let rows = decode_table(&self.model, table, false)?;
        self.certified(exact_cover(
            &self.model,
            Some(rows),
            true,
            self.cancel.as_ref(),
        )?)
    }

    /// Evaluates the target invariants on every `inside` and `boundary` row
    /// of `table`.
    ///
    /// # Errors
    ///
    /// `table` is malformed or empty, or a target is false on a row.
    pub fn targets(&self, table: &Value) -> Result<TargetChecks, ExportError> {
        let checked = target_checks(&self.model, table, self.cancel.as_ref())?;
        Ok(TargetChecks {
            binding: bound_question(&self.model)?,
            checked,
            producer_targets: target_manifest(&self.model),
        })
    }
}

#[cfg(test)]
mod limits {
    use super::{
        Arc, Candidate, Coverage, HashSet, MAX_GENERATED, MAX_STATES, StateVals, TlaValue, limit,
    };

    #[test]
    fn generated_counts_include_the_last_allowed_emission() {
        assert_eq!(MAX_GENERATED, 5_000_000);
        let mut coverage = Coverage {
            generated: MAX_GENERATED - 1,
            ..Coverage::default()
        };
        assert_eq!(coverage.emit(), Ok(()));
        assert_eq!(
            coverage.emit(),
            Err(limit("finite induction generated-state limit"))
        );
    }

    #[test]
    fn distinct_and_boundary_limits_apply_only_to_new_rows() {
        assert_eq!(MAX_STATES, 100_000);
        let row = |i: usize| -> StateVals { Arc::from([Some(TlaValue::int(i.into()))]) };
        let mut candidate = Candidate {
            rows: Vec::new(),
            members: HashSet::new(),
            fixed: false,
            retained_boundary: Some(HashSet::new()),
        };
        for index in (0..MAX_STATES).chain([0]) {
            assert_eq!(candidate.require_or_extend(row(index), "step"), Ok(()));
            assert_eq!(
                candidate.retain_boundary(row(index + MAX_STATES + 1)),
                Ok(())
            );
        }
        assert_eq!(candidate.rows.len(), MAX_STATES);
        assert_eq!(
            candidate.require_or_extend(row(MAX_STATES), "step"),
            Err(limit("finite induction state limit"))
        );
        assert_eq!(
            candidate.retain_boundary(row(2 * MAX_STATES + 1)),
            Err(limit("finite induction boundary row limit"))
        );
    }
}
