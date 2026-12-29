//! `--const-init`: one check over a family of constant values.
//!
//! The operator named by `--const-init` is a conjunction. Each constant the
//! configuration leaves unassigned needs a bounding conjunct `C = e`,
//! `C \in S` or `C \subseteq S`, which may read constants bounded before it;
//! every other conjunct filters. A member of the family is an assignment that
//! satisfies the whole operator and every `ASSUME`.
//!
//! Each member is checked on its own, by the ordinary strategy, under the
//! configuration with the member's values appended, so a counterexample is
//! replayed against that configuration. A violation of any member is
//! reported with the values, picking the shortest trace found. A family
//! passes only if every member does. An empty family never does. `distinct` and
//! `generated` are sums over the members and `depth` is the maximum, as for
//! the specification with the open constants turned into variables that
//! `Init` picks and no step changes.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use dive_eval::{AssumptionOutcome, ConstBinding, HostControl, HostControlScope, St};
use dive_ir::{BuiltinOp, ConstId, DefId, Expr, ExprId, Ir, JunctionKind, Level, OpRef, StdOp};
use dive_model::ControlledBindError;
use dive_symbolic::{Error, Json, Profile, Row, StopReason, formats, pyjson};
use serde_json::Value;

use super::request::{CheckRequest, Outcome, Status, Strategy, UsageError};
use super::strategy::symbolic::printed;
use super::{files, lower, on_binding_stack, profile_options, search_options};

/// The most assignments one family may enumerate.
const MEMBER_LIMIT: usize = 10_000;

/// The most members a set bounded by `\subseteq` may have.
const SUBSET_LIMIT: usize = 13;

/// The values of one member, by constant, in the order they are bounded.
type Assignment = Vec<(String, Value)>;

/// The members to check and the assignments the `ASSUME`s removed.
#[derive(Debug)]
struct Family {
    members: Vec<Assignment>,
    excluded: u64,
}

/// Checks the family of `request`, delivering one result row.
pub(super) fn check(
    request: &CheckRequest,
    name: &str,
    rows: &mut dyn FnMut(&Row),
) -> Result<Outcome, UsageError> {
    let started = Instant::now();
    let finish = |mut row: Row, status, rows: &mut dyn FnMut(&Row)| {
        row.insert("profile", request.profile().as_str());
        rows(&row);
        Ok(Outcome::Done(status))
    };
    let family = match enumerate(request, name, started) {
        Ok(family) => family,
        Err(error) => {
            let error = super::budget::over_limit(error);
            return finish(Row::terminal(&error), error.status(), rows);
        }
    };
    let scratch = match Scratch::new() {
        Ok(scratch) => scratch,
        Err(error) => return finish(Row::terminal(&error), error.status(), rows),
    };
    let mut results = Vec::with_capacity(family.members.len());
    for (index, member) in family.members.iter().enumerate() {
        let run = match run_member(request, &scratch, index, member, started) {
            Ok(run) => run?,
            Err(error) => {
                results.push(Member::stopped(index, &error));
                break;
            }
        };
        // Nothing further can be established after a stop or an internal
        // error.
        let last = matches!(run.status, Status::Stopped | Status::Error);
        results.push(run);
        if last {
            break;
        }
    }
    Ok(report(request, name, &family, results, started, rows))
}

/// One member's rows and status.
struct Member {
    index: usize,
    rows: Vec<Row>,
    status: Status,
    trace: Option<PathBuf>,
    /// What binding the member says before any state is explored.
    warnings: Vec<String>,
}

impl Member {
    fn stopped(index: usize, error: &Error) -> Self {
        Self {
            index,
            rows: vec![Row::terminal(error)],
            status: error.status(),
            trace: None,
            warnings: Vec::new(),
        }
    }

    fn number(&self, key: &str) -> Option<u64> {
        let value = self.rows.last()?.get(key)?.as_int()?;
        u64::try_from(value).ok()
    }

    fn liveness_violation(&self) -> bool {
        self.rows
            .last()
            .and_then(|row| row.get("verdict"))
            .and_then(Json::as_str)
            == Some("liveness-violation")
    }

    /// A temporal result keeps the depth of the entire state graph. Count
    /// the states in the validated witness, including for a trace on disk.
    fn witness_length(&self) -> Option<u64> {
        #[derive(serde::Deserialize)]
        struct Witness {
            states: Vec<serde::de::IgnoredAny>,
        }

        if !self.liveness_violation() {
            return self.number("depth");
        }
        let length = if let Some(path) = &self.trace {
            let file = std::io::BufReader::new(fs::File::open(path).ok()?);
            let witness: Witness = serde_json::from_reader(file).ok()?;
            witness.states.len()
        } else {
            let Json::Array(states) = self.rows.last()?.get("trace")?.get("states")? else {
                return None;
            };
            states.len()
        };
        u64::try_from(length).ok()
    }
}

fn run_member(
    request: &CheckRequest,
    scratch: &Scratch,
    index: usize,
    member: &Assignment,
    started: Instant,
) -> Result<Result<Member, UsageError>, Error> {
    let revision = request
        .revisions
        .first()
        .ok_or_else(|| Error::Bug("a check without a revision".to_owned()))?;
    let base = read(&revision.config)?;
    let config = scratch.0.join(format!("member-{index}.cfg"));
    let text = configuration(&base, member, &[], request.profile())?;
    fs::write(&config, text).map_err(|error| Error::refusal(error.to_string()))?;

    let mut single = request.clone();
    single.const_init = None;
    // Only the selected result may publish files in the run directory.
    single.run_dir = None;
    if let Some(revision) = single.revisions.first_mut() {
        revision.config = config;
    }
    if matches!(single.strategy, Strategy::Auto { .. }) {
        single.strategy = Strategy::Symbolic;
    }
    let trace = request
        .trace
        .is_some()
        .then(|| scratch.0.join(format!("member-{index}.trace.json")));
    single.trace.clone_from(&trace);
    single.budget.time_limit = remaining(request, started)?;
    let warnings = match single.revisions.first().map(|revision| {
        super::startup_for(
            revision,
            request.profile(),
            super::Applies::default(),
            &single.budget,
        )
    }) {
        Some(super::Startup::Warnings(found)) => found,
        _ => Vec::new(),
    };
    single.budget.time_limit = remaining(request, started)?;
    let mut rows = Vec::new();
    let outcome = super::check(&single, &mut |row| rows.push(row.clone()));
    Ok(match outcome {
        Ok(Outcome::Done(status)) => Ok(Member {
            index,
            rows,
            status,
            trace,
            warnings,
        }),
        Ok(Outcome::UseCore { .. }) => {
            return Err(Error::Bug("a family member asked for Core".to_owned()));
        }
        Err(error) => Err(error),
    })
}

/// Picks the rows of the family's result and delivers them.
fn report(
    request: &CheckRequest,
    name: &str,
    family: &Family,
    mut results: Vec<Member>,
    started: Instant,
    rows: &mut dyn FnMut(&Row),
) -> Outcome {
    let config = request
        .revisions
        .first()
        .map(|revision| printed(0, &revision.config))
        .unwrap_or_default();
    let complete = results.len() == family.members.len()
        && results
            .iter()
            .all(|run| matches!(run.status, Status::Success | Status::Violation));
    // Temporal search can return any fair cycle. Even a shorter safety
    // trace cannot establish a minimum across all the members in that case.
    let shortest = complete && !results.iter().any(Member::liveness_violation);
    // Equal lengths keep the order of enumeration.
    let violation = results
        .iter()
        .enumerate()
        .filter(|(_, run)| run.status == Status::Violation)
        .min_by_key(|(at, run)| (run.witness_length().unwrap_or(u64::MAX), *at))
        .map(|(at, _)| at);
    let other = violation.or_else(|| results.iter().position(|run| run.status != Status::Success));
    let mut warnings: Vec<&str> = Vec::new();
    for warning in results.iter().flat_map(|run| &run.warnings) {
        if !warnings.contains(&warning.as_str()) {
            warnings.push(warning);
        }
    }
    let warnings: Vec<Json> = warnings.into_iter().map(Json::from).collect();
    let annotate = |row: &mut Row| {
        if !warnings.is_empty() {
            row.insert("warnings", Json::Array(warnings.clone()));
        }
        row.insert("const_init", name)
            .insert("instances", family.members.len())
            .insert("excluded_by_assume", family.excluded);
    };
    if let Some(at) = other {
        let run = results.swap_remove(at);
        let constants = family
            .members
            .get(run.index)
            .map_or(Json::Null, |member| constants(member));
        let trace = publish(request.trace.as_deref(), run.trace.as_deref());
        for mut row in run.rows {
            if row.get("config").is_some() {
                row.insert("config", config.as_str());
            }
            annotate(&mut row);
            row.insert("constants", constants.clone());
            if run.status == Status::Violation {
                row.insert("shortest", shortest);
                if row.get("trace_file").is_some() {
                    match &trace {
                        Ok(Some(path)) => {
                            row.insert("trace_file", path.as_str());
                        }
                        Ok(None) => {
                            row.remove("trace_file");
                        }
                        Err(error) => {
                            row.remove("trace_file");
                            row.insert("trace_error", error.to_string());
                        }
                    }
                }
            }
            row.seconds(started.elapsed().as_secs_f64());
            rows(&row);
        }
        return Outcome::Done(run.status);
    }
    let Some(mut row) = results.first().and_then(|run| run.rows.last()).cloned() else {
        let error = Error::Bug("a family without a result".to_owned());
        rows(&Row::terminal(&error));
        return Outcome::Done(error.status());
    };
    sum(&mut row, &results);
    row.insert("config", config.as_str());
    let module = request
        .revisions
        .first()
        .map(|revision| printed(0, &revision.module))
        .unwrap_or_default();
    row.envelope(formats::REPORT, &module, &config);
    annotate(&mut row);
    row.seconds(started.elapsed().as_secs_f64());
    rows(&row);
    Outcome::Done(Status::Success)
}

/// Turns the first member's success row into the family's: counts are summed,
/// `depth` is the maximum, and a field on which members differ is dropped.
fn sum(row: &mut Row, results: &[Member]) {
    let differing: Vec<String> = row
        .iter()
        .filter(|(key, value)| {
            results
                .iter()
                .any(|run| run.rows.last().and_then(|other| other.get(key)) != Some(*value))
        })
        .map(|(key, _)| key.to_owned())
        .collect();
    for key in &differing {
        if !matches!(key.as_str(), "distinct" | "generated" | "depth") {
            row.remove(key);
        }
    }
    for key in ["distinct", "generated"] {
        let total = results
            .iter()
            .map(|run| run.rows.last().and_then(|row| row.get(key)?.as_int()))
            .collect::<Option<Vec<_>>>()
            .and_then(|values| {
                let (first, rest) = values.split_first()?;
                let mut total = (*first).clone();
                for value in rest {
                    total += *value;
                }
                Some(total)
            });
        match total {
            Some(total) => {
                row.insert(key, Json::from(total));
            }
            None => {
                row.remove(key);
            }
        }
    }
    if let Some(depth) = results.iter().filter_map(|run| run.number("depth")).max() {
        row.insert("depth", depth);
    }
    // The size of one member's diagram says nothing about the family, even
    // where every member's is the same.
    row.remove("reachable_bdd_nodes");
}

/// Writes the reported member's trace to the file the request names.
fn publish(to: Option<&Path>, from: Option<&Path>) -> Result<Option<String>, Error> {
    let (Some(to), Some(from)) = (to, from) else {
        return Ok(None);
    };
    let bytes = fs::read(from).map_err(|error| Error::refusal(error.to_string()))?;
    files::write_atomic(to, &bytes).map_err(|error| Error::refusal(error.to_string()))?;
    Ok(Some(to.to_string_lossy().into_owned()))
}

fn constants(member: &[(String, Value)]) -> Json {
    Json::object(
        member
            .iter()
            .map(|(name, value)| (name.as_str(), pyjson::from_serde(value))),
    )
}

fn read(path: &Path) -> Result<String, Error> {
    fs::read_to_string(path).map_err(|error| Error::refusal(format!("{}: {error}", path.display())))
}

/// The time left of the request's limit.
fn remaining(
    request: &CheckRequest,
    started: Instant,
) -> Result<Option<std::time::Duration>, Error> {
    if let Some(cancel) = &request.budget.cancel
        && cancel.load(Ordering::Relaxed)
    {
        return Err(Error::Stopped(StopReason::Budget("interrupted".to_owned())));
    }
    let Some(limit) = request.budget.time_limit else {
        return Ok(None);
    };
    limit
        .checked_sub(started.elapsed())
        .filter(|left| !left.is_zero())
        .map(Some)
        .ok_or_else(|| Error::Stopped(StopReason::Budget("time limit".to_owned())))
}

/// `base` with the values of `assigned` and a placeholder for each of
/// `unassigned` added.
fn configuration(
    base: &str,
    assigned: &[(String, Value)],
    unassigned: &[String],
    profile: Profile,
) -> Result<String, Error> {
    let mut text = base.to_owned();
    for (name, value) in assigned {
        let literal = literal(value, profile)?;
        let _ = write!(text, "\nCONSTANT {name} = {literal}");
    }
    for name in unassigned {
        let _ = write!(text, "\nCONSTANT {name} = {{}}");
    }
    text.push('\n');
    Ok(text)
}

/// `value`, in the trace's JSON form, as a configuration file writes it.
fn literal(value: &Value, profile: Profile) -> Result<String, Error> {
    let unwritable = || {
        Error::refusal(format!(
            "--const-init value {value} cannot be written in a configuration file"
        ))
    };
    Ok(match value {
        Value::Bool(flag) => if *flag { "TRUE" } else { "FALSE" }.to_owned(),
        Value::Number(number) => {
            let text = number.to_string();
            // TLC's cfg grammar has no negative numbers.
            if text.starts_with('-') && profile == Profile::Tlc {
                return Err(unwritable());
            }
            text
        }
        Value::String(text) => {
            if text
                .chars()
                .any(|c| c == '"' || c == '\\' || c.is_control())
            {
                return Err(unwritable());
            }
            format!("\"{text}\"")
        }
        Value::Object(members) => {
            if let Some(Value::String(name)) = members.get("model") {
                name.clone()
            } else if let Some(Value::Array(items)) = members.get("set") {
                let items = items
                    .iter()
                    .map(|item| literal(item, profile))
                    .collect::<Result<Vec<_>, _>>()?;
                format!("{{{}}}", items.join(", "))
            } else {
                return Err(unwritable());
            }
        }
        _ => return Err(unwritable()),
    })
}

/// A conjunct and the definition whose frame it is read in.
type Conjunct = (DefId, ExprId);

/// A constant's bounding conjunct.
struct Bound {
    name: String,
    op: BuiltinOp,
    def: DefId,
    domain: ExprId,
}

/// The definition whose body a use of `def` evaluates under the
/// configuration, as the evaluator resolves it: the target of `def <- D`, or
/// `def` itself. `None` when the configuration assigns `def` a value, so that
/// no body is read.
fn resolved(model: &dive_model::Model, def: DefId) -> Option<DefId> {
    let target = model.evaluator.redirected(def);
    if target == def {
        (!model.evaluator.is_value_override(def)).then_some(def)
    } else {
        Some(target)
    }
}

/// The conjuncts of `expr`, through the definitions it names.
fn conjuncts(model: &dive_model::Model, def: DefId, expr: ExprId, out: &mut Vec<Conjunct>) {
    let ir = model.evaluator.ir();
    match ir.expr(expr) {
        Expr::Junction {
            kind: JunctionKind::And,
            items,
            ..
        } => {
            for &item in items {
                conjuncts(model, def, item, out);
            }
        }
        Expr::Label { body, .. } => conjuncts(model, def, *body, out),
        Expr::Def(inner) => match resolved(model, *inner).map(|d| (d, ir.def(d))) {
            Some((d, target)) if target.params.is_empty() && target.std.is_none() => {
                conjuncts(model, d, target.body, out);
            }
            _ => out.push((def, expr)),
        },
        _ => out.push((def, expr)),
    }
}

/// The name of the constant `expr` is a use of.
fn constant_name(ir: &Ir, expr: ExprId) -> Option<&str> {
    let decl = match ir.expr(expr) {
        Expr::Const(id) => *ir.consts().get(id.index())?,
        Expr::SubstRef {
            decl,
            primed: false,
        } => *decl,
        _ => return None,
    };
    Some(ir.decl(decl).name.as_str())
}

/// The constants `root` reads, through the definitions it uses as the
/// configuration resolves them: `D <- E`, a substituted constant and a
/// replaced standard operator.
fn reads(model: &dive_model::Model, root: ExprId) -> BTreeSet<String> {
    let ir = model.evaluator.ir();
    // Every copy of a standard operator may be reached through a replacement
    // of any one of them.
    let replaced: Vec<(StdOp, DefId)> = (0..ir.defs().len())
        .filter_map(|i| {
            let def = DefId(u32::try_from(i).ok()?);
            let target = model.evaluator.redirected(def);
            (target != def).then(|| ir.def(def).std.map(|op| (op, target)))?
        })
        .collect();
    let replacements = |op: StdOp| {
        replaced
            .iter()
            .filter(move |(other, _)| *other == op)
            .map(|&(_, target)| target)
    };
    let bound = |id: ConstId| match model.evaluator.constant_binding(id) {
        Some(ConstBinding::Def(target)) => resolved(model, target),
        _ => None,
    };
    let mut names = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut exprs = vec![root];
    while let Some(e) = exprs.pop() {
        let node = ir.expr(e);
        let mut used = Vec::new();
        let mut targets = Vec::new();
        if let Some(name) = constant_name(ir, e) {
            names.insert(name.to_owned());
        }
        match node {
            Expr::Def(d) => used.push(*d),
            Expr::Let { defs: local, .. } => used.extend(local.iter().copied()),
            Expr::Const(id) => targets.extend(bound(*id)),
            Expr::SubstRef { decl, .. } => {
                targets.extend(ir.decl(*decl).constant.and_then(bound));
            }
            _ => {}
        }
        for op in node.op_refs() {
            match op {
                OpRef::Def(d) => used.push(*d),
                OpRef::Std(op) => targets.extend(replacements(*op)),
                OpRef::Const(id) => targets.extend(bound(*id)),
                _ => {}
            }
        }
        for d in used {
            if let Some(op) = ir.def(d).std {
                targets.extend(replacements(op));
            }
            targets.extend(resolved(model, d));
        }
        for d in targets {
            if seen.insert(d.index()) && ir.def(d).std.is_none() {
                exprs.push(ir.def(d).body);
            }
        }
        node.for_each_child(|child| exprs.push(child));
    }
    names
}

/// The source of one enumeration.
struct Source {
    ir: Arc<Ir>,
    base: String,
    open: Vec<String>,
    profile: Profile,
    control: Option<Arc<dyn HostControl>>,
}

/// A bound model, whose evaluator the run's limits stop.
struct Watched {
    model: dive_model::Model,
    _scope: Option<HostControlScope>,
}

impl std::ops::Deref for Watched {
    type Target = dive_model::Model;

    fn deref(&self) -> &Self::Target {
        &self.model
    }
}

impl Source {
    /// The model bound with `assigned`; the open constants not in it hold a
    /// placeholder that nothing evaluated here reads.
    fn bind(&self, assigned: &Assignment) -> Result<Watched, Error> {
        let unassigned: Vec<String> = self
            .open
            .iter()
            .filter(|name| assigned.iter().all(|(bound, _)| bound != *name))
            .cloned()
            .collect();
        let text = configuration(&self.base, assigned, &unassigned, self.profile)?;
        let (reading, binding) = profile_options(self.profile);
        let parsed = dive_config::parse_with(&text, reading);
        let reason = parsed.error().map_or_else(
            || "invalid configuration".to_owned(),
            |error| format!("invalid configuration: {}", error.message),
        );
        let mut cfg = parsed.into_config().ok_or_else(|| Error::refusal(reason))?;
        // Enumeration reads constants, definitions and `ASSUME`s only. An
        // invariant of the constants must not be read against a placeholder.
        cfg.invariants.clear();
        cfg.properties.clear();
        let model = dive_model::bind_reachable_controlled(
            self.ir.clone(),
            &cfg,
            &binding,
            self.control.clone(),
        )
        .map_err(|error| match error {
            ControlledBindError::Binding(failure) => Error::refusal(format!("{failure:?}")),
            other => Error::refusal(other.to_string()),
        })?;
        let scope = self
            .control
            .clone()
            .map(|control| model.evaluator.host_control(Some(control)))
            .transpose()
            .map_err(|error| Error::Bug(error.to_string()))?;
        Ok(Watched {
            model,
            _scope: scope,
        })
    }
}

fn evaluate(model: &dive_model::Model, (def, expr): Conjunct) -> Result<dive_value::Value, Error> {
    model
        .evaluator
        .eval_in(def, expr, &St::constant())
        .map_err(|error| Error::refusal(format!("--const-init: evaluation error: {error}")))
}

/// The values `bound` offers its constant under `model`.
fn domain(model: &dive_model::Model, bound: &Bound) -> Result<Vec<Value>, Error> {
    let value = evaluate(model, (bound.def, bound.domain))?;
    let ctx = model.evaluator.options().ctx;
    // Count a set before listing it, so that a wide bound is refused without
    // building its members.
    if bound.op != BuiltinOp::Eq
        && let dive_value::Value::Set(set) = &value
        && !set.is_infinite()
    {
        let most = if bound.op == BuiltinOp::In {
            MEMBER_LIMIT
        } else {
            SUBSET_LIMIT
        };
        let size = set.size(ctx).map_err(|_| too_many())?;
        if usize::try_from(size).map_or(true, |size| size > most) {
            return Err(too_many());
        }
    }
    let value = dive_trace::value_json::to_json(&value, ctx).map_err(|why| {
        Error::refusal(format!("--const-init: the bound of {}: {why}", bound.name))
    })?;
    if bound.op == BuiltinOp::Eq {
        return Ok(vec![value]);
    }
    let Some(items) = value.get("set").and_then(Value::as_array) else {
        return Err(Error::refusal(format!(
            "--const-init: the bound of {} is not a set",
            bound.name
        )));
    };
    if bound.op == BuiltinOp::In {
        return Ok(items.clone());
    }
    Ok((0_usize..1 << items.len())
        .map(|mask| {
            let chosen: Vec<&Value> = items
                .iter()
                .enumerate()
                .filter(|(at, _)| mask & (1 << at) != 0)
                .map(|(_, item)| item)
                .collect();
            serde_json::json!({ "set": chosen })
        })
        .collect())
}

fn too_many() -> Error {
    Error::refusal(format!(
        "--const-init admits more than {MEMBER_LIMIT} assignments"
    ))
}

/// The root constants `cfg` assigns, and those it leaves open.
fn constant_names(
    ir: &Ir,
    cfg: &dive_config::ModelConfig,
) -> Result<(BTreeSet<String>, Vec<String>), Error> {
    let named: BTreeSet<&str> = cfg
        .constants
        .iter()
        .filter_map(|entry| match entry {
            dive_config::ConstantEntry::Assignment {
                name, module: None, ..
            }
            | dive_config::ConstantEntry::Substitution {
                name, module: None, ..
            } => Some(name.text.as_str()),
            _ => None,
        })
        .collect();
    let (assigned, open): (Vec<_>, Vec<_>) = ir
        .module(ir.root())
        .tlc_constants
        .iter()
        .map(|&id| ir.decl(id))
        .filter(|decl| decl.arity == 0)
        .map(|decl| decl.name.clone())
        .partition(|name| named.contains(name.as_str()));
    if open.is_empty() {
        return Err(Error::refusal(
            "--const-init: the configuration assigns every constant",
        ));
    }
    Ok((assigned.into_iter().collect(), open))
}

/// The definition and body `--const-init name` reads.
fn root(model: &dive_model::Model, name: &str) -> Result<(DefId, ExprId), Error> {
    let ir = model.evaluator.ir();
    ir.root_def(name)
        .filter(|&def| ir.def(def).params.is_empty())
        .and_then(|def| resolved(model, def))
        .map(|def| (def, ir.def(def)))
        .filter(|(_, def)| {
            def.params.is_empty() && def.std.is_none() && def.level == Level::Constant
        })
        .map(|(id, def)| (id, def.body))
        .ok_or_else(|| {
            Error::refusal(format!(
                "--const-init {name} is not a constant-level definition without parameters"
            ))
        })
}

/// The source, the bounding conjuncts and the filters of `name`.
fn plan(
    request: &CheckRequest,
    name: &str,
    control: Option<Arc<dyn HostControl>>,
) -> Result<(Source, Vec<Bound>, Vec<Conjunct>), Error> {
    let revision = request
        .revisions
        .first()
        .ok_or_else(|| Error::Bug("a check without a revision".to_owned()))?;
    let analysis = dive_sema::analyze_file(&revision.module, &search_options(revision))
        .map_err(|error| Error::refusal(format!("{}: {error}", revision.module.display())))?;
    let ir = lower(&analysis).map_err(|error| Error::refusal(error.to_string()))?;
    let base = revision
        .config_text()
        .map_err(|error| Error::refusal(format!("{}: {error}", revision.config.display())))?;
    let profile = request.profile();
    let (reading, _) = profile_options(profile);
    let parsed = dive_config::parse_with(&base, reading);
    let reason = parsed.error().map_or_else(
        || "invalid configuration".to_owned(),
        |error| format!("invalid configuration: {}", error.message),
    );
    let cfg = parsed.into_config().ok_or_else(|| Error::refusal(reason))?;
    let (assigned, open) = constant_names(&ir, &cfg)?;
    let source = Source {
        ir,
        base,
        open,
        profile,
        control,
    };
    // Every open constant holds a placeholder here: the walks below read only
    // the shape of the definitions, as the configuration resolves them.
    let model = source.bind(&Vec::new())?;
    let (def, body) = root(&model, name)?;
    let mut items = Vec::new();
    conjuncts(&model, def, body, &mut items);
    let (ir, open) = (model.evaluator.ir(), &source.open);
    let mut bounds: Vec<Bound> = Vec::new();
    let mut filters = Vec::new();
    for (def, expr) in items {
        let shape = match ir.expr(expr) {
            Expr::Builtin {
                op: op @ (BuiltinOp::Eq | BuiltinOp::In | BuiltinOp::Subseteq),
                args,
            } => match args.as_ref() {
                [left, right] => constant_name(ir, *left).map(|c| (c, *op, *right)),
                _ => None,
            },
            _ => None,
        };
        match shape {
            Some((constant, _, _)) if assigned.contains(constant) => {
                return Err(Error::refusal(format!(
                    "--const-init: constant {constant} is assigned by the configuration and \
                     bounded by {name}"
                )));
            }
            Some((constant, op, right))
                if open.iter().any(|c| c == constant)
                    && bounds.iter().all(|bound| bound.name != constant) =>
            {
                if let Some(early) = reads(&model, right).into_iter().find(|read| {
                    open.contains(read) && bounds.iter().all(|bound| bound.name != *read)
                }) {
                    return Err(Error::refusal(format!(
                        "--const-init: the bound of {constant} reads {early}, which is not \
                         bounded before it"
                    )));
                }
                bounds.push(Bound {
                    name: constant.to_owned(),
                    op,
                    def,
                    domain: right,
                });
            }
            _ => filters.push((def, expr)),
        }
    }
    if let Some(missing) = open
        .iter()
        .find(|c| bounds.iter().all(|bound| bound.name != **c))
    {
        return Err(Error::refusal(format!(
            "--const-init: no conjunct of {name} bounds constant {missing} (write {missing} = e, \
             {missing} \\in S or {missing} \\subseteq S)"
        )));
    }
    Ok((source, bounds, filters))
}

/// Every member of the family of `name`.
///
/// The run's limits end the evaluation of the constants too.
fn enumerate(request: &CheckRequest, name: &str, started: Instant) -> Result<Family, Error> {
    let watchdog = super::budget::watch_startup(&request.budget)
        .map_err(|error| Error::refusal(format!("the run's limits cannot be watched: {error}")))?;
    let control = super::budget::startup_control(watchdog.as_ref())
        .map_err(|error| Error::Bug(error.to_string()))?;
    let family = enumerate_watched(request, name, started, control.as_ref());
    // What the stop cut short is no answer.
    family.map_err(|error| {
        watchdog
            .as_ref()
            .and_then(super::budget::startup_stop)
            .unwrap_or(error)
    })
}

fn enumerate_watched(
    request: &CheckRequest,
    name: &str,
    started: Instant,
    control: Option<&Arc<dyn HostControl>>,
) -> Result<Family, Error> {
    on_binding_stack(|| {
        let (source, bounds, filters) = plan(request, name, control.cloned())?;
        let mut partial: Vec<Assignment> = vec![Vec::new()];
        for bound in &bounds {
            let mut next = Vec::new();
            for assigned in &partial {
                remaining(request, started)?;
                let model = source.bind(assigned)?;
                for value in domain(&model, bound)? {
                    if next.len() == MEMBER_LIMIT {
                        return Err(too_many());
                    }
                    let mut extended = assigned.clone();
                    extended.push((bound.name.clone(), value));
                    next.push(extended);
                }
            }
            partial = next;
        }
        let mut family = Family {
            members: Vec::new(),
            excluded: 0,
        };
        'members: for member in partial {
            remaining(request, started)?;
            let model = source.bind(&member)?;
            for &filter in &filters {
                match evaluate(&model, filter)? {
                    dive_value::Value::Bool(true) => {}
                    dive_value::Value::Bool(false) => continue 'members,
                    _ => {
                        return Err(Error::refusal(format!(
                            "--const-init: a conjunct of {name} is not a boolean"
                        )));
                    }
                }
            }
            for &assumption in &model.assumptions {
                match model.evaluator.check_assumption(assumption) {
                    AssumptionOutcome::AllTrue => {}
                    AssumptionOutcome::False { .. } => {
                        family.excluded += 1;
                        continue 'members;
                    }
                    AssumptionOutcome::Error { message, .. } => {
                        return Err(Error::refusal(message));
                    }
                }
            }
            family.members.push(member);
        }
        if family.members.is_empty() {
            return Err(Error::refusal(format!(
                "{name} and the ASSUMEs admit no assignment of the constants"
            )));
        }
        Ok(family)
    })
}

/// A private directory for the members' configurations and traces.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Result<Self, Error> {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        loop {
            let path = std::env::temp_dir().join(format!(
                "dive-const-init-{}-{}",
                std::process::id(),
                COUNTER.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(Error::refusal(error.to_string())),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::{Family, Member, Profile, literal, report};
    use crate::symbolic::request::{CheckRequest, Outcome, Status, Strategy};
    use dive_symbolic::{Json, Row};
    use serde_json::json;
    use std::time::Instant;

    /// The family's status and row when its members end in `statuses`.
    fn combined(statuses: &[Status]) -> (Status, Row) {
        let request = CheckRequest::new("M.tla".into(), "M.cfg".into(), Strategy::Symbolic);
        let family = Family {
            members: statuses.iter().map(|_| Vec::new()).collect(),
            excluded: 0,
        };
        let results = statuses
            .iter()
            .enumerate()
            .map(|(index, &status)| {
                let mut row = Row::new();
                row.insert("verdict", format!("{status:?}"))
                    .insert("depth", 1_u64);
                Member {
                    index,
                    rows: vec![row],
                    status,
                    trace: None,
                    warnings: Vec::new(),
                }
            })
            .collect();
        let mut rows = Vec::new();
        let outcome = report(
            &request,
            "C",
            &family,
            results,
            Instant::now(),
            &mut |row| {
                rows.push(row.clone());
            },
        );
        let Outcome::Done(status) = outcome else {
            unreachable!("a family finishes");
        };
        (status, rows.pop().unwrap_or_default())
    }

    #[test]
    fn a_member_that_did_not_succeed_keeps_the_family_from_succeeding() {
        use Status::{Error, Stopped, Success, Unsupported, Violation};
        for other in [Unsupported, Error, Stopped] {
            for statuses in [[other, Success], [Success, other]] {
                assert_eq!(combined(&statuses).0, other, "{statuses:?}");
            }
            for statuses in [[other, Violation], [Violation, other]] {
                let (status, row) = combined(&statuses);
                assert_eq!(status, Violation, "{statuses:?}");
                assert_eq!(row.get("shortest"), Some(&Json::from(false)));
            }
        }
    }

    #[test]
    fn temporal_traces_rank_by_length() -> Result<(), Box<dyn std::error::Error>> {
        let scratch = super::Scratch::new()?;
        let family = Family {
            members: vec![vec![("N".into(), json!(1))], vec![("N".into(), json!(2))]],
            excluded: 0,
        };
        for external in [false, true] {
            let mut request = CheckRequest::new("M.tla".into(), "M.cfg".into(), Strategy::Symbolic);
            request.trace = external.then(|| scratch.0.join("result.json"));
            let mut members = Vec::new();
            for (index, depth, states) in [(0, 3_u64, json!([0, 1, 2])), (1, 5, json!([0]))] {
                let mut row = Row::new();
                row.insert("verdict", "liveness-violation")
                    .insert("depth", depth);
                let doc = json!({"states": states});
                let trace = external.then(|| scratch.0.join(format!("{index}.json")));
                if let Some(path) = &trace {
                    std::fs::write(path, doc.to_string())?;
                }
                row.validated(
                    trace.as_ref().and_then(|path| path.to_str()),
                    super::pyjson::from_serde(&doc),
                );
                members.push(Member {
                    index,
                    rows: vec![row],
                    status: Status::Violation,
                    trace,
                    warnings: Vec::new(),
                });
            }
            let mut result = Row::new();
            let mut collect = |row: &Row| result.clone_from(row);
            let outcome = report(
                &request,
                "C",
                &family,
                members,
                Instant::now(),
                &mut collect,
            );
            assert_eq!(outcome, Outcome::Done(Status::Violation));
            assert_eq!(result.get("depth"), Some(&Json::from(5_u64)));
            assert_eq!(result.get("shortest"), Some(&Json::from(false)));
        }
        Ok(())
    }

    #[test]
    fn values_are_written_as_a_configuration_reads_them() {
        let set = json!({"set": [{"model": "n1"}, "a", -2, true, {"set": []}]});
        assert_eq!(
            literal(&set, Profile::Default).map_err(|e| e.to_string()),
            Ok("{n1, \"a\", -2, TRUE, {}}".to_owned())
        );
        for (value, profile) in [
            (json!(-2), Profile::Tlc),
            (json!("a\"b"), Profile::Default),
            (json!({"seq": [1]}), Profile::Default),
            (json!({"record": {"a": 1}}), Profile::Default),
        ] {
            assert!(literal(&value, profile).is_err(), "{value}");
        }
    }
}
