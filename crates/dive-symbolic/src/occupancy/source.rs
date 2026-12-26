//! Admission to the occupancy strategy.
//!
//! A model whose state is a table from anonymous owners to a status is
//! checked on population vectors: how many owners hold each status. An
//! admitted action changes the status of one owner and reads only which
//! statuses are occupied, so what a population can do depends on its
//! support alone. [`admit`] reads the model once and tabulates, for each of
//! the at most 256 supports, the moves it enables and the obligation it
//! violates.
//!
//! Every check is made in the order of the Python engine and refuses with
//! its text. Ported from `scripts/symbolic/occupancy_source.py`
//! (`PopulationSource`).

use std::collections::{HashMap, HashSet};

use dive_ir::{
    Arg, Bound, BuiltinOp, DefId, DefScope, Expr, ExprId, Ir, JunctionKind, Level, OpRef, Pass,
    QuantKind, VarId,
};

use crate::error::{Error, StopReason, require};
use crate::input::{Constant, InputFormat, SymbolicInput};
use crate::limits::DEFAULT_DEPTH_LIMIT;
use crate::report::Ending;

/// The bound expressions admission reads before it refuses.
pub const EXPANSION_LIMIT: usize = 100_000;

/// The owner action branches a model may have.
pub const BRANCH_LIMIT: usize = 256;

/// The statuses a table may range over.
pub const STATUS_LIMIT: usize = 8;

/// The stop of a bound expression nested deeper than
/// [`DEFAULT_DEPTH_LIMIT`], where Python raises `RecursionError`.
pub const NESTING_LIMIT: &str = "bound expression nesting limit";

/// One row of a move table: `count` action branches take an owner from the
/// status `source` to the status `target`.
///
/// Both are indices into [`Source::statuses`]. A branch that leaves the
/// table unchanged without naming an owner has neither.
///
/// ```
/// use dive_symbolic::occupancy::source::Move;
///
/// let wait = Move { source: Some(0), target: Some(1), count: 2 };
/// assert!(!wait.stutters());
/// assert!(Move { source: None, target: None, count: 1 }.stutters());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Move {
    /// The status the owner leaves.
    pub source: Option<usize>,
    /// The status the owner takes.
    pub target: Option<usize>,
    /// How many action branches make this move.
    pub count: u64,
}

impl Move {
    /// Whether the move leaves the table as it is.
    #[must_use]
    pub fn stutters(&self) -> bool {
        self.source == self.target
    }
}

/// An admitted population model.
///
/// ```
/// use std::sync::Arc;
/// use dive_symbolic::input::{Constant, InputFormat, SymbolicInput};
/// use dive_symbolic::occupancy::source::{self, Move};
///
/// let analysis = dive_sema::analyze_source(
///     "Machines.tla",
///     "---- MODULE Machines ----\n\
///      CONSTANT Ids\n\
///      VARIABLE mode\n\
///      TypeInvariant == mode \\in [Ids -> {\"off\",\"on\"}]\n\
///      Init == mode = [i \\in Ids |-> \"off\"]\n\
///      Next == \\E i \\in Ids : mode' = [mode EXCEPT ![i] = \"on\"]\n\
///      ====\n",
///     &dive_sema::Options::default(),
/// );
/// let ir = Arc::new(dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?);
/// let body = |name: &str| ir.root_def(name).map(|def| ir.def(def).body).ok_or(name.to_owned());
/// let ids = serde_json::json!({"set": [{"model": "a"}, {"model": "b"}]});
/// let input = SymbolicInput {
///     assumptions: Vec::new(),
///     check_deadlock: true,
///     constants: vec![Constant::Value(ids)],
///     action_constraints: Vec::new(),
///     constraints: Vec::new(),
///     explicit_deadlock: false,
///     format: InputFormat::Safety,
///     init: body("Init")?,
///     invariants: vec![("TypeInvariant".to_owned(), body("TypeInvariant")?).into()],
///     next: body("Next")?,
///     overrides: Default::default(),
///     profile: dive_symbolic::input::Profile::Tlc,
///     specification: None,
///     init_properties: Vec::new(),
///     step_properties: None,
///     temporal: Vec::new(),
///     symmetry: None,
///     ir,
/// };
/// let model = source::admit(&input, "TypeInvariant")?;
/// assert_eq!(model.name(), "mode");
/// assert_eq!(model.owners(), ["a", "b"]);
/// assert_eq!(model.statuses(), ["off", "on"]);
/// assert_eq!(model.initial(), [0]);
/// // With both statuses occupied an owner can go from either to "on".
/// assert_eq!(
///     model.moves(0b11),
///     [
///         Move { source: Some(0), target: Some(1), count: 1 },
///         Move { source: Some(1), target: Some(1), count: 1 },
///     ]
/// );
/// assert_eq!(model.violation(0b11), None);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Source {
    name: String,
    owners: Vec<String>,
    statuses: Vec<String>,
    initial: Vec<usize>,
    invariants: Vec<String>,
    tables: Vec<Vec<Move>>,
    violations: Vec<Option<Ending>>,
}

impl Source {
    /// The state table's variable name.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The owners: the model values of the table's domain, in configured
    /// order.
    #[must_use]
    pub fn owners(&self) -> &[String] {
        &self.owners
    }

    /// The statuses, in the order the type invariant lists them. Bit `i` of
    /// a support mask stands for `statuses()[i]`.
    #[must_use]
    pub fn statuses(&self) -> &[String] {
        &self.statuses
    }

    /// The status every owner holds in each initial state, one entry per
    /// disjunct of the initial predicate.
    #[must_use]
    pub fn initial(&self) -> &[usize] {
        &self.initial
    }

    /// The configured invariants, the type invariant included, in
    /// configuration order.
    #[must_use]
    pub fn invariants(&self) -> &[String] {
        &self.invariants
    }

    /// How many supports there are: two to the number of statuses.
    #[must_use]
    pub fn supports(&self) -> usize {
        self.tables.len()
    }

    /// The moves a population with support `mask` can make, in the order
    /// the action branches first produce them. Empty for a mask outside the
    /// status domain.
    #[must_use]
    pub fn moves(&self, mask: usize) -> &[Move] {
        self.tables.get(mask).map_or(&[], Vec::as_slice)
    }

    /// What a population with support `mask` violates: the first configured
    /// invariant that fails or, when deadlock is checked, the absence of
    /// any move.
    #[must_use]
    pub fn violation(&self, mask: usize) -> Option<&Ending> {
        self.violations.get(mask).and_then(Option::as_ref)
    }
}

/// Admits `input` with the layout invariant `type_name`.
///
/// # Errors
///
/// [`Error::Refusal`] with the Python engine's reason when the model is
/// outside the fragment; [`Error::Stopped`] with
/// `bound expression nesting limit` when its expressions nest deeper than
/// [`DEFAULT_DEPTH_LIMIT`]; [`Error::Bug`] for a document that does not fit
/// its own program.
pub fn admit(input: &SymbolicInput, type_name: &str) -> Result<Source, Error> {
    input.require_unconstrained_actions()?;
    require(input.format == InputFormat::Safety, "bound exporter format")?;
    require(
        input.symmetry.is_none(),
        "configured symmetry changes labeled count scope",
    )?;
    require(input.constraints.is_empty(), "state constraint")?;
    require(input.assumptions.is_empty(), "ASSUME")?;
    require(input.overrides.is_empty(), "operator override")?;
    let ir: &Ir = &input.ir;
    let mut reader = Reader {
        ir,
        visits: 0,
        next_slot: 0,
        depth: 0,
        domain: None,
        statuses: Vec::new(),
    };
    let [table] = ir.vars() else {
        return Err(Error::refusal("expected one anonymous state table"));
    };
    let name = ir
        .decls()
        .get(table.index())
        .ok_or_else(|| malformed("state variable"))?
        .name
        .clone();
    let mut matches = input
        .invariants
        .iter()
        .filter(|invariant| invariant.name == type_name);
    let (Some(layout), None) = (matches.next(), matches.next()) else {
        return Err(Error::refusal(format!(
            "expected a configured table type invariant named {type_name}"
        )));
    };
    let owners = reader.read_type(layout.expr, &input.constants)?;
    if let Some(specification) = &input.specification {
        reader.check_specification(input, specification)?;
    }
    let initial = reader.initial_statuses(input.init)?;
    let rules = reader.actions(input.next, &Env::new(), false)?;
    require(
        !rules.is_empty() && rules.len() <= BRANCH_LIMIT,
        "expected at most 256 owner action branches",
    )?;
    let invariants: Vec<String> = input
        .invariants
        .iter()
        .map(|invariant| invariant.name.clone())
        .collect();
    let mut predicates = Vec::new();
    for invariant in &input.invariants {
        if invariant.name != type_name {
            let predicate = reader.predicate(invariant.expr, &Env::new(), false, false)?;
            predicates.push((invariant.name.as_str(), predicate));
        }
    }
    // Every admitted assignment preserves the table type by construction.
    let statuses = reader.statuses;
    let mut tables = Vec::new();
    let mut violations = Vec::new();
    for mask in 0..1_usize << statuses.len() {
        let present: Vec<usize> = (0..statuses.len())
            .filter(|status| mask & (1 << status) != 0)
            .collect();
        let moves = moves(&rules, &present);
        let bad = predicates
            .iter()
            .find(|(_, predicate)| !predicate.holds(&present, &mut Vec::new()));
        violations.push(match bad {
            Some((name, _)) => Some(Ending::Invariant {
                name: (*name).to_owned(),
            }),
            None if input.check_deadlock && moves.is_empty() => Some(Ending::Deadlock),
            None => None,
        });
        tables.push(moves);
    }
    Ok(Source {
        name,
        owners,
        statuses,
        initial,
        invariants,
        tables,
        violations,
    })
}

/// The move table of the support `present`: each enabled branch counts
/// once for each status its owner can hold, in first-seen order.
fn moves(rules: &[Rule], present: &[usize]) -> Vec<Move> {
    let mut table: Vec<Move> = Vec::new();
    for rule in rules {
        let sources: Vec<Option<usize>> = if rule.owner {
            present.iter().copied().map(Some).collect()
        } else {
            vec![None]
        };
        for source in sources {
            let mut scope = vec![(OWNER, source)];
            if !rule
                .guards
                .iter()
                .all(|guard| guard.holds(present, &mut scope))
            {
                continue;
            }
            let target = rule.target.map_or(source, Some);
            match table
                .iter_mut()
                .find(|entry| entry.source == source && entry.target == target)
            {
                Some(entry) => entry.count += 1,
                None => table.push(Move {
                    source,
                    target,
                    count: 1,
                }),
            }
        }
    }
    table
}

/// The slot that stands for the owner an action changes.
const OWNER: i64 = -1;

/// What the bound slots of the current frame stand for: the owner or a
/// quantified token.
type Env = HashMap<u32, i64>;

/// A predicate on the support and on the statuses of bound owners.
#[derive(Clone, Debug)]
enum Predicate {
    Bool(bool),
    /// The status of the owner in this slot is one of the set bits.
    Member(i64, u8),
    Not(Box<Predicate>),
    And(Vec<Predicate>),
    Or(Vec<Predicate>),
    /// Every choice of occupied statuses for the slots satisfies the body.
    Every(Vec<i64>, Box<Predicate>),
    /// Some choice does.
    Some(Vec<i64>, Box<Predicate>),
}

impl Predicate {
    /// Whether the predicate holds on a population with the support
    /// `present`. `scope` holds the status of each bound slot; the latest
    /// binding of a slot wins.
    fn holds(&self, present: &[usize], scope: &mut Vec<(i64, Option<usize>)>) -> bool {
        match self {
            Self::Bool(value) => *value,
            Self::Member(slot, allowed) => scope
                .iter()
                .rev()
                .find(|(bound, _)| bound == slot)
                .and_then(|(_, status)| *status)
                .is_some_and(|status| allowed & (1 << status) != 0),
            Self::Not(body) => !body.holds(present, scope),
            Self::And(terms) => terms.iter().all(|term| term.holds(present, scope)),
            Self::Or(terms) => terms.iter().any(|term| term.holds(present, scope)),
            Self::Every(slots, body) => choices(slots, body, present, scope, true),
            Self::Some(slots, body) => choices(slots, body, present, scope, false),
        }
    }
}

/// Whether `body` holds for every (`every`) or some choice of occupied
/// statuses for `slots`.
fn choices(
    slots: &[i64],
    body: &Predicate,
    present: &[usize],
    scope: &mut Vec<(i64, Option<usize>)>,
    every: bool,
) -> bool {
    let Some((first, rest)) = slots.split_first() else {
        return body.holds(present, scope);
    };
    for status in present {
        scope.push((*first, Some(*status)));
        let holds = choices(rest, body, present, scope, every);
        scope.pop();
        if holds != every {
            return holds;
        }
    }
    every
}

/// One action branch: whether it names an owner, its guards, and the status
/// the owner takes (none when the table is unchanged).
struct Rule {
    owner: bool,
    guards: Vec<Predicate>,
    target: Option<usize>,
}

fn malformed(what: &str) -> Error {
    Error::Bug(format!("occupancy input: {what} is outside the program"))
}

fn mismatch(kind: &str, actual: &Expr) -> Error {
    Error::refusal(format!("expected {kind}, found {}", actual.tag()))
}

/// The walk over the bound program, with the counters the Python class
/// keeps.
struct Reader<'a> {
    ir: &'a Ir,
    visits: usize,
    next_slot: i64,
    depth: usize,
    domain: Option<dive_ir::ConstId>,
    statuses: Vec<String>,
}

impl<'a> Reader<'a> {
    fn node(&mut self, index: ExprId) -> Result<&'a Expr, Error> {
        self.visits += 1;
        require(
            self.visits <= EXPANSION_LIMIT,
            "bound expression expansion limit",
        )?;
        self.ir
            .nodes()
            .get(index.index())
            .map(|node| &node.expr)
            .ok_or_else(|| malformed("expression"))
    }

    /// One more level of recursion over the program.
    fn enter(&mut self) -> Result<(), Error> {
        self.depth += 1;
        if self.depth > DEFAULT_DEPTH_LIMIT {
            return Err(Error::Stopped(StopReason::Budget(NESTING_LIMIT.to_owned())));
        }
        Ok(())
    }

    fn local(&mut self, index: ExprId, env: &Env) -> Result<i64, Error> {
        let bound = match self.node(index)? {
            Expr::Local(local) if local.up == 0 => env.get(&local.slot.0).copied(),
            _ => None,
        };
        bound.ok_or_else(|| Error::refusal("owner identity must be a currently bound table index"))
    }

    /// Follows definition uses and applications to the expression they
    /// stand for, with the frame it is read in.
    fn resolve(&mut self, mut index: ExprId, env: &Env) -> Result<(ExprId, &'a Expr, Env), Error> {
        let mut env = env.clone();
        let mut seen: HashSet<DefId> = HashSet::new();
        loop {
            let expr = self.node(index)?;
            let (callee, args): (DefId, &[Arg]) = match expr {
                Expr::Def(callee) => (*callee, &[]),
                Expr::Apply { callee, args } => {
                    let OpRef::Def(callee) = callee else {
                        return Err(Error::refusal("standard or dynamic operator"));
                    };
                    (*callee, args)
                }
                _ => return Ok((index, expr, env)),
            };
            let definition = self
                .ir
                .defs()
                .get(callee.index())
                .ok_or_else(|| malformed("definition"))?;
            if seen.contains(&callee)
                || definition.recursive
                || definition.std.is_some()
                || definition.scope != DefScope::TopLevel
                || definition.source.is_some()
            {
                return Err(Error::refusal(format!(
                    "recursive, local, standard or instantiated operator {}",
                    definition.name
                )));
            }
            seen.insert(callee);
            require(
                args.len() == definition.params.len()
                    && definition.params.iter().all(|param| param.arity == 0),
                "operator parameter signature",
            )?;
            let mut frame = Env::new();
            for (position, arg) in (0_u32..).zip(args) {
                let Arg::Expr {
                    expr,
                    pass: Pass::Strict,
                } = arg
                else {
                    return Err(Error::refusal("non-value argument"));
                };
                frame.insert(position, self.local(*expr, &env)?);
            }
            index = definition.body;
            env = frame;
        }
    }

    fn variable(&mut self, index: ExprId, primed: bool) -> Result<bool, Error> {
        Ok(matches!(
            self.node(index)?,
            Expr::Var { var: VarId(0), primed: found } if *found == primed
        ))
    }

    fn same_domain(&mut self, index: ExprId) -> Result<bool, Error> {
        Ok(matches!(self.node(index)?, Expr::Const(domain) if Some(*domain) == self.domain))
    }

    /// Reads the table type `table \in [Owners -> {statuses}]` and returns
    /// the owners.
    fn read_type(&mut self, root: ExprId, constants: &[Constant]) -> Result<Vec<String>, Error> {
        let (_, expr, _) = self.resolve(root, &Env::new())?;
        let Expr::Builtin {
            op: BuiltinOp::In,
            args,
        } = expr
        else {
            return Err(Error::refusal("expected table type membership"));
        };
        let [table, space] = **args else {
            return Err(malformed("membership"));
        };
        require(
            self.variable(table, false)?,
            "expected the unprimed state table",
        )?;
        let (domain, range) = match self.node(space)? {
            Expr::FcnSet { domain, range } => (*domain, *range),
            other => return Err(mismatch("FcnSet", other)),
        };
        let domain = match self.node(domain)? {
            Expr::Const(domain) => *domain,
            other => return Err(mismatch("Const", other)),
        };
        self.domain = Some(domain);
        let configured = constants
            .get(domain.index())
            .ok_or_else(|| malformed("constant"))?;
        let members = match configured {
            Constant::Value(serde_json::Value::Object(fields)) if fields.len() == 1 => {
                fields.get("set")
            }
            _ => None,
        };
        let Some(members) = members else {
            return Err(Error::refusal("expected a finite configured owner set"));
        };
        let members = members
            .as_array()
            .ok_or_else(|| malformed("configured set"))?;
        let mut owners = Vec::new();
        for member in members {
            let model = match member {
                serde_json::Value::Object(fields) if fields.len() == 1 => fields.get("model"),
                _ => None,
            };
            let Some(model) = model else {
                return Err(Error::refusal("expected untyped model-value owners"));
            };
            let model = model.as_str().ok_or_else(|| malformed("model value"))?;
            require(!model.contains('_'), "expected untyped model-value owners")?;
            owners.push(model.to_owned());
        }
        require(distinct(&owners), "owner uniqueness")?;
        let items = match self.node(range)? {
            Expr::SetEnum(items) => items,
            other => return Err(mismatch("SetEnum", other)),
        };
        let mut statuses = Vec::new();
        for item in items {
            match self.node(*item)? {
                Expr::Str(status) => statuses.push(status.to_string()),
                other => return Err(mismatch("Str", other)),
            }
        }
        require(
            (1..=STATUS_LIMIT).contains(&statuses.len()) && distinct(&statuses),
            "expected one to eight distinct literal string statuses",
        )?;
        self.statuses = statuses;
        Ok(owners)
    }

    fn status(&mut self, index: ExprId) -> Result<usize, Error> {
        let value = match self.node(index)? {
            Expr::Str(value) => value,
            other => return Err(mismatch("Str", other)),
        };
        self.statuses
            .iter()
            .position(|status| **status == **value)
            .ok_or_else(|| Error::refusal("literal outside the declared status domain"))
    }

    fn slots(&mut self, bounds: &[Bound]) -> Result<Vec<u32>, Error> {
        let [bound] = bounds else {
            return Err(Error::refusal("expected one group of owner binders"));
        };
        let complete = match bound.domain {
            Some(domain) if !bound.tuple => self.same_domain(domain)?,
            _ => false,
        };
        require(complete, "binder must use the complete owner domain")?;
        let slots: Vec<u32> = bound.vars.iter().map(|slot| slot.0).collect();
        require(
            (1..=2).contains(&slots.len()) && distinct(&slots),
            "owner binder arity",
        )?;
        Ok(slots)
    }

    /// Checks that the `SPECIFICATION` is `Init /\ [][Next]_table` for the
    /// roles the document carries.
    fn check_specification(&mut self, input: &SymbolicInput, name: &str) -> Result<(), Error> {
        let mut named = self
            .ir
            .defs()
            .iter()
            .filter(|def| def.name == name && def.scope == DefScope::TopLevel);
        let (Some(definition), None) = (named.next(), named.next()) else {
            return Err(Error::refusal("ambiguous specification"));
        };
        let (kind, items) = match self.node(definition.body)? {
            Expr::Junction { kind, items, .. } => (*kind, items),
            other => return Err(mismatch("Junction", other)),
        };
        let (JunctionKind::And, [init, temporal]) = (kind, &**items) else {
            return Err(Error::refusal("expected Init and always Next"));
        };
        let empty = Env::new();
        let found = self.resolve(*init, &empty)?.0;
        let role = self.resolve(input.init, &empty)?.0;
        require(found == role, "specification Init")?;
        let always = match self.node(*temporal)? {
            Expr::Always(body) => *body,
            other => return Err(mismatch("Always", other)),
        };
        let (action, sub) = match self.node(always)? {
            Expr::StepBox { action, sub } => (*action, *sub),
            other => return Err(mismatch("StepBox", other)),
        };
        let found = self.resolve(action, &empty)?.0;
        let role = self.resolve(input.next, &empty)?.0;
        require(found == role, "specification Next")?;
        let (mut sub, expr, _) = self.resolve(sub, &empty)?;
        if let Expr::Tuple(fields) = expr
            && let [field] = **fields
        {
            sub = self.resolve(field, &empty)?.0;
        }
        require(
            self.variable(sub, false)?,
            "stuttering subscript must contain the state table",
        )
    }

    fn initial_statuses(&mut self, root: ExprId) -> Result<Vec<usize>, Error> {
        self.enter()?;
        let (_, expr, _) = self.resolve(root, &Env::new())?;
        let found = match expr {
            Expr::Junction {
                kind: JunctionKind::Or,
                items,
                ..
            } => {
                let mut statuses = Vec::new();
                for item in items {
                    statuses.extend(self.initial_statuses(*item)?);
                }
                statuses
            }
            Expr::Builtin {
                op: BuiltinOp::Eq,
                args,
            } => {
                let [left, right] = **args else {
                    return Err(malformed("equality"));
                };
                require(
                    self.variable(left, false)?,
                    "expected an initial table assignment",
                )?;
                let (bounds, body) = match self.node(right)? {
                    Expr::FcnCons { bounds, body } => (bounds, *body),
                    other => return Err(mismatch("FcnCons", other)),
                };
                require(
                    self.slots(bounds)?.len() == 1,
                    "initial table constructor arity",
                )?;
                vec![self.status(body)?]
            }
            _ => return Err(Error::refusal("expected a uniform initial assignment")),
        };
        self.depth -= 1;
        Ok(found)
    }

    fn predicate(
        &mut self,
        index: ExprId,
        env: &Env,
        guard: bool,
        nested: bool,
    ) -> Result<Predicate, Error> {
        self.enter()?;
        let (_, expr, env) = self.resolve(index, env)?;
        let found = match expr {
            Expr::Bool(value) => Predicate::Bool(*value),
            Expr::Not(body) => {
                Predicate::Not(Box::new(self.predicate(*body, &env, guard, nested)?))
            }
            Expr::Junction { kind, items, .. } => {
                require(
                    !guard || *kind != JunctionKind::Or,
                    "disjunctive action guard can carry witnesses",
                )?;
                let mut terms = Vec::new();
                for item in items {
                    terms.push(self.predicate(*item, &env, guard, nested)?);
                }
                match kind {
                    JunctionKind::And => Predicate::And(terms),
                    JunctionKind::Or => Predicate::Or(terms),
                }
            }
            Expr::Quant { kind, bounds, body } => {
                require(
                    !nested && matches!(kind, QuantKind::Forall | QuantKind::Exists),
                    "nested or unsupported quantifier",
                )?;
                require(
                    !guard || *kind == QuantKind::Forall,
                    "existential action guard can carry witnesses",
                )?;
                let declared = self.slots(bounds)?;
                let mut inner = env.clone();
                let mut tokens = Vec::new();
                for slot in declared {
                    inner.insert(slot, self.next_slot);
                    tokens.push(self.next_slot);
                    self.next_slot += 1;
                }
                let body = Box::new(self.predicate(*body, &inner, guard, true)?);
                if *kind == QuantKind::Forall {
                    Predicate::Every(tokens, body)
                } else {
                    Predicate::Some(tokens, body)
                }
            }
            Expr::Builtin {
                op: op @ (BuiltinOp::Eq | BuiltinOp::Neq | BuiltinOp::In | BuiltinOp::NotIn),
                args,
            } => self.comparison(*op, args, &env)?,
            other => {
                return Err(Error::refusal(format!(
                    "non-status predicate {}",
                    other.tag()
                )));
            }
        };
        self.depth -= 1;
        Ok(found)
    }

    /// `table[owner]` compared with a status or a set of statuses.
    fn comparison(
        &mut self,
        op: BuiltinOp,
        args: &[ExprId],
        env: &Env,
    ) -> Result<Predicate, Error> {
        let [mut left, mut right] = *args else {
            return Err(malformed("comparison"));
        };
        let equality = matches!(op, BuiltinOp::Eq | BuiltinOp::Neq);
        if equality && matches!(self.node(left)?, Expr::Str(_)) {
            (left, right) = (right, left);
        }
        let (table, owner) = match self.node(left)? {
            Expr::FcnApply { fcn, arg } => (*fcn, *arg),
            other => return Err(mismatch("FcnApply", other)),
        };
        require(
            self.variable(table, false)?,
            "expected an unprimed status lookup",
        )?;
        let slot = self.local(owner, env)?;
        let mut allowed = 0_u8;
        if equality {
            allowed |= 1 << self.status(right)?;
        } else {
            let terms = match self.node(right)? {
                Expr::SetEnum(terms) => terms,
                other => return Err(mismatch("SetEnum", other)),
            };
            for term in terms {
                allowed |= 1 << self.status(*term)?;
            }
        }
        let member = Predicate::Member(slot, allowed);
        Ok(if matches!(op, BuiltinOp::Neq | BuiltinOp::NotIn) {
            Predicate::Not(Box::new(member))
        } else {
            member
        })
    }

    fn actions(&mut self, root: ExprId, env: &Env, owner: bool) -> Result<Vec<Rule>, Error> {
        self.enter()?;
        let (index, expr, env) = self.resolve(root, env)?;
        let rules = match expr {
            Expr::Quant { kind, bounds, body } => {
                require(
                    !owner && *kind == QuantKind::Exists,
                    "expected a single action owner",
                )?;
                let slots = self.slots(bounds)?;
                let [slot] = *slots else {
                    return Err(Error::refusal("multiple action owners"));
                };
                let mut inner = env.clone();
                inner.insert(slot, OWNER);
                self.actions(*body, &inner, true)?
            }
            Expr::Junction {
                kind: JunctionKind::Or,
                items,
                ..
            } => {
                let mut rules = Vec::new();
                for item in items {
                    rules.extend(self.actions(*item, &env, owner)?);
                }
                rules
            }
            _ => {
                let mut guards = Vec::new();
                let mut targets = Vec::new();
                self.conjunct(index, &env, owner, &mut guards, &mut targets)?;
                let [target] = *targets else {
                    return Err(Error::refusal(
                        "every action branch must assign the complete table once",
                    ));
                };
                vec![Rule {
                    owner,
                    guards,
                    target,
                }]
            }
        };
        self.depth -= 1;
        Ok(rules)
    }

    /// Sorts one conjunct of an action branch into its guards and its
    /// assignments to the table.
    fn conjunct(
        &mut self,
        node: ExprId,
        scope: &Env,
        owner: bool,
        guards: &mut Vec<Predicate>,
        targets: &mut Vec<Option<usize>>,
    ) -> Result<(), Error> {
        self.enter()?;
        let (original, term, scope) = self.resolve(node, scope)?;
        let level = self
            .ir
            .nodes()
            .get(original.index())
            .map(|node| node.level)
            .ok_or_else(|| malformed("expression"))?;
        match term {
            Expr::Junction {
                kind: JunctionKind::And,
                items,
                ..
            } if level == Level::Action => {
                for item in items {
                    self.conjunct(*item, &scope, owner, guards, targets)?;
                }
            }
            Expr::Unchanged(body) => {
                let mut body = *body;
                if matches!(self.node(body)?, Expr::Tuple(_)) {
                    let fields = match self.node(body)? {
                        Expr::Tuple(fields) => fields,
                        other => return Err(mismatch("Tuple", other)),
                    };
                    let [field] = **fields else {
                        return Err(Error::refusal("UNCHANGED subscript"));
                    };
                    body = field;
                }
                require(
                    self.variable(body, false)?,
                    "UNCHANGED must name the status table",
                )?;
                targets.push(None);
            }
            Expr::Builtin {
                op: BuiltinOp::Eq,
                args,
            } if self.assigns(args)? => {
                let [_, right] = **args else {
                    return Err(malformed("assignment"));
                };
                if self.variable(right, false)? {
                    targets.push(None);
                } else {
                    targets.push(Some(self.update(right, &scope, owner)?));
                }
            }
            _ => guards.push(self.predicate(original, &scope, true, false)?),
        }
        self.depth -= 1;
        Ok(())
    }

    /// Whether an equality assigns the primed table.
    fn assigns(&mut self, args: &[ExprId]) -> Result<bool, Error> {
        let first = args.first().ok_or_else(|| malformed("equality"))?;
        self.variable(*first, true)
    }

    /// The status `[table EXCEPT ![owner] = status]` gives the owner.
    fn update(&mut self, right: ExprId, scope: &Env, owner: bool) -> Result<usize, Error> {
        let (base, updates) = match self.node(right)? {
            Expr::Except { base, updates } => (*base, updates),
            other => return Err(mismatch("Except", other)),
        };
        let single = owner && self.variable(base, false)? && updates.len() == 1;
        let (true, [change]) = (single, &**updates) else {
            return Err(Error::refusal(
                "expected a single owner update to its original table",
            ));
        };
        let affects = match *change.path {
            [index] => self.local(index, scope)? == OWNER,
            _ => false,
        };
        require(affects, "status update must affect the bound owner")?;
        self.status(change.value)
    }
}

fn distinct<T: Eq + std::hash::Hash>(items: &[T]) -> bool {
    items.iter().collect::<HashSet<_>>().len() == items.len()
}

#[cfg(test)]
mod tests {
    use super::{NESTING_LIMIT, Reader};
    use crate::error::{Error, StopReason};
    use crate::limits::DEFAULT_DEPTH_LIMIT;

    /// The reader admits recursion down to the depth limit itself and stops
    /// one level below it, where Python raises `RecursionError`.
    #[test]
    fn the_nesting_limit_admits_its_own_depth() -> Result<(), String> {
        let analysis = dive_sema::analyze_source(
            "Empty.tla",
            "---- MODULE Empty ----\n====\n",
            &dive_sema::Options::default(),
        );
        let ir = dive_ir::lower(&analysis).map_err(|error| format!("{error:?}"))?;
        let mut reader = Reader {
            ir: &ir,
            visits: 0,
            next_slot: 0,
            depth: 0,
            domain: None,
            statuses: Vec::new(),
        };
        for level in 1..=DEFAULT_DEPTH_LIMIT {
            reader
                .enter()
                .map_err(|error| format!("level {level}: {error:?}"))?;
        }
        match reader.enter() {
            Err(Error::Stopped(StopReason::Budget(reason))) if reason == NESTING_LIMIT => Ok(()),
            other => Err(format!("one level past the limit: {other:?}")),
        }
    }
}
