//! The option rules of a symbolic check.
//!
//! [`usage`] is the rule table of `scripts/symbolic/check.py` over the
//! options as a command line gives them, with the worker's messages in the
//! worker's order. A typed [`CheckRequest`] cannot express every
//! combination the table refuses (`--max-orbits` without occupancy, a path
//! bound without `symbolic-path`), and those rules sit between ones it can,
//! so a command line checks its [`Flags`] here, before it builds the
//! request, and gets the worker's message for a doubly invalid command too.
//! [`CheckRequest::validate`] applies the same table to a request.

use super::request::{CheckRequest, Mode, Strategy, UsageError};

/// Which strategy a command line names.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum StrategyKind {
    /// `auto`.
    Auto,
    /// `symbolic`.
    #[default]
    Symbolic,
    /// `occupancy`.
    Occupancy,
    /// `compiled`.
    Compiled,
    /// `finite-induction`.
    FiniteInduction,
    /// `symbolic-path`.
    SymbolicPath,
    /// `smt`.
    Smt,
}

/// The options of a symbolic check as a command line gives them: which were
/// given, and the numbers as written.
///
/// ```
/// use dive_api::symbolic::{self, Flags, StrategyKind};
///
/// let mut flags = Flags::default();
/// flags.strategy = StrategyKind::Compiled;
/// flags.max_orbits = Some(5);
/// flags.recheck = true;
/// let refused = symbolic::usage(&flags).err().map(|error| error.to_string());
/// assert_eq!(
///     refused.as_deref(),
///     Some("--max-orbits requires occupancy and a positive integer")
/// );
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each flag is one independent command-line switch"
)]
pub struct Flags {
    /// `--strategy`.
    pub strategy: StrategyKind,
    /// `--property-proof NAME`.
    pub property_proof: Option<String>,
    /// Whether `--type-invariant` named an invariant. Python tests the name
    /// for truth, so an empty one does not count as given.
    pub type_invariant: bool,
    /// Whether `--recheck` was given.
    pub recheck: bool,
    /// Whether `--const-init` was given.
    pub const_init: bool,
    /// `--refine-domains`.
    pub refine_domains: bool,
    /// `--prove-inductive`.
    pub prove_inductive: bool,
    /// Inductive candidate operator selected with `--candidate`.
    pub candidate: Option<String>,
    /// Safety invariant selected with `--property`.
    pub property: Option<String>,
    /// The ablation switch `--order-by-path`.
    pub order_by_path: bool,
    /// The ablation switch `--single-partition`.
    pub single_partition: bool,
    /// `--workers N`.
    pub workers: Option<i64>,
    /// `--max-orbits N`.
    pub max_orbits: Option<i64>,
    /// Every `--path-bound N`.
    pub path_bounds: Vec<i64>,
    /// `--k-induction N`.
    pub k_induction: Option<i64>,
    /// Whether `--write-path-receipt` was given.
    pub write_path_receipt: bool,
    /// Whether `--verify-path-receipt` was given.
    pub verify_path_receipt: bool,
    /// Whether `--write-predicate` was given.
    pub write_predicate: bool,
    /// Whether `--verify-predicate` was given.
    pub verify_predicate: bool,
    /// Whether `--trace` was given.
    pub trace: bool,
    /// Whether `--example-trace` was given.
    pub example_trace: bool,
    /// Whether to sample one path (`--simulate`).
    pub simulate: bool,
    /// The requested simulation seed (`--seed`).
    pub simulation_seed: Option<i64>,
    /// Maximum number of distinct failing paths to return, shortest first.
    pub max_error: Option<u32>,
    /// Variable or nullary state operator observed at each step of a failing path.
    pub view: Option<String>,
    /// `--solver`.
    pub solver: bool,
    /// A transition or invariant filter.
    pub guided: bool,
}

impl From<&CheckRequest> for Flags {
    fn from(request: &CheckRequest) -> Self {
        let mut flags = Self {
            guided: request.guidance.active(),
            property_proof: match &request.mode {
                Mode::PropertyProof { property } => Some(property.clone()),
                _ => None,
            },
            type_invariant: request
                .type_invariant
                .as_deref()
                .is_some_and(|name| !name.is_empty()),
            recheck: request.revisions.len() > 1,
            const_init: request.const_init.is_some(),
            refine_domains: request.refine_domains,
            prove_inductive: request.mode == Mode::ProveInductive,
            candidate: request.induction_names.as_ref().map(|pair| pair.0.clone()),
            property: request.induction_names.as_ref().map(|pair| pair.1.clone()),
            order_by_path: request.ablation.order_by_path,
            single_partition: request.ablation.single_partition,
            write_predicate: request.write_predicate.is_some(),
            verify_predicate: request.verify_predicate.is_some(),
            trace: request.trace.is_some(),
            example_trace: request.example_trace.is_some(),
            simulate: request.simulation_seed.is_some(),
            simulation_seed: request.simulation_seed,
            max_error: request.max_error,
            view: request.view.clone(),
            ..Self::default()
        };
        match &request.strategy {
            Strategy::Auto { workers } => {
                flags.strategy = StrategyKind::Auto;
                flags.workers = Some(i64::from(*workers));
            }
            Strategy::Symbolic => flags.strategy = StrategyKind::Symbolic,
            Strategy::Occupancy { max_orbits } => {
                flags.strategy = StrategyKind::Occupancy;
                flags.max_orbits =
                    max_orbits.map(|orbits| i64::try_from(orbits).unwrap_or(i64::MAX));
            }
            Strategy::Compiled { workers } => {
                flags.strategy = StrategyKind::Compiled;
                flags.workers = Some(i64::from(*workers));
            }
            Strategy::FiniteInduction => flags.strategy = StrategyKind::FiniteInduction,
            Strategy::SymbolicPath {
                bounds,
                k_induction,
                receipt,
            } => {
                flags.strategy = StrategyKind::SymbolicPath;
                flags.path_bounds = bounds.iter().map(|bound| i64::from(*bound)).collect();
                flags.k_induction = k_induction.map(i64::from);
                flags.write_path_receipt = receipt.write.is_some();
                flags.verify_path_receipt = receipt.verify.is_some();
            }
            Strategy::Smt { bound, solver } => {
                flags.strategy = StrategyKind::Smt;
                flags.path_bounds = bound.iter().map(|bound| i64::from(*bound)).collect();
                flags.solver = solver.is_some();
            }
        }
        flags
    }
}

/// An integer option's value as Python's `int(str)` reads it: surrounding
/// whitespace, an optional sign, and ASCII digits with single underscores
/// between them.
///
/// ```
/// use dive_api::symbolic::parse_int;
///
/// assert_eq!(parse_int("--path-bound", " +1_0 "), Ok(10));
/// let refused = parse_int("--path-bound", "_1").map_err(|error| error.to_string());
/// assert_eq!(refused, Err("argument --path-bound: invalid int value: '_1'".to_owned()));
/// ```
///
/// # Errors
///
/// argparse's message for a value that is not an integer, and a named
/// refusal for one outside 64 bits, which Python would accept.
pub fn parse_int(option: &str, value: &str) -> Result<i64, UsageError> {
    if !int_like(value) {
        return Err(UsageError::new(format!(
            "argument {option}: invalid int value: '{value}'"
        )));
    }
    value.trim().replace('_', "").parse().map_err(|_| {
        UsageError::new(format!(
            "argument {option}: {value} is outside the 64-bit integers dive accepts"
        ))
    })
}

/// Whether `value` is an integer of any size by Python's `int(str)`.
#[must_use]
pub fn int_like(value: &str) -> bool {
    let text = value.trim();
    let digits = text.strip_prefix(['+', '-']).unwrap_or(text);
    !digits.is_empty()
        && digits
            .bytes()
            .all(|byte| byte.is_ascii_digit() || byte == b'_')
        && !digits.starts_with('_')
        && !digits.ends_with('_')
        && !digits.contains("__")
}

fn refuse(message: &str) -> Result<(), UsageError> {
    Err(UsageError::new(message))
}

/// Checks the combination of options: the first rule `flags` breaks, in the
/// worker's order.
///
/// # Errors
///
/// The broken rule, with the worker's message.
#[allow(
    clippy::too_many_lines,
    reason = "one table, rule for rule with check.py"
)]
pub fn usage(flags: &Flags) -> Result<(), UsageError> {
    let strategy = flags.strategy;
    let ablation = flags.order_by_path || flags.single_partition;
    let predicate = flags.write_predicate || flags.verify_predicate;
    // Python tests these two for truth, so a zero does not count as given.
    let orbits = flags.max_orbits.is_some_and(|orbits| orbits != 0);
    let proof = flags
        .property_proof
        .as_deref()
        .is_some_and(|name| !name.is_empty());

    // What the worker's argument parser rejects before any rule runs.
    if flags
        .workers
        .is_some_and(|workers| !(1..=8).contains(&workers))
    {
        return refuse("--workers expects an integer from 1 to 8");
    }
    if flags.simulation_seed.is_some() && !flags.simulate {
        return refuse("--seed requires --simulate for a symbolic strategy");
    }
    if flags.view.is_some() && (flags.max_error.is_none() || flags.view.as_deref() == Some("")) {
        return refuse("--view requires a name and --max-error");
    }
    if let Some(limit) = flags.max_error {
        if limit == 0 || strategy != StrategyKind::SymbolicPath || flags.path_bounds.len() != 1 {
            return refuse(
                "--max-error requires a positive integer, --strategy symbolic-path and one --path-bound",
            );
        }
        if flags.k_induction.is_some()
            || flags.write_path_receipt
            || flags.verify_path_receipt
            || flags.simulate
            || flags.trace
            || flags.example_trace
        {
            return refuse(
                "--max-error cannot be combined with induction, receipts, simulation or trace files",
            );
        }
    }
    if flags.simulate {
        if strategy != StrategyKind::SymbolicPath || flags.path_bounds.len() != 1 {
            return refuse("--simulate requires --strategy symbolic-path and one --path-bound");
        }
        if flags.k_induction.is_some() || flags.write_path_receipt || flags.verify_path_receipt {
            return refuse("--simulate cannot be combined with induction or path receipts");
        }
    }
    if flags.example_trace {
        if strategy != StrategyKind::SymbolicPath {
            return refuse("--example-trace requires --strategy symbolic-path");
        }
        if flags.trace {
            return refuse("--example-trace cannot be combined with --trace");
        }
    }
    if flags.candidate.is_some() || flags.property.is_some() {
        if strategy != StrategyKind::Symbolic
            || !flags.prove_inductive
            || !flags.type_invariant
            || flags.candidate.as_deref().is_none_or(str::is_empty)
            || flags.property.as_deref().is_none_or(str::is_empty)
        {
            return refuse(
                "named induction requires --strategy symbolic --prove-inductive --type-invariant NAME --candidate NAME --property NAME",
            );
        }
        if flags.trace
            || flags.recheck
            || flags.const_init
            || flags.refine_domains
            || predicate
            || ablation
            || flags.property_proof.is_some()
        {
            return refuse(
                "named induction checks one safety obligation without reachability options or trace export",
            );
        }
    }
    if flags.property_proof.is_some() && strategy != StrategyKind::Symbolic {
        return refuse("--property-proof cannot be combined with another strategy");
    }

    if flags.const_init {
        if !matches!(strategy, StrategyKind::Symbolic | StrategyKind::Auto) {
            return refuse("--const-init requires the symbolic or auto strategy");
        }
        if proof || flags.recheck || flags.refine_domains || predicate {
            return refuse("--const-init checks reachability or direct induction of one revision");
        }
    }
    if strategy == StrategyKind::FiniteInduction
        && (flags.type_invariant
            || flags.recheck
            || flags.refine_domains
            || flags.prove_inductive
            || ablation
            || flags.workers.is_some()
            || orbits)
    {
        return refuse(
            "finite induction accepts only a fresh finite safety question or a portable predicate",
        );
    }
    if strategy == StrategyKind::SymbolicPath {
        if flags.path_bounds.is_empty() || flags.path_bounds.iter().any(|bound| *bound < 0) {
            return refuse("symbolic-path requires a nonnegative --path-bound");
        }
        if flags.k_induction.is_some_and(|length| length < 1) {
            return refuse("--k-induction must be positive");
        }
        if flags.recheck || flags.refine_domains || flags.prove_inductive || predicate || ablation {
            return refuse("symbolic-path uses one source relation and its configured invariants");
        }
    } else if (!flags.path_bounds.is_empty() && strategy != StrategyKind::Smt)
        || flags.k_induction.is_some()
        || flags.write_path_receipt
        || flags.verify_path_receipt
    {
        return refuse("path bounds, k-induction and path receipts require symbolic-path");
    }
    if flags.guided
        && (strategy != StrategyKind::Smt || flags.prove_inductive || flags.path_bounds.len() != 1)
    {
        return refuse(
            "--transition-filter and --invariant-filter require --strategy smt with one --path-bound",
        );
    }
    if flags.solver && strategy != StrategyKind::Smt {
        return refuse("--solver requires --strategy smt");
    }
    if strategy == StrategyKind::Smt {
        if flags.path_bounds.len() != usize::from(!flags.prove_inductive)
            || flags.path_bounds.iter().any(|bound| *bound < 0)
        {
            return refuse("smt requires one nonnegative --path-bound or --prove-inductive");
        }
        if flags.type_invariant || flags.recheck || flags.refine_domains || predicate || ablation {
            return refuse("smt checks one model's configured invariants");
        }
    }
    if strategy == StrategyKind::Auto
        && (flags.trace
            || flags.recheck
            || flags.refine_domains
            || flags.prove_inductive
            || predicate
            || orbits
            || ablation)
    {
        return refuse("auto selects an exhaustive check of a single original configuration");
    }
    if flags.prove_inductive && predicate {
        return refuse("direct induction and portable predicate checking require separate runs");
    }
    if flags.write_predicate
        && flags.verify_predicate
        && !proof
        && strategy != StrategyKind::FiniteInduction
    {
        return refuse("checking and repairing a portable predicate requires --property-proof");
    }
    if flags.property_proof.as_deref() == Some("") {
        return refuse("--property-proof requires a nonempty invariant name");
    }
    if proof && (flags.refine_domains || flags.prove_inductive || ablation) {
        return refuse("property proof chooses its own finite closure and induction checks");
    }
    if proof && flags.recheck && predicate {
        return refuse("a portable property predicate belongs to a single revision");
    }
    if flags
        .max_orbits
        .is_some_and(|orbits| strategy != StrategyKind::Occupancy || orbits < 1)
    {
        return refuse("--max-orbits requires occupancy and a positive integer");
    }
    if strategy == StrategyKind::Occupancy && (flags.recheck || flags.refine_domains || ablation) {
        return refuse("occupancy does not accept BDD layout or --recheck options");
    }
    if flags.workers.is_some() && !matches!(strategy, StrategyKind::Compiled | StrategyKind::Auto) {
        return refuse("--workers requires compiled checking");
    }
    if strategy == StrategyKind::Compiled
        && (flags.recheck || flags.refine_domains || ablation || flags.prove_inductive || predicate)
    {
        return refuse("compiled checking accepts one fresh finite safety check");
    }
    Ok(())
}

/// The rules for a typed request.
pub(super) fn request(request: &CheckRequest) -> Result<(), UsageError> {
    if request.revisions.is_empty() {
        return refuse("missing TLA+ module");
    }
    usage(&Flags::from(request))
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::super::request::{CheckRequest, Mode, PathReceipt, Revision, Strategy};
    use super::{Flags, StrategyKind, parse_int, usage};

    fn request(strategy: Strategy) -> CheckRequest {
        CheckRequest::new(PathBuf::from("M.tla"), PathBuf::from("M.cfg"), strategy)
    }

    fn refusal(request: &CheckRequest) -> Option<String> {
        request.validate().err().map(|error| error.to_string())
    }

    fn broken(flags: &Flags) -> Option<String> {
        usage(flags).err().map(|error| error.to_string())
    }

    #[test]
    fn plain_requests_pass() {
        for strategy in [
            Strategy::auto(1),
            Strategy::Symbolic,
            Strategy::occupancy(Some(10)),
            Strategy::compiled(8),
            Strategy::FiniteInduction,
            Strategy::symbolic_path(vec![0, 4], Some(2), PathReceipt::default()),
        ] {
            assert_eq!(refusal(&request(strategy)), None);
        }
    }

    #[test]
    fn each_strategy_refuses_what_the_worker_refuses() {
        let mut finite = request(Strategy::FiniteInduction);
        finite.type_invariant = Some("TypeOK".to_owned());
        assert_eq!(
            refusal(&finite).as_deref(),
            Some(
                "finite induction accepts only a fresh finite safety question or a portable predicate"
            )
        );

        let path = request(Strategy::symbolic_path(
            Vec::new(),
            None,
            PathReceipt::default(),
        ));
        assert_eq!(
            refusal(&path).as_deref(),
            Some("symbolic-path requires a nonnegative --path-bound")
        );
        let path = request(Strategy::symbolic_path(
            vec![1],
            Some(0),
            PathReceipt::default(),
        ));
        assert_eq!(
            refusal(&path).as_deref(),
            Some("--k-induction must be positive")
        );

        let mut auto = request(Strategy::auto(1));
        auto.trace = Some(PathBuf::from("trace.json"));
        assert_eq!(
            refusal(&auto).as_deref(),
            Some("auto selects an exhaustive check of a single original configuration")
        );
        assert_eq!(
            refusal(&request(Strategy::auto(9))).as_deref(),
            Some("--workers expects an integer from 1 to 8")
        );

        let mut occupancy = request(Strategy::occupancy(Some(0)));
        assert_eq!(
            refusal(&occupancy).as_deref(),
            Some("--max-orbits requires occupancy and a positive integer")
        );
        occupancy.strategy = Strategy::occupancy(None);
        occupancy.revisions.push(Revision::new("N.tla", "N.cfg"));
        assert_eq!(
            refusal(&occupancy).as_deref(),
            Some("occupancy does not accept BDD layout or --recheck options")
        );

        let mut compiled = request(Strategy::compiled(2));
        compiled.refine_domains = true;
        assert_eq!(
            refusal(&compiled).as_deref(),
            Some("compiled checking accepts one fresh finite safety check")
        );
        compiled.revisions.clear();
        assert_eq!(refusal(&compiled).as_deref(), Some("missing TLA+ module"));
    }

    #[test]
    fn predicate_and_property_rules_keep_the_workers_order() {
        let mut both = request(Strategy::Symbolic);
        both.write_predicate = Some(PathBuf::from("out.json"));
        both.verify_predicate = Some(PathBuf::from("in.json"));
        assert_eq!(
            refusal(&both).as_deref(),
            Some("checking and repairing a portable predicate requires --property-proof")
        );
        both.mode = Mode::PropertyProof {
            property: String::new(),
        };
        assert_eq!(
            refusal(&both).as_deref(),
            Some("checking and repairing a portable predicate requires --property-proof")
        );
        both.verify_predicate = None;
        assert_eq!(
            refusal(&both).as_deref(),
            Some("--property-proof requires a nonempty invariant name")
        );
        both.verify_predicate = Some(PathBuf::from("in.json"));
        both.mode = Mode::PropertyProof {
            property: "Safe".to_owned(),
        };
        assert_eq!(refusal(&both), None);
        both.revisions.push(Revision::new("N.tla", "N.cfg"));
        assert_eq!(
            refusal(&both).as_deref(),
            Some("a portable property predicate belongs to a single revision")
        );
        both.ablation.order_by_path = true;
        assert_eq!(
            refusal(&both).as_deref(),
            Some("property proof chooses its own finite closure and induction checks")
        );
        both.strategy = Strategy::compiled(1);
        assert_eq!(
            refusal(&both).as_deref(),
            Some("--property-proof cannot be combined with another strategy")
        );
    }

    #[test]
    fn an_empty_type_invariant_is_not_given() {
        let mut finite = request(Strategy::FiniteInduction);
        finite.type_invariant = Some(String::new());
        assert_eq!(refusal(&finite), None);
        let flags = Flags {
            strategy: StrategyKind::FiniteInduction,
            type_invariant: true,
            ..Flags::default()
        };
        assert_eq!(
            broken(&flags).as_deref(),
            Some(
                "finite induction accepts only a fresh finite safety question or a portable predicate"
            )
        );
    }

    #[test]
    fn integers_follow_pythons_int() {
        let read = |text: &str| parse_int("--k", text).map_err(|error| error.to_string());
        for (text, value) in [("1_0", 10), (" -3\t", -3), ("+007", 7), ("0", 0)] {
            assert_eq!(read(text), Ok(value), "{text}");
        }
        for text in [
            "_1", "1_", "1__0", "", "-", "1.0", "0x1", "1 0", "+-1", "-_1",
        ] {
            assert_eq!(
                read(text),
                Err(format!("argument --k: invalid int value: '{text}'")),
                "{text}"
            );
        }
        assert_eq!(
            read("99999999999999999999"),
            Err(
                "argument --k: 99999999999999999999 is outside the 64-bit integers dive accepts"
                    .to_owned()
            )
        );
    }

    /// Combinations only a command line can write, between rules a request
    /// can break: the first broken rule in check.py's order wins.
    #[test]
    fn doubly_invalid_commands_keep_the_workers_precedence() {
        let mut flags = Flags {
            strategy: StrategyKind::Compiled,
            max_orbits: Some(5),
            recheck: true,
            ..Flags::default()
        };
        assert_eq!(
            broken(&flags).as_deref(),
            Some("--max-orbits requires occupancy and a positive integer")
        );
        flags.max_orbits = None;
        assert_eq!(
            broken(&flags).as_deref(),
            Some("compiled checking accepts one fresh finite safety check")
        );

        let flags = Flags {
            max_orbits: Some(5),
            prove_inductive: true,
            write_predicate: true,
            ..Flags::default()
        };
        assert_eq!(
            broken(&flags).as_deref(),
            Some("direct induction and portable predicate checking require separate runs")
        );

        let mut flags = Flags {
            workers: Some(2),
            path_bounds: vec![3],
            ..Flags::default()
        };
        assert_eq!(
            broken(&flags).as_deref(),
            Some("path bounds, k-induction and path receipts require symbolic-path")
        );
        flags.path_bounds.clear();
        assert_eq!(
            broken(&flags).as_deref(),
            Some("--workers requires compiled checking")
        );
        flags.strategy = StrategyKind::FiniteInduction;
        assert_eq!(
            broken(&flags).as_deref(),
            Some(
                "finite induction accepts only a fresh finite safety question or a portable predicate"
            )
        );

        let flags = Flags {
            strategy: StrategyKind::SymbolicPath,
            path_bounds: vec![2, -1],
            k_induction: Some(0),
            ..Flags::default()
        };
        assert_eq!(
            broken(&flags).as_deref(),
            Some("symbolic-path requires a nonnegative --path-bound")
        );

        // `--max-orbits 0` is not "given" to the rules that test for truth.
        let flags = Flags {
            strategy: StrategyKind::Auto,
            max_orbits: Some(0),
            ..Flags::default()
        };
        assert_eq!(
            broken(&flags).as_deref(),
            Some("--max-orbits requires occupancy and a positive integer")
        );
    }
}
