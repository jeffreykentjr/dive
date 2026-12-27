//! `--strategy smt`: bounded checking and induction by an SMT solver.
//!
//! The model is lowered to its transition form, encoded by `dive-smt` and
//! solved outside this process. A counterexample is reported only after
//! `dive-trace` has replayed it against the sources.

mod solver;

use std::path::Path;

use dive_smt::{Obligations, Question, Verdict};
use dive_symbolic::datum::Datum;
use dive_symbolic::limits::{Limits, on_engine_stack};
use dive_symbolic::report::Ending;
use dive_symbolic::system::System;
use dive_symbolic::witness::Trace;
use dive_symbolic::{Error, Json, Row, Status, pyjson};

use self::solver::{RESOURCE_LIMIT, Solver};
use super::super::budget;
use super::super::request::{CheckRequest, Outcome, Replay, Revision, Strategy};
use super::super::{ExportError, files, smt_input, validate};

const INCONCLUSIVE: &str = "inconclusive";

pub(in crate::symbolic) fn run(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
) -> Result<Outcome, Error> {
    let Strategy::Smt { bound, solver } = &request.strategy else {
        return Err(Error::Bug(
            "the smt strategy ran another strategy".to_owned(),
        ));
    };
    let solver = solver.clone().map_or(Solver::Sail, Solver::Direct);
    let (row, status) =
        on_engine_stack(move || check(request, *bound, &solver)).and_then(|result| result)?;
    rows(&row);
    Ok(Outcome::Done(status))
}

fn check(
    request: &CheckRequest,
    bound: Option<u32>,
    solver: &Solver,
) -> Result<(Row, Status), Error> {
    let watch = budget::limits(&request.budget)?;
    let revision = request
        .revisions
        .first()
        .ok_or_else(|| Error::Bug("a check without a revision".to_owned()))?;
    let input = smt_input(revision, request.profile(), request.budget.cancel.as_ref()).map_err(
        |error: ExportError| Error::refusal(format!("Dive frontend: {}", error.message())),
    )?;
    let system = dive_symbolic::lower::lower(&input)
        .map_err(|unsupported| Error::refusal(format!("smt: {}", unsupported.detail)))?;
    let check = Check {
        request,
        revision,
        system: &system,
        solver,
        limits: watch.limits(),
    };
    check.answer(bound).map_err(|error| watch.reason(error))
}

struct Check<'a> {
    request: &'a CheckRequest,
    revision: &'a Revision,
    system: &'a System,
    solver: &'a Solver,
    limits: &'a Limits,
}

impl Check<'_> {
    fn answer(&self, bound: Option<u32>) -> Result<(Row, Status), Error> {
        let unsupported = |detail: String| Error::refusal(format!("smt: {detail}"));
        let mut row = Row::new();
        row.insert("strategy", "smt");
        row.insert("solver", self.solver.name());
        row.insert("resource_limit", RESOURCE_LIMIT);
        if let Some(bound) = bound {
            row.insert("bound", u64::from(bound));
            let obligations = self
                .request
                .guidance
                .bounded(self.system, bound, &mut row)
                .map_err(unsupported)?;
            return match self.solve(&obligations)? {
                Verdict::Holds => {
                    row.insert("verdict", "bounded-safe");
                    row.insert("model_proved", false);
                    Ok((row, Status::Success))
                }
                Verdict::Unknown(reason) => Ok(inconclusive(row, &reason)),
                Verdict::Counterexample(at) => self.counterexample(row, &obligations, at),
            };
        }
        let [base, step] = dive_smt::induction(self.system).map_err(unsupported)?;
        match self.solve(&base)? {
            Verdict::Holds => {}
            Verdict::Unknown(reason) => return Ok(inconclusive(row, &reason)),
            Verdict::Counterexample(at) => return self.counterexample(row, &base, at),
        }
        Ok(match self.solve(&step)? {
            Verdict::Holds => {
                row.insert("verdict", "inductive");
                row.insert("model_proved", true);
                row.insert("deadlock_checked", self.system.check_deadlock);
                (row, Status::Success)
            }
            Verdict::Unknown(reason) => inconclusive(row, &reason),
            Verdict::Counterexample(at) => {
                use dive_trace::induction::Configured;

                let (kind, ending) = match step.checks.get(at).map(|check| &check.question) {
                    Some(Question::Deadlock) => (Configured::Deadlock, Ending::Deadlock),
                    Some(Question::Violation(name)) => (
                        Configured::Consecution,
                        Ending::Invariant { name: name.clone() },
                    ),
                    _ => return Err(Error::Bug("smt: a missing check".to_owned())),
                };
                // The answer is known. Failing to read a state for it, or
                // running out of time there, leaves the verdict as it is.
                let trace = self
                    .states(&step, at, ending)
                    .unwrap_or_else(|error| Err(error.to_string()))
                    .map(|trace| trace.to_json());
                let profile = self.request.profile();
                super::induction::show(&mut row, self.revision, profile, kind, trace);
                let reason = match step.checks.get(at).map(|check| &check.question) {
                    Some(Question::Deadlock) => "a state satisfying the invariants can have no \
                         successor; strengthen them or check for deadlock another way"
                        .to_owned(),
                    Some(Question::Violation(name)) => format!(
                        "the invariants are not inductive: a step from a state satisfying them \
                         breaks {name}"
                    ),
                    _ => "the invariants are not inductive".to_owned(),
                };
                inconclusive(row, &reason)
            }
        })
    }

    fn solve(&self, obligations: &Obligations) -> Result<Verdict, Error> {
        if obligations.checks.is_empty() {
            return Ok(obligations.verdict(&[]));
        }
        let reply = self.solver.solve(&obligations.script, self.limits)?;
        Ok(obligations.verdict(&reply.answers))
    }

    /// A skipped invariant can invalidate a later witness even when that
    /// witness satisfies the bounded query. Never publish that candidate.
    fn replay(&self, row: &Row, trace: &mut Json) -> Result<Option<String>, Error> {
        use crate::trace::{Check as TraceCheck, Validation};

        let replay = Replay::of(self.request.profile());
        let failed =
            |text: String| Error::Bug(format!("{}{}", validate::FAILED, validate::tail(&text)));
        let value = validate::to_value(trace).map_err(failed)?;
        let report = validate::replay_report(self.revision, &value, replay, None, Some(trace))
            .map_err(failed)?;
        if let Some(reason) = undecided(&report) {
            return Ok(Some(reason));
        }
        if let Validation::Invalid(failure) = &report.validation
            && failure.check == TraceCheck::Invariant
            && row
                .get("skipped_invariants")
                .is_some_and(|n| n != &Json::from(0_usize))
        {
            return Ok(Some(
                "independent replay found an earlier invariant failure outside the selected checks"
                    .to_owned(),
            ));
        }
        validate::accepted(&report).map_err(failed)?;
        Ok(None)
    }

    /// The states behind check `at` as the solver gives them, or why it gives
    /// none that replay can read.
    fn states(
        &self,
        obligations: &Obligations,
        at: usize,
        ending: Ending,
    ) -> Result<Result<Trace, String>, Error> {
        let script = obligations
            .witness_script(at)
            .ok_or_else(|| Error::Bug("smt: no transcript for a counterexample".to_owned()))?;
        let reply = self.solver.solve(&script, self.limits)?;
        let Some(states) = obligations.witness(at, &reply.text) else {
            return Ok(Err(
                "the solver found a counterexample and returned no states for it".to_owned(),
            ));
        };
        if states.iter().flatten().any(beyond_64_bits) {
            return Ok(Err(
                "the solver found a counterexample with an integer beyond 64 bits, which \
                 trace replay does not read"
                    .to_owned(),
            ));
        }
        let variables: Vec<String> = self.system.vars.iter().map(|v| v.name.clone()).collect();
        Ok(Ok(Trace {
            states: states
                .iter()
                .map(|state| {
                    variables
                        .iter()
                        .cloned()
                        .zip(state.iter().map(value))
                        .collect()
                })
                .collect(),
            variables,
            ending,
        }))
    }

    /// Reads the states of the counterexample at check `at`, replays them
    /// and reports them.
    fn counterexample(
        &self,
        mut row: Row,
        obligations: &Obligations,
        at: usize,
    ) -> Result<(Row, Status), Error> {
        let bug = |what: &str| Error::Bug(format!("smt: {what}"));
        let check = obligations
            .checks
            .get(at)
            .ok_or_else(|| bug("a missing check"))?;
        let ending = match &check.question {
            Question::Violation(name) => Ending::Invariant { name: name.clone() },
            Question::Deadlock => Ending::Deadlock,
            Question::Fault => return Err(bug("a fault reported as a counterexample")),
        };
        let verdict = ending.verdict();
        let trace = match self.states(obligations, at, ending)? {
            Ok(trace) => trace,
            Err(reason) => return Ok(inconclusive(row, &reason)),
        };
        let mut trace = validate::candidate(self.revision, trace.to_json());
        if let Some(reason) = self.replay(&row, &mut trace)? {
            return Ok(inconclusive(row, &reason));
        }
        row.insert("verdict", verdict);
        row.insert("depth", check.step + 1);
        match &self.request.trace {
            Some(path) => {
                write_trace(path, &trace)?;
                row.validated(Some(&path.to_string_lossy()), trace);
            }
            None => {
                row.validated(None, trace);
            }
        }
        Ok((row, Status::Violation))
    }
}

/// Why replay neither confirms nor contradicts a counterexample. The solver
/// decides over infinite sets that the independent checker cannot enumerate,
/// and it asks about a state's invariants before its constraints, so the last
/// state may be one where a constraint has no value or one that is not
/// Boolean. A false transition, a false claim and a bug the evaluator reports
/// in itself give no reason here and remain an internal error.
fn undecided(report: &crate::trace::Report) -> Option<String> {
    use crate::trace::{Check as TraceCheck, Validation};

    let says = |text: &str| match &report.validation {
        Validation::Invalid(failure) => failure.detail.contains(text),
        Validation::Unsupported(reason) => {
            reason.contains(text) || report.notes.iter().any(|note| note.contains(text))
        }
        _ => false,
    };
    // Replay's own words for such a bug, and `EvalError`'s, which an `ENABLED`
    // search passes on.
    if says("internal evaluator error (a bug)") || says("internal error: ") {
        return None;
    }
    if says("non-enumerable quantifier bound") {
        return Some(
            "independent trace replay cannot decide this non-enumerable quantifier bound"
                .to_owned(),
        );
    }
    if says("is not enumerable") {
        return Some(
            "the solver found a counterexample, and independent trace replay cannot enumerate \
             the infinite set it depends on"
                .to_owned(),
        );
    }
    match &report.validation {
        Validation::Unsupported(reason) => Some(format!(
            "independent trace replay cannot decide the solver's counterexample: {reason}"
        )),
        Validation::Invalid(failure)
            if failure.check == TraceCheck::Constraint
                && (failure.detail.starts_with("evaluating ")
                    || failure.detail.contains(" is not a boolean here: ")) =>
        {
            Some(format!(
                "a constraint cannot be evaluated in a state of the solver's counterexample: {}",
                failure.detail
            ))
        }
        _ => None,
    }
}

/// Whether an integer of `datum` does not fit in 64 bits.
fn beyond_64_bits(datum: &Datum) -> bool {
    match datum {
        Datum::Int(n) => i64::try_from(n).is_err(),
        Datum::Set(items) | Datum::Tuple(items) => items.iter().any(beyond_64_bits),
        Datum::Record(fields) => fields.iter().any(|(_, x)| beyond_64_bits(x)),
        Datum::Function(pairs) => pairs
            .iter()
            .any(|(k, x)| beyond_64_bits(k) || beyond_64_bits(x)),
        Datum::Bool(_) | Datum::Str(_) | Datum::Model(_) => false,
    }
}

fn inconclusive(mut row: Row, reason: &str) -> (Row, Status) {
    row.insert("verdict", INCONCLUSIVE);
    row.insert("reason", reason);
    (row, Status::Unsupported)
}

fn write_trace(path: &Path, trace: &Json) -> Result<(), Error> {
    let mut raw = pyjson::dumps(trace)?;
    raw.push('\n');
    files::write_atomic(path, raw.as_bytes()).map_err(|error| Error::refusal(error.to_string()))
}

/// `datum` in the value form of a trace.
fn value(datum: &Datum) -> Json {
    let tagged = |tag: &str, body: Json| Json::object([(tag, body)]);
    let list = |items: &[Datum]| Json::Array(items.iter().map(value).collect());
    match datum {
        Datum::Bool(flag) => Json::Bool(*flag),
        Datum::Int(number) => Json::Int(number.clone()),
        Datum::Str(text) => Json::Str(text.clone()),
        Datum::Model(name) => tagged("model", Json::Str(name.clone())),
        Datum::Tuple(items) => tagged("seq", list(items)),
        Datum::Set(items) => tagged("set", list(items)),
        Datum::Record(fields) => tagged(
            "record",
            Json::object(fields.iter().map(|(name, x)| (name.clone(), value(x)))),
        ),
        Datum::Function(pairs) => tagged(
            "fcn",
            Json::Array(
                pairs
                    .iter()
                    .map(|(k, x)| Json::Array(vec![value(k), value(x)]))
                    .collect(),
            ),
        ),
    }
}

#[cfg(test)]
mod tests {
    use dive_symbolic::datum::Datum;

    use super::beyond_64_bits;

    #[test]
    fn a_nested_wide_integer_is_found() {
        let narrow = Datum::Int(i64::MIN.into());
        let wide = Datum::Int((i128::from(i64::MAX) + 1).into());
        assert!(!beyond_64_bits(&Datum::Tuple(vec![narrow])));
        assert!(beyond_64_bits(&Datum::Set(vec![Datum::Tuple(vec![wide])])));
    }
}

#[cfg(test)]
#[allow(
    clippy::panic,
    reason = "test code: a failed expectation fails the test"
)]
mod as_written_tests {
    use dive_smt::Question;
    use dive_symbolic::Json;
    use dive_symbolic::report::Ending;
    use dive_symbolic::witness::Trace;

    use super::super::super::request::Replay;
    use super::super::super::{Profile, Revision, smt_input, validate};
    use crate::trace::{Report, Validation};

    /// Whether the questions for a model include a fault. `definitions` are
    /// added to a module with one variable and `lines` to its configuration.
    fn faults(number: usize, definitions: &str, lines: &str) -> std::io::Result<bool> {
        let folder =
            std::env::temp_dir().join(format!("dive-smt-written-{}-{number}", std::process::id()));
        std::fs::create_dir_all(&folder)?;
        let module = folder.join("Case.tla");
        let config = folder.join("Case.cfg");
        std::fs::write(
            &module,
            format!(
                "---- MODULE Case ----\nEXTENDS Integers, FiniteSets, Sequences\nVARIABLE x\n\
                 {definitions}\nInit == x = 0\nNext == x' = x\n====\n"
            ),
        )?;
        std::fs::write(&config, format!("INIT Init\nNEXT Next\n{lines}\n"))?;
        let input = smt_input(&Revision::new(&module, &config), Profile::Default, None)
            .unwrap_or_else(|error| panic!("{}", error.message()));
        std::fs::remove_dir_all(folder)?;
        let system = dive_symbolic::lower::lower(&input)
            .unwrap_or_else(|unsupported| panic!("{}", unsupported.detail));
        let obligations = dive_smt::bounded(&system, 1).unwrap_or_else(|error| panic!("{error}"));
        Ok(obligations
            .checks
            .iter()
            .any(|check| check.question == Question::Fault))
    }

    /// What replay leaves undecided of the word `states` of a model with one
    /// variable, claimed to end as `ending` says.
    fn undecided(
        number: usize,
        definitions: &str,
        lines: &str,
        states: &[i64],
        ending: &Ending,
    ) -> std::io::Result<Option<String>> {
        let folder = std::env::temp_dir().join(format!(
            "dive-smt-undecided-{}-{number}",
            std::process::id()
        ));
        std::fs::create_dir_all(&folder)?;
        let module = folder.join("Case.tla");
        let config = folder.join("Case.cfg");
        std::fs::write(
            &module,
            format!(
                "---- MODULE Case ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n\
                 {definitions}\n====\n"
            ),
        )?;
        std::fs::write(&config, format!("INIT Init\nNEXT Next\n{lines}\n"))?;
        let trace = Trace {
            states: states
                .iter()
                .map(|&x| [("x".to_owned(), Json::from(x))].into_iter().collect())
                .collect(),
            variables: vec!["x".to_owned()],
            ending: ending.clone(),
        };
        let report = validate::to_value(&trace.to_json()).and_then(|value| {
            let revision = Revision::new(&module, &config);
            validate::replay_report(&revision, &value, Replay::Default, None, None)
        });
        std::fs::remove_dir_all(folder)?;
        let report = report.unwrap_or_else(|error| panic!("{error}"));
        assert!(validate::accepted(&report).is_err(), "{definitions}");
        Ok(super::undecided(&report))
    }

    #[test]
    fn a_deadlock_over_an_infinite_set_is_left_undecided() -> std::io::Result<()> {
        for (number, next) in [
            r"x' \in Nat /\ x' <= x - 1",
            r"x' \in Nat /\ x > 0",
            r"x' \in Int /\ x' * x' < 0",
            r"(x' \in Nat /\ x' <= x - 1) \/ (x > 5 /\ x' = 0)",
        ]
        .iter()
        .enumerate()
        {
            let next = format!("Next == {next}");
            let reason = undecided(number, &next, "", &[0], &Ending::Deadlock)?;
            assert!(
                reason.is_some_and(|text| text.contains("cannot enumerate the infinite set")),
                "{next}"
            );
        }
        // A successor exists: a wrong claim, whatever the solver said.
        let next = "Next == x' = x + 1";
        assert_eq!(undecided(4, next, "", &[0], &Ending::Deadlock)?, None);
        Ok(())
    }

    #[test]
    fn only_a_constraint_without_a_value_is_left_undecided() -> std::io::Result<()> {
        let small = Ending::Invariant {
            name: "Small".to_owned(),
        };
        let lines = "INVARIANT Small\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE";
        let model = |con: &str| format!("Next == x' = x + 1\nSmall == x < 2\nCon == {con}");
        let fails = model(r"10 \div (2 - x) > 0");
        let reason = undecided(10, &fails, lines, &[0, 1, 2], &small)?;
        assert!(
            reason.is_some_and(|text| text.starts_with("a constraint cannot be evaluated")),
            "{fails}"
        );
        let number = model("IF x = 2 THEN 5 ELSE TRUE");
        let reason = undecided(13, &number, lines, &[0, 1, 2], &small)?;
        assert!(
            reason.is_some_and(|text| text.contains("is not a boolean here")),
            "{number}"
        );
        // A constraint that is false on the way and a step Next does not take
        // are wrong counterexamples.
        for (number, con, states) in [(11, "x < 1", [0, 1, 2]), (12, "TRUE", [0, 1, 3])] {
            assert_eq!(
                undecided(number, &model(con), lines, &states, &small)?,
                None,
                "{con}"
            );
        }
        Ok(())
    }

    #[test]
    fn a_bug_in_the_evaluator_is_never_left_undecided() {
        let report = |reason: &str, notes: &[&str]| Report {
            validation: Validation::Unsupported(reason.to_owned()),
            notes: notes.iter().map(|&note| note.to_owned()).collect(),
            length: 1,
        };
        let refusal = "the evaluator refuses: an operator";
        assert!(super::undecided(&report(refusal, &[])).is_some());
        for (reason, notes) in [
            (
                "internal evaluator error (a bug): internal error: a slot",
                &[][..],
            ),
            ("ENABLED: internal error: a slot", &[]),
            (refusal, &["internal error: a slot"]),
            // The reasons above it do not hide it.
            (
                "internal evaluator error (a bug): internal error: Nat is not enumerable",
                &[],
            ),
        ] {
            assert_eq!(super::undecided(&report(reason, notes)), None, "{reason}");
        }
    }

    #[test]
    fn smt_restores_constant_faults_on_the_selected_revision() -> std::io::Result<()> {
        let folder = std::env::temp_dir().join(format!("dive-smt-roles-{}", std::process::id()));
        let modules = folder.join("modules");
        std::fs::create_dir_all(&modules)?;
        std::fs::write(
            modules.join("Values.tla"),
            "---- MODULE Values ----\nStartValue == 7\n====\n",
        )?;
        let module = folder.join("Case.tla");
        let config = folder.join("Case.cfg");
        std::fs::write(
            &module,
            r#"---- MODULE Case ----
EXTENDS Values
VARIABLE x
Start == x = StartValue
Step == x' = x
Inv == <<"a">> \in {<<{}>>, <<"a">>}
====
"#,
        )?;
        std::fs::write(&config, "INVARIANT Inv\nCHECK_DEADLOCK TRUE\n")?;
        let mut revision = Revision::new(module, config);
        revision.predicates.init = Some("Start".to_owned());
        revision.predicates.next = Some("Step".to_owned());
        revision.no_deadlock = true;
        revision.module_paths.push(modules);
        let input = smt_input(&revision, Profile::Default, None)
            .unwrap_or_else(|error| panic!("{}", error.message()));
        std::fs::remove_dir_all(folder)?;
        assert!(!input.check_deadlock);
        let system = dive_symbolic::lower::lower(&input)
            .unwrap_or_else(|unsupported| panic!("{}", unsupported.detail));
        let obligations = dive_smt::bounded(&system, 1).unwrap_or_else(|error| panic!("{error}"));
        assert!(
            obligations
                .checks
                .iter()
                .any(|q| q.question == Question::Fault)
        );
        Ok(())
    }

    #[test]
    fn smt_keeps_closed_arithmetic_and_sequence_substitutions() -> std::io::Result<()> {
        for (number, (body, value)) in [
            ("D == 2^3", "8"),
            (r"D == <<1>> \o <<2>>", "<<1,2>>"),
            (
                "RECURSIVE R(_)\nR(n) == IF n=0 THEN 1 ELSE n+R(n-1)\nD == R(2)",
                "4",
            ),
        ]
        .iter()
        .enumerate()
        {
            let definitions = format!("CONSTANT C\n{body}\nInv == C = {value} /\\ x >= 0");
            assert!(
                !faults(100 + number, &definitions, "CONSTANT C <- D\nINVARIANT Inv")?,
                "{body}"
            );
        }
        Ok(())
    }

    #[test]
    fn what_binding_evaluated_is_asked_about_its_faults() -> std::io::Result<()> {
        let bad = r#"Bad == <<"a">> \in {<<{}>>, <<"a">>}"#;
        let replaced = format!("CONSTANT K\n{bad}");
        let cases = [
            (
                r#"Inv == <<"a">> \in {<<{}>>, <<"a">>}"#.to_owned(),
                "INVARIANT Inv",
            ),
            (
                r#"Inv == Cardinality({<<"b">>, 1}) \in Int"#.to_owned(),
                "INVARIANT Inv",
            ),
            (
                r#"Inv == {"a"} \subseteq ({[i \in {} |-> "a"]} \cup {"a"})"#.to_owned(),
                "INVARIANT Inv",
            ),
            (
                r#"Inv == {<<(0..1)>>, <<"a">>} # {<<"b">>}"#.to_owned(),
                "INVARIANT Inv",
            ),
            (
                format!("{replaced}\nInv == K"),
                "CONSTANT K <- Bad\nINVARIANT Inv",
            ),
            (
                "CONSTANT K\nBad == {1, \"a\"} = {\"a\", 1}\nInv == K /\\ x >= 0".to_owned(),
                "CONSTANT K <- Bad\nINVARIANT Inv",
            ),
            (bad.to_owned(), "CONSTRAINT Bad"),
            (replaced, "CONSTANT K <- Bad\nCONSTRAINT K"),
        ];
        for (number, (definitions, lines)) in cases.iter().enumerate() {
            assert!(faults(number, definitions, lines)?, "{definitions} {lines}");
        }
        assert!(!faults(cases.len(), "Inv == 1 = 1", "INVARIANT Inv")?);
        Ok(())
    }
}
