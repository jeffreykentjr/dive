//! What the solver's answers establish.

/// One answer to one `(check-sat)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// The condition can hold.
    Sat,
    /// The condition cannot hold.
    Unsat,
    /// The solver did not decide, for instance at its resource limit.
    Unknown,
}

/// What one `(check-sat)` asks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Question {
    /// Whether the named invariant can be false.
    Violation(String),
    /// Whether a state can have no successor.
    Deadlock,
    /// Whether an operator can be applied outside its domain or type, an
    /// `Assert` can fail or an assumption can be false.
    Fault,
}

/// One question and the number of steps behind the state it asks about.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Check {
    /// What is asked.
    pub question: Question,
    /// Steps from the first state of the transcript's path.
    pub step: usize,
}

/// The outcome of a set of questions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every question was answered `unsat`.
    Holds,
    /// The check at this index of [`crate::Obligations::checks`] is a
    /// violation or a deadlock.
    Counterexample(usize),
    /// Nothing is established.
    Unknown(String),
}

/// The first question that is not answered `unsat` decides.
pub(crate) fn verdict(checks: &[Check], answers: &[Answer]) -> Verdict {
    if answers.len() != checks.len() {
        return Verdict::Unknown(format!(
            "the solver answered {} of {} questions",
            answers.len(),
            checks.len()
        ));
    }
    let mut undecided = None;
    for (at, (check, answer)) in checks.iter().zip(answers).enumerate() {
        let step = check.step;
        match (answer, &check.question) {
            (Answer::Unsat, _) => {}
            (Answer::Unknown, _) => {
                undecided.get_or_insert_with(|| {
                    format!("the solver answered unknown after {step} steps")
                });
            }
            (Answer::Sat, Question::Fault) => {
                return Verdict::Unknown(undecided.unwrap_or_else(|| {
                    format!(
                        "an evaluation can fail after {step} steps; \
                         check the model with the explicit engine"
                    )
                }));
            }
            // A counterexample found behind an unanswered question is still
            // one.
            (Answer::Sat, _) => return Verdict::Counterexample(at),
        }
    }
    undecided.map_or(Verdict::Holds, Verdict::Unknown)
}

#[cfg(test)]
mod tests {
    use super::{Answer, Check, Question, Verdict, verdict};

    fn checks() -> Vec<Check> {
        [Question::Fault, Question::Violation("Inv".to_owned())]
            .into_iter()
            .map(|question| Check { question, step: 1 })
            .collect()
    }

    #[test]
    fn only_all_unsat_holds() {
        let checks = checks();
        assert_eq!(
            verdict(&checks, &[Answer::Unsat, Answer::Unsat]),
            Verdict::Holds
        );
        for answers in [
            &[Answer::Unsat][..],
            &[Answer::Unknown, Answer::Unsat],
            &[Answer::Unsat, Answer::Unknown],
            &[Answer::Sat, Answer::Unsat],
        ] {
            assert!(matches!(verdict(&checks, answers), Verdict::Unknown(_)));
        }
        assert_eq!(
            verdict(&checks, &[Answer::Unsat, Answer::Sat]),
            Verdict::Counterexample(1)
        );
    }
}
