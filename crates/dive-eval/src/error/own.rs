//! Whose an evaluation error is: the specification's, or dive's own.
//!
//! To decide `ENABLED`, dive searches values for the primed variables one
//! after another. An error met on the way may belong to the search: it read
//! a primed variable that had no value yet, or it tried a next state that the
//! specification does not ask about. Such an error says nothing about the
//! specification, and a report must not blame it. The mark is set where the
//! error is made or where it leaves the search, and stays when a library
//! operator wraps the error.

use super::{Ec, ErrorClass, EvalError, UNDEFINED_PREFIX, UNDEFINED_SUFFIX};

/// Whose an error is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) enum Owner {
    /// The specification's: the expression has no value in TLA+, or TLC stops
    /// at it in the same state.
    #[default]
    Specification,
    /// The search's, which read a primed variable that had no value.
    Unassigned {
        name: String,
        /// Where the variable is read.
        at: String,
    },
    /// The search's, at a next state it tried.
    Search,
}

impl EvalError {
    /// The error of reading the variable `name` at the location `at`, which
    /// has no value.
    pub(crate) fn unassigned(name: &str, at: &str) -> Self {
        let mut error = Self::coded(
            Ec::UndefinedOrNoOperator,
            format!("{UNDEFINED_PREFIX}{name}{UNDEFINED_SUFFIX}{at}"),
        );
        error.0.owner = Owner::Unassigned {
            name: name.to_owned(),
            at: at.to_owned(),
        };
        error
    }

    /// The variable without a value that [`Self::unassigned`] names.
    pub(crate) fn undefined_identifier(&self) -> Option<&str> {
        match &self.0.owner {
            Owner::Unassigned { name, .. } => Some(name),
            Owner::Specification | Owner::Search => None,
        }
    }

    /// This error, met in the search for a next state. It stays the
    /// specification's only if `proven`: every next state meets it.
    pub(crate) fn met_in_search(mut self, proven: bool) -> Self {
        if !proven && self.0.owner == Owner::Specification {
            self.0.owner = Owner::Search;
        }
        self
    }

    /// Whether the specification itself has this error: the expression has no
    /// value in TLA+, or TLC cannot evaluate it in this state either. An
    /// error of dive's search for a next state under `ENABLED` is not one,
    /// and a report must not blame the specification for it.
    ///
    /// ```
    /// use dive_eval::{Ec, EvalError};
    /// assert!(EvalError::coded(Ec::DivisionByZero, "").is_of_specification());
    /// assert!(!EvalError::unsupported("a feature").is_of_specification());
    /// ```
    #[must_use]
    pub fn is_of_specification(&self) -> bool {
        self.0.class == ErrorClass::Eval && self.0.owner == Owner::Specification
    }

    /// The refusal that stands for this error where
    /// [`Self::is_of_specification`] is false. `place` is the expression
    /// under evaluation.
    #[must_use]
    pub fn refused_at(&self, place: &str) -> Self {
        if self.0.class != ErrorClass::Eval {
            return self.clone();
        }
        if crate::eq3::is_open(self) {
            // Still open for the expression around this one.
            return crate::eq3::undecided_after(self).inside(self);
        }
        let refusal = match &self.0.owner {
            Owner::Unassigned { name, at } => format!(
                "ENABLED of an action that reads {name}' before it gives {name}' a value, at {at}"
            ),
            Owner::Specification | Owner::Search => format!(
                "an error met while dive searched a next state for an ENABLED, which the specification may not have, at {place}: {}",
                self.0.message
            ),
        };
        Self::unsupported(refusal).inside(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_wrapper_keeps_whose_the_error_is() {
        let wrapped = |inner: &EvalError| {
            EvalError::wrapped_override(dive_ir::StdOp::SequencesLen, String::new(), inner)
        };
        let own = EvalError::general("no value");
        assert!(wrapped(&own).is_of_specification());
        assert!(own.in_membership().is_of_specification());
        for error in [
            EvalError::unassigned("v", "line 3"),
            own.met_in_search(false),
        ] {
            assert!(!error.is_of_specification());
            assert!(!wrapped(&error).is_of_specification());
            assert!(!wrapped(&wrapped(&error)).is_of_specification());
            assert!(!error.in_membership().is_of_specification());
        }
    }

    #[test]
    fn only_a_proven_error_stays_the_specifications() {
        let own = EvalError::general("no value");
        assert!(own.clone().met_in_search(true).is_of_specification());
        let searched = own.met_in_search(false);
        assert!(!searched.is_of_specification());
        // An outer step cannot prove what an inner one did not.
        assert!(!searched.met_in_search(true).is_of_specification());
    }

    #[test]
    fn a_refusal_names_the_primed_variable() {
        let refused = EvalError::unassigned("v", "line 3").refused_at("L");
        assert_eq!(refused.class(), ErrorClass::Unsupported);
        assert_eq!(
            refused.message(),
            "ENABLED of an action that reads v' before it gives v' a value, at line 3"
        );
    }
}
