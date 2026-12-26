//! The initial and next-state predicates named on the command line.

use std::borrow::Cow;

use crate::{Options, parser};

/// The predicates of `--init` and `--next`. Each replaces the one the
/// configuration names.
///
/// ```
/// use dive_config::{Options, Predicates};
///
/// let mut chosen = Predicates::default();
/// chosen.init = Some("IndInv".to_owned());
/// let text = chosen
///     .apply("INIT Init\nNEXT Next\n", Options::dive())
///     .expect("replaced");
/// let parsed = dive_config::parse(&text);
/// let cfg = parsed.config().expect("accepted");
/// assert_eq!(cfg.init.as_ref().map(|n| n.text.as_str()), Some("IndInv"));
/// assert_eq!(cfg.next.as_ref().map(|n| n.text.as_str()), Some("Next"));
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Predicates {
    /// The initial predicate (`--init`).
    pub init: Option<String>,
    /// The next-state action (`--next`).
    pub next: Option<String>,
}

/// Why the named predicates cannot stand in for the configured ones.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PredicateError(String);

impl std::fmt::Display for PredicateError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for PredicateError {}

impl Predicates {
    /// Whether neither predicate is named.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.init.is_none() && self.next.is_none()
    }

    /// The configuration `source` with these predicates in place of its own:
    /// the text of a configuration that names them. The statements they
    /// replace are blanked, so every other line keeps its number. A
    /// `SPECIFICATION` is replaced as a whole, fairness included.
    ///
    /// Text that `options` rejects is returned unchanged, so that its own
    /// error is reported.
    ///
    /// # Errors
    ///
    /// A name that is not an identifier, or only one of the two predicates
    /// for a configuration with a `SPECIFICATION`, which has no statement
    /// for the other one to keep.
    pub fn apply<'a>(
        &self,
        source: &'a str,
        options: Options,
    ) -> Result<Cow<'a, str>, PredicateError> {
        if self.is_empty() {
            return Ok(Cow::Borrowed(source));
        }
        for (option, name) in [("--init", &self.init), ("--next", &self.next)] {
            if let Some(name) = name
                && !is_name(name)
            {
                return Err(PredicateError(format!(
                    "{option} expects the name of an operator, not `{name}`"
                )));
            }
        }
        let Some((cfg, statements)) = parser::behavior(source, options) else {
            return Ok(Cow::Borrowed(source));
        };
        // `SPECIFICATION` beside `INIT` or `NEXT` is a configuration error,
        // which stays one.
        if cfg.specification.is_some() && (cfg.init.is_some() || cfg.next.is_some()) {
            return Ok(Cow::Borrowed(source));
        }
        if let Some(specification) = &cfg.specification
            && (self.init.is_none() || self.next.is_none())
        {
            return Err(PredicateError(format!(
                "the configuration has SPECIFICATION {}: give both --init and --next to replace it",
                specification.text
            )));
        }
        let replaced = |keyword: &str| match keyword {
            "INIT" => self.init.is_some(),
            "NEXT" => self.next.is_some(),
            _ => true,
        };
        let mut text = String::with_capacity(source.len() + 32);
        let mut copied = 0;
        for range in statements {
            let range = std::ops::Range::<usize>::from(range);
            let Some(statement) = source.get(range.clone()) else {
                continue;
            };
            let keyword = ["INIT", "NEXT", "SPECIFICATION"]
                .into_iter()
                .find(|keyword| statement.starts_with(keyword));
            if !keyword.is_some_and(replaced) {
                continue;
            }
            text.push_str(source.get(copied..range.start).unwrap_or(""));
            text.extend(
                statement
                    .chars()
                    .map(|c| if c == '\n' { '\n' } else { ' ' }),
            );
            copied = range.end;
        }
        text.push_str(source.get(copied..).unwrap_or(""));
        for (keyword, name) in [("INIT", &self.init), ("NEXT", &self.next)] {
            if let Some(name) = name {
                text.push('\n');
                text.push_str(keyword);
                text.push(' ');
                text.push_str(name);
            }
        }
        text.push('\n');
        Ok(Cow::Owned(text))
    }
}

fn is_name(name: &str) -> bool {
    !parser::is_keyword(name)
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && name.chars().any(|c| c.is_ascii_alphabetic())
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "a failed expectation is a failed test")]
mod tests {
    use super::*;

    fn named(init: Option<&str>, next: Option<&str>) -> Predicates {
        Predicates {
            init: init.map(str::to_owned),
            next: next.map(str::to_owned),
        }
    }

    fn roles(chosen: &Predicates, source: &str) -> [Option<String>; 3] {
        let text = chosen.apply(source, Options::dive()).expect("applied");
        let parsed = crate::parse_with(&text, Options::dive());
        let cfg = parsed.config().expect("accepted");
        [&cfg.init, &cfg.next, &cfg.specification].map(|n| n.as_ref().map(|n| n.text.clone()))
    }

    fn some(names: [&str; 2]) -> [Option<String>; 3] {
        [Some(names[0].to_owned()), Some(names[1].to_owned()), None]
    }

    #[test]
    fn each_predicate_replaces_its_own_statement() {
        let source = "INIT Init\nNEXT \\* comment\n  Next\nINVARIANT A B\n";
        assert_eq!(roles(&named(Some("I"), None), source), some(["I", "Next"]));
        assert_eq!(roles(&named(None, Some("N")), source), some(["Init", "N"]));
        assert_eq!(
            roles(&named(Some("I"), Some("N")), source),
            some(["I", "N"])
        );
    }

    #[test]
    fn predicates_are_added_to_a_configuration_without_them() {
        let source = "INVARIANT A";
        assert_eq!(
            roles(&named(Some("I"), Some("N")), source),
            some(["I", "N"])
        );
    }

    #[test]
    fn both_predicates_replace_a_specification() {
        let source = "SPECIFICATION Spec\nINVARIANT A\n";
        assert_eq!(
            roles(&named(Some("I"), Some("N")), source),
            some(["I", "N"])
        );
        for one in [named(Some("I"), None), named(None, Some("N"))] {
            let error = one.apply(source, Options::dive()).expect_err("refused");
            assert!(error.to_string().contains("give both"), "{error}");
        }
    }

    #[test]
    fn a_specification_beside_init_or_next_stays_an_error() {
        for source in [
            "SPECIFICATION Spec\nINIT Init\n",
            "NEXT Next\nSPECIFICATION Spec\n",
        ] {
            assert_eq!(
                named(Some("I"), Some("N")).apply(source, Options::dive()),
                Ok(source.into())
            );
        }
    }

    #[test]
    fn other_lines_keep_their_numbers() {
        let source = "INIT Init\nNEXT Next\nINVARIANT A\n";
        let text = named(Some("I"), None)
            .apply(source, Options::dive())
            .expect("applied");
        assert_eq!(text.lines().nth(2), Some("INVARIANT A"));
    }

    #[test]
    fn a_name_is_one_identifier() {
        for bad in ["", "A B", "1", "INVARIANT", "A\nINVARIANT B"] {
            assert!(
                named(Some(bad), None).apply("", Options::dive()).is_err(),
                "{bad}"
            );
        }
    }

    #[test]
    fn rejected_and_unchanged_text_is_returned_as_it_is() {
        let bad = "INIT\n";
        assert_eq!(
            named(Some("I"), None).apply(bad, Options::dive()),
            Ok(bad.into())
        );
        assert_eq!(
            Predicates::default().apply("x", Options::dive()),
            Ok("x".into())
        );
    }
}
