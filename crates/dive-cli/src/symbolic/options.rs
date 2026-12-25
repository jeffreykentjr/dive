//! The options of `dive check --strategy ...`, grouped by what they ask for.
//!
//! [`super::parse`] reads the module, configuration, strategy and profile,
//! and offers every other argument to each family here. A family owns the
//! arguments it takes: [`Family::take`] reads one, [`Family::apply`] puts
//! what it read on the request. A new family is one file and one entry in
//! [`Families`].

mod budget;
mod output;
mod path;
mod proof;
mod search;

use dive_api::symbolic::{CheckRequest, Flags};

/// One argument being read.
pub(super) struct Argument<'a, 'r> {
    /// The option name, without any `=value`.
    pub key: &'a str,
    /// The `value` of `--key=value`.
    pub inline: Option<&'a str>,
    /// The arguments after this one.
    pub rest: &'r mut std::slice::Iter<'a, String>,
}

impl<'a> Argument<'a, '_> {
    /// The option's value: inline, or else the next argument.
    pub fn value(&mut self) -> Result<&'a str, String> {
        self.inline
            .or_else(|| self.rest.next().map(String::as_str))
            .ok_or_else(|| format!("{} needs a value", self.key))
    }
}

/// A group of options.
pub(super) trait Family {
    /// Read `argument` if it is one of this family's, noting it in `flags`
    /// for the rule table. `false` when it is not.
    fn take(&mut self, argument: &mut Argument<'_, '_>, flags: &mut Flags) -> Result<bool, String>;

    /// Put what was read on the request.
    fn apply(self, flags: &Flags, request: &mut CheckRequest);
}

/// Every option family.
#[derive(Default)]
pub(super) struct Families {
    budget: budget::Budget,
    output: output::Output,
    pub path: path::Path,
    proof: proof::Proof,
    search: search::Search,
}

impl Families {
    /// Offer `argument` to each family until one takes it.
    pub fn take(
        &mut self,
        argument: &mut Argument<'_, '_>,
        flags: &mut Flags,
    ) -> Result<bool, String> {
        Ok(self.budget.take(argument, flags)?
            || self.output.take(argument, flags)?
            || self.path.take(argument, flags)?
            || self.proof.take(argument, flags)?
            || self.search.take(argument, flags)?)
    }

    /// Put every family's options on the request.
    pub fn apply(self, flags: &Flags, request: &mut CheckRequest) {
        self.budget.apply(flags, request);
        self.output.apply(flags, request);
        self.path.apply(flags, request);
        self.proof.apply(flags, request);
        // After the families that add revisions.
        self.search.apply(flags, request);
    }
}
