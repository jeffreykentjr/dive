//! Counterexample and example trace destinations.

use std::path::PathBuf;

use dive_api::symbolic::{CheckRequest, Flags};

use super::{Argument, Family};

#[derive(Default)]
pub(in super::super) struct Output {
    trace: Option<PathBuf>,
    example: Option<PathBuf>,
}

impl Family for Output {
    fn take(&mut self, argument: &mut Argument<'_, '_>, flags: &mut Flags) -> Result<bool, String> {
        match argument.key {
            "--example-trace" => {
                self.example = Some(PathBuf::from(argument.value()?));
                flags.example_trace = true;
            }
            "--trace" => {
                self.trace = Some(PathBuf::from(argument.value()?));
                flags.trace = true;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn apply(self, _: &Flags, request: &mut CheckRequest) {
        request.trace = self.trace;
        request.example_trace = self.example;
    }
}
