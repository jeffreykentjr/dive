//! What a run writes besides its report: `--trace` and `--run-dir`.

use std::path::PathBuf;

use dive_api::symbolic::{CheckRequest, Flags};

use super::{Argument, Family};

#[derive(Default)]
pub(in super::super) struct Output {
    trace: Option<PathBuf>,
    run_dir: Option<PathBuf>,
}

impl Family for Output {
    fn take(&mut self, argument: &mut Argument<'_, '_>, flags: &mut Flags) -> Result<bool, String> {
        match argument.key {
            "--trace" => {
                self.trace = Some(PathBuf::from(argument.value()?));
                flags.trace = true;
            }
            "--run-dir" => {
                if self
                    .run_dir
                    .replace(PathBuf::from(argument.value()?))
                    .is_some()
                {
                    return Err("--run-dir given twice".to_owned());
                }
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn apply(self, _: &Flags, request: &mut CheckRequest) {
        request.trace = self.trace;
        request.run_dir = self.run_dir;
    }
}
