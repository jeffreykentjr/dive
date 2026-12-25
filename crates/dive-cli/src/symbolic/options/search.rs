//! Where modules are searched for: `--library-path` and `--module-path`, as
//! in `dive check`.

use std::path::PathBuf;

use dive_api::symbolic::{CheckRequest, Flags};

use super::{Argument, Family};

/// The directories given, in order.
#[derive(Default)]
pub(super) struct Search {
    library_paths: Vec<PathBuf>,
    module_paths: Vec<PathBuf>,
}

impl Family for Search {
    fn take(&mut self, argument: &mut Argument<'_, '_>, _: &mut Flags) -> Result<bool, String> {
        let list = match argument.key {
            "--library-path" => &mut self.library_paths,
            "--module-path" => &mut self.module_paths,
            _ => return Ok(false),
        };
        list.push(argument.value()?.into());
        Ok(true)
    }

    fn apply(self, _: &Flags, request: &mut CheckRequest) {
        for revision in &mut request.revisions {
            revision.library_paths.clone_from(&self.library_paths);
            revision.module_paths.clone_from(&self.module_paths);
        }
    }
}
