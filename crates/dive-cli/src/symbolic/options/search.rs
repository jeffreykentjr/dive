//! What `dive check` takes about the model itself: `--init`, `--next`,
//! `--library-path`, `--module-path` and `-deadlock`.

use std::path::PathBuf;

use dive_api::Predicates;
use dive_api::symbolic::{CheckRequest, Flags};

use super::{Argument, Family};

/// The directories given, in order, and whether deadlock is unchecked.
#[derive(Default)]
pub(super) struct Search {
    library_paths: Vec<PathBuf>,
    module_paths: Vec<PathBuf>,
    no_deadlock: bool,
    predicates: Predicates,
}

impl Family for Search {
    fn take(&mut self, argument: &mut Argument<'_, '_>, _: &mut Flags) -> Result<bool, String> {
        if argument.key == "-deadlock" && argument.inline.is_none() {
            self.no_deadlock = true;
            return Ok(true);
        }
        let predicate = match argument.key {
            "--init" => Some(&mut self.predicates.init),
            "--next" => Some(&mut self.predicates.next),
            _ => None,
        };
        if let Some(predicate) = predicate {
            if predicate.replace(argument.value()?.to_owned()).is_some() {
                return Err(format!("{} given twice", argument.key));
            }
            return Ok(true);
        }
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
            revision.no_deadlock = self.no_deadlock;
            revision.predicates.clone_from(&self.predicates);
        }
    }
}
