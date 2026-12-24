//! `--time-limit` and `--max-memory`.

use std::time::Duration;

use dive_api::BudgetSetting;
use dive_api::symbolic::{CheckRequest, Flags};

use super::{Argument, Family};

#[derive(Default)]
pub(in super::super) struct Budget {
    time_limit: Option<Duration>,
    max_memory: Option<u64>,
}

impl Family for Budget {
    fn take(&mut self, argument: &mut Argument<'_, '_>, _: &mut Flags) -> Result<bool, String> {
        match argument.key {
            "--time-limit" => match crate::time_limit(argument.value()?) {
                Some(BudgetSetting::Explicit(time)) => self.time_limit = Some(time),
                Some(BudgetSetting::Unlimited) => self.time_limit = None,
                _ => return Err("expected a positive duration or none".to_owned()),
            },
            "--max-memory" => match crate::max_memory(argument.value()?) {
                Some(BudgetSetting::Explicit(bytes)) if bytes >= 1 << 20 => {
                    self.max_memory = Some(bytes >> 20 << 20);
                }
                Some(BudgetSetting::Default) => self.max_memory = None,
                // An explicit `none` turns the default off.
                Some(BudgetSetting::Unlimited) => self.max_memory = Some(u64::MAX),
                _ => {
                    return Err(
                        "symbolic memory budget must be auto, none or at least 1 MiB".to_owned(),
                    );
                }
            },
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn apply(self, _: &Flags, request: &mut CheckRequest) {
        request.budget.time_limit = self.time_limit;
        request.budget.max_memory = self.max_memory;
    }
}
