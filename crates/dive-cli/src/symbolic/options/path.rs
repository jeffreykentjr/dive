//! `symbolic-path` and `smt` options: bounds, k-induction, path receipts and
//! the solver.

use std::path::PathBuf;

use dive_api::symbolic::{CheckRequest, Flags, Guidance, PathReceipt};

use super::{Argument, Family};

#[derive(Default)]
pub(in super::super) struct Path {
    write_receipt: Option<PathBuf>,
    verify_receipt: Option<PathBuf>,
    pub solver: Option<PathBuf>,
    guidance: Guidance,
}

impl Path {
    /// The receipt paths, which belong to the strategy, not the request.
    pub fn receipt(&mut self) -> PathReceipt {
        PathReceipt::new(self.write_receipt.take(), self.verify_receipt.take())
    }
}

impl Family for Path {
    fn take(&mut self, argument: &mut Argument<'_, '_>, flags: &mut Flags) -> Result<bool, String> {
        let key = argument.key;
        match key {
            "--max-error" => {
                if flags.max_error.is_some() {
                    return Err("--max-error given twice".to_owned());
                }
                flags.max_error = Some(
                    argument
                        .value()?
                        .parse::<u32>()
                        .map_err(|_| "--max-error expects a positive integer")?,
                );
            }
            "--view" => {
                if flags.view.is_some() {
                    return Err("--view given twice".to_owned());
                }
                flags.view = Some(argument.value()?.to_owned());
            }
            "--simulate" => {
                if argument.inline.is_some() || flags.simulate {
                    return Err("--simulate takes no value and can only be given once".to_owned());
                }
                flags.simulate = true;
            }
            "--seed" => {
                if flags.simulation_seed.is_some() {
                    return Err("--seed given twice".to_owned());
                }
                flags.simulation_seed = Some(
                    dive_api::parse_seed(argument.value()?)
                        .ok_or("--seed expects a signed 64-bit integer")?,
                );
            }
            "--path-bound" => flags
                .path_bounds
                .push(super::super::int(key, argument.value()?)?),
            "--k-induction" => {
                flags.k_induction = Some(super::super::int(key, argument.value()?)?);
            }
            "--transition-filter" | "--invariant-filter" => {
                let pattern = argument.value()?;
                if key == "--transition-filter" {
                    self.guidance.set_transition(pattern)
                } else {
                    self.guidance.set_invariant(pattern)
                }
                .map_err(|err| err.to_string())?;
                flags.guided = self.guidance.active();
            }
            "--solver" => {
                self.solver = Some(PathBuf::from(argument.value()?));
                flags.solver = true;
            }
            "--write-path-receipt" => {
                self.write_receipt = Some(PathBuf::from(argument.value()?));
                flags.write_path_receipt = true;
            }
            "--verify-path-receipt" => {
                self.verify_receipt = Some(PathBuf::from(argument.value()?));
                flags.verify_path_receipt = true;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn apply(self, flags: &Flags, request: &mut CheckRequest) {
        request.guidance = self.guidance;
        request.max_error = flags.max_error;
        request.view.clone_from(&flags.view);
        if flags.simulate {
            request.simulate_path(flags.simulation_seed);
        }
    }
}
