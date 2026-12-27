//! What is proved and from what: property and inductive proofs, predicates,
//! domain refinement and rechecking.

use std::path::PathBuf;

use dive_api::symbolic::{CheckRequest, Flags, Mode, Revision};

use super::{Argument, Family};

#[derive(Default)]
pub(in super::super) struct Proof {
    type_invariant: Option<String>,
    write_predicate: Option<PathBuf>,
    verify_predicate: Option<PathBuf>,
    recheck: Vec<Revision>,
}

impl Family for Proof {
    fn take(&mut self, argument: &mut Argument<'_, '_>, flags: &mut Flags) -> Result<bool, String> {
        match argument.key {
            "--candidate" | "--property" => {
                let slot = if argument.key == "--candidate" {
                    &mut flags.candidate
                } else {
                    &mut flags.property
                };
                if slot.replace(argument.value()?.to_owned()).is_some() {
                    return Err(format!("{} given twice", argument.key));
                }
            }
            "--property-proof" => flags.property_proof = Some(argument.value()?.to_owned()),
            "--type-invariant" => {
                let name = argument.value()?;
                flags.type_invariant = !name.is_empty();
                self.type_invariant = Some(name.to_owned());
            }
            "--write-predicate" => {
                self.write_predicate = Some(PathBuf::from(argument.value()?));
                flags.write_predicate = true;
            }
            "--verify-predicate" => {
                self.verify_predicate = Some(PathBuf::from(argument.value()?));
                flags.verify_predicate = true;
            }
            "--recheck" if argument.inline.is_none() => {
                let revision = argument.value()?;
                let config = argument
                    .rest
                    .next()
                    .ok_or_else(|| "--recheck needs MODULE CONFIG".to_owned())?;
                self.recheck.push(Revision::new(revision, config));
                flags.recheck = true;
            }
            "--prove-inductive" if argument.inline.is_none() => flags.prove_inductive = true,
            "--refine-domains" if argument.inline.is_none() => flags.refine_domains = true,
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn apply(self, flags: &Flags, request: &mut CheckRequest) {
        request.revisions.extend(self.recheck);
        request.mode = match &flags.property_proof {
            Some(property) => Mode::PropertyProof {
                property: property.clone(),
            },
            None if flags.prove_inductive => Mode::ProveInductive,
            None => Mode::Search,
        };
        request.type_invariant = self.type_invariant;
        request.induction_names = flags.candidate.clone().zip(flags.property.clone());
        request.refine_domains = flags.refine_domains;
        request.write_predicate = self.write_predicate;
        request.verify_predicate = self.verify_predicate;
    }
}
