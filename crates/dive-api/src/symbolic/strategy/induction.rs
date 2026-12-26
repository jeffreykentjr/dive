//! A failed proof is a diagnostic. Its candidate state need not be reachable.

use super::super::budget;
use super::super::request::{CheckRequest, Outcome, Revision};
use super::super::{export_revision, validate};
use crate::trace::{SpecModel, TraceDoc, TraceOptions};
use dive_symbolic::bdd::Manager;
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::named::{self, Failure, Obligation, Question};
use dive_symbolic::{Error, InputFormat, Profile, Row, Status};
use dive_trace::induction::{self, Failure as Claim};

pub(in crate::symbolic) fn run(
    request: &CheckRequest,
    rows: &mut dyn FnMut(&Row),
) -> Result<Outcome, Error> {
    let (status, row) = on_engine_stack(move || check(request)).and_then(|r| r)?;
    rows(&row);
    Ok(Outcome::Done(status))
}

fn check(request: &CheckRequest) -> Result<(Status, Row), Error> {
    let ([revision], Some(layout), Some((candidate, property))) = (
        request.revisions.as_slice(),
        request.type_invariant.as_deref(),
        request.induction_names.as_ref(),
    ) else {
        return Err(Error::refusal("missing named induction inputs"));
    };
    let question = Question {
        layout,
        candidate,
        property,
    };
    let watch = budget::limits(&request.budget)?;
    let export = || {
        export_revision(revision, InputFormat::Safety, request.profile())
            .map_err(|e| Error::refusal(e.message().to_owned()))
    };
    let input = export()?;
    let digest = named::input_sha256(&input)?;
    let mut manager = Manager::new(watch.limits())?;
    let proof = named::diagnose(&mut manager, &input, &question, watch.limits())
        .map_err(|e| watch.reason(e))?;
    let mut row = Row::new();
    row.insert("strategy", "symbolic")
        .insert("layout", layout)
        .insert("candidate", candidate.as_str())
        .insert("property", property.as_str());
    let status = match proof {
        Ok(proof) => {
            row.insert("verdict", "inductive-safety")
                .insert("result", "proved")
                .insert("model_proved", true)
                .insert("proof", proof.certificate.to_json());
            Status::Success
        }
        Err(failure) => {
            explain(&mut row, revision, request.profile(), question, failure)?;
            row.insert("verdict", "induction-inconclusive")
                .insert("result", "inconclusive")
                .insert("model_proved", false);
            Status::Unsupported
        }
    };
    if named::input_sha256(&export()?)? != digest {
        return Err(Error::refusal(
            "named induction sources changed during checking",
        ));
    }
    watch.limits().check()?;
    Ok((status, row))
}

fn explain(
    row: &mut Row,
    revision: &Revision,
    profile: Profile,
    q: Question<'_>,
    failure: Failure,
) -> Result<(), Error> {
    let (kind, predicate, claim) = match failure.obligation {
        Obligation::InitialSafety => ("initial-safety", q.property, Claim::Initial(q.property)),
        Obligation::Initiation => ("initiation", q.candidate, Claim::Initial(q.candidate)),
        Obligation::Implication => ("implication", q.property, Claim::Implication),
        Obligation::Consecution | Obligation::DestinationSafety => {
            let (name, ordinal) = failure
                .action
                .as_ref()
                .ok_or_else(|| Error::Bug("missing induction action".to_owned()))?;
            row.insert("action", name.as_str())
                .insert("action_index", *ordinal + 1);
            let safety = failure.obligation == Obligation::DestinationSafety;
            (
                "consecution",
                if safety { q.property } else { q.candidate },
                Claim::Step {
                    action: name,
                    ordinal: *ordinal,
                    safety,
                },
            )
        }
    };
    let trace = dive_symbolic::witness::Trace {
        variables: failure.variables,
        states: failure.states,
        ending: dive_symbolic::report::Ending::Invariant {
            name: predicate.to_owned(),
        },
    };
    let json = validate::candidate(revision, trace.to_json());
    let options = TraceOptions {
        compat_tlc: profile == Profile::Tlc,
        library_paths: revision.library_paths.clone(),
        module_paths: revision.module_paths.clone(),
        predicates: revision.predicates.clone(),
        ..TraceOptions::default()
    };
    let model = SpecModel::load(&revision.module, &revision.config, &options)
        .map_err(|e| Error::refusal(e.to_string()))?;
    let doc = TraceDoc::from_json(&validate::to_value(&json).map_err(Error::refusal)?)
        .map_err(Error::refusal)?;
    let witness = dive_trace::Trace::decode(model.model(), &doc)
        .map_err(|e| Error::refusal(e.to_string()))?;
    induction::validate(
        model.model(),
        &witness.states,
        q.layout,
        q.candidate,
        q.property,
        claim,
    )
    .map_err(|reason| Error::refusal(format!("independent induction replay failed: {reason}")))?;
    row.insert("obligation", kind)
        .insert("failed_predicate", predicate)
        .insert("witness_validated", true)
        .insert(
            "states",
            json.get("states")
                .cloned()
                .ok_or_else(|| Error::Bug("missing induction states".to_owned()))?,
        );
    Ok(())
}
