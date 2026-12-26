//! A failed proof is a diagnostic. Its candidate state need not be reachable.

use super::super::budget;
use super::super::request::{CheckRequest, Outcome, Revision};
use super::super::{export, profile_options, search_options, validate};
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

// Bind a selected source invariant through the usual role checker. Keep
// the original files intact and never treat the option as configuration text.
fn selected_input(
    revision: &Revision,
    profile: Profile,
    property: &str,
) -> Result<dive_symbolic::SymbolicInput, Error> {
    let mut text = revision
        .config_text()
        .map_err(|e| Error::refusal(e.to_string()))?;
    let (options, _) = profile_options(profile);
    let cfg = dive_config::parse_with(&text, options)
        .into_config()
        .ok_or_else(|| Error::refusal("invalid induction configuration"))?;
    if !cfg.invariants.iter().any(|name| name.text == property) {
        if !property
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || !property.bytes().any(|b| b.is_ascii_alphabetic())
        {
            return Err(Error::refusal("expected a single induction property name"));
        }
        text.push_str("\nINVARIANT ");
        text.push_str(property);
        text.push('\n');
    }
    let analysis = dive_sema::analyze_file(&revision.module, &search_options(revision))
        .map_err(|e| Error::refusal(e.to_string()))?;
    export(&analysis, &text, InputFormat::Safety, profile)
        .map_err(|e| Error::refusal(e.message().to_owned()))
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
    let export = || selected_input(revision, request.profile(), property);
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
                .insert("property_proved", true)
                .insert("proof", proof.certificate.to_json());
            Status::Success
        }
        Err(failure) => {
            explain(&mut row, revision, request.profile(), question, failure)?;
            row.insert("verdict", "induction-inconclusive")
                .insert("result", "inconclusive")
                .insert("property_proved", false);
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
    let witness =
        dive_trace::Trace::decode(model.model(), &doc).map_err(|e| Error::refusal(e.detail))?;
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

#[cfg(test)]
mod tests {
    use super::{Claim, SpecModel, TraceDoc, TraceOptions, induction};
    use serde_json::json;

    #[test]
    fn an_unreachable_state_can_disprove_induction_but_a_forged_step_cannot()
    -> Result<(), Box<dyn std::error::Error>> {
        let module = r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Layout == x \in 0..3
Init == x=0
Stay == UNCHANGED x
Move == x=1 /\ x'=2
Next == Stay \/ Move
Candidate == x<2
Safe == x<3
====
";
        let spec = SpecModel::from_source(
            "M.tla",
            module,
            "INIT Init\nNEXT Next\nINVARIANT Layout Safe\n",
            &TraceOptions::default(),
        )?;
        let model = spec.model();
        let doc = TraceDoc::from_json(&json!({
            "format":"dive-trace","version":1,"variables":["x"],
            "states":[{"values":{"x":1}},{"values":{"x":2}},{"values":{"x":0}}],
            "ending":{"kind":"behavior"}
        }))?;
        let states = dive_trace::Trace::decode(model, &doc)
            .map_err(|e| e.detail)?
            .states;
        let replay = |word: &[dive_trace::State], claim: Claim<'_>| {
            induction::validate(model, word, "Layout", "Candidate", "Safe", claim)
        };
        let step = Claim::Step {
            action: "Move",
            ordinal: 1,
            safety: false,
        };
        replay(&states[..2], step)?;
        assert!(
            replay(
                &states[..2],
                Claim::Step {
                    action: "Stay",
                    ordinal: 0,
                    safety: false
                }
            )
            .is_err()
        );
        assert!(
            replay(
                &states[..2],
                Claim::Step {
                    action: "Move",
                    ordinal: 0,
                    safety: false
                }
            )
            .is_err()
        );
        assert!(
            replay(
                &states[..2],
                Claim::Step {
                    action: "Move",
                    ordinal: 1,
                    safety: true
                }
            )
            .is_err()
        );
        assert!(replay(&states[..1], step).is_err());
        assert!(replay(&[states[2].clone(), states[1].clone()], step).is_err());
        assert!(replay(&[states[0].clone(), states[0].clone()], step).is_err());
        assert!(replay(&states[..1], Claim::Implication).is_err());
        assert!(replay(&states[1..2], Claim::Initial("Candidate")).is_err());
        Ok(())
    }
}
