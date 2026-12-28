//! A temporal property's error on an initial state is confirmed only by the
//! validator's own replay on a fresh model (#1716); forged witnesses fail.
use dive_eval::{Options, St};
use dive_model::{BindOptions, Model, Recipe};
use dive_trace::{Ending, Session, TemporalStateEndpoint, TraceDoc, Validation};
use dive_value::Value;
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;

const SPEC: &str =
    "Init == x \\in {0, 1}\nNext == x' = x\nBad == x > 0 => 1 \\div (x - x) = 0\nLive == <>Bad";

struct Input {
    ir: Arc<dive_ir::Ir>,
    config: dive_config::ModelConfig,
}

impl Input {
    fn new(body: &str) -> Result<Self, Box<dyn std::error::Error>> {
        Self::configured(body, "PROPERTY Live\n")
    }

    fn configured(body: &str, checks: &str) -> Result<Self, Box<dyn std::error::Error>> {
        let text =
            format!("---- MODULE Initial ----\nEXTENDS Naturals\nVARIABLE x\n{body}\n====\n");
        let source =
            dive_sema::analyze_source("Initial.tla", &text, &dive_sema::Options::default());
        assert!(source.accepted(), "{source:?}");
        Ok(Self {
            ir: Arc::new(dive_ir::lower(&source)?),
            config: dive_config::parse(&format!("INIT Init\nNEXT Next\n{checks}"))
                .into_config()
                .ok_or("config")?,
        })
    }

    fn model(&self, options: Options) -> Result<Model, Box<dyn std::error::Error>> {
        Ok(dive_model::bind(
            self.ir.clone(),
            &self.config,
            &BindOptions {
                eval: options,
                ..BindOptions::tlc()
            },
        )?)
    }

    fn validation(
        &self,
        options: Options,
        doc: &TraceDoc,
    ) -> Result<Validation, Box<dyn std::error::Error>> {
        let session = Session::new(
            Recipe::new(self.ir.clone(), self.config.clone(), options, false),
            None,
        );
        Ok(session.try_read(doc)?.0.validation)
    }

    /// The witness of `Bad`'s actual error on `x = 1`, placed on `states`.
    fn witness(
        &self,
        options: Options,
        states: &[i64],
    ) -> Result<TraceDoc, Box<dyn std::error::Error>> {
        let model = self.model(options)?;
        let def = self.ir.root_def("Bad").ok_or("Bad")?;
        let error = model
            .evaluator
            .eval_def(def, &St::state(Arc::from([Some(Value::Int(1))])))
            .err()
            .ok_or("Bad must fail on x = 1")?;
        let endpoint =
            TemporalStateEndpoint::from_initial_error(&self.ir, &error).ok_or("source context")?;
        let states = states
            .iter()
            .map(|x| serde_json::json!({ "x": x }))
            .collect();
        Ok(
            TraceDoc::behavior(states)?.with_ending(Ending::InitialTemporalError {
                ec: error.ec().name().into(),
                endpoint,
            }),
        )
    }
}

fn invalid(validation: &Validation) -> bool {
    matches!(validation, Validation::Invalid(_))
}

#[test]
fn the_actual_initial_error_validates_and_round_trips() -> TestResult {
    let input = Input::new(SPEC)?;
    for options in [Options::dive(), Options::tlc()] {
        let doc = input.witness(options, &[1])?;
        assert_eq!(input.validation(options, &doc)?, Validation::Valid);
        let wire = doc.to_json();
        assert_eq!(wire["version"], 9);
        assert_eq!(wire["ending"]["kind"], "error");
        assert_eq!(
            wire["ending"]["endpoint"]["stage"],
            "temporal-initial-state"
        );
        assert_eq!(TraceDoc::from_json(&wire)?.ending, doc.ending);
        let session = Session::new(
            Recipe::new(input.ir.clone(), input.config.clone(), options, false),
            None,
        );
        assert!(matches!(
            session.read(&doc).0.validation,
            Validation::Unsupported(feature) if feature.contains("try_read")
        ));
    }
    Ok(())
}

#[test]
fn forged_witnesses_are_rejected() -> TestResult {
    let input = Input::new(SPEC)?;
    for options in [Options::dive(), Options::tlc()] {
        // An initial state on which no part errors.
        let wrong = input.witness(options, &[0])?;
        assert!(invalid(&input.validation(options, &wrong)?));
        // A state on which the part errors but which Init does not produce.
        let outside = input.witness(options, &[5])?;
        assert!(invalid(&input.validation(options, &outside)?));
        // The claimed error class or its source differs from the actual one.
        let doc = input.witness(options, &[1])?;
        let mut wire = doc.to_json();
        wire["ending"]["ec"] = serde_json::json!("TLC_MODULE_EVALUATING");
        assert!(invalid(
            &input.validation(options, &TraceDoc::from_json(&wire)?)?
        ));
        let mut wire = doc.to_json();
        wire["ending"]["endpoint"]["source"]["start"] = serde_json::json!(0);
        assert!(invalid(
            &input.validation(options, &TraceDoc::from_json(&wire)?)?
        ));
        // More than the one initial state.
        let longer = input.witness(options, &[1, 1])?;
        assert!(invalid(&input.validation(options, &longer)?));
    }
    // The same witness against a spec whose temporal parts never fail.
    let total = Input::new(&SPEC.replace("Live == <>Bad", "Live == <>(x = 0)"))?;
    let doc = input.witness(Options::tlc(), &[1])?;
    assert!(invalid(&total.validation(Options::tlc(), &doc)?));
    Ok(())
}

/// TLC queues the initial state that violates an invariant and evaluates the
/// temporal properties on it, unless a constraint excludes it or an invariant
/// before the violated one has no value there.
#[test]
fn an_error_on_the_violating_state_itself_validates() -> TestResult {
    let body = format!("{SPEC}\nInv == x # 1\nPartial == 1 \\div (x - 1) # 7");
    for (checks, valid) in [
        ("INVARIANT Inv\nPROPERTY Live\n", true),
        ("PROPERTY Inv Live\n", true),
        ("INVARIANT Inv Partial\nPROPERTY Live\n", true),
        ("INVARIANT Partial Inv\nPROPERTY Live\n", false),
        ("CONSTRAINT Inv\nINVARIANT Inv\nPROPERTY Live\n", false),
    ] {
        let input = Input::configured(&body, checks)?;
        for options in [Options::dive(), Options::tlc()] {
            let doc = input.witness(options, &[1])?;
            let validation = input.validation(options, &doc)?;
            assert_eq!(
                validation == Validation::Valid,
                valid,
                "{checks}: {validation:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn a_part_under_other_temporal_shapes_is_not_claimed() -> TestResult {
    // In `[]<>Bad` TLC evaluates `Bad` only when it checks a component, and in
    // `(x = 0) \/ <>Bad` only when `x = 0` is false: neither is replayed here.
    for formula in ["[]<>Bad", "(x = 0) \\/ <>Bad"] {
        let input = Input::new(&SPEC.replace("Live == <>Bad", &format!("Live == {formula}")))?;
        let doc = input.witness(Options::tlc(), &[1])?;
        assert!(
            invalid(&input.validation(Options::tlc(), &doc)?),
            "{formula}"
        );
    }
    Ok(())
}
