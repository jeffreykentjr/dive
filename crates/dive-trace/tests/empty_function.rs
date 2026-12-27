//! A step that updates an empty function outside its domain replays only
//! where the function stays empty (#2509, D-078).
use dive_eval::Options;
use dive_model::Recipe;
use dive_trace::{Check, Ending, Session, TraceDoc, Validation};
use serde_json::json;
use std::sync::Arc;

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn session(empty: &str, update: &str, tlc: bool) -> Result<Session, Box<dyn std::error::Error>> {
    let source = format!(
        r"---- MODULE Empty ----
EXTENDS Naturals
CONSTANTS m, t
VARIABLES r, n
Names == [zz |-> 0]
Init == r = {empty} /\ n = 0
Next == n' = n + 1 /\ r' = [r EXCEPT {update} = 1 \div 0]
Inv == n # 2
====
"
    );
    let analysis = dive_sema::analyze_source("Empty.tla", &source, &dive_sema::Options::default());
    assert!(analysis.accepted(), "{analysis:?}");
    let config = dive_config::parse(
        "CONSTANT m = m\nCONSTANT t = A_t\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .into_config()
    .ok_or("config")?;
    let options = if tlc { Options::tlc() } else { Options::dive() };
    let recipe = Recipe::new(Arc::new(dive_ir::lower(&analysis)?), config, options, true);
    Ok(Session::new(recipe, None))
}

/// The new value is never evaluated, so its error is never raised.
#[test]
fn a_changed_empty_function_is_rejected_at_every_key() -> TestResult {
    let kept = json!({"seq": []});
    for tlc in [false, true] {
        for empty in [r"[s \in {} |-> 0]", "<<>>", r"[i \in 1..0 |-> 0]"] {
            for update in [
                "!.zz",
                "![TRUE]",
                "![1]",
                "![<<1, 2>>]",
                "![[a |-> 1]]",
                "![{1}]",
                "![m]",
                "![t]",
                "!.a[1]",
            ] {
                let model = session(empty, update, tlc)?;
                for changed in [
                    kept.clone(),
                    json!({"seq": [5]}),
                    json!({"record": {"zz": 5}}),
                ] {
                    let states = vec![
                        json!({"r": kept, "n": 0}),
                        json!({"r": kept, "n": 1}),
                        json!({"r": changed, "n": 2}),
                    ];
                    let doc =
                        TraceDoc::behavior(states)?.with_ending(Ending::Invariant("Inv".into()));
                    let read = model.try_read(&doc)?.0.validation;
                    let label = format!("{empty} {update} {changed} {tlc}");
                    if changed == kept {
                        assert_eq!(read, Validation::Valid, "{label}");
                    } else {
                        assert!(
                            matches!(read, Validation::Invalid(ref failure)
                                if failure.check == Check::Next),
                            "{label}: {read:?}"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}
