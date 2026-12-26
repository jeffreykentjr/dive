//! D-068. Record field names are strings, so their lengths constrain
//! equality with a tuple used as the key of an EXCEPT update.

use dive_api::trace::{SpecModel, TraceDoc, TraceOptions, Validation};
use dive_api::{CheckRequest, ExitConvention, check_file_core_opts};

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn a_tuple_can_miss_every_record_key_by_length() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("dive-field-length-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let file = dir.join("Field.tla");
    let config = file.with_extension("cfg");
    std::fs::write(&config, CONFIG)?;
    for (base, key) in [
        ("[a |-> x]", "![<<>>]"),
        ("[a |-> x, bbb |-> x]", "![<<1,2>>]"),
        ("[z |-> [a |-> x]]", "!.z[<<1,2>>]"),
        (r#"[k \in {"a"} |-> x]"#, "![<<1,2>>]"),
        (r#"[k \in {"é"} |-> x]"#, "![<<1,2>>]"),
    ] {
        let source = format!(
            r"---- MODULE Field ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
F == {base}
Inv == x = 0 \/ [F EXCEPT {key} = 1 \div (x - x)] # F
====
"
        );
        std::fs::write(&file, &source)?;
        let request = CheckRequest {
            file: file.clone(),
            config: Some(config.clone()),
            workers: Some(1),
            ..CheckRequest::default()
        };
        let checked = check_file_core_opts(&request, "")?;
        let row = checked.to_json();
        assert_eq!(checked.exit_code_for(ExitConvention::Tlc), 12, "{row}");
        assert_eq!(row["property"], "Inv");
        assert_eq!(row["statistics"]["depth"], 2);
        let trace = TraceDoc::from_json(&row["counterexample"]["trace"])?;
        let replay = |text: &str, compat_tlc| {
            let options = TraceOptions {
                compat_tlc,
                ..TraceOptions::default()
            };
            SpecModel::from_source("Field.tla", text, CONFIG, &options)
                .map(|model| model.validate(&trace).validation)
        };
        assert_eq!(replay(&source, false)?, Validation::Valid, "{source}");
        assert!(matches!(replay(&source, true)?, Validation::Invalid(_)));
        let mutant = source.replace("] # F", "] = F");
        std::fs::write(&file, &mutant)?;
        let unchanged = check_file_core_opts(&request, "")?;
        assert_eq!(unchanged.exit_code_for(ExitConvention::Tlc), 0, "{mutant}");
        let row = unchanged.to_json();
        assert_eq!(row["verdict"], "success");
        assert_eq!(row["statistics"]["distinct"], 2);
        assert!(
            matches!(replay(&mutant, false)?, Validation::Invalid(f) if f.check == dive_trace::Check::Ending)
        );
    }
    std::fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn one_field_of_the_same_length_blocks_the_shortcut() -> Result<(), Box<dyn std::error::Error>> {
    use dive_trace::Ending;
    use serde_json::json;

    let trace =
        TraceDoc::behavior(vec![json!({"x": 0})])?.with_ending(Ending::Invariant("Inv".into()));
    for (base, key) in [
        ("[a |-> x]", "<<1>>"),
        ("[a |-> x, bb |-> x]", "<<1,2>>"),
        (r#"[k \in {"é"} |-> x]"#, "<<1>>"),
    ] {
        let source = format!(
            r"---- MODULE Field ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
F == {base}
Inv == [F EXCEPT ![{key}] = 2] # F
====
"
        );
        let model = SpecModel::from_source("Field.tla", &source, CONFIG, &TraceOptions::default())?;
        let result = model.validate(&trace).validation;
        assert!(
            matches!(&result, Validation::Invalid(f) if f.check == dive_trace::Check::Invariant),
            "{source}: {result:?}"
        );
    }
    Ok(())
}
