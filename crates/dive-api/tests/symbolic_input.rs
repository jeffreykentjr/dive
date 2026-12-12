//! `dive_api::symbolic` writes the documents the symbolic worker reads.
//!
//! `fixtures/symbolic-input/expected/` holds every document of the fixture
//! models, byte for byte. Each document's `ir` object is replaced by the
//! string `"<ir>"` and stored once per module (`<Module>.ir.json`); `Swap`
//! and `scripts/symbolic/fixtures/ReplayTiny` extend `TLC`, so their IR is
//! not kept. The files were first written by the `symbolic_input` and
//! `finite_induction` examples as they were before their logic moved into
//! the library. After an intended format change, rewrite them with
//!
//! ```sh
//! cargo test -p dive-api --test symbolic_input -- --ignored regenerate
//! ```

use dive_api::symbolic::finite::{FiniteCover, FiniteQuestion};
use dive_api::symbolic::{
    Constant, DefId, ExportError, InputFormat, Ir, Profile, SymbolicInput, export, export_file,
};
use std::path::{Path, PathBuf};

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

const FIXTURES: &str = "tests/fixtures/symbolic-input";
const REPLAY: &str = "../../scripts/symbolic/fixtures";
const IR: &str = "\"<ir>\"";

fn fixture(name: &str) -> PathBuf {
    Path::new(FIXTURES).join(name)
}

fn expected(name: &str) -> PathBuf {
    fixture("expected").join(name)
}

/// One stored file: its name and its bytes.
type Stored = (String, String);

/// Serialises `value`, checks that it reads back to the same value and
/// writes the same bytes again, and returns the JSON with the IR cut out.
fn document<T>(name: &str, value: &T, ir: Option<&Ir>) -> Result<Stored>
where
    T: serde::Serialize + serde::de::DeserializeOwned + PartialEq + std::fmt::Debug,
{
    let json = serde_json::to_string(value)?;
    let back: T = serde_json::from_str(&json)?;
    assert_eq!(&back, value, "{name}");
    assert_eq!(serde_json::to_string(&back)?, json, "{name}");
    let json = match ir {
        Some(ir) => {
            let cut = json.replacen(&ir_json(ir)?, IR, 1);
            assert_ne!(cut, json, "{name}");
            cut
        }
        None => json,
    };
    Ok((format!("{name}.json"), json + "\n"))
}

fn ir_json(ir: &Ir) -> Result<String> {
    Ok(serde_json::to_string(&serde_json::to_value(ir)?)?)
}

fn safety(dir: &str, module: &str, config: &str, format: InputFormat) -> Result<SymbolicInput> {
    bound(dir, module, config, format, Profile::Tlc)
}

fn bound(
    dir: &str,
    module: &str,
    config: &str,
    format: InputFormat,
    profile: Profile,
) -> Result<SymbolicInput> {
    let dir = Path::new(dir);
    Ok(export_file(
        &dir.join(format!("{module}.tla")),
        &dir.join(format!("{config}.cfg")),
        format,
        profile,
    )?)
}

/// The exported fixture documents: name, directory, module, cfg and format.
type Case = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    InputFormat,
);

fn cases() -> [Case; 8] {
    [
        ("Toggle", FIXTURES, "Toggle", "Toggle", InputFormat::Safety),
        (
            "Toggle.orbit",
            FIXTURES,
            "Toggle",
            "Toggle",
            InputFormat::OrbitProof,
        ),
        (
            "ToggleOrbit.orbit",
            FIXTURES,
            "Toggle",
            "ToggleOrbit",
            InputFormat::OrbitProof,
        ),
        ("Lanes", FIXTURES, "Lanes", "Lanes", InputFormat::Safety),
        ("Swap", FIXTURES, "Swap", "Swap", InputFormat::Safety),
        (
            "Swap.orbit",
            FIXTURES,
            "Swap",
            "Swap",
            InputFormat::OrbitProof,
        ),
        (
            "ReplayTiny",
            REPLAY,
            "ReplayTiny",
            "ReplayTiny",
            InputFormat::Safety,
        ),
        (
            "ReplayTiny.orbit",
            REPLAY,
            "ReplayTiny",
            "ReplayTiny",
            InputFormat::OrbitProof,
        ),
    ]
}

/// Every stored file, built by the typed API.
fn documents() -> Result<Vec<Stored>> {
    let mut stored = Vec::new();
    for (name, dir, module, config, format) in cases() {
        let input = safety(dir, module, config, format)?;
        stored.push(document(name, &input, Some(&input.ir))?);
        if name == module && module != "Swap" && module != "ReplayTiny" {
            stored.push((format!("{module}.ir.json"), ir_json(&input.ir)? + "\n"));
        }
    }

    let question = FiniteQuestion::load(&fixture("Lanes.tla"), &fixture("Lanes.cfg"))?;
    let cover = question.cover()?;
    let rows = serde_json::to_value(&cover.states)?;
    let produced = question.produce()?;
    let ir = produced.binding.as_ref().ok_or("no binding")?.ir.clone();
    let table = serde_json::to_value(&produced.table)?;
    stored.push(("Lanes.rows.json".into(), format!("{rows}\n")));
    stored.push(("Lanes.table.json".into(), format!("{table}\n")));
    stored.push(document("Lanes.cover", &cover, None)?);
    stored.push(document(
        "Lanes.cover-rows",
        &question.cover_rows(&rows)?,
        None,
    )?);
    stored.push(document("Lanes.produce", &produced, Some(&ir))?);
    stored.push(document(
        "Lanes.check",
        &question.check(&table)?,
        Some(&ir),
    )?);
    stored.push(document(
        "Lanes.freeze",
        &question.freeze(&table)?,
        Some(&ir),
    )?);
    stored.push(document(
        "Lanes.targets",
        &question.targets(&table)?,
        Some(&ir),
    )?);
    Ok(stored)
}

#[test]
fn documents_match_the_stored_bytes() -> Result {
    let documents = documents()?;
    for (name, json) in &documents {
        assert_eq!(json, &std::fs::read_to_string(expected(name))?, "{name}");
    }
    let mut on_disk = std::fs::read_dir(fixture("expected"))?
        .map(|entry| Ok(entry?.file_name().to_string_lossy().into_owned()))
        .collect::<Result<Vec<_>>>()?;
    let mut built: Vec<_> = documents.into_iter().map(|(name, _)| name).collect();
    on_disk.sort();
    built.sort();
    assert_eq!(on_disk, built);
    Ok(())
}

#[test]
#[ignore = "rewrites the expected fixtures from the typed API"]
fn regenerate() -> Result {
    for (name, json) in documents()? {
        std::fs::write(expected(&name), json)?;
    }
    Ok(())
}

/// The documents rely on `serde_json` writing object keys in sorted order,
/// which its `preserve_order` feature would change.
#[test]
fn serde_json_objects_are_sorted() {
    let object = serde_json::json!({"b": 0, "a": 0});
    assert_eq!(object.to_string(), r#"{"a":0,"b":0}"#);
}

/// The default profile binds every fixture as the TLC profile does, the
/// orbit-proof documents with their `SYMMETRY` and step properties
/// included; only the document's `profile` differs.
#[test]
fn both_profiles_bind_the_fixtures_alike() -> Result {
    for (name, dir, module, config, format) in cases() {
        let tlc = bound(dir, module, config, format, Profile::Tlc)?;
        let mut default = bound(dir, module, config, format, Profile::Default)?;
        assert_eq!(
            (tlc.profile, default.profile),
            (Profile::Tlc, Profile::Default)
        );
        default.profile = Profile::Tlc;
        assert_eq!(default, tlc, "{name}");
    }
    let swap = bound(
        FIXTURES,
        "Swap",
        "Swap",
        InputFormat::OrbitProof,
        Profile::Default,
    )?;
    assert!(swap.symmetry.is_some() && swap.step_properties.is_some());
    Ok(())
}

/// A document without its profile is refused.
#[test]
fn a_document_without_a_profile_is_refused() -> Result {
    let input = safety(FIXTURES, "Toggle", "Toggle", InputFormat::Safety)?;
    let mut value = serde_json::to_value(&input)?;
    let removed = value
        .as_object_mut()
        .and_then(|members| members.remove("profile"));
    assert_eq!(removed, Some(serde_json::json!("tlc")));
    let read = serde_json::from_value::<SymbolicInput>(value);
    assert!(read.is_err_and(|error| error.to_string().contains("profile")));
    Ok(())
}

#[test]
fn symmetry_and_overrides_are_exported() -> Result {
    let input = safety(FIXTURES, "Swap", "Swap", InputFormat::Safety)?;
    let symmetry = input.symmetry.ok_or("no symmetry")?;
    assert_eq!(symmetry.atoms, ["p1", "p2", "p3"]);
    assert_eq!(symmetry.maps.len(), 5);
    assert_eq!(input.overrides.len(), 1);
    assert_eq!(input.specification.as_deref(), Some("Spec"));
    assert!(input.explicit_deadlock);
    Ok(())
}

#[test]
fn source_text_exports_like_the_file() -> Result {
    let module = fixture("Toggle.tla");
    let analysis = dive_api::dive_sema::analyze_source(
        &module.display().to_string(),
        &std::fs::read_to_string(&module)?,
        &dive_api::dive_sema::Options::default(),
    );
    let config = std::fs::read_to_string(fixture("Toggle.cfg"))?;
    assert_eq!(
        export(&analysis, &config, InputFormat::Safety, Profile::Tlc)?,
        safety(FIXTURES, "Toggle", "Toggle", InputFormat::Safety)?
    );
    Ok(())
}

#[test]
fn override_keys_are_written_in_string_order() -> Result {
    let mut input = safety(FIXTURES, "Toggle", "Toggle", InputFormat::Safety)?;
    for id in [2, 10, 9] {
        input.overrides.insert(DefId(id), serde_json::json!(id));
    }
    input.constants.push(Constant::Unbound {
        unbound: "N".into(),
    });
    let (_, json) = document("edited", &input, None)?;
    assert!(json.contains(r#""overrides":{"10":10,"2":2,"9":9}"#));
    assert!(json.contains(r#"{"unbound":"N"}]"#));
    Ok(())
}

#[test]
fn errors_are_classified_and_keep_the_exporter_messages() -> Result {
    let export = |module: &str, config: &str, format| {
        export_file(&fixture(module), &fixture(config), format, Profile::Tlc).map(|_| ())
    };
    let refused = export("Toggle.tla", "ToggleOrbit.cfg", InputFormat::Safety);
    assert_eq!(
        refused,
        Err(ExportError::Unsupported {
            feature: "symbolic checking admits safety invariants and deadlock only".into()
        })
    );
    assert_eq!(
        refused.map_err(|error| error.to_string()),
        Err("symbolic checking admits safety invariants and deadlock only".into())
    );

    let missing = std::fs::read(fixture("Missing.cfg"))
        .err()
        .ok_or("Missing.cfg exists")?
        .to_string();
    for (module, config, path) in [
        ("Missing.tla", "Toggle.cfg", "Missing.tla"),
        ("Toggle.tla", "Missing.cfg", "Missing.cfg"),
    ] {
        assert_eq!(
            export(module, config, InputFormat::Safety),
            Err(ExportError::Io {
                path: fixture(path),
                message: missing.clone()
            })
        );
    }

    let analysis = dive_api::dive_sema::analyze_source(
        "Toggle.tla",
        &std::fs::read_to_string(fixture("Toggle.tla"))?,
        &dive_api::dive_sema::Options::default(),
    );
    for config in ["INIT Init\nNEXT\n", "INIT Absent\nNEXT Next\n"] {
        let rejected =
            dive_api::symbolic::export(&analysis, config, InputFormat::Safety, Profile::Tlc);
        assert!(
            matches!(rejected, Err(ExportError::Rejected { .. })),
            "{rejected:?}"
        );
    }

    for (module, feature) in [
        ("Toggle", "ASSUME is unsupported in finite induction"),
        ("Swap", "SPECIFICATION is unsupported in finite induction"),
    ] {
        let refused = FiniteQuestion::load(
            &fixture(&format!("{module}.tla")),
            &fixture(&format!("{module}.cfg")),
        )
        .map(|_| ());
        assert_eq!(
            refused,
            Err(ExportError::Unsupported {
                feature: feature.into()
            })
        );
    }
    Ok(())
}

/// A module the frontend rejects is refused with the diagnostics `dive check`
/// prints: file, line, column, stable code and message (issue 1728).
#[test]
fn a_rejected_module_is_refused_with_its_diagnostics() -> Result {
    for (expression, at, between) in [
        (r"(0 - N) * 2 \div 2", "5:25", r"`*` and `\div`"),
        (r"-y \div -1", "5:21", r"`\div` and prefix `-`"),
    ] {
        let source = format!(
            "---- MODULE M ----\nEXTENDS Integers\nCONSTANT N\nVARIABLE y\n\
             Init == y = {expression}\nNext == UNCHANGED y\n====\n"
        );
        let options = dive_api::AnalyzeOptions::default();
        let check = dive_api::analyze_source("M.tla", &source, &options);
        assert!(!check.accepted(), "{expression}");
        let printed = check.render_human();
        assert_eq!(
            printed.lines().next(),
            Some(
                format!(
                    "M.tla:{at}: error[DIVE-S0012]: precedence conflict between operators {between}"
                )
                .as_str()
            ),
            "{printed}"
        );
        let analysis = dive_api::dive_sema::analyze_source(
            "M.tla",
            &source,
            &dive_api::dive_sema::Options::default(),
        );
        assert_eq!(
            export(
                &analysis,
                "CONSTANT N = 1\nINIT Init\nNEXT Next\n",
                InputFormat::Safety,
                Profile::Default,
            )
            .map(|_| ()),
            Err(ExportError::Rejected {
                message: printed.trim_end().to_owned()
            }),
            "{expression}"
        );
    }
    Ok(())
}

#[test]
fn finite_checks_refuse_a_wrong_predicate() -> Result {
    let question = FiniteQuestion::load(&fixture("Lanes.tla"), &fixture("Lanes.cfg"))?;
    let unit = |result: std::result::Result<FiniteCover, ExportError>| result.map(|_| ());
    // One state of four: the other initial state is missing.
    let open = serde_json::json!([[0, {"model": "a"}]]);
    assert_eq!(
        unit(question.cover_rows(&open)),
        Err(ExportError::Failed {
            message: "Init inclusion".into()
        })
    );
    assert_eq!(
        unit(question.cover_rows(&serde_json::json!({}))),
        Err(ExportError::Candidate {
            message: "expected finite predicate rows".into()
        })
    );
    assert_eq!(
        unit(question.check(&serde_json::json!({"columns": []}))),
        Err(ExportError::Candidate {
            message: "wrong number of finite predicate columns".into()
        })
    );
    Ok(())
}

#[test]
fn oversized_export_action_expansion_has_a_named_refusal() -> Result {
    let source = r"---- MODULE Choices ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in {0, 1}
Init == x = 0
Next == \/ x' = 1
        \/ \E a \in SUBSET (2..16) :
              \E b \in SUBSET (2..16) : x' = 0
====";
    let analysis = dive_api::dive_sema::analyze_source(
        "Choices.tla",
        source,
        &dive_api::dive_sema::Options::default(),
    );
    let result = export(
        &analysis,
        "INIT Init NEXT Next INVARIANT TypeInvariant",
        InputFormat::Safety,
        Profile::Tlc,
    );
    let Some(reason) = result.err() else {
        return Err("the exporter accepted an oversized action expansion".into());
    };
    assert!(
        reason
            .message()
            .contains("next-state action expansion limit"),
        "{reason}"
    );
    Ok(())
}
