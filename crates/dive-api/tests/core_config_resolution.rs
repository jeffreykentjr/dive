//! Cfg entries are resolved as pinned TLC resolves them (#2216, #2221): a
//! definition takes the first entry down its body, and a substitution takes
//! what TLC's table of names holds for its right-hand side.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, check_file};

#[test]
fn entries_resolve_as_tlc_resolves_them() {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/corpus/substitution-resolution/specifications");
    for (name, verdict) in [
        ("NestedValue", "success"),
        ("NestedSubstitution", "success"),
        ("NestedValueOverLeaf", "success"),
        ("NestedSubstitutionOverLeaf", "success"),
        ("ScopedValueOnNat", "invariant-violation"),
        ("ScopedSubstitutionOnNat", "invariant-violation"),
        ("ScopedLeftSide", "invariant-violation"),
        ("LocalNaturals", "invariant-violation"),
        ("UnusedCopyValue", "invariant-violation"),
        ("UnusedCopySubstitution", "invariant-violation"),
    ] {
        let file = corpus.join(name).join(format!("{name}.tla"));
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                config: Some(file.with_extension("cfg")),
                file: file.clone(),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], verdict, "{name}");
        }
    }
}

/// A call of the copy of Op with an instance parameter cannot be bound.
/// Use, in contrast, reads the original Op with its configured value.
#[test]
fn a_used_parameterized_copy_is_refused() {
    let dir = std::env::temp_dir().join(format!("dive-used-copy-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("directory");
    let modules = [
        ("UsedBase", "Op == 1\nUse == Op"),
        ("UsedMid", "EXTENDS UsedBase"),
        (
            "Used",
            "N(p) == INSTANCE UsedMid\nLOCAL INSTANCE UsedMid\nVARIABLE x\n\
             Init == x = N(0)!Use\nDirect == x = N(0)!Op\nNext == x' = x\nInv == x # 22",
        ),
    ];
    for (name, body) in modules {
        let text = format!("---- MODULE {name} ----\n{body}\n====\n");
        std::fs::write(dir.join(format!("{name}.tla")), text).expect("module");
    }
    for (init, verdict) in [("Direct", "unsupported"), ("Init", "invariant-violation")] {
        std::fs::write(
            dir.join("Used.cfg"),
            format!("CONSTANT Op = [UsedMid] 22\nINIT {init}\nNEXT Next\nINVARIANT Inv\n"),
        )
        .expect("config");
        for compat_tlc in [false, true] {
            let report = check_file(&CheckRequest {
                file: dir.join("Used.tla"),
                config: Some(dir.join("Used.cfg")),
                compat_tlc,
                ..CheckRequest::default()
            })
            .expect("check")
            .to_json();
            assert_eq!(report["verdict"], verdict, "{init}: {report}");
        }
    }
    std::fs::remove_dir_all(&dir).expect("cleanup");
}
