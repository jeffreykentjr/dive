//! A storage failure late in a run names the property the search had found
//! violated.
#![allow(clippy::panic, reason = "test setup")]
use super::*;

#[test]
fn a_late_storage_failure_names_the_event_and_its_property() {
    let dir = std::env::temp_dir().join(format!("dive-storage-report-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{e}"));
    let file = dir.join("M.tla");
    let module = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE n\nInit == n = 0\n\
                  Next == n' = n + 1\nInv == n < 2\n====\n";
    std::fs::write(&file, module).unwrap_or_else(|e| panic!("{e}"));
    std::fs::write(dir.join("M.cfg"), "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        .unwrap_or_else(|e| panic!("{e}"));
    let mut report = check_file(&CheckRequest {
        file,
        seen_disk: Some(dive_runtime::SeenOptions::default()),
        predecessor_memory_bytes: Some(1 << 20),
        ..CheckRequest::default()
    })
    .unwrap_or_else(|e| panic!("{e}"));
    let _ = std::fs::remove_dir_all(dir);
    let absent = report.to_json();
    let Phase::Checked(result) = &mut report.phase else {
        panic!("{absent}");
    };
    let verdict = result.verdict.clone();
    assert_eq!(verdict.property(), Some("Inv"), "{absent}");
    for (event, property) in [
        (
            &mut result.frontier.deciding_event_before_failure,
            &mut result.frontier.deciding_property_before_failure,
        ),
        (
            &mut result.predecessor.deciding_event_before_failure,
            &mut result.predecessor.deciding_property_before_failure,
        ),
    ] {
        *event = Some(verdict.kind().to_owned());
        *property = verdict.property().map(str::to_owned);
    }
    let Some(seen) = &mut result.seen else {
        panic!("{absent}");
    };
    seen.deciding_event_before_failure = Some(verdict);
    let json = report.to_json();
    for (storage, event, property) in [
        (
            "frontier_storage",
            "search_event_before_storage_failure",
            "search_property_before_storage_failure",
        ),
        (
            "predecessor_storage",
            "deciding_event_before_failure",
            "deciding_property_before_failure",
        ),
        (
            "seen_storage",
            "deciding_event_before_failure",
            "deciding_property_before_failure",
        ),
    ] {
        assert_eq!(json[storage][event], "invariant-violation", "{storage}");
        assert_eq!(json[storage][property], "Inv", "{storage}");
        assert!(absent[storage].get(property).is_none(), "{storage}");
    }
}
