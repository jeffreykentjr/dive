//! `depth` at a stop is search progress: the deepest breadth-first level
//! admitted before the stop, like the counts beside it, and not the
//! counterexample's length. Core reports it as TLC does, so a deadlock found
//! after a sibling admitted a deeper state has a depth above its trace
//! length. The symbolic engine checks a whole layer before taking its image,
//! so its depth at a stop is the violation's layer (D-030, D-010).

use std::path::PathBuf;

use dive_api::symbolic::{self, CheckRequest, Json, Outcome, ProofKey, Status, Strategy};

type Checked = Result<(), Box<dyn std::error::Error>>;

/// A shape: its name, `TypeInvariant` set, Init, Next, then Core's depth,
/// the trace length and the symbolic depth.
struct Shape {
    name: &'static str,
    types: &'static str,
    init: &'static str,
    next: &'static str,
    core_depth: u64,
    length: u64,
    symbolic_depth: u64,
}

const SHAPES: [Shape; 3] = [
    // The deadlocked initial state is expanded after its sibling admitted a
    // level-2 state.
    Shape {
        name: "DeepLast",
        types: "{0, 1, 10}",
        init: r"x \in {0, 10}",
        next: r"x = 0 /\ x' = 1",
        core_depth: 2,
        length: 1,
        symbolic_depth: 1,
    },
    // The deadlocked initial state is expanded first.
    Shape {
        name: "DeepFirst",
        types: "{0, 10, 11}",
        init: r"x \in {0, 10}",
        next: r"x = 10 /\ x' = 11",
        core_depth: 1,
        length: 1,
        symbolic_depth: 1,
    },
    // A deadlock at level 2 found after a sibling admitted level 3.
    Shape {
        name: "L2sib",
        types: "0..3",
        init: "x = 0",
        next: r"(x = 0 /\ x' \in {1, 2}) \/ (x = 1 /\ x' = 3)",
        core_depth: 3,
        length: 2,
        symbolic_depth: 2,
    },
];

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn depth_at_a_deadlock_is_search_progress_on_core_and_the_layer_symbolically() -> Checked {
    let folder =
        Folder(std::env::temp_dir().join(format!("dive-depth-at-stop-{}", std::process::id())));
    std::fs::create_dir_all(&folder.0)?;
    for shape in &SHAPES {
        let module = folder.0.join(format!("{}.tla", shape.name));
        std::fs::write(
            &module,
            format!(
                "---- MODULE {} ----\nEXTENDS Naturals\nVARIABLE x\nTypeInvariant == x \\in {}\nInit == {}\nNext == {}\n====\n",
                shape.name, shape.types, shape.init, shape.next
            ),
        )?;
        let config = folder.0.join(format!("{}.cfg", shape.name));
        std::fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT TypeInvariant\n")?;
        for compat_tlc in [false, true] {
            for workers in [1, 4] {
                let core = dive_api::check_file(&dive_api::CheckRequest {
                    file: module.clone(),
                    compat_tlc,
                    seed: Some(0),
                    fp: Some(0),
                    workers: Some(workers),
                    ..dive_api::CheckRequest::default()
                })?
                .to_json();
                let at = format!("{} tlc={compat_tlc} workers={workers}", shape.name);
                assert_eq!(core["verdict"], "deadlock", "{at}: {core}");
                assert_eq!(
                    core["statistics"]["depth"], shape.core_depth,
                    "{at}: {core}"
                );
                assert_eq!(
                    core["counterexample"]["length"], shape.length,
                    "{at}: {core}"
                );
            }
        }
        let mut request = CheckRequest::new(module.clone(), config, Strategy::Symbolic);
        request.proof_key = ProofKey::None;
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        assert_eq!(outcome, Outcome::Done(Status::Violation), "{}", shape.name);
        let row = rows.pop().ok_or("no row")?;
        assert_eq!(
            row.get("depth"),
            Some(&Json::from(shape.symbolic_depth)),
            "{}: {row:?}",
            shape.name
        );
        let states = match row.get("trace").and_then(|trace| trace.get("states")) {
            Some(Json::Array(states)) => u64::try_from(states.len())?,
            _ => 0,
        };
        assert_eq!(states, shape.length, "{}", shape.name);
    }
    Ok(())
}
