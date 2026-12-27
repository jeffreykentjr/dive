//! `x \in [S -> T]` in `Init` (#1625).
//!
//! TLC and Core start from every function of the set. The symbolic route
//! enumerates them, one witness each, and its counts agree with Core's; a
//! codomain that is not a set of scalars is refused by name. The Python
//! engine (`scripts/symbolic/engine.py`) enumerates them the same way.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{self, CheckRequest, Outcome, ProofKey, Row, Status, Strategy};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A function `c` over three nodes and a counter `n`, with `init` as the
/// initial predicate.
fn module(init: &str) -> String {
    format!(
        "---- MODULE Ring ----
EXTENDS Naturals
VARIABLES c, n
Node == 0..2
TypeOK == c \\in [Node -> 0..1] /\\ n \\in 0..3
Init == {init}
Next == /\\ n < 3
        /\\ \\E i \\in Node : c' = [c EXCEPT ![i] = 1 - c[i]]
        /\\ n' = (n + 1) % 4
Small == n < 2
====
"
    )
}

const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// The function set before and after another assignment, with a smaller
/// codomain, under a later guard, and inside `\E`.
const INITS: &[&str] = &[
    "c \\in [Node -> 0..1] /\\ n = 0",
    "n = 0 /\\ c \\in [Node -> {1}]",
    "/\\ n = 0
        /\\ c \\in [Node -> {0, 1}]
        /\\ c[0] = 0",
    "\\E m \\in 0..1 : n = m /\\ c \\in [Node -> 0..1]",
];

/// Init shapes that bind several variables together: nested `\E`, one
/// conjunction choosing both variables, overlapping and disjoint
/// disjunctions, guard conjuncts and `IF`.
const SHAPES: &[&str] = &[
    "\\E a \\in 0..1 : \\E b \\in 0..1 :
        /\\ n = a + b
        /\\ c = [i \\in Node |-> IF i = 0 THEN a ELSE b]",
    "\\E m \\in 0..1 : n = m /\\ c = [i \\in Node |-> m]",
    "\\/ n = 0 /\\ c \\in [Node -> {0}]
        \\/ n = 1 /\\ c \\in [Node -> 0..1]",
    "\\/ n = 0 /\\ c \\in [Node -> 0..1]
        \\/ n = 0 /\\ c = [i \\in Node |-> 0]",
    "n = 0 /\\ n < 1 /\\ c \\in [Node -> 0..1] /\\ c[0] = c[1]",
    "c \\in [Node -> 0..1] /\\ n \\in 0..1 /\\ n <= c[2]",
    "n = 0 /\\ c = IF n = 0 THEN [i \\in Node |-> 0] ELSE [i \\in Node |-> 1]",
    "n \\in 0..1 /\\ c \\in [Node -> IF n = 0 THEN {0} ELSE 0..1]",
];

/// Generated shapes: every order of a choice for `c` and one for `n`,
/// under each wrapper.
fn generated() -> Vec<String> {
    let functions = [
        "c \\in [Node -> 0..1]",
        "c \\in [Node -> {1}]",
        "c = [i \\in Node |-> 0]",
        "c \\in [{0, 1, 2} -> 0..1]",
    ];
    let counters = ["n = 0", "n \\in 0..1", "n = IF Node = {} THEN 2 ELSE 1"];
    let wrappers = [
        "{}",
        "\\E k \\in 0..1 : ({})",
        "({}) \\/ (n = 3 /\\ c = [i \\in Node |-> 1])",
        "({}) /\\ c[0] <= c[2]",
    ];
    let mut shapes = Vec::new();
    for function in functions {
        for counter in counters {
            for body in [
                format!("{function} /\\ {counter}"),
                format!("({counter}) /\\ {function}"),
            ] {
                for wrapper in wrappers {
                    shapes.push(wrapper.replace("{}", &body));
                }
            }
        }
    }
    shapes
}

fn folder(name: &str) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-init-functions-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    Ok(Directory(path))
}

fn write(dir: &Path, source: &str, config: &str) -> std::io::Result<()> {
    std::fs::write(dir.join("Ring.tla"), source)?;
    std::fs::write(dir.join("Ring.cfg"), config)
}

fn symbolic(dir: &Path) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut request = CheckRequest::new(
        dir.join("Ring.tla"),
        dir.join("Ring.cfg"),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    let mut rows = Vec::new();
    let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    Ok((status, rows.pop().ok_or("no row")?))
}

/// Core's report on the same files, at one worker.
fn core(dir: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: dir.join("Ring.tla"),
        config: Some(dir.join("Ring.cfg")),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

fn number(report: &serde_json::Value, key: &str) -> Result<Json, String> {
    report["statistics"][key]
        .as_u64()
        .map(Json::from)
        .ok_or_else(|| format!("no {key} in {report}"))
}

#[test]
fn initial_function_sets_agree_with_core() -> Checked {
    let dir = folder("success")?;
    for init in INITS {
        agrees(&dir.0, init)?;
    }
    Ok(())
}

/// Asserts that the symbolic route and Core agree on `init`'s verdict,
/// distinct and generated counts and depth.
fn agrees(dir: &Path, init: &str) -> Checked {
    agrees_on(dir, init, &module(init))
}

/// [`agrees`] on a whole module, `init` naming it in failures.
fn agrees_on(dir: &Path, init: &str, source: &str) -> Checked {
    write(dir, source, CONFIG)?;
    let core = core(dir)?;
    assert_eq!(core["verdict"], "success", "{init}: {core}");
    let (status, row) = symbolic(dir)?;
    assert_eq!(status, Status::Success, "{init}: {row:?}");
    for key in ["distinct", "generated", "depth"] {
        assert_eq!(field(&row, key)?, &number(&core, key)?, "{init}: {key}");
    }
    Ok(())
}

/// String codomains, as in the bosco and bcastFolklore Examples, and a
/// `BOOLEAN` codomain, as in `nbacg_guer01`, chosen in one conjunction with
/// a guard on both functions.
#[test]
fn string_and_boolean_codomains_agree_with_core() -> Checked {
    let dir = folder("codomains")?;
    let source = |flag: &str| {
        format!(
            "---- MODULE Ring ----
VARIABLES pc, fail, n
Proc == {{1, 2, 3}}
TypeOK == /\\ pc \\in [Proc -> {{\"V0\", \"V1\", \"S\"}}]
          /\\ fail \\in [Proc -> {flag}]
          /\\ n \\in SUBSET Proc
Init == /\\ n = {{}}
        /\\ pc \\in [Proc -> {{\"V0\", \"V1\"}}]
        /\\ fail \\in [Proc -> {flag}]
        /\\ pc[1] /= fail[2]
Next == \\E p \\in Proc : /\\ pc[p] # \"S\"
                        /\\ pc' = [pc EXCEPT ![p] = \"S\"]
                        /\\ n' = n \\cup {{p}}
                        /\\ UNCHANGED fail
====
"
        )
    };
    agrees_on(&dir.0, "strings", &source("{\"V0\", \"S\"}"))?;
    let boolean = source("BOOLEAN").replace("pc[1] /= fail[2]", "fail[2] = TRUE");
    agrees_on(&dir.0, "booleans", &boolean)
}

#[test]
fn initial_shapes_that_bind_several_variables_agree_with_core() -> Checked {
    let dir = folder("shapes")?;
    for init in SHAPES {
        agrees(&dir.0, init)?;
    }
    Ok(())
}

#[test]
fn generated_initial_shapes_agree_with_core() -> Checked {
    let dir = folder("generated")?;
    for init in generated() {
        agrees(&dir.0, &init)?;
    }
    Ok(())
}

#[test]
fn initial_function_set_violations_replay_at_cores_depth() -> Checked {
    let dir = folder("violation")?;
    let config = CONFIG.replace("INVARIANT TypeOK", "INVARIANT TypeOK\nINVARIANT Small");
    write(&dir.0, &module(INITS[0]), &config)?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    assert_eq!(field(&row, "depth")?, &number(&core, "depth")?);
    Ok(())
}

/// `\\E` over a function set is a binder, not an Init choice: Core checks
/// it, and the symbolic route still refuses it by name.
#[test]
fn a_binder_over_a_function_set_in_init_is_refused() -> Checked {
    let dir = folder("binder")?;
    for init in [
        "\\E m \\in 0..1 : \\E f \\in [Node -> 0..m] : n = m /\\ c = f",
        "\\E f \\in [Node -> 0..1] : c = f /\\ n = f[0] + f[1]",
    ] {
        refused(&dir.0, init, "binder over a non-atomic set")?;
    }
    Ok(())
}

/// TLC tests a completed state once, including where both arms hold.
/// Before the last assignment it counts both witnesses instead.
#[test]
fn disjunctions_in_a_completed_init_are_one_test() -> Checked {
    let dir = folder("guards")?;
    for (init, generated, distinct) in [
        (
            r"n = 0 /\ c \in [Node -> 0..1] /\ (c[0] = 0 \/ c[1] = 0)",
            72_u64,
            30_u64,
        ),
        (
            r"n = 0 /\ c \in [Node -> 0..1] /\ (c[0] = 0 \/ c[0] = 0)",
            64,
            28,
        ),
    ] {
        agrees(&dir.0, init)?;
        let row = core(&dir.0)?;
        for (key, count) in [
            ("generated", generated),
            ("distinct", distinct),
            ("depth", 4),
        ] {
            assert_eq!(number(&row, key)?, Json::from(count), "{init}: {row:?}");
        }
    }
    refused(
        &dir.0,
        r"c \in [Node -> 0..1] /\ (c[0] = 0 \/ c[1] = 0) /\ n = 0",
        "choice without assignment in action guard",
    )?;
    refused(
        &dir.0,
        "n = 0 /\\ c \\in {[i \\in Node |-> 0], [i \\in Node |-> 1]}",
        "set of nonscalars",
    )
}

/// `CHOOSE` in `Init` takes Core's witness, among numbers and among tuples.
#[test]
fn choose_in_init_agrees_with_core() -> Checked {
    let dir = folder("choose")?;
    agrees(
        &dir.0,
        "n = (CHOOSE m \\in 0..3 : m > 1) /\\ c \\in [Node -> 0..1]",
    )?;
    agrees(
        &dir.0,
        "n = (IF (CHOOSE t \\in {<<2>>, <<1>>} : TRUE) = <<1>> THEN 0 ELSE 1) /\\ c \\in [Node -> 0..1]",
    )
}

/// Asserts that Core checks `init` and the symbolic route refuses it with
/// `reason`.
fn refused(dir: &Path, init: &str, reason: &str) -> Checked {
    write(dir, &module(init), CONFIG)?;
    let core = core(dir)?;
    assert_eq!(core["verdict"], "success", "{init}: {core}");
    let (status, row) = symbolic(dir)?;
    assert_eq!(status, Status::Unsupported, "{init}: {row:?}");
    assert_eq!(field(&row, "reason")?, &Json::from(reason), "{init}");
    Ok(())
}

/// A codomain of sets: Core checks it, and the symbolic route refuses by
/// name.
#[test]
fn a_function_set_of_sets_in_init_is_refused() -> Checked {
    let dir = folder("refused")?;
    let source = module("c \\in [Node -> 0..1] /\\ n = 0")
        .replace("VARIABLES c, n", "VARIABLES c, n, s")
        .replace(
            "TypeOK == c",
            "TypeOK == s \\in [Node -> SUBSET {1, 2}] /\\ c",
        )
        .replace(
            "Init == c \\in [Node -> 0..1] /\\ n = 0",
            "Init == c \\in [Node -> 0..1] /\\ n = 0 /\\ s \\in [Node -> SUBSET {1, 2}]",
        )
        .replace(
            "/\\ n' = (n + 1) % 4",
            "/\\ n' = (n + 1) % 4 /\\ UNCHANGED s",
        );
    write(&dir.0, &source, CONFIG)?;
    let core = core(&dir.0)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let (status, row) = symbolic(&dir.0)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert_eq!(
        field(&row, "reason")?,
        &Json::from("Init choice over a function set with a non-atomic codomain")
    );
    Ok(())
}

/// `x \in SUBSET S` offers every subset, the empty set of an empty `S`
/// included, as Core does.
#[test]
fn initial_subsets_agree_with_core() -> Checked {
    let dir = folder("subsets")?;
    for (set, init) in [
        ("Node", "c \\in SUBSET Node /\\ n = 0"),
        ("{}", "c \\in SUBSET {} /\\ n = 0"),
        ("Node", "n \\in 0..1 /\\ c \\in SUBSET (0..n)"),
        ("Node", "c \\in SUBSET Node /\\ n = 0 /\\ 1 \\in c"),
    ] {
        let source = format!(
            "---- MODULE Ring ----
EXTENDS Naturals
VARIABLES c, n
Node == 0..2
TypeOK == c \\in SUBSET Node /\\ n \\in 0..3
Init == {init}
Next == n < 3 /\\ n' = n + 1 /\\ c' = c
====
"
        );
        agrees_on(&dir.0, &format!("{set}: {init}"), &source)?;
    }
    // The same as a record field.
    let source = "---- MODULE Ring ----
EXTENDS Naturals
VARIABLES c, n
Node == 0..2
TypeOK == c \\in [m : SUBSET Node, k : 0..1] /\\ n \\in 0..3
Init == c \\in [m : SUBSET Node, k : 0..1] /\\ n = 0
Next == n < 3 /\\ n' = n + 1 /\\ c' = c
====
";
    agrees_on(&dir.0, "record field", source)
}

/// TLC counts a constant choice once per true arm while an initial variable
/// remains unbound. A pending guard on a complete state is one Boolean.
#[test]
fn constant_guards_keep_initial_witnesses() -> Checked {
    let dir = folder("constant-guard")?;
    let config = format!("{CONFIG}CONSTANT K <- G\n");
    for (init, generated) in [
        (r"K /\ x = 0 /\ y = 0", 3_u64),
        (r"x = 0 /\ K /\ y = 0", 3),
        (r"x = 0 /\ y = 0 /\ K", 2),
        (r"G /\ x = 0 /\ y = 0", 2),
        (r"(TRUE \/ TRUE) /\ x = 0 /\ y = 0", 3),
        (r"(\E i \in 1..3 : i > 0) /\ x = 0 /\ y = 0", 4),
        (r"x = 0 /\ y = 0 /\ (\E i \in 1..3 : i > 0)", 2),
        (r"x = 0 /\ y = 0 /\ (TRUE \/ (1 \div 0 = 1))", 2),
    ] {
        let source = format!(
            r"---- MODULE Ring ----
EXTENDS Integers
VARIABLES x, y
CONSTANT K
G == TRUE \/ TRUE
Init == {init}
Next == UNCHANGED <<x, y>>
TypeOK == x \in 0..1 /\ y \in 0..1
====
"
        );
        write(&dir.0, &source, &config)?;
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let request =
                CheckRequest::new(dir.0.join("Ring.tla"), dir.0.join("Ring.cfg"), strategy);
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            assert_eq!(outcome, Outcome::Done(Status::Success), "{init}: {rows:?}");
            let row = rows.last().ok_or("no row")?;
            for (key, count) in [("generated", generated), ("distinct", 1), ("depth", 1)] {
                assert_eq!(field(row, key)?, &Json::from(count), "{init}: {key}");
            }
        }
    }
    Ok(())
}

/// A second alternative can fail after the first has yielded a valid state.
/// An indexed guard instead contributes one initial witness.
#[test]
fn replaced_initial_guards_check_later_failures_and_replay() -> Checked {
    let dir = folder("initial-replacement")?;
    let config = format!("{CONFIG}CONSTANT K <- G\nINVARIANT Safe\n");
    for (body, init, expected) in [
        (r"[i \in 0..1 |-> i = 0 \/ TRUE]", "K[0]", Status::Success),
        (r"\E i \in 1..2 : TRUE", "K", Status::Success),
        (r"TRUE \/ (1 \div 0 = 1)", "K", Status::Unsupported),
        (r"TRUE \/ TRUE", "K", Status::Violation),
    ] {
        let x = u8::from(expected == Status::Violation);
        let source = format!(
            r"---- MODULE Ring ----
EXTENDS Integers
VARIABLES x, y
CONSTANT K
G == {body}
Init == {init} /\ x = {x} /\ y = 0
Next == UNCHANGED <<x, y>>
TypeOK == x \in 0..1 /\ y \in 0..1
Safe == x = 0
====
"
        );
        write(&dir.0, &source, &config)?;
        for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
            let request =
                CheckRequest::new(dir.0.join("Ring.tla"), dir.0.join("Ring.cfg"), strategy);
            let mut rows = Vec::new();
            let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
            assert_eq!(outcome, Outcome::Done(expected), "{body}: {rows:?}");
            let row = rows.last().ok_or("no row")?;
            if expected == Status::Violation {
                assert_eq!(field(row, "trace_validated")?, &Json::from(true));
                assert_eq!(field(row, "depth")?, &Json::from(1_u64));
            } else if expected == Status::Unsupported {
                assert_eq!(field(row, "reason")?, &Json::from("division by zero"));
            } else {
                let generated = if init == "K" { 3_u64 } else { 2 };
                assert_eq!(field(row, "generated")?, &Json::from(generated));
            }
        }
    }
    Ok(())
}
