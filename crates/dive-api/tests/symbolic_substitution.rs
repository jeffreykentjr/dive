//! Configured constant substitutions (`C <- D`) on the symbolic routes.
//!
//! The Apalache-style configurations of the bounded peer panel bind each
//! constant to a definition of the root module (`Peers <- PeersVal`). The
//! symbolic engine sees the value Core gives the constant, so its verdicts,
//! counts and replayed counterexamples agree with Core's on the same files.
//! Bindings whose value is not one fixed value are refused by name.

use std::path::{Path, PathBuf};

use dive_api::symbolic::{
    self, CheckRequest, Constant, ExportError, InputFormat, Outcome, PathReceipt, Profile,
    ProofKey, Replay, Revision, Row, Status, Strategy,
};
use dive_symbolic::Json;

type Checked = Result<(), Box<dyn std::error::Error>>;

struct Directory(PathBuf);

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The constants the configurations bind, and the definitions they bind
/// them to.
const ROOT: &str = "---- MODULE Bound ----
EXTENDS Naturals, TLC
CONSTANTS Peers, Limit, Cap
VARIABLES owner, count
TypeOK == owner \\in Peers /\\ count \\in 0..Limit
Init == owner \\in Peers /\\ count = 0
Next == \\E p \\in Peers :
          owner' = p /\\ count' = IF count < Limit THEN count + 1 ELSE count
Below == count < 2
PeersVal == {\"p1\", \"p2\"}
LimitVal == Cap + 1
Pair(a) == {a}
Owned == {owner}
====
";

/// `C <- D` for both constants; `Cap` is an ordinary value.
const BOUND: &str = "CONSTANTS\n  Peers <- PeersVal\n  Limit <- LimitVal\n  Cap = 2\n\
                     INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

/// The same constants assigned as values.
const VALUES: &str = "CONSTANTS\n  Peers = {\"p1\", \"p2\"}\n  Limit = 3\n  Cap = 2\n\
                      INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

fn folder(name: &str, configs: &[(&str, &str)]) -> std::io::Result<Directory> {
    let path = std::env::temp_dir().join(format!(
        "dive-symbolic-substitution-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path)?;
    let folder = Directory(path);
    std::fs::write(folder.0.join("Bound.tla"), ROOT)?;
    for (config, text) in configs {
        std::fs::write(folder.0.join(config), text)?;
    }
    Ok(folder)
}

fn run(request: &CheckRequest) -> Result<(Status, Row), Box<dyn std::error::Error>> {
    let mut rows = Vec::new();
    let outcome = symbolic::check(request, &mut |row| rows.push(row.clone()))?;
    let Outcome::Done(status) = outcome else {
        return Err(format!("no rows: {outcome:?}").into());
    };
    let row = rows.pop().ok_or("no row")?;
    Ok((status, row))
}

fn symbolic(folder: &Path, config: &str) -> CheckRequest {
    let mut request = CheckRequest::new(
        folder.join("Bound.tla"),
        folder.join(config),
        Strategy::Symbolic,
    );
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    request
}

/// Core's report on the same files, at one worker.
fn core(folder: &Path, config: &str) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: folder.join("Bound.tla"),
        config: Some(folder.join(config)),
        workers: Some(1),
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

fn field<'a>(row: &'a Row, key: &str) -> Result<&'a Json, String> {
    row.get(key).ok_or_else(|| format!("no {key} in {row:?}"))
}

#[test]
fn substituted_constants_export_the_value_core_gives_them() -> Checked {
    let folder = folder("export", &[("Bound.cfg", BOUND)])?;
    let input = symbolic::export_file(
        &folder.0.join("Bound.tla"),
        &folder.0.join("Bound.cfg"),
        InputFormat::Safety,
        Profile::Default,
    )?;
    assert_eq!(
        input.constants,
        [
            Constant::Value(serde_json::json!({"set": ["p1", "p2"]})),
            Constant::Value(serde_json::json!(3)),
            Constant::Value(serde_json::json!(2)),
        ]
    );
    Ok(())
}

#[test]
fn substituted_constants_agree_with_core() -> Checked {
    let violated = BOUND.replace("INVARIANT TypeOK", "INVARIANT TypeOK\nINVARIANT Below");
    // `C <- D` with `D` also assigned a value: `C` is that value, in TLC
    // (one distinct state for one peer) as in Core.
    let reassigned = BOUND.replace("Cap = 2", "Cap = 2\n  PeersVal = {\"q\"}");
    let folder = folder(
        "agree",
        &[
            ("Bound.cfg", BOUND),
            ("Violated.cfg", &violated),
            ("Values.cfg", VALUES),
            ("Reassigned.cfg", &reassigned),
        ],
    )?;
    for (config, states) in [("Values.cfg", 8), ("Bound.cfg", 8), ("Reassigned.cfg", 4)] {
        let core = core(&folder.0, config)?;
        assert_eq!(core["verdict"], "success", "{core}");
        let (status, row) = run(&symbolic(&folder.0, config))?;
        assert_eq!(status, Status::Success, "{config}: {row:?}");
        assert_eq!(field(&row, "verdict")?, &Json::from("success"));
        let distinct = core["statistics"]["distinct"].as_u64().ok_or("distinct")?;
        assert_eq!(distinct, states, "{config}: {core}");
        assert_eq!(field(&row, "distinct")?, &Json::from(distinct), "{config}");
    }

    let core = core(&folder.0, "Violated.cfg")?;
    assert_eq!(core["verdict"], "invariant-violation", "{core}");
    let (status, row) = run(&symbolic(&folder.0, "Violated.cfg"))?;
    assert_eq!(status, Status::Violation, "{row:?}");
    assert_eq!(field(&row, "verdict")?, &Json::from("invariant-violation"));
    assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
    let depth = core["statistics"]["depth"].as_u64().ok_or("depth")?;
    assert_eq!(field(&row, "depth")?, &Json::from(depth), "{core}");

    // The bounded path route proves the same property to length five.
    let mut path = CheckRequest::new(
        folder.0.join("Bound.tla"),
        folder.0.join("Bound.cfg"),
        Strategy::symbolic_path(vec![5], None, PathReceipt::default()),
    );
    path.proof_key = ProofKey::None;
    path.type_invariant = Some("TypeOK".to_owned());
    let (status, row) = run(&path)?;
    assert_eq!(status, Status::Success, "{row:?}");
    Ok(())
}

#[test]
fn unfixed_substitutions_are_refused_by_name() -> Checked {
    let scoped = BOUND.replace("Peers <- PeersVal", "Peers <- [Bound] PeersVal");
    let drawn = BOUND.replace("Peers <- PeersVal", "Peers <- Drawn");
    let operator = BOUND.replace("Peers <- PeersVal", "Peers <- Pair");
    let state = BOUND.replace("Peers <- PeersVal", "Peers <- Owned");
    let folder = folder(
        "refused",
        &[
            ("Scoped.cfg", &scoped),
            ("Drawn.cfg", &drawn),
            ("Operator.cfg", &operator),
            ("State.cfg", &state),
        ],
    )?;
    let export = |config: &str| {
        symbolic::export_file(
            &folder.0.join("Bound.tla"),
            &folder.0.join(config),
            InputFormat::Safety,
            Profile::Default,
        )
        .map(|_| ())
    };
    // A drawn target has no fixed value. The binder already refuses a
    // model with an unseeded draw.
    std::fs::write(
        folder.0.join("Drawn.tla"),
        ROOT.replace("MODULE Bound", "MODULE Drawn").replace(
            "Pair(a) ==",
            "Drawn == {RandomElement({\"p1\", \"p2\"})}\nPair(a) ==",
        ),
    )?;
    let drawn = symbolic::export_file(
        &folder.0.join("Drawn.tla"),
        &folder.0.join("Drawn.cfg"),
        InputFormat::Safety,
        Profile::Default,
    );
    assert!(
        matches!(
            &drawn,
            Err(ExportError::Unsupported { feature: message } | ExportError::Rejected { message })
                if message.contains("RandomElement")
        ),
        "{drawn:?}"
    );
    // TLC's start-up errors: a state-level target, a wrong arity, and a
    // module-scoped substitution, which assigns a constant nothing.
    for config in ["State.cfg", "Operator.cfg", "Scoped.cfg"] {
        let refused = export(config);
        assert!(
            matches!(refused, Err(ExportError::Rejected { .. })),
            "{config}: {refused:?}"
        );
    }
    Ok(())
}

/// Targets whose value depends on the value order: `Flip` and `ChS` choose
/// one string in dive's default order and possibly another in TLC's, so
/// the violation depth can differ between the profiles. `One` chooses from
/// a single string and has one value in every order.
const CHOICE: &str = "---- MODULE Choice ----
CONSTANT C
VARIABLE x
Flip == CHOOSE s \\in {\"b\", \"a\"} : TRUE
ChS == CHOOSE s \\in {\"c\", \"b\", \"a\"} : TRUE
One == CHOOSE s \\in {\"c\"} : TRUE
TypeOK == x \\in {\"a\", \"b\", \"c\"}
Init == x = \"a\"
Next == x' = IF x = \"a\" THEN \"b\" ELSE \"c\"
Inv == x # C
====
";

/// Core's report on `module` under `config` at one worker, in `profile`.
fn core_in(
    folder: &Path,
    module: &str,
    config: &str,
    profile: Profile,
) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let request = dive_api::CheckRequest {
        file: folder.join(module),
        config: Some(folder.join(config)),
        workers: Some(1),
        compat_tlc: profile == Profile::Tlc,
        ..dive_api::CheckRequest::default()
    };
    Ok(dive_api::check_file(&request)?.to_json())
}

/// The symbolic route on `module` under `config`, in `profile`.
fn symbolic_in(folder: &Path, module: &str, config: &str, profile: Profile) -> CheckRequest {
    let mut request =
        CheckRequest::new(folder.join(module), folder.join(config), Strategy::Symbolic);
    request.proof_key = ProofKey::None;
    request.type_invariant = Some("TypeOK".to_owned());
    request.compat_tlc = profile == Profile::Tlc;
    request
}

#[test]
fn substitutions_bind_in_the_profile_of_the_route_as_core_does() -> Checked {
    let folder = folder("choice", &[])?;
    std::fs::write(folder.0.join("Choice.tla"), CHOICE)?;
    for target in ["Flip", "ChS", "One"] {
        std::fs::write(
            folder.0.join(format!("{target}.cfg")),
            format!(
                "CONSTANT C <- {target}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n"
            ),
        )?;
    }
    for profile in [Profile::Tlc, Profile::Default] {
        for target in ["Flip", "ChS", "One"] {
            let config = format!("{target}.cfg");
            let core = core_in(&folder.0, "Choice.tla", &config, profile)?;
            assert_eq!(
                core["verdict"], "invariant-violation",
                "{profile:?} {target}: {core}"
            );
            let request = symbolic_in(&folder.0, "Choice.tla", &config, profile);
            let (status, row) = run(&request)?;
            assert_eq!(status, Status::Violation, "{profile:?} {target}: {row:?}");
            assert_eq!(field(&row, "trace_validated")?, &Json::from(true));
            let depth = core["statistics"]["depth"].as_u64().ok_or("depth")?;
            assert_eq!(
                field(&row, "depth")?,
                &Json::from(depth),
                "{profile:?} {target}: {core}"
            );
            let trace = field(&row, "trace")?.clone();
            let revision = Revision::new(folder.0.join("Choice.tla"), folder.0.join(&config));
            assert_eq!(
                symbolic::validate_trace(&revision, &trace, Replay::of(profile)),
                Ok(())
            );
        }
    }
    // `One` is "c" in every order: the walk reaches it at depth 3.
    let core = core_in(&folder.0, "Choice.tla", "One.cfg", Profile::Default)?;
    assert_eq!(core["statistics"]["depth"], 3, "{core}");
    Ok(())
}

/// `D`'s product leaves TLC's 32-bit range, though its value does not.
const WRAP: &str = "---- MODULE Wrap ----
EXTENDS Integers
CONSTANT C
VARIABLE x
D == (2147483647 * 2) \\div 2
TypeOK == x \\in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == x < C
====
";

#[test]
fn substitutions_overflow_in_the_tlc_profile_as_core_does() -> Checked {
    let folder = folder("wrap", &[])?;
    std::fs::write(folder.0.join("Wrap.tla"), WRAP)?;
    std::fs::write(
        folder.0.join("Wrap.cfg"),
        "CONSTANT C <- D\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
    )?;
    let module = folder.0.join("Wrap.tla");
    let config = folder.0.join("Wrap.cfg");

    // The TLC profile: Core stops on the overflow, and the symbolic route
    // refuses the binding by name.
    let core = core_in(&folder.0, "Wrap.tla", "Wrap.cfg", Profile::Tlc)?;
    assert!(
        core["verdict"] != "success" && core["verdict"] != "unsupported",
        "{core}"
    );
    let refused = symbolic::export_file(&module, &config, InputFormat::Safety, Profile::Tlc);
    assert!(
        matches!(
            &refused,
            Err(ExportError::Unsupported { feature })
                if feature.starts_with("unsupported constant substitution C <- D: evaluation error")
        ),
        "{refused:?}"
    );
    let request = symbolic_in(&folder.0, "Wrap.tla", "Wrap.cfg", Profile::Tlc);
    let (status, row) = run(&request)?;
    assert_eq!(status, Status::Unsupported, "{row:?}");
    assert!(
        row.get("reason")
            .and_then(Json::as_str)
            .is_some_and(|reason| reason.contains("constant substitution C <- D")),
        "{row:?}"
    );

    // The default profile: `C` is 2147483647, and the route agrees with Core.
    let input = symbolic::export_file(&module, &config, InputFormat::Safety, Profile::Default)?;
    assert_eq!(
        input.constants,
        [Constant::Value(serde_json::json!(2_147_483_647))]
    );
    let core = core_in(&folder.0, "Wrap.tla", "Wrap.cfg", Profile::Default)?;
    assert_eq!(core["verdict"], "success", "{core}");
    let request = symbolic_in(&folder.0, "Wrap.tla", "Wrap.cfg", Profile::Default);
    let (status, row) = run(&request)?;
    assert_eq!(status, Status::Success, "{row:?}");
    assert_eq!(
        field(&row, "distinct")?,
        &Json::from(core["statistics"]["distinct"].as_u64().ok_or("distinct")?)
    );
    Ok(())
}

/// `Next` is enabled in every state, since the level is never 0 there. Core
/// and TLC find `x = 2`. Read once at start-up the constant would be FALSE.
const LEVEL: &str = "---- MODULE Level ----
EXTENDS Integers, TLC
CONSTANT C
VARIABLE x
Direct == TLCGet(\"level\") > 0
Below == TLCGet(\"level\") < 2
Through == Direct
TypeOK == x \\in 0..2
Init == x = 0
Next == C /\\ x' = (x + 1) % 3
Small == x < 2
====
";

#[test]
fn a_constant_that_reads_the_level_is_refused() -> Checked {
    let folder = folder("level", &[])?;
    std::fs::write(folder.0.join("Level.tla"), LEVEL)?;
    for (target, verdict) in [
        ("Direct", "invariant-violation"),
        ("Through", "invariant-violation"),
        ("Below", "success"),
    ] {
        let config = format!("{target}.cfg");
        std::fs::write(
            folder.0.join(&config),
            format!(
                "CONSTANT C <- {target}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n\
                 INVARIANT Small\nCHECK_DEADLOCK FALSE\n"
            ),
        )?;
        for profile in [Profile::Default, Profile::Tlc] {
            let core = core_in(&folder.0, "Level.tla", &config, profile)?;
            assert_eq!(core["verdict"], verdict, "{core}");
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let mut request = symbolic_in(&folder.0, "Level.tla", &config, profile);
                request.strategy = strategy;
                let (status, row) = run(&request)?;
                assert_eq!(status, Status::Unsupported, "{target}: {row:?}");
                assert!(
                    row.get("reason")
                        .and_then(Json::as_str)
                        .is_some_and(|reason| reason.contains("constant substitution C <- ")),
                    "{row:?}"
                );
            }
        }
    }
    Ok(())
}

/// Definitions that read the level only through an operator argument. The
/// binder's level bound, which is TLC's, takes them for constants.
const LEVEL_ARGUMENT: &str = "---- MODULE LevelArgument ----
EXTENDS Integers, TLC
CONSTANT C
VARIABLE x
ApplyTo(F(_), k) == F(k)
Mid(G(_), k) == ApplyTo(G, k)
Above(k) == TLCGet(\"level\") > 0
Early(k) == TLCGet(\"level\") < 3
Get(k) == TLCGet(k)
Fixed(k) == k > 0
Named == ApplyTo(Above, 1)
Lambda == ApplyTo(LAMBDA k : TLCGet(\"level\") > 0, 1)
Nested == Mid(Above, 1)
Local == LET Q(k) == TLCGet(\"level\") > 0 IN ApplyTo(Q, 1)
Key == ApplyTo(Get, \"level\") > 0
Soon == ApplyTo(Early, 1)
Always1 == ApplyTo(Fixed, 1)
Through == Named
Table[i \\in 0..1] == ApplyTo(Above, i)
---- MODULE Inner ----
Of(F(_)) == F(1)
====
I == INSTANCE Inner
Outside == I!Of(Above)
TypeOK == x \\in 0..2
Init == x = 0
Step == x' = (x + 1) % 3
NextConstant == C /\\ Step
NextNamed == Named /\\ Step
NextLambda == Lambda /\\ Step
NextNested == Nested /\\ Step
NextLocal == Local /\\ Step
NextKey == Key /\\ Step
NextSoon == Soon /\\ Step
NextFixed == Always1 /\\ Step
NextTable == Table[1] /\\ Step
NextOutside == Outside /\\ Step
Small == x < 2
====
";

#[test]
fn a_level_read_through_an_operator_argument_is_not_a_constant() -> Checked {
    let folder = folder("level-argument", &[])?;
    std::fs::write(folder.0.join("LevelArgument.tla"), LEVEL_ARGUMENT)?;
    // The verdict and the number of states. `Soon` is true at levels 1 and 2:
    // both steps are taken, and as an invariant it fails at level 3, where
    // TLC keeps the value of level 1 (D-086).
    let small = |next: &str, target: &str| {
        (
            format!("{next}-{target}"),
            format!("CONSTANT C <- {target}\nNEXT {next}\nINVARIANT Small\n"),
        )
    };
    let mut cases = Vec::new();
    for target in [
        "Named", "Lambda", "Nested", "Local", "Key", "Soon", "Always1", "Through", "Outside",
    ] {
        cases.push(small("NextConstant", target));
    }
    for next in [
        "NextNamed",
        "NextLambda",
        "NextNested",
        "NextLocal",
        "NextKey",
        "NextSoon",
        "NextFixed",
        "NextTable",
        "NextOutside",
    ] {
        cases.push(small(next, "Always1"));
    }
    for invariant in ["Soon", "C"] {
        cases.push((
            format!("Invariant-{invariant}"),
            format!("CONSTANT C <- Soon\nNEXT Step\nINVARIANT {invariant}\n"),
        ));
    }
    for role in ["CONSTRAINT", "ACTION_CONSTRAINT"] {
        cases.push((
            role.to_owned(),
            format!("CONSTANT C <- Through\nNEXT Step\n{role} C\nINVARIANT Small\n"),
        ));
    }
    let mut wrong = Vec::new();
    for (name, text) in cases {
        let config = format!("{name}.cfg");
        std::fs::write(
            folder.0.join(&config),
            format!("{text}INIT Init\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n"),
        )?;
        for profile in [Profile::Default, Profile::Tlc] {
            let core = core_in(&folder.0, "LevelArgument.tla", &config, profile)?;
            // Core refuses `TLCGet` of a key that is not a literal, and in the
            // body of a function.
            let right = if name.contains("Key") || name.contains("Table") {
                core["verdict"] == "unsupported"
            } else {
                core["verdict"] == "invariant-violation" && core["statistics"]["distinct"] == 3
            };
            if !right {
                wrong.push(format!("core {name}: {core}"));
            }
            for strategy in [Strategy::Symbolic, Strategy::compiled(1)] {
                let mut request = symbolic_in(&folder.0, "LevelArgument.tla", &config, profile);
                request.strategy = strategy;
                let (status, row) = run(&request)?;
                if !matches!(status, Status::Unsupported | Status::Violation) {
                    wrong.push(format!("symbolic {name}: {status:?} {row:?}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}
