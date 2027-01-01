//! Properties and behaviors found under an instance of an instance. The exit
//! codes and counts are the pinned TLC's.

use std::fmt::Write as _;
use std::path::PathBuf;

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Json, Outcome, PathReceipt, Row, Strategy,
};

type Checked = Result<(), Box<dyn std::error::Error>>;

const INNER: &str = r"---- MODULE Inner ----
EXTENDS Naturals
CONSTANT Top
VARIABLES v, w
Init == v = 0 /\ w = 0
Up == v < Top /\ v' = v + 1 /\ w' = w
Reset == v = Top /\ v' = 0 /\ w' = 1 - w
Next == Up \/ Reset
Spec == Init /\ [][Next]_<<v, w>>
Fair == Spec /\ WF_<<v, w>>(Next)
Bounded == [](v <= Top)
Low == [](v < Top)
Returns == []<>(v = 0)
Stays == <>[](v = 0)
Leads == (v = Top) ~> (w = 1)
Steps == []<><<Reset>>_<<v, w>>
====
";

/// `Inner` under two substitutions: `count` is read as `v` and `side` as `w`.
const MIDDLE: &str = r"---- MODULE Middle ----
EXTENDS Naturals
CONSTANT Limit
VARIABLES count, side
N == INSTANCE Inner WITH Top <- Limit, v <- count, w <- IF side THEN 1 ELSE 0
Passed == N!Fair
Built == N!Init /\ [][N!Next]_<<count, side>> /\ WF_count(N!Up)
====
";

const ROOT: &str = r"---- MODULE Root ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE Middle WITH Limit <- 2, count <- x[1], side <- y = 1
Init == x = <<0>> /\ y = 0
Next == \/ x[1] < 2 /\ x' = <<x[1] + 1>> /\ y' = y
        \/ x[1] = 2 /\ x' = <<0>> /\ y' = 1 - y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Prop == PROPERTY
====
";

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> std::io::Result<Self> {
        let path = std::env::temp_dir().join(format!(
            "dive-nested-instances-{name}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)?;
        std::fs::write(path.join("Inner.tla"), INNER)?;
        std::fs::write(path.join("Middle.tla"), MIDDLE)?;
        std::fs::write(
            path.join("Root.cfg"),
            "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
        )?;
        Ok(Self(path))
    }

    /// The exit code of `root` and its last row.
    fn check(
        &self,
        root: &str,
        strategy: Strategy,
        tlc: bool,
    ) -> Result<(u8, Row), Box<dyn std::error::Error>> {
        std::fs::write(self.0.join("Root.tla"), root)?;
        let mut request =
            CheckRequest::new(self.0.join("Root.tla"), self.0.join("Root.cfg"), strategy);
        request.compat_tlc = tlc;
        let mut rows: Vec<Row> = Vec::new();
        let mut exit = ExitStatus::default();
        let outcome = symbolic::check(&request, &mut |row| {
            exit.observe(row);
            rows.push(row.clone());
        })?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no row: {outcome:?}").into());
        };
        let row = rows.pop().ok_or("no row")?;
        Ok((exit.code(status, ExitConvention::Tlc), row))
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn strategies() -> [Strategy; 3] {
    [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![8], None, PathReceipt::default()),
    ]
}

/// Whether a check that should exit with `expected` did, and not by Core's
/// search.
fn answered(strategy: &Strategy, expected: u8, code: u8, row: &Row) -> bool {
    let counted = matches!(strategy, Strategy::SymbolicPath { .. })
        || expected != 0
        || row.get("distinct") == Some(&Json::from(6_u64))
            && row.get("generated") == Some(&Json::from(7_u64));
    code == expected && counted && row.get("witness_strategy") != Some(&Json::from("core"))
}

/// Checks each property of `root` against TLC's exit code, in the default
/// profile and, when `tlc` says so, in TLC's. A property that profile does not
/// answer is refused there.
fn agree(name: &str, root: &str, tlc: bool, cases: &[(&str, u8)]) -> Checked {
    agree_through(name, MIDDLE, root, tlc, cases)
}

/// [`agree`] with `middle` as the module between.
fn agree_through(name: &str, middle: &str, root: &str, tlc: bool, cases: &[(&str, u8)]) -> Checked {
    let folder = Folder::new(name)?;
    std::fs::write(folder.0.join("Middle.tla"), middle)?;
    let mut failures = String::new();
    for &(property, expected) in cases {
        let root = root.replace("PROPERTY", property);
        for strategy in strategies() {
            for compat in [false, true] {
                let expected = if compat && !tlc { 3 } else { expected };
                let (code, row) = folder.check(&root, strategy.clone(), compat)?;
                if !answered(&strategy, expected, code, &row) {
                    writeln!(
                        failures,
                        "{property} tlc: {compat} {strategy:?}: {code} {row:?}"
                    )?;
                }
            }
        }
    }
    assert!(failures.is_empty(), "{failures}");
    Ok(())
}

#[test]
fn a_property_of_a_nested_instance_agrees_with_tlc() -> Checked {
    let cases = [
        ("I!N!Spec", 0),
        ("I!N!Bounded", 0),
        ("I!N!Low", 12),
        ("I!N!Returns", 0),
        ("I!N!Stays", 13),
        ("I!N!Leads", 0),
        ("~I!N!Leads", 13),
        ("I!N!Steps", 0),
        ("~I!N!Steps", 13),
    ];
    agree("claims", ROOT, true, &cases)?;
    // One step up in two is left out.
    let slow = ROOT.replace("Limit <- 2", "Limit <- 1");
    agree(
        "violated",
        &slow,
        true,
        &[("I!N!Spec", 13), ("I!N!Low", 12)],
    )
}

/// The names of the variables are the same in each layer, so no instance has
/// a `WITH` for them. The behavior is fair under the instance too, which TLC's
/// profile refuses beside a temporal property.
#[test]
fn a_nested_instance_without_a_renaming_agrees_with_tlc() -> Checked {
    let folder = Folder::new("plain")?;
    let middle = "---- MODULE Middle ----\nEXTENDS Naturals\nCONSTANT Top\nVARIABLES v, w\n\
                  N == INSTANCE Inner\nPassed == N!Fair\n====\n";
    std::fs::write(folder.0.join("Middle.tla"), middle)?;
    let root = "---- MODULE Root ----\nEXTENDS Naturals\nVARIABLES v, w\nTop == 2\n\
                I == INSTANCE Middle\nSpec == I!N!Fair\nProp == PROPERTY\n====\n";
    for (property, expected, tlc) in [
        ("I!Passed", 0, 3),
        ("I!N!Low", 12, 12),
        ("I!N!Returns", 0, 3),
        ("I!N!Stays", 13, 3),
    ] {
        let root = root.replace("PROPERTY", property);
        for strategy in strategies() {
            for compat in [false, true] {
                let expected = if compat { tlc } else { expected };
                let (code, row) = folder.check(&root, strategy.clone(), compat)?;
                assert!(
                    answered(&strategy, expected, code, &row),
                    "{property} tlc: {compat} {strategy:?}: {code} {row:?}"
                );
            }
        }
    }
    Ok(())
}

/// `WF` under instances that bind each variable to a variable is answered. It
/// is refused under an instance that binds a variable of the action to an
/// expression.
#[test]
fn fairness_of_a_nested_instance_agrees_with_tlc() -> Checked {
    let root = ROOT
        .replace("x[1]", "x")
        .replace("<<x + 1>>", "x + 1")
        .replace("<<0>>", "0")
        .replace("side <- y = 1", "side <- y");
    let middle = MIDDLE.replace("IF side THEN 1 ELSE 0", "side");
    let cases = ["I!N!Fair", "I!Passed", "I!Built"];
    let fair = cases.map(|case| (case, 0));
    agree_through("fair", &middle, &root, true, &fair)?;
    let free = |root: &str| root.replace(" /\\ WF_<<x, y>>(Next)", "");
    let unfair = cases.map(|case| (case, 13));
    agree_through("unfair", &middle, &free(&root), true, &unfair)?;
    let refused = cases.map(|case| (case, 3));
    agree("expression", ROOT, false, &refused)?;
    agree("free", &free(ROOT), false, &refused)
}

/// The root extends a module that one of its instances also instantiates, so
/// the module's variable and constant are the root's own in one place and
/// bound in the other.
#[test]
fn a_module_both_extended_and_instantiated_agrees_with_tlc() -> Checked {
    let folder = Folder::new("both")?;
    let base = "---- MODULE Base ----\nEXTENDS Naturals\nCONSTANT K\nVARIABLE a\n\
                Start == a \\in 0..K\nTurn == a' = 1 - a\nCap == [](a < K)\n\
                Whole == Start /\\ [][Turn]_a\n====\n";
    let layer = "---- MODULE Layer ----\nEXTENDS Naturals\nVARIABLE p\n\
                 L == INSTANCE Base WITH a <- p, K <- 2\nPassed == L!Whole\n====\n";
    std::fs::write(folder.0.join("Base.tla"), base)?;
    std::fs::write(folder.0.join("Layer.tla"), layer)?;
    std::fs::write(
        folder.0.join("Root.cfg"),
        "CONSTANT K = 1\nSPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    )?;
    let root = "---- MODULE Root ----\nEXTENDS Base\nM == INSTANCE Layer WITH p <- BOUND\n\
                Spec == Whole\nProp == PROPERTY\n====\n";
    for (bound, property, expected) in [
        ("1 - a", "M!L!Whole", 0),
        ("1 - a", "M!Passed", 0),
        ("a + 1", "M!Passed", 13),
        ("1 - a", "M!L!Cap", 0),
        ("a + 1", "M!L!Cap", 12),
        ("1 - a", "Cap", 12),
        ("1 - a", "Whole /\\ M!Passed", 0),
        ("1 - a", "Cap /\\ M!L!Cap", 12),
    ] {
        let root = root.replace("BOUND", bound).replace("PROPERTY", property);
        for strategy in strategies() {
            for compat in [false, true] {
                let (code, row) = folder.check(&root, strategy.clone(), compat)?;
                assert!(
                    code == expected && row.get("witness_strategy") != Some(&Json::from("core")),
                    "{bound}: {property} tlc: {compat} {strategy:?}: {code} {row:?}"
                );
            }
        }
    }
    Ok(())
}
