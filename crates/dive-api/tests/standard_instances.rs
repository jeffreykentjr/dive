//! Standard definitions read through an instance. Each claim is checked with
//! its opposite, in both profiles, by Core and by the symbolic strategies.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::symbolic::{self, Json, Strategy};
use dive_api::{CheckRequest, ExitConvention, check_file};

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "dive-standard-instances-{name}-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&path).expect("folder");
        for (module, text) in [
            ("Y", "EXTENDS Integers, Sequences\nVARIABLE x"),
            ("Z", "VARIABLE x\nJ == INSTANCE Naturals"),
        ] {
            std::fs::write(
                path.join(format!("{module}.tla")),
                format!("---- MODULE {module} ----\n{text}\n====\n"),
            )
            .expect("module");
        }
        Self(path)
    }

    /// `n` counts from 0 to 2. `constant` is a line of the configuration.
    fn write(&self, claim: &str, role: &str, constant: &str) {
        std::fs::write(
            self.0.join("Model.tla"),
            format!(
                "---- MODULE Model ----\nEXTENDS Integers, Sequences\nVARIABLE n\nS == 0..1\n\
                 Top == INSTANCE Naturals\nA(x) == INSTANCE Y\n\
                 Init == n = 0\nNext == n < 2 /\\ n' = n + 1\n\
                 Spec == Init /\\ [][Next]_n\nP == {claim}\n====\n"
            ),
        )
        .expect("model");
        std::fs::write(
            self.0.join("Model.cfg"),
            format!("{constant}\nSPECIFICATION Spec\n{role} P\nCHECK_DEADLOCK FALSE\n"),
        )
        .expect("configuration");
    }

    fn core(&self, compat_tlc: bool) -> u8 {
        check_file(&CheckRequest {
            file: self.0.join("Model.tla"),
            config: Some(self.0.join("Model.cfg")),
            workers: Some(1),
            compat_tlc,
            ..CheckRequest::default()
        })
        .expect("check")
        .exit_code_for(ExitConvention::Tlc)
    }

    /// The verdict of each symbolic strategy.
    fn symbolic(&self, compat_tlc: bool) -> [String; 2] {
        [Strategy::Symbolic, Strategy::compiled(1)].map(|strategy| {
            let mut request = symbolic::CheckRequest::new(
                self.0.join("Model.tla"),
                self.0.join("Model.cfg"),
                strategy,
            );
            request.compat_tlc = compat_tlc;
            let mut rows = Vec::new();
            symbolic::check(&request, &mut |row| rows.push(row.clone())).expect("symbolic");
            rows.pop()
                .and_then(|row| row.get("verdict").and_then(Json::as_str).map(str::to_owned))
                .expect("verdict")
        })
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Places in which an instance of a standard module is written in a `LET`.
/// `{}` stands for a claim about its `Nat`, as `I!Nat`.
const LETS: [(&str, &str); 6] = [
    ("I!Nat", "LET I == INSTANCE Naturals IN {}"),
    (
        "I!Nat",
        "LET k == n IN LET I == INSTANCE Integers IN k = n /\\ {}",
    ),
    ("I!Nat", "LET I == INSTANCE Y WITH x <- n IN {}"),
    ("I!J!Nat", "LET I == INSTANCE Z WITH x <- n IN {}"),
    (
        "I!Nat",
        "\\A k \\in {n} : LET I == INSTANCE Naturals IN k = n /\\ {}",
    ),
    ("I!Int", "LET I == INSTANCE Integers IN {}"),
];

/// True of the natural numbers and of the integers, and false of `{ }`, which
/// is the body the standard modules give `Nat` and `Int` and what TLC reads.
const ABOUT_NAT: [&str; 4] = [
    "n \\in NAT",
    "{q \\in 0..2 : q \\in NAT} = 0..2",
    "0..n \\subseteq NAT",
    "[q \\in {1} |-> n] \\in [{1} -> NAT]",
];

#[test]
fn nat_of_an_instance_in_a_let_is_the_natural_numbers() {
    let folder = Folder::new("let");
    for constant in ["", "CONSTANT Nat <- S"] {
        for (nat, place) in LETS {
            for about in ABOUT_NAT {
                for (holds, not) in [(true, ""), (false, "~")] {
                    let claim =
                        place.replace("{}", &format!("{not}({})", about.replace("NAT", nat)));
                    for (role, claim, violated) in [
                        ("INVARIANT", claim.clone(), 12),
                        ("PROPERTY", format!("[][{claim}]_n"), 13),
                    ] {
                        folder.write(&claim, role, constant);
                        let context = format!("{constant} {role} {claim}");
                        for compat in [false, true] {
                            // `--compat=tlc` keeps the empty set.
                            let success = holds != compat;
                            let exit = if success { 0 } else { violated };
                            assert_eq!(folder.core(compat), exit, "{context} {compat}");
                            for verdict in folder.symbolic(compat) {
                                assert!(
                                    verdict == "unsupported" || (verdict == "success") == success,
                                    "{context} {compat} {verdict}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The symbolic strategies do answer.
#[test]
fn the_symbolic_strategies_read_nat_of_an_instance_in_a_let() {
    let folder = Folder::new("let-symbolic");
    for (not, default, compat) in [
        ("", "success", "invariant-violation"),
        ("~", "invariant-violation", "success"),
    ] {
        folder.write(
            &format!("LET I == INSTANCE Naturals IN {not}(n \\in I!Nat)"),
            "INVARIANT",
            "",
        );
        assert_eq!(folder.symbolic(false), [default; 2]);
        assert_eq!(folder.symbolic(true), [compat; 2]);
    }
}

/// How an instance with a parameter is written, and its name applied.
const PARAMETERS: [(&str, &str); 3] = [
    ("A(n)", "{}"),
    ("I(n)", "LET I(x) == INSTANCE Y IN {}"),
    ("I(7)", "LET I(y) == INSTANCE Y WITH x <- y IN {}"),
];

/// True claims about the operators of an instance `I` of `Y`.
const OPERATORS: [&str; 10] = [
    "I!<(n, 3)",
    "I!+(n, 1) = n + 1",
    "I!-(n, 1) = n - 1",
    "I!..(0, n) = 0..n",
    "I!-.(n) = 0 - n",
    "n \\in I!Nat",
    "0 - n \\in I!Int",
    "I!Len(<<n, n>>) = 2",
    "I!Append(<<n>>, 1) = <<n, 1>>",
    "<<n>> \\in I!Seq({n})",
];

/// TLC passes the instance's argument to its own operator and exits with 75
/// on each of these.
#[test]
fn an_operator_of_an_instance_with_a_parameter_gets_its_own_arguments() {
    let folder = Folder::new("parameter");
    for constant in ["", "CONSTANT Nat <- S"] {
        for (name, place) in PARAMETERS {
            for operator in OPERATORS {
                for (not, exit) in [("", 0), ("~", 12)] {
                    let about = operator.replace("I!", &format!("{name}!"));
                    let claim = place.replace("{}", &format!("{not}({about})"));
                    folder.write(&claim, "INVARIANT", constant);
                    assert_eq!(folder.core(false), exit, "{constant} {claim}");
                    assert_eq!(folder.core(true), 3, "{constant} {claim}");
                    for verdict in folder.symbolic(false) {
                        assert!(
                            verdict == "unsupported" || (verdict == "success") == (exit == 0),
                            "{constant} {claim} {verdict}"
                        );
                    }
                    assert_eq!(folder.symbolic(true), ["unsupported"; 2], "{claim}");
                }
            }
        }
    }
}

/// An operator passed on takes the instance's argument first, so it stays
/// refused.
#[test]
fn an_operator_of_an_instance_with_a_parameter_is_refused_where_it_is_passed_on() {
    let folder = Folder::new("passed-on");
    for not in ["", "~"] {
        let claim = format!("LET F(G(_, _)) == G(n, <<n>>) IN {not}(F(A!Len) = 1)");
        folder.write(&claim, "INVARIANT", "");
        for compat in [false, true] {
            assert_eq!(folder.core(compat), 3, "{claim} {compat}");
        }
    }
}
