//! A state predicate, a constraint or a `VIEW` that gets to a primed variable
//! through an action the configuration puts in place of an operator. No level
//! check sees it, and there is no successor to read. An exit code here is
//! TLC's unless a comment says otherwise.
#![allow(clippy::expect_used, reason = "test fixtures")]

use std::path::PathBuf;

use dive_api::{CheckRequest, ExitConvention, SimulateRequest, check_file, simulate_file};

/// How `P` applies `Op`: what is declared, what is defined, and the claim.
/// `h` counts from 0 to 2.
const PLACES: [(&str, &str, &str, &str); 7] = [
    ("directly", "CONSTANT Op(_)", "", "Op(h)"),
    ("in a definition", "CONSTANT Op(_)", "Q(k) == Op(k)", "Q(h)"),
    ("in a LET", "CONSTANT Op(_)", "", "(LET e == Op(h) IN e)"),
    (
        "as an argument",
        "CONSTANT Op(_)",
        "F(G(_), k) == G(k)",
        "F(Op, h)",
    ),
    (
        "in an instance",
        "CONSTANT Op(_)",
        "I == INSTANCE Asks WITH x <- h",
        "I!Ask",
    ),
    ("in place of a definition", "", "Op(k) == k = 1", "Op(h)"),
    (
        "in a recursive operator",
        "CONSTANT Op(_)",
        "RECURSIVE R(_)\nR(k) == IF k = 0 THEN Op(h) ELSE R(k - 1)",
        "R(1)",
    ),
];

/// What `Op(d)` is replaced by, and TLC's exit codes for the invariants `P`
/// and `~P`, for the constraints `P` and `~P`, and for a `VIEW` of `P`.
const REPLACEMENTS: [(&str, [u8; 5]); 7] = [
    // The prime is read in the second state.
    (r"d = 1 /\ h' = 5", [12, 76, 0, 75, 75]),
    (r"d = 1 /\ UNCHANGED h", [12, 76, 0, 75, 75]),
    (r"d = 1 /\ [h' = 5]_h", [12, 76, 0, 75, 75]),
    (r"d = 1 /\ \E k \in 0..2 : h' = k", [12, 76, 0, 75, 75]),
    // It is never read.
    (r"d = 7 /\ h' = 5", [12, 0, 0, 0, 0]),
    // `ENABLED` looks for a successor of its own.
    (r"d = 1 /\ ENABLED (h' = 5)", [12, 12, 0, 0, 0]),
    (r"d = 1 /\ h = 1", [12, 12, 0, 0, 0]),
];

const ROLES: [(&str, &str, &str); 5] = [
    ("INVARIANT", "", ""),
    ("INVARIANT", "~", ""),
    ("CONSTRAINT", "", ""),
    ("CONSTRAINT", "~", ""),
    ("VIEW", "<<h, ", ">>"),
];

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "dive-configured-next-state-{name}-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&path).expect("folder");
        std::fs::write(
            path.join("Asks.tla"),
            "---- MODULE Asks ----\nVARIABLE x\nCONSTANT Op(_)\nAsk == Op(x)\n====\n",
        )
        .expect("Asks");
        Self(path)
    }

    fn write(&self, place: (&str, &str, &str), replacement: &str, role: (&str, &str, &str)) {
        let (declared, defined, claim) = place;
        let (role, before, after) = role;
        std::fs::write(
            self.0.join("Model.tla"),
            format!(
                "---- MODULE Model ----\nEXTENDS Integers\n{declared}\nVARIABLE h\n\
                 Impl(d) == {replacement}\n{defined}\n\
                 Init == h = 0\nNext == h < 2 /\\ h' = h + 1\n\
                 P == {before}{claim}{after}\n====\n"
            ),
        )
        .expect("model");
        std::fs::write(
            self.0.join("Model.cfg"),
            format!("CONSTANT Op <- Impl\nINIT Init\nNEXT Next\n{role} P\nCHECK_DEADLOCK FALSE\n"),
        )
        .expect("configuration");
    }

    fn check(&self, workers: usize, compat_tlc: bool) -> u8 {
        check_file(&CheckRequest {
            file: self.0.join("Model.tla"),
            config: Some(self.0.join("Model.cfg")),
            workers: Some(workers),
            compat_tlc,
            ..CheckRequest::default()
        })
        .expect("check")
        .exit_code_for(ExitConvention::Tlc)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn a_state_role_does_not_read_a_successor_through_a_replacement() {
    let folder = Folder::new("check");
    for (place, declared, defined, claim) in PLACES {
        for (replacement, exits) in REPLACEMENTS {
            for (role, tlc) in ROLES.into_iter().zip(exits) {
                // Core refuses an `ENABLED` in what replaces a constant.
                let refused = replacement.contains("ENABLED") && !declared.is_empty();
                let expected = if refused { 3 } else { tlc };
                folder.write((declared, defined, claim), replacement, role);
                for (workers, compat_tlc) in [(1, false), (4, false), (1, true), (4, true)] {
                    assert_eq!(
                        folder.check(workers, compat_tlc),
                        expected,
                        "{role:?} {place}: {replacement}, {workers} workers, {compat_tlc}"
                    );
                }
            }
        }
    }
}

/// An instance that applies `Op` to constants only, while what replaces it
/// reads the state. The claim is a formula of the state, not a constant
/// (#3132).
#[test]
fn a_constant_application_in_an_instance_reads_the_state() {
    let folder = Folder::new("constant");
    std::fs::write(
        folder.0.join("Outer.tla"),
        "---- MODULE Outer ----\nVARIABLE x\nCONSTANT Op(_)\nJ == INSTANCE Calls\n====\n",
    )
    .expect("Outer");
    for (holds, called) in [(false, "Op(1)"), (true, "~Op(1)")] {
        std::fs::write(
            folder.0.join("Calls.tla"),
            format!(
                "---- MODULE Calls ----\nVARIABLE x\nCONSTANT Op(_)\nCalled == {called}\n====\n"
            ),
        )
        .expect("Calls");
        for (defined, claim) in [
            ("I == INSTANCE Calls WITH x <- h", "I!Called"),
            ("I == INSTANCE Outer WITH x <- h", "I!J!Called"),
        ] {
            for (role, before, tlc) in [
                ("INVARIANT", "", if holds { 0 } else { 12 }),
                ("INVARIANT", "~", if holds { 12 } else { 0 }),
                ("CONSTRAINT", "", 0),
                ("CONSTRAINT", "~", 0),
            ] {
                let place = ("CONSTANT Op(_)", defined, claim);
                folder.write(place, r"d = 2 /\ h < 5", (role, before, ""));
                for (workers, compat_tlc) in [(1, false), (4, false), (1, true), (4, true)] {
                    assert_eq!(
                        folder.check(workers, compat_tlc),
                        tlc,
                        "{role} {before}{claim}, {called}, {workers} workers, {compat_tlc}"
                    );
                }
            }
        }
    }
}

/// Conjuncts that can get to the prime beside conjuncts that cannot, in steps
/// that change what one of them reads and leave the other's variables alone.
#[test]
fn a_conjunct_beside_a_replacement_keeps_the_result() {
    let folder = Folder::new("conjuncts");
    for (place, declared, defined, claim) in PLACES {
        for (invariant, expected) in [
            (format!(r"g < 4 /\ ({claim} \/ h < 9)"), 76),
            (format!(r"g < 4 /\ (h < 9 \/ {claim})"), 0),
            (format!(r"(h < 1 \/ {claim}) /\ g < 4"), 76),
            (format!(r"g < 4 /\ ~{claim} /\ h < 9"), 76),
            (format!(r"g # 3 /\ (h < 9 \/ {claim})"), 12),
            (format!(r"(h < 9 \/ {claim}) /\ g # 3"), 12),
            (format!(r"g < 4 /\ (g < 3 \/ h < 1 \/ {claim})"), 76),
        ] {
            std::fs::write(
                folder.0.join("Model.tla"),
                format!(
                    "---- MODULE Model ----\nEXTENDS Integers\n{declared}\nVARIABLES h, g\n\
                     Impl(d) == d = 1 /\\ h' = 5\n{defined}\n\
                     Init == h = 0 /\\ g = 0\n\
                     Next == (h < 2 /\\ h' = h + 1 /\\ g' = g) \\/ (g' = (g + 1) % 4 /\\ h' = h)\n\
                     P == {invariant}\n====\n"
                ),
            )
            .expect("model");
            std::fs::write(
                folder.0.join("Model.cfg"),
                "CONSTANT Op <- Impl\nINIT Init\nNEXT Next\nINVARIANT P\nCHECK_DEADLOCK FALSE\n",
            )
            .expect("configuration");
            for (workers, compat_tlc) in [(1, false), (4, false), (1, true), (4, true)] {
                assert_eq!(
                    folder.check(workers, compat_tlc),
                    expected,
                    "{invariant} {place}, {workers} workers, {compat_tlc}"
                );
            }
        }
    }
}

/// A sampled trace evaluates the same roles.
#[test]
fn a_sample_does_not_read_a_successor_through_a_replacement() {
    let folder = Folder::new("sample");
    for (place, declared, defined, claim) in PLACES {
        for (role, expected) in [
            (("INVARIANT", "", ""), 12),
            (("INVARIANT", "~", ""), 76),
            // TLC exits with 151.
            (("CONSTRAINT", "~", ""), 255),
        ] {
            folder.write((declared, defined, claim), r"d = 1 /\ h' = 5", role);
            for compat_tlc in [false, true] {
                let mut request = SimulateRequest::default();
                request.file = folder.0.join("Model.tla");
                request.compat_tlc = compat_tlc;
                request.seed = Some(1);
                request.depth = Some(5);
                request.traces = 20;
                let report = simulate_file(&request).expect("sample");
                assert_eq!(
                    report.exit_code_for(ExitConvention::Tlc),
                    expected,
                    "{role:?} {place} {compat_tlc}"
                );
            }
        }
    }
}
