//! Saved proofs over a sequence of edits: safe, faulty, safe again, a safe
//! edit of an action, faulty, and faulty in an assigned value alone.
//!
//! The module is edited in place. At each step a fresh run must give the
//! answer of the pinned TLC, and every proof saved so far must agree with it:
//! it proves the safe revisions and never the faulty one. The safe edit
//! changes the transition, so a proof saved before it is not simply the same
//! question again. The last edit keeps every guard of the first revision, so an
//! answer kept for an action must depend on what the action assigns.

use std::path::{Path, PathBuf};

use dive_api::ExitConvention;
use dive_api::symbolic::{
    self, CheckRequest, ExitStatus, Mode, NamedInduction, ObligationRequest, Outcome, ProofKey,
    Revision, Status, Strategy,
};
use serde_json::Value;

use crate::symbolic_golden::{Checked, golden};

type Tried<T> = Result<T, Box<dyn std::error::Error>>;

/// A corpus and one of its models.
type Source = (&'static str, &'static str);

const COMMIT: &[Source] = &[
    ("symbolic-smt", "TCommit"),
    ("symbolic-smt", "TCommitMutant"),
    ("symbolic-proof-edits", "TCommitEdited"),
    ("symbolic-proof-edits", "TCommitAssigned"),
];
const WHOLE: &[Source] = &[
    ("symbolic-whole-proof", "WholeProof"),
    ("symbolic-whole-proof", "WholeProofBad"),
    ("symbolic-proof-edits", "WholeProofEdited"),
];
const SAFE: usize = 0;
const FAULTY: usize = 1;
const EDITED: usize = 2;
const ASSIGNED: usize = 3;
const STEPS: [usize; 6] = [SAFE, FAULTY, SAFE, EDITED, FAULTY, ASSIGNED];

fn is_safe(which: usize) -> bool {
    matches!(which, SAFE | EDITED)
}

/// The files of one sequence: a module edited in place and its proofs.
struct Edits {
    folder: PathBuf,
    sources: &'static [Source],
}

impl Edits {
    fn new(name: &str, sources: &'static [Source]) -> Tried<Self> {
        let folder =
            std::env::temp_dir().join(format!("dive-proof-edits-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&folder)?;
        Ok(Self { folder, sources })
    }

    fn path(&self, name: &str) -> PathBuf {
        self.folder.join(name)
    }

    /// The revisions in order. Not every sequence has the last one.
    fn steps(&self) -> impl Iterator<Item = (usize, usize)> {
        let known = self.sources.len();
        STEPS
            .into_iter()
            .filter(move |&which| which < known)
            .enumerate()
    }

    /// Writes revision `which` over the module and gives TLC's result for it.
    fn edit(&self, which: usize) -> Tried<Value> {
        let (corpus, name) = self.sources[which];
        let model = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
            "../../conformance/corpus/{corpus}/specifications/{name}/{name}"
        ));
        let text = std::fs::read_to_string(model.with_extension("tla"))?;
        let text = text.replacen(&format!("MODULE {name} "), "MODULE Model ", 1);
        assert!(text.contains("MODULE Model "), "{name}");
        std::fs::write(self.path("Model.tla"), text)?;
        std::fs::copy(model.with_extension("cfg"), self.path("Model.cfg"))?;
        let result = golden(corpus, name)?;
        let verdict = if is_safe(which) {
            "success"
        } else {
            "safety-violation"
        };
        assert_eq!(result["verdict"], verdict, "{name}");
        Ok(result)
    }
}

impl Drop for Edits {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.folder);
    }
}

/// A strategy that saves a proof with `--write-predicate`.
struct Route {
    strategy: Strategy,
    mode: Mode,
    /// Whether the saved file is signed for the relation it was made for.
    signed: bool,
    /// Whether a rejected file can be repaired in the same run.
    repairs: bool,
}

impl Route {
    /// The exit code and the row of one check.
    fn check(
        &self,
        edits: &Edits,
        verify: Option<&Path>,
        write: Option<&Path>,
    ) -> Tried<(u8, Value)> {
        let mut request = CheckRequest::new(
            edits.path("Model.tla"),
            edits.path("Model.cfg"),
            self.strategy.clone(),
        );
        if self.strategy != Strategy::FiniteInduction {
            request.type_invariant = Some("TypeOK".into());
        }
        request.mode = self.mode.clone();
        request.proof_key = ProofKey::Bytes([7; 32]);
        request.verify_predicate = verify.map(Path::to_path_buf);
        request.write_predicate = write.map(Path::to_path_buf);
        let mut rows = Vec::new();
        let outcome = symbolic::check(&request, &mut |row| rows.push(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("no answer: {outcome:?}").into());
        };
        let [row] = rows.as_slice() else {
            return Err(format!("expected one row: {rows:?}").into());
        };
        let mut exit = ExitStatus::default();
        exit.observe(row);
        let code = exit.code(status, ExitConvention::Tlc);
        Ok((code, serde_json::from_str(&row.dumps()?)?))
    }

    /// A run without a saved proof answers as TLC does.
    fn agrees_with_tlc(&self, code: u8, row: &Value, tlc: &Value) {
        assert_eq!(Value::from(code), tlc["exit_code"], "{row}");
        if tlc["verdict"] == "safety-violation" {
            assert_eq!(row["verdict"], "invariant-violation", "{row}");
            assert_eq!(row["ending"]["name"], tlc["violated_property"], "{row}");
            assert_eq!(row["depth"], tlc["trace"]["length"], "{row}");
            assert_eq!(row["trace_validated"], true, "{row}");
        } else if self.repairs {
            assert_eq!(row["proof"], "inductive-safety", "{row}");
        } else {
            assert_eq!(row["verdict"], "success", "{row}");
            let counts = &tlc["counts"];
            assert_eq!(row["distinct"], counts["distinct_states"], "{row}");
            assert_eq!(row["generated"], counts["states_generated"], "{row}");
            assert_eq!(row["depth"], counts["depth"], "{row}");
        }
    }

    /// The saved proof at `file` proves this revision exactly if it is safe.
    /// `own` says whether the proof was made for it.
    fn saved(&self, edits: &Edits, file: &Path, safe: bool, own: bool) -> Checked {
        let (code, row) = self.check(edits, Some(file), None)?;
        if !safe {
            assert_eq!(code, 3, "a saved proof of a faulty revision: {row}");
            assert_eq!(row["proof"], "inconclusive", "{row}");
            assert!(row["failed_obligation"].is_string(), "{row}");
            return Ok(());
        }
        assert_eq!(code, 0, "{row}");
        assert_eq!(row["proof"], "inductive-safety", "{row}");
        if self.signed {
            assert_eq!(row["authorized_closure"], own, "{row}");
        }
        if self.mode != Mode::Search {
            // The obligations of the unchanged actions stay discharged.
            let (reused, all) = (
                row["reused_obligations"].as_u64().ok_or("no reuse")?,
                row["transition_obligations"].as_u64().ok_or("no count")?,
            );
            assert!(reused > 0, "{row}");
            assert_eq!(reused == all, own, "{row}");
        }
        Ok(())
    }

    /// Checks and repairs `file` in one run. Gives the new file if one was
    /// written.
    fn repair(&self, edits: &Edits, file: &Path, new: PathBuf, tlc: &Value) -> Tried<PathBuf> {
        let (code, row) = self.check(edits, Some(file), Some(&new))?;
        let safe = tlc["verdict"] == "success";
        assert_eq!(new.exists(), safe, "{row}");
        if safe || self.mode != Mode::Search {
            self.agrees_with_tlc(code, &row, tlc);
        } else {
            // Finite induction does not search again for the violation.
            assert_eq!((code, &row["proof"]), (3, &"inconclusive".into()), "{row}");
        }
        Ok(new)
    }

    fn follow(&self, name: &str, sources: &'static [Source]) -> Checked {
        let edits = Edits::new(name, sources)?;
        // Each saved proof and the revision it was made for.
        let mut saved: Vec<(PathBuf, usize)> = Vec::new();
        for (step, which) in edits.steps() {
            let tlc = edits.edit(which)?;
            let safe = is_safe(which);
            let fresh = edits.path(&format!("fresh-{step}.json"));
            let (code, row) = self.check(&edits, None, Some(&fresh))?;
            self.agrees_with_tlc(code, &row, &tlc);
            assert_eq!(fresh.exists(), safe, "step {step}: {row}");
            for (file, made_for) in &saved {
                self.saved(&edits, file, safe, *made_for == which)?;
            }
            let mut newest = fresh;
            if self.repairs
                && let Some((file, _)) = saved.last()
            {
                let new = edits.path(&format!("repaired-{step}.json"));
                newest = self.repair(&edits, file, new, &tlc)?;
            }
            if safe {
                self.saved(&edits, &newest, true, true)?;
                saved.push((newest, which));
            }
        }
        Ok(())
    }
}

#[test]
fn a_reachable_predicate_follows_the_edits() -> Checked {
    Route {
        strategy: Strategy::Symbolic,
        mode: Mode::Search,
        signed: false,
        repairs: false,
    }
    .follow("predicate", COMMIT)
}

#[test]
fn a_whole_value_predicate_follows_the_edits() -> Checked {
    Route {
        strategy: Strategy::Symbolic,
        mode: Mode::Search,
        signed: true,
        repairs: false,
    }
    .follow("whole", WHOLE)
}

#[test]
fn an_occupancy_support_follows_the_edits() -> Checked {
    Route {
        strategy: Strategy::occupancy(None),
        mode: Mode::Search,
        signed: false,
        repairs: false,
    }
    .follow("occupancy", COMMIT)
}

#[test]
fn a_finite_certificate_follows_the_edits() -> Checked {
    Route {
        strategy: Strategy::FiniteInduction,
        mode: Mode::Search,
        signed: true,
        repairs: true,
    }
    .follow("finite", COMMIT)
}

#[test]
fn a_property_predicate_follows_the_edits() -> Checked {
    Route {
        strategy: Strategy::Symbolic,
        mode: Mode::PropertyProof {
            property: "Consistent".into(),
        },
        signed: false,
        repairs: true,
    }
    .follow("property", COMMIT)
}

/// A named certificate is bound to its source. The obligation cache is not:
/// it keeps the answers whose exact inputs return.
#[test]
fn a_named_certificate_and_its_cache_follow_the_edits() -> Checked {
    let edits = Edits::new("named", COMMIT)?;
    let mut request = ObligationRequest::new(Revision::new(
        edits.path("Model.tla"),
        edits.path("Model.cfg"),
    ));
    request.layout = Some("TypeOK".into());
    request.property = Some("Consistent".into());
    request.candidate = Some("Consistent".into());
    let mut cached = request.clone();
    cached.proof_key = ProofKey::Bytes([7; 32]);
    cached.obligation_cache = Some(edits.path("cache.json"));
    let prove = |proof: &NamedInduction| -> Tried<(Status, Value, Value)> {
        let (status, row) = symbolic::named_induction(proof);
        let mut row: Value = serde_json::from_str(&row.dumps()?)?;
        let reuse = row
            .as_object_mut()
            .and_then(|members| members.remove("reuse"))
            .unwrap_or_default();
        Ok((status, row, reuse))
    };
    let mut saved: Vec<(PathBuf, usize)> = Vec::new();
    for (step, which) in edits.steps() {
        edits.edit(which)?;
        let safe = is_safe(which);
        let certificate = edits.path(&format!("certificate-{step}.json"));
        let mut fresh = NamedInduction::new(request.clone());
        fresh.save = Some(certificate.clone());
        let (status, expected, _) = prove(&fresh)?;
        let wanted = if safe {
            Status::Success
        } else {
            Status::Unsupported
        };
        assert_eq!(status, wanted, "step {step}: {expected}");
        assert_eq!(certificate.exists(), safe, "step {step}: {expected}");

        let (status, row, reuse) = prove(&NamedInduction::new(cached.clone()))?;
        assert_eq!((status, &row), (wanted, &expected), "step {step}: {reuse}");
        if safe {
            let count = |names: [&str; 2]| -> u64 {
                names.iter().filter_map(|name| reuse[*name].as_u64()).sum()
            };
            let kept = count(["retained", "retained_groups"]);
            let checked = count(["discharged", "discharged_groups"]);
            assert_eq!(kept > 0, step > 0, "step {step}: {reuse}");
            assert_eq!(checked == 0, step == 2, "step {step}: {reuse}");
        }
        for (file, made_for) in &saved {
            let mut old = NamedInduction::new(cached.clone());
            old.verify = Some(file.clone());
            let (status, row, _) = prove(&old)?;
            if *made_for == which {
                assert_eq!((status, &row), (Status::Success, &expected));
            } else {
                assert_eq!(status, Status::Unsupported, "step {step}: {row}");
                assert_eq!(
                    row["reason"],
                    "certificate belongs to a different source or configuration"
                );
            }
        }
        if safe {
            saved.push((certificate, which));
        }
    }
    Ok(())
}
