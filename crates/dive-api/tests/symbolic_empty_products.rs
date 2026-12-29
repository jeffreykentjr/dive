//! Membership in a product or record set without a member, with the TLC
//! profile: TLC compares the candidate with the factors before it answers.

use dive_api::symbolic::{self, CheckRequest, Outcome, PathReceipt, Status, Strategy};

type Checked<T = ()> = Result<T, Box<dyn std::error::Error>>;

struct Scratch(std::path::PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn statuses(invariant: &str, compat_tlc: bool) -> Checked<Vec<(Status, String)>> {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let folder = Scratch(std::env::temp_dir().join(format!(
        "dive-empty-products-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    )));
    std::fs::create_dir_all(&folder.0)?;
    let module = folder.0.join("M.tla");
    std::fs::write(
        &module,
        format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nTypeOK == x \\in 0..1\nInit == x = 0\nNext == x' = x\nInv == {invariant}\n====\n"
        ),
    )?;
    let config = module.with_extension("cfg");
    std::fs::write(&config, "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n")?;
    let mut found = Vec::new();
    for strategy in [
        Strategy::Symbolic,
        Strategy::compiled(1),
        Strategy::symbolic_path(vec![2], None, PathReceipt::default()),
    ] {
        let mut request = CheckRequest::new(module.clone(), config.clone(), strategy);
        request.compat_tlc = compat_tlc;
        let mut last = None;
        let outcome = symbolic::check(&request, &mut |row| last = Some(row.clone()))?;
        let Outcome::Done(status) = outcome else {
            return Err(format!("{invariant}: {outcome:?}").into());
        };
        found.push((status, format!("{last:?}")));
    }
    Ok(found)
}

/// TLC exits 75 on each of these.
#[test]
fn a_comparison_with_a_factor_of_an_empty_product_refuses_with_the_tlc_profile() -> Checked {
    for invariant in [
        r"<<x, 1>> \notin (({} \X {}) \X {1})",
        r"<<x, 1>> \notin (({1} \X {1}) \X {})",
        r#"<<x, 1>> \notin ({"a"} \X {})"#,
        r"<<<<x, 1>>, 1>> \notin ((({1} \X {}) \X {1}) \X {1})",
        r"LET P == ({} \X {}) \X {1} IN <<x, 1>> \notin P",
        r"[i \in 1..2 |-> x] \notin (({} \X {}) \X {1})",
        r"<<x, 1>> \notin (IF x = 0 THEN ({} \X {}) \X {1} ELSE {})",
        r"~({<<x, 1>>} \subseteq (({} \X {}) \X {1}))",
        r"{<<x, 1>>} \notin SUBSET (({} \X {}) \X {1})",
        r"{<<x, 1>>} \cap (({} \X {}) \X {1}) = {}",
        r"{<<x, 1>>} \ (({} \X {}) \X {1}) # {}",
        r"[f |-> x, g |-> 1] \notin [f : {} \X {}, g : {1}]",
        r"[i \in {1} |-> <<x, 1>>] \notin [{1} -> ({} \X {}) \X {1}]",
    ] {
        for (status, row) in statuses(invariant, true)? {
            assert_eq!(status, Status::Unsupported, "{invariant}: {row}");
        }
        for (status, row) in statuses(invariant, false)? {
            assert_eq!(status, Status::Success, "{invariant}: {row}");
        }
    }
    Ok(())
}

/// TLC reports success on each of these: it stops at the first component
/// outside its factor, or never compares one.
#[test]
fn a_candidate_that_tlc_decides_is_answered_in_both_profiles() -> Checked {
    for invariant in [
        r"<<<<x, 1>>, 1>> \notin (({} \X {}) \X {1})",
        r"<<x, 1>> \notin ({} \X ({} \X {}))",
        r"<<x + 5, x>> \notin ({1} \X ({} \X {}))",
        r"<<x>> \notin (({} \X {}) \X {1})",
        r"<<x, 1>> \notin ({0} \X {})",
        r"[f |-> x, h |-> 1] \notin [f : {} \X {}, g : {1}]",
        r"<<x, 1>> \notin (IF x = 1 THEN ({} \X {}) \X {1} ELSE {})",
    ] {
        for compat in [false, true] {
            for (status, row) in statuses(invariant, compat)? {
                assert_eq!(status, Status::Success, "{invariant}: {row}");
            }
        }
    }
    Ok(())
}
