//! Every format string the engine reads or writes, and the identity it signs
//! receipts with, in one place.
//!
//! The strings are the ones the Python engine uses today. A format changes
//! here and nowhere else.

use std::fmt::Write as _;
use std::sync::LazyLock;

use sha2::{Digest as _, Sha256};

/// The bound safety question ([`InputFormat::Safety`](crate::InputFormat)).
pub const INPUT: &str = "dive-symbolic-input-v3";
/// The orbit-proof question ([`InputFormat::OrbitProof`](crate::InputFormat)).
pub const ORBIT_INPUT: &str = "dive-orbit-proof-input-v2";
/// Rows of the symbolic, compiled and auto strategies.
pub const REPORT: &str = "dive-symbolic-report-v1";
/// Results of bounded paths and k-induction, separate from stored receipts.
pub const PATH_REPORT: &str = "dive-symbolic-path-report-v1";
/// Results of a symbolic SMT query.
pub const SMT_REPORT: &str = "dive-smt-report-v1";
/// A stop, failure or refusal without a strategy-specific report.
pub const TERMINAL_REPORT: &str = "dive-symbolic-terminal-report-v1";
/// Rows of a property proof.
pub const PROPERTY_PROOF: &str = "dive-property-proof-v1";
/// Rows of the occupancy strategy.
pub const OCCUPANCY_REPORT: &str = "dive-occupancy-report-v1";
/// The occupancy strategy's support predicate.
pub const OCCUPANCY_SUPPORT: &str = "dive-occupancy-support-v1";
/// Rows of finite induction.
pub const FINITE_INDUCTION_REPORT: &str = "dive-finite-induction-report-v1";
/// The finite-induction certificate.
pub const FINITE_INDUCTION_CERTIFICATE: &str = "dive-finite-induction-certificate-v1";
/// The receipt of a symbolic-path query, bound to the canonical digest of
/// the document ([`path::input_digest`](crate::path::input_digest)).
pub const PATH_RECEIPT: &str = "dive-symbolic-path-receipt-v2";
/// The receipt the Python preview wrote, bound to its exporter's bytes and
/// binary. Read, and verified by a full check ([`crate::path::bound_by`]).
pub const PATH_RECEIPT_V1: &str = "dive-symbolic-path-receipt-v1";
/// A transferred Boolean state predicate, as a node list.
pub const PREDICATE: &str = dive_bdd::PREDICATE_FORMAT;
/// The whole-values predicate.
pub const WHOLE_PREDICATE: &str = "dive-whole-values-predicate-v1";
/// The namespace of a closure receipt.
pub const CLOSURE_OBLIGATIONS: &str = "dive-closure-obligations-v1";
/// The named-induction certificate.
pub const NAMED_INDUCTION: &str = "source-named-induction-v1";
/// Rows of `source_obligations`.
pub const SOURCE_OBLIGATIONS: &str = "dive-source-obligations-v1";
/// The obligation cache file.
pub const OBLIGATION_CACHE: &str = "source-obligation-cache-v1";
/// The reachability replay fixture.
pub const REPLAY: &str = "dive-symbolic-replay-v1";
/// The trace document a counterexample candidate is written as.
pub const TRACE: &str = "dive-trace";
/// The version of [`TRACE`].
pub const TRACE_VERSION: u32 = 1;
/// The version of [`TRACE`] with a finite refutation of a temporal property.
pub const BAD_PREFIX_TRACE_VERSION: u32 = 7;

/// The covered sources this crate's [`IMPLEMENTATION`] is bound to: the
/// [`SOURCE_DIGEST`](crate::SOURCE_DIGEST) of each crate, computed at build
/// from its own package (ADR 0175). They are the decision diagrams, the IR
/// and this engine. `dive-api` binds the rest of what an artifact vouches
/// for (the evaluator, model and value crates and its own symbolic code)
/// into the proof key it hands this crate.
pub const SOURCES: &[(&str, &str)] = &[
    ("dive-bdd", dive_bdd::SOURCE_DIGEST),
    ("dive-ir", dive_ir::SOURCE_DIGEST),
    ("dive-symbolic", crate::SOURCE_DIGEST),
];

/// The checking implementation that receipts, seals and caches are bound to:
/// the crate version and the [`combined`] digest of [`SOURCES`]. A receipt,
/// seal or obligation cache records that this engine discharged some
/// obligations, and a later run trusts it only while the code that
/// discharged them is unchanged, so an artifact signed by another
/// implementation, a build with other sources or the Python engine does not
/// authenticate, and its obligations are discharged again.
pub static IMPLEMENTATION: LazyLock<String> = LazyLock::new(|| {
    format!(
        "dive-symbolic {} sources {}",
        env!("CARGO_PKG_VERSION"),
        combined(SOURCES)
    )
});

/// The lowercase hex SHA-256 of `bytes`, as receipts name source files.
///
/// ```
/// use dive_symbolic::formats::digest;
///
/// assert!(digest(b"").starts_with("e3b0c442"));
/// ```
#[must_use]
pub fn digest(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        let _ = write!(text, "{byte:02x}");
    }
    text
}

/// The digest of named source digests: the SHA-256 of one
/// `name digest` line per entry, in the order given, as lower-case hex.
///
/// ```
/// use dive_symbolic::formats::combined;
///
/// let one = combined(&[("a", "00"), ("b", "11")]);
/// assert_eq!(one.len(), 64);
/// assert_ne!(one, combined(&[("a", "00"), ("b", "12")]));
/// ```
#[must_use]
pub fn combined(digests: &[(&str, &str)]) -> String {
    let mut hash = Sha256::new();
    for (name, digest) in digests {
        hash.update(format!("{name} {digest}\n").as_bytes());
    }
    let mut text = String::with_capacity(64);
    for byte in hash.finalize() {
        // Writing to a String cannot fail.
        let _ = write!(text, "{byte:02x}");
    }
    text
}

/// The capabilities callers may probe for: the names the retired Python
/// worker's installation listed under `libexec/dive-symbolic/capabilities/`.
pub const CAPABILITIES: &[&str] = &["named-predicate-repair-v1"];

#[cfg(test)]
mod tests {
    #[test]
    fn predicate_format_is_the_node_list_of_dive_bdd() {
        assert_eq!(super::PREDICATE, "finite-state-predicate-v1");
    }

    #[test]
    fn the_implementation_names_the_version_and_the_sources() {
        assert_eq!(
            *super::IMPLEMENTATION,
            format!(
                "dive-symbolic {} sources {}",
                env!("CARGO_PKG_VERSION"),
                super::combined(super::SOURCES)
            )
        );
    }
}
