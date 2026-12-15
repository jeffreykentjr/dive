//! Computes `SOURCE_DIGEST`: the SHA-256 of this package's covered sources
//! (ADR 0175).
//!
//! The digest covers the files under [`ROOTS`], relative to the package
//! directory, so a build from the repository and a build of the published
//! package compute the same value. Each file contributes its relative path,
//! with `/` separators, and its bytes, in path order. Every covered crate
//! carries this file unchanged except for [`ROOTS`];
//! `crates/dive-symbolic/tests/formats.rs` checks that.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use sha2::{Digest as _, Sha256};

/// The covered sources: files, or directories covered with every file below.
pub(crate) const ROOTS: &[&str] = &["src/symbolic.rs", "src/symbolic"];

fn main() {
    let package = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap_or_default());
    let mut files = Vec::new();
    for root in ROOTS {
        println!("cargo::rerun-if-changed={root}");
        if let Err(error) = collect(&package, Path::new(root), &mut files) {
            println!("cargo::error=cannot read the covered source {root}: {error}");
            return;
        }
    }
    let mut entries = Vec::with_capacity(files.len());
    for file in files {
        match std::fs::read(package.join(&file)) {
            Ok(bytes) => entries.push((relative(&file), bytes)),
            Err(error) => {
                println!("cargo::error=cannot read {}: {error}", file.display());
                return;
            }
        }
    }
    println!(
        "cargo::rustc-env=DIVE_SOURCE_DIGEST={}",
        digest(&mut entries)
    );
}

/// The files at or below `path`, relative to `package`.
pub(crate) fn collect(package: &Path, path: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    let full = package.join(path);
    if full.is_dir() {
        for entry in std::fs::read_dir(full)? {
            collect(package, &path.join(entry?.file_name()), out)?;
        }
    } else {
        out.push(path.to_owned());
    }
    Ok(())
}

/// `path` with `/` separators, whatever the platform's.
pub(crate) fn relative(path: &Path) -> String {
    let parts: Vec<_> = path
        .components()
        .map(|part| part.as_os_str().to_string_lossy())
        .collect();
    parts.join("/")
}

/// The digest of `(relative path, bytes)` entries: SHA-256 over each path
/// and its bytes, both length-prefixed, in path order, as lower-case hex.
pub(crate) fn digest(entries: &mut [(String, Vec<u8>)]) -> String {
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut hash = Sha256::new();
    for (path, bytes) in entries.iter() {
        for part in [path.as_bytes(), bytes.as_slice()] {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        }
    }
    let mut text = String::with_capacity(64);
    for byte in hash.finalize() {
        // Writing to a String cannot fail.
        let _ = write!(text, "{byte:02x}");
    }
    text
}
