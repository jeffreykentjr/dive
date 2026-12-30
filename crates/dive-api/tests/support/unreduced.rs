//! A model's configuration without its `SYMMETRY`, to compare a run that
//! declines the reduction (D-016) with the plain search.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// A temporary configuration file, removed when dropped.
pub struct Configuration(PathBuf);

impl Configuration {
    /// The file.
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Configuration {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// The configuration beside `spec` without its `SYMMETRY` line.
#[allow(clippy::expect_used, reason = "test fixtures")]
pub fn configuration(spec: &Path) -> Configuration {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let text = std::fs::read_to_string(spec.with_extension("cfg")).expect("configuration");
    let plain: Vec<&str> = text
        .lines()
        .filter(|line| !line.starts_with("SYMMETRY "))
        .collect();
    assert_eq!(
        plain.len() + 1,
        text.lines().count(),
        "one SYMMETRY line: {}",
        spec.display()
    );
    let file = std::env::temp_dir().join(format!(
        "dive-unreduced-{}-{}.cfg",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&file, plain.join("\n") + "\n").expect("configuration copy");
    Configuration(file)
}
