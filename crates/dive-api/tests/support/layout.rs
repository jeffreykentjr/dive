//! Cargo does not discover this crate's test files (`autotests = false`), so
//! a file that no program lists would silently never run.
#![allow(clippy::expect_used, reason = "an unreadable test tree fails the test")]

#[test]
fn every_test_file_is_in_a_program() {
    let tests = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let read =
        |path: &std::path::Path| std::fs::read_to_string(path).expect("readable test source");
    let list = |directory: &std::path::Path| {
        std::fs::read_dir(directory)
            .expect("test directory")
            .map(|entry| entry.expect("directory entry").path())
            .collect::<Vec<_>>()
    };
    let entries = |directory: &std::path::Path| {
        let mut files = list(directory);
        files.retain(|path| path.extension().is_some_and(|e| e == "rs"));
        files
    };
    let programs: String = entries(&tests.join("groups"))
        .iter()
        .map(|path| read(path))
        .collect();
    let manifest = read(&tests.join("../Cargo.toml"));
    for file in entries(&tests) {
        let name = file.file_name().expect("file name").to_string_lossy();
        assert!(
            programs.contains(&format!("#[path = \"../{name}\"]")),
            "add tests/{name} to a program in tests/groups"
        );
    }
    // A directory with a `main.rs` is a test too, listed by that file.
    for directory in list(&tests) {
        if directory.join("main.rs").is_file() {
            let name = directory
                .file_name()
                .expect("directory name")
                .to_string_lossy();
            assert!(
                programs.contains(&format!("#[path = \"../{name}/main.rs\"]")),
                "add tests/{name}/main.rs to a program in tests/groups"
            );
        }
    }
    for program in entries(&tests.join("groups")) {
        let name = program.file_name().expect("file name").to_string_lossy();
        assert!(
            manifest.contains(&format!("path = \"tests/groups/{name}\"")),
            "add a [[test]] entry for tests/groups/{name}"
        );
    }
}
