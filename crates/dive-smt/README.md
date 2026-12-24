# dive-smt

The SMT backend of dive's symbolic checker: it writes solver scripts and reads solver answers, and runs no solver itself.

This crate is part of [dive](https://github.com/jeffreykentjr/dive), a native Rust
TLA+ toolchain whose model checker reports the same results as TLC. Most users
want the `dive-cli` command-line tool or the `dive-api` library.
API documentation is on [docs.rs](https://docs.rs/dive-smt).
