//! An operand of a set too large to build is evaluated once, so that an
//! effect in it (`TLCSet`) happens once, or the question is refused.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn an_effect_in_an_operand_is_not_repeated() -> Result<(), Box<dyn std::error::Error>> {
    let counted = "(IF TLCSet(1, TLCGet(1) + 1) THEN 1..9 ELSE {})";
    let functions = format!("[1..9 -> {counted}]");
    let few = "(IF TLCSet(1, TLCGet(1) + 1) THEN {[i \\in 1..9 |-> 1]} ELSE {})";
    for (name, question) in [
        (
            "exists",
            format!(r"\E f \in {{f \in {functions} : TRUE}} : TRUE"),
        ),
        ("exists-set", format!(r"\E f \in {functions} : TRUE")),
        (
            "two",
            format!(r"\E i \in {counted}, f \in [1..9 -> 1..9] : TRUE"),
        ),
        (
            "choose",
            format!(r"(CHOOSE f \in {functions} : TRUE)[1] = 1"),
        ),
        ("empty", format!(r"{{f \in {functions} : TRUE}} # {{}}")),
        ("equal", format!(r"{{f \in [1..9 -> 1..9] : TRUE}} # {few}")),
        (
            "finite",
            format!(r"IsFiniteSet({{f \in {functions} : TRUE}})"),
        ),
        (
            "part",
            format!(r"{few} \subseteq {{f \in [1..9 -> 1..9] : TRUE}}"),
        ),
        (
            "whole",
            format!(r"~({{f \in {functions} : TRUE}} \subseteq {{}})"),
        ),
        (
            "within",
            format!(r"~({{f \in [1..9 -> 1..9] : TRUE}} \subseteq {few})"),
        ),
        (
            "cap",
            format!(r"({few} \cap {{f \in [1..9 -> 1..9] : TRUE}}) # {{}}"),
        ),
        (
            "member",
            format!(r"[i \in 1..9 |-> 1] \in {{f \in {functions} : TRUE}}"),
        ),
    ] {
        for compat in ["dive", "tlc"] {
            let folder = Folder(std::env::temp_dir().join(format!(
                "dive-large-set-effects-{name}-{compat}-{}",
                std::process::id()
            )));
            fs::create_dir_all(&folder.0)?;
            fs::write(
                folder.0.join("M.tla"),
                format!(
                    "---- MODULE M ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLE x\n\
                     Init == x = 0\nNext == UNCHANGED x\n\
                     Inv == TLCSet(1, 0) /\\ ({question}) /\\ TLCGet(1) = 1\n====\n"
                ),
            )?;
            fs::write(
                folder.0.join("M.cfg"),
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            )?;
            let mut dive = Command::new(env!("CARGO_BIN_EXE_dive"));
            dive.current_dir(&folder.0).env_remove("DIVE_COMPAT");
            if compat == "tlc" {
                dive.env("DIVE_COMPAT", "tlc");
            }
            let output = dive.args(["check", "M.tla", "--workers=1"]).output()?;
            assert!(
                matches!(output.status.code(), Some(0 | 3)),
                "{name}, {compat}: {output:?}"
            );
        }
    }
    Ok(())
}
