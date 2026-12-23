//! Spike S5 (throwaway): writes the bounded path query of a bound model as
//! SMT-LIB over the model's own state bits, one `check-sat` per obligation.
//!
//! The relation, the initial states and the invariants are the BDDs the
//! engine built; a diagram node becomes one `define-fun` over an `ite`.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;

use dive_bdd::{BddNode, Var};

use crate::bdd::{Bdd, Bit};
use crate::error::Error;
use crate::model::Cx;
use crate::search;

struct Script {
    text: String,
    nodes: HashMap<(String, String, String), String>,
    fresh: usize,
}

impl Script {
    fn constant(&mut self) -> String {
        self.fresh += 1;
        let name = format!("v{}", self.fresh);
        let _ = writeln!(self.text, "(declare-const {name} Bool)");
        name
    }

    fn define(&mut self, body: &str) -> String {
        self.fresh += 1;
        let name = format!("d{}", self.fresh);
        let _ = writeln!(self.text, "(define-fun {name} () Bool {body})");
        name
    }

    /// The term of `f` with each diagram variable read through `env`.
    fn term(
        &mut self,
        cx: &mut Cx<'_>,
        f: &Bdd,
        env: &HashMap<u32, String>,
        memo: &mut HashMap<Bdd, String>,
    ) -> Result<String, Error> {
        if let Some(name) = memo.get(f) {
            return Ok(name.clone());
        }
        let name = match cx.manager.node(f)? {
            BddNode::Terminal(value) => value.to_string(),
            BddNode::Inner { var, low, high } => {
                let low = self.term(cx, &low, env, memo)?;
                let high = self.term(cx, &high, env, memo)?;
                let test = env
                    .get(&var.index())
                    .cloned()
                    .ok_or_else(|| Error::Bug(format!("spike: unbound variable {}", var.index())))?;
                let key = (test, high, low);
                if let Some(name) = self.nodes.get(&key) {
                    name.clone()
                } else {
                    let (test, high, low) = &key;
                    let name = self.define(&format!("(ite {test} {high} {low})"));
                    self.nodes.insert(key, name.clone());
                    name
                }
            }
        };
        memo.insert(f.clone(), name.clone());
        Ok(name)
    }
}

/// Writes the query up to `length` transitions, and a manifest naming each
/// `check-sat` in order, into the directory `DIVE_SPIKE_SMT`.
pub(crate) fn export(cx: &mut Cx<'_>, length: u32) -> Result<(), Error> {
    let Ok(directory) = std::env::var("DIVE_SPIKE_SMT") else {
        return Ok(());
    };
    let width = cx.model.width;
    let actions = search::actions(cx)?;
    let initial = cx.model.initial.clone();
    let constraint = cx.model.constraint.clone();
    let invalid = cx.model.invalid_sources.clone();
    let mut bad: Vec<(String, Bdd)> = Vec::new();
    for (name, safe) in cx.model.properties.clone() {
        bad.push((format!("invariant {name}"), cx.manager.not(&safe)?));
    }
    if cx.model.doc.check_deadlock {
        let enabled = cx.manager.any(actions.iter().map(|(guard, _)| guard))?;
        let disabled = cx.manager.not(&enabled)?;
        bad.push(("deadlock".to_owned(), cx.manager.and(&constraint, &disabled)?));
    }
    for (reason, states) in cx.model.invariant_partials.clone().iter() {
        bad.push((format!("error {reason}"), states.clone()));
    }
    for (reason, states) in cx.model.action_partials.clone().iter() {
        bad.push((format!("error {reason}"), cx.manager.and(&constraint, states)?));
    }
    if !cx.manager.is_false(&invalid) {
        bad.push((
            "outside layout".to_owned(),
            cx.manager.and(&constraint, &invalid)?,
        ));
    }

    let mut script = Script {
        text: "(set-logic QF_UF)\n".to_owned(),
        nodes: HashMap::new(),
        fresh: 0,
    };
    let mut checks: Vec<String> = Vec::new();
    let mut state: Vec<String> = (0..width).map(|_| script.constant()).collect();
    let environment = |state: &[String]| -> HashMap<u32, String> {
        state
            .iter()
            .enumerate()
            .map(|(i, name)| (Bit(u32::try_from(i).unwrap_or(u32::MAX)).current().index(), name.clone()))
            .collect()
    };
    let mut env = environment(&state);
    let mut memo = HashMap::new();
    let term = script.term(cx, &initial, &env, &mut memo)?;
    let _ = writeln!(script.text, "(assert {term})");
    for depth in 0..=length {
        if depth > 0 {
            let next: Vec<String> = (0..width).map(|_| script.constant()).collect();
            let admitted = script.term(cx, &constraint, &env, &mut memo)?;
            let _ = writeln!(script.text, "(assert {admitted})");
            // Each action constrains only the bits it rewrites; a bit no
            // chosen action rewrites keeps its value. At most one action is
            // chosen (sequential counter), so the frame stays linear.
            let mut selected = Vec::new();
            let mut writers: Vec<Vec<String>> = vec![Vec::new(); state.len()];
            for (guard, parts) in &actions {
                let chosen = script.constant();
                let mut conjuncts = vec![script.term(cx, guard, &env, &mut memo)?];
                let mut current = state.clone();
                let mut written = BTreeSet::new();
                for part in parts.iter() {
                    let mut scope = environment(&current);
                    let mut primed: HashMap<Var, String> = HashMap::new();
                    for (from, _) in &part.rename {
                        let name = script.constant();
                        scope.insert(from.index(), name.clone());
                        primed.insert(*from, name);
                    }
                    let mut local = HashMap::new();
                    conjuncts.push(script.term(cx, &part.relation, &scope, &mut local)?);
                    for var in &part.quantify {
                        let (bit, _) = Bit::of(*var);
                        current[bit.0 as usize] = script.constant();
                        written.insert(bit.0 as usize);
                    }
                    for (from, to) in &part.rename {
                        let (bit, _) = Bit::of(*to);
                        current[bit.0 as usize] = primed[from].clone();
                        written.insert(bit.0 as usize);
                    }
                }
                for bit in written {
                    conjuncts.push(format!("(= {} {})", next[bit], current[bit]));
                    writers[bit].push(chosen.clone());
                }
                let body = format!("(and true {})", conjuncts.join(" "));
                let _ = writeln!(script.text, "(assert (=> {chosen} {body}))");
                selected.push(chosen);
            }
            let _ = writeln!(script.text, "(assert (or false {}))", selected.join(" "));
            let mut taken: Option<String> = None;
            for chosen in &selected {
                taken = Some(match taken {
                    None => chosen.clone(),
                    Some(before) => {
                        let _ = writeln!(script.text, "(assert (not (and {before} {chosen})))");
                        script.define(&format!("(or {before} {chosen})"))
                    }
                });
            }
            for (bit, by) in writers.iter().enumerate() {
                let _ = writeln!(
                    script.text,
                    "(assert (or (= {} {}) {} false))",
                    next[bit],
                    state[bit],
                    by.join(" ")
                );
            }
            state = next;
            env = environment(&state);
            memo = HashMap::new();
        }
        for (name, states) in &bad {
            // Only states that are expanded can leave the layout.
            if depth == length && name == "outside layout" {
                continue;
            }
            let term = script.term(cx, states, &env, &mut memo)?;
            let _ = writeln!(script.text, "(push 1)\n(assert {term})\n(check-sat)\n(pop 1)");
            checks.push(format!("{depth}\t{name}"));
        }
    }
    let term = script.term(cx, &constraint, &env, &mut memo)?;
    let _ = writeln!(script.text, "(push 1)\n(assert {term})\n(check-sat)\n(pop 1)");
    checks.push(format!("{length}\texecutions"));
    let fail = |error: std::io::Error| Error::Bug(format!("spike: {error}"));
    std::fs::write(format!("{directory}/query.smt2"), script.text).map_err(fail)?;
    std::fs::write(format!("{directory}/checks.tsv"), checks.join("\n") + "\n").map_err(fail)?;
    Ok(())
}
