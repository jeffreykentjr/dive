//! Targeted shapes for routes the general generator does not reach: model
//! values inside set keys under `SYMMETRY`, the whole-values route with tuple
//! patterns, and property proofs over partial invariants under a
//! `CONSTRAINT`.

use std::fmt::Write as _;

use crate::generate::{Model, Random};

fn pick<'a>(random: &mut Random, items: &[&'a str]) -> &'a str {
    items[random.below(items.len())]
}

/// Some of `items`, at least one.
fn some(random: &mut Random, items: Vec<String>) -> Vec<String> {
    let first = random.below(items.len());
    items
        .into_iter()
        .enumerate()
        .filter(|(index, _)| *index == first || random.chance(40))
        .map(|(_, item)| item)
        .collect()
}

fn disjunction(items: &[String]) -> String {
    let mut text = String::new();
    for item in items {
        let _ = writeln!(text, "    \\/ {item}");
    }
    text
}

/// An action that assigns `assigned` and leaves the other variables.
fn action(prefix: &str, assigned: &[(&str, String)], variables: &[&str]) -> String {
    let mut parts = Vec::new();
    if !prefix.is_empty() {
        parts.push(prefix.to_owned());
    }
    for (variable, value) in assigned {
        parts.push(format!("{variable}' {value}"));
    }
    let rest: Vec<&str> = variables
        .iter()
        .filter(|v| !assigned.iter().any(|(name, _)| name == *v))
        .copied()
        .collect();
    if !rest.is_empty() {
        parts.push(format!("UNCHANGED <<{}>>", rest.join(", ")));
    }
    format!("({})", parts.join(" /\\ "))
}

/// Sets of values that hold model values, mostly under `SYMMETRY`.
#[allow(clippy::too_many_lines, reason = "one model, part by part")]
pub fn family(seed: u64, mut random: Random) -> Model {
    let r = &mut random;
    let name = format!("Gen{seed}");
    let wrap = pick(
        r,
        &["{s}", "{s}", "{{s}}", "<<s, 1>>", "[a |-> s]", "<<{s}, 1>>"],
    );
    let member = r.chance(50);
    let table = r.chance(40);
    let flags = r.chance(50);
    let keyed = r.chance(30);
    let mut variables = vec!["x"];
    let mut types = vec!["x \\in SUBSET Fam"];
    let mut init =
        vec![pick(r, &["x = {}", "x = {}", "x = Fam", "x = {W(s) : s \\in P}"]).to_owned()];
    if member {
        variables.push("y");
        types.push("y \\in Fam");
        init.push("y \\in Fam".to_owned());
    }
    if table {
        variables.push("f");
        types.push("f \\in [P -> SUBSET Fam]");
        init.push("f = [s \\in P |-> {}]".to_owned());
    }
    if flags {
        variables.push("h");
        types.push("h \\in [P -> BOOLEAN]");
        init.push("h = [s \\in P |-> FALSE]".to_owned());
    }
    if keyed {
        variables.push("g");
        types.push("g \\in [Fam -> 0..1]");
        init.push("g = [m \\in Fam |-> 0]".to_owned());
    }
    // A model value held as a scalar, beside disjuncts with no effect.
    let idle = flags && r.chance(30);
    if idle {
        variables.push("z");
        types.push("z \\in P");
        init.push("z \\in P".to_owned());
    }
    let v = variables.clone();
    let some_s = |body: String| format!("\\E s \\in P : {body}");
    let mut actions = vec![
        some_s(action("", &[("x", "= x \\cup {W(s)}".to_owned())], &v)),
        some_s(action(
            "W(s) \\in x",
            &[("x", "= x \\ {W(s)}".to_owned())],
            &v,
        )),
    ];
    if member {
        actions.push(some_s(action("", &[("y", "= W(s)".to_owned())], &v)));
        actions.push(action("", &[("y", "\\in Fam".to_owned())], &v));
        actions.push(format!(
            "\\E m \\in x : {}",
            action("", &[("y", "= m".to_owned())], &v)
        ));
        actions.push(action(
            "y \\notin x",
            &[("x", "= x \\cup {y}".to_owned())],
            &v,
        ));
    }
    if table {
        actions.push(format!(
            "\\E s, t \\in P : {}",
            action(
                "",
                &[("f", "= [f EXCEPT ![s] = @ \\cup {W(t)}]".to_owned())],
                &v
            )
        ));
        actions.push(action("", &[("f", "= [s \\in P |-> x]".to_owned())], &v));
        actions.push(some_s(action("", &[("x", "= f[s]".to_owned())], &v)));
    }
    if keyed {
        actions.push(some_s(action(
            "",
            &[("g", "= [g EXCEPT ![W(s)] = 1 - @]".to_owned())],
            &v,
        )));
        actions.push(action(
            "",
            &[(
                "g",
                "= [m \\in Fam |-> IF m \\in x THEN 1 ELSE 0]".to_owned(),
            )],
            &v,
        ));
        actions.push(format!(
            "\\E m \\in Fam : {}",
            action("g[m] = 1", &[("x", "= x \\cup {m}".to_owned())], &v)
        ));
    }
    if flags {
        actions.push(some_s(action(
            "",
            &[("h", "= [h EXCEPT ![s] = ~@]".to_owned())],
            &v,
        )));
        // Disjuncts with no effect whose guards depend on the state.
        actions.push(some_s(action("h[s]", &[], &v)));
        actions.push(action("(\\A s \\in P : ~h[s])", &[], &v));
    }
    actions.push(some_s(action("W(s) \\in x", &[], &v)));
    actions.push(action("x = {}", &[], &v));
    let mut actions = some(r, actions);
    if idle {
        actions = vec![
            some_s(action(
                "",
                &[("h", "= [h EXCEPT ![s] = ~@]".to_owned())],
                &v,
            )),
            some_s(action("h[s]", &[], &v)),
            action("(\\A s \\in P : ~h[s])", &[], &v),
        ];
    }
    let mut invariants = vec![
        "x = x".to_owned(),
        "Cardinality(x) <= 2".to_owned(),
        "x # Fam".to_owned(),
        "\\A s \\in P : W(s) \\in x => x # {W(s)}".to_owned(),
    ];
    if member {
        invariants.push("y \\in x \\/ Cardinality(x) < 2".to_owned());
    }
    if keyed {
        invariants.push("\\E m \\in Fam : g[m] = 0".to_owned());
    }
    if table {
        invariants.push("\\A s \\in P : f[s] # Fam".to_owned());
    }
    let invariant = invariants[r.below(invariants.len())].clone();
    let module = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets, TLC\nCONSTANT P\n\
         VARIABLES {}\nPerms == Permutations(P)\nW(s) == {wrap}\nFam == {{W(s) : s \\in P}}\n\
         TypeOK == {}\nInit == {}\nNext ==\n{}Inv == {invariant}\n====\n",
        variables.join(", "),
        types.join(" /\\ "),
        init.join(" /\\ "),
        disjunction(&actions),
    );
    let mut config =
        "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n"
            .to_owned();
    if r.chance(75) {
        config.push_str("SYMMETRY Perms\n");
    }
    if r.chance(50) {
        config.push_str("CHECK_DEADLOCK FALSE\n");
    }
    Model {
        shape: "family",
        name,
        module,
        config,
    }
}

/// Records updated as whole values, without constants and only in the forms
/// the whole-values route reads (no arithmetic, intervals or `IF`), with tuple
/// patterns, some of them over values that are not tuples.
#[allow(clippy::too_many_lines, reason = "one model, part by part")]
pub fn whole(seed: u64, mut random: Random) -> Model {
    let r = &mut random;
    let name = format!("Gen{seed}");
    let v = ["r", "x", "y"];
    let pattern = |r: &mut Random| {
        let (binder, domain, a, b) = match r.below(8) {
            0..=2 => ("<<v, w>>", "{<<0, \"u\">>, <<1, \"v\">>}", "v", "w"),
            3 => ("<<v>>", "{<<0>>, <<1>>}", "v", "r.b"),
            4 | 5 => ("<<v>>", "{0, 1}", "v", "r.b"),
            6 => ("<<v>>", "{<<0, 1>>}", "v", "r.b"),
            _ => ("v", "{0, 1}", "v", "r.b"),
        };
        format!("\\E {binder} \\in {domain} : (r' = [a |-> {a}, b |-> {b}] /\\ UNCHANGED <<x, y>>)")
    };
    let mut actions = vec![pattern(r)];
    for _ in 0..r.below(3) {
        let guard = pick(
            r,
            &[
                "r.a = 0",
                "r.a = 1",
                "r.b = \"u\"",
                "x = 0",
                "x # 1",
                "r = [a |-> 0, b |-> \"u\"]",
                "r.a \\in {0, 1}",
            ],
        );
        let next = match r.below(9) {
            0 => action(guard, &[("r", "= [r EXCEPT !.a = 1]".to_owned())], &v),
            1 => action(
                guard,
                &[("r", "\\in [a : {0, 1}, b : {\"u\", \"v\"}]".to_owned())],
                &v,
            ),
            2 => action(guard, &[("x", "= 1".to_owned())], &v),
            3 => action(guard, &[("r", "= [a |-> x, b |-> r.b]".to_owned())], &v),
            4 => action(
                guard,
                &[("x", "= CASE r.a = 0 -> x [] r.a = 1 -> r.a".to_owned())],
                &v,
            ),
            5 => action(guard, &[("y", "\\in SUBSET {0, 1}".to_owned())], &v),
            6 => action(
                guard,
                &[(
                    "y",
                    pick(
                        r,
                        &[
                            "= y \\ {r.a}",
                            "= y \\cap {x}",
                            "= UNION {y, {r.a}}",
                            "= {x}",
                        ],
                    )
                    .to_owned(),
                )],
                &v,
            ),
            7 => format!(
                "\\E e \\in y : {}",
                action(guard, &[("x", "= e".to_owned())], &v)
            ),
            _ => pattern(r),
        };
        actions.push(next);
    }
    let invariant = pick(
        r,
        &[
            "r = r",
            "r.a = 0 \\/ x = 0",
            "r # [a |-> 1, b |-> \"v\"]",
            "x # 1",
            "y # {0, 1}",
        ],
    );
    let start = pick(
        r,
        &[
            "r = [a |-> 0, b |-> \"u\"] /\\ x = 0",
            "r.a = 0 /\\ x = 0",
            "x = 0",
        ],
    );
    let module = format!(
        "---- MODULE {name} ----\nVARIABLES r, x\n\
         TypeOK == r \\in [a : {{0, 1}}, b : {{\"u\", \"v\"}}] /\\ x \\in {{0, 1}} /\\ y \\in SUBSET {{0, 1}}\n\
         Init == TypeOK /\\ {start} /\\ y = {{}}\nNext ==\n{}Inv == {invariant}\n====\n",
        disjunction(&actions),
    );
    let deadlock = if r.chance(70) {
        "CHECK_DEADLOCK FALSE\n"
    } else {
        ""
    };
    let config = format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n{deadlock}");
    Model {
        shape: "whole",
        name,
        module,
        config,
    }
}

/// Tuple patterns in `Init`, guards, comprehensions, function constructors and
/// invariants, some over members that are not tuples of that length.
pub fn patterns(seed: u64, mut random: Random) -> Model {
    let r = &mut random;
    let name = format!("Gen{seed}");
    let domain = pick(
        r,
        &[
            "{<<0, 1>>, <<1, 1>>}",
            "{<<0, 1>>, <<1, 0>>}",
            "((0..1) \\X (0..1))",
            "{<<0, 1>>}",
            "{0, 1}",
            "{<<0>>}",
            "{<<0, 1, 1>>}",
        ],
    );
    let init = pick(
        r,
        &[
            "x = 0 /\\ y = {}",
            "x = 0 /\\ y = {}",
            "\\E <<a, b>> \\in D : x = a /\\ y = {b}",
            "x \\in {a : <<a, b>> \\in D} /\\ y = {}",
        ],
    );
    let v = ["x", "y"];
    let actions = vec![
        format!(
            "\\E <<a, b>> \\in D : {}",
            action("", &[("x", "= (a + b) % 3".to_owned())], &v)
        ),
        action("", &[("y", "= {a : <<a, b>> \\in D}".to_owned())], &v),
        action(
            "(\\A <<a, b>> \\in D : a <= b)",
            &[("x", "= (x + 1) % 3".to_owned())],
            &v,
        ),
        action(
            "(\\E <<a, b>> \\in D : a = x)",
            &[("y", "= y \\cup {x % 2}".to_owned())],
            &v,
        ),
        action(
            "",
            &[("y", "= {b \\in y : \\E <<a, c>> \\in D : c = b}".to_owned())],
            &v,
        ),
        action(
            "<<0, 1>> \\in D",
            &[("x", "= [<<a, b>> \\in D |-> a + b][<<0, 1>>]".to_owned())],
            &v,
        ),
    ];
    let actions = some(r, actions);
    let invariant = pick(
        r,
        &[
            "x = x",
            "\\A <<a, b>> \\in D : x # a + b + 1",
            "y # {0, 1}",
            "x < 2 \\/ \\E <<a, b>> \\in D : b = x",
        ],
    );
    let module = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x, y\nD == {domain}\n\
         TypeOK == x \\in 0..2 /\\ y \\in SUBSET (0..1)\nInit == {init}\n\
         Next ==\n{}Inv == {invariant}\n====\n",
        disjunction(&actions),
    );
    let deadlock = if r.chance(70) {
        "CHECK_DEADLOCK FALSE\n"
    } else {
        ""
    };
    let config = format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n{deadlock}");
    Model {
        shape: "patterns",
        name,
        module,
        config,
    }
}

/// A property with a second invariant that is partial somewhere and also
/// guards an action, mostly under a `CONSTRAINT`.
pub fn proof(seed: u64, mut random: Random) -> Model {
    let r = &mut random;
    let name = format!("Gen{seed}");
    let partial = pick(
        r,
        &[
            "tab[x] # 1",
            "tab[y] = 0",
            "(2 \\div (2 - x)) >= 0",
            "(x % (3 - x)) >= 0",
            "(CHOOSE v \\in 0..1 : v >= x) <= 3",
            "x < 3",
        ],
    );
    let invariant = pick(r, &["x # 3", "x < 3", "x + y < 6", "y <= x", "x = x"]);
    let constraint = pick(r, &["x < 2", "x < 3", "y < 2", "x + y < 3"]);
    let v = ["x", "y"];
    let guard = pick(r, &["x < 2", "x < 3", "TRUE"]);
    let mut actions = vec![action(
        &format!("{guard} /\\ D"),
        &[("x", "= (x + 1) % 4".to_owned())],
        &v,
    )];
    if r.chance(60) {
        let step = pick(r, &["(y + 1) % 4", "x", "0"]);
        let guard = pick(r, &["y < 2", "D", "x > y", "TRUE"]);
        actions.push(action(guard, &[("y", format!("= {step}"))], &v));
    }
    let module = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES x, y\n\
         tab == [i \\in {{0, 1}} |-> 0]\nD == {partial}\n\
         TypeOK == x \\in 0..3 /\\ y \\in 0..3\nInit == x = 0 /\\ y \\in 0..1\n\
         Next ==\n{}Inv == {invariant}\nCon == {constraint}\n====\n",
        disjunction(&actions),
    );
    let mut config = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n".to_owned();
    if r.chance(75) {
        config.push_str("INVARIANT D\n");
    }
    if r.chance(75) {
        config.push_str("CONSTRAINT Con\n");
    }
    if r.chance(70) {
        config.push_str("CHECK_DEADLOCK FALSE\n");
    }
    Model {
        shape: "proof",
        name,
        module,
        config,
    }
}
