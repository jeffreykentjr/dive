//! A seeded, typed generator of small TLA+ safety models.
//!
//! Every model has two to four state variables over finite types, a `TypeOK`
//! that bounds them, an `Init`, a `Next` of a few actions and an invariant.
//! Expressions are generated from their type, so most models are well formed;
//! partial operators (`Head`, `Tail`, `CHOOSE`, `CASE` without `OTHER`,
//! application outside a domain, `%` by zero) appear both under a guard and
//! without one, and assignments may leave the layout. The same seed always
//! gives the same model.

use std::fmt::Write as _;

use super::shapes;

/// Splitmix64: a fixed sequence for each seed.
pub struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, bound: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(bound.max(1)).unwrap_or(1)).unwrap_or(0)
    }

    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

/// The type of a variable or an expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    Bool,
    /// `0..2` in the layout; expressions may step outside it.
    Int,
    /// A model value of `P`.
    Elem,
    SetElem,
    SetInt,
    /// `[P -> T]`.
    ProcFun(Scalar),
    /// `[1..2 -> T]`.
    IndexFun(Scalar),
    /// `[a : BOOLEAN, b : 0..2]`.
    Rec,
    /// Sequences over `0..1` of length at most two.
    Seq,
}

/// The value type of a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Scalar {
    Bool,
    Int,
    Elem,
    SetElem,
}

impl Scalar {
    fn ty(self) -> Ty {
        match self {
            Self::Bool => Ty::Bool,
            Self::Int => Ty::Int,
            Self::Elem => Ty::Elem,
            Self::SetElem => Ty::SetElem,
        }
    }

    fn domain(self) -> &'static str {
        match self {
            Self::Bool => "BOOLEAN",
            Self::Int => "0..2",
            Self::Elem => "P",
            Self::SetElem => "SUBSET P",
        }
    }

    fn size(self) -> usize {
        match self {
            Self::Bool => 2,
            Self::Int | Self::Elem => 3,
            Self::SetElem => 8,
        }
    }
}

const SEQUENCES: &str = "{<<>>, <<0>>, <<1>>, <<0, 0>>, <<0, 1>>, <<1, 0>>, <<1, 1>>}";

impl Ty {
    fn domain(self) -> String {
        match self {
            Self::Bool => "BOOLEAN".to_owned(),
            Self::Int => "0..2".to_owned(),
            Self::Elem => "P".to_owned(),
            Self::SetElem => "SUBSET P".to_owned(),
            Self::SetInt => "SUBSET (0..2)".to_owned(),
            Self::ProcFun(v) => format!("[P -> {}]", v.domain()),
            Self::IndexFun(v) => format!("[1..2 -> {}]", v.domain()),
            Self::Rec => "[a : BOOLEAN, b : 0..2]".to_owned(),
            Self::Seq => SEQUENCES.to_owned(),
        }
    }

    fn size(self) -> usize {
        match self {
            Self::Bool => 2,
            Self::Int | Self::Elem => 3,
            Self::SetElem | Self::SetInt => 8,
            Self::ProcFun(v) => v.size().pow(3),
            Self::IndexFun(v) => v.size().pow(2),
            Self::Rec => 6,
            Self::Seq => 7,
        }
    }
}

/// One generated model.
pub struct Model {
    /// Which part of the generator made it.
    pub shape: &'static str,
    /// The module's name.
    pub name: String,
    /// The module text.
    pub module: String,
    /// The configuration text.
    pub config: String,
}

struct Generator {
    random: Random,
    vars: Vec<(String, Ty)>,
    /// Bound variables in scope.
    bound: Vec<(String, Ty)>,
    symmetric: bool,
    /// Whether the state variables are in scope.
    state: bool,
    next_name: usize,
}

impl Generator {
    fn fresh(&mut self) -> String {
        self.next_name += 1;
        format!("v{}", self.next_name)
    }

    fn pick(&mut self, items: &[&str]) -> String {
        items[self.random.below(items.len())].to_owned()
    }

    /// A state or bound variable of `ty`, if one is in scope.
    fn name_of(&mut self, ty: Ty) -> Option<String> {
        let state = self.state;
        let found: Vec<String> = self
            .vars
            .iter()
            .filter(|_| state)
            .chain(&self.bound)
            .filter(|(_, t)| *t == ty)
            .map(|(n, _)| n.clone())
            .collect();
        if found.is_empty() {
            None
        } else {
            Some(found[self.random.below(found.len())].clone())
        }
    }

    /// Whether an element can be written without breaking symmetry.
    fn has_elem(&self) -> bool {
        !self.symmetric
            || self
                .bound
                .iter()
                .chain(self.vars.iter().filter(|_| self.state))
                .any(|(_, t)| {
                    matches!(
                        t,
                        Ty::Elem | Ty::ProcFun(Scalar::Elem) | Ty::IndexFun(Scalar::Elem)
                    )
                })
    }

    fn elem(&mut self, depth: u32) -> Option<String> {
        for _ in 0..4 {
            match self.random.below(4) {
                0 | 1 => {
                    if let Some(n) = self.name_of(Ty::Elem) {
                        return Some(n);
                    }
                }
                2 => {
                    if let Some(f) = self.name_of(Ty::IndexFun(Scalar::Elem)) {
                        let i = 1 + self.random.below(2);
                        return Some(format!("{f}[{i}]"));
                    }
                }
                _ => {
                    if !self.symmetric {
                        // `CHOOSE` of a model value; partial when none holds.
                        let v = self.fresh();
                        self.bound.push((v.clone(), Ty::Elem));
                        let body = if self.random.chance(70) {
                            "TRUE".to_owned()
                        } else {
                            self.expr(Ty::Bool, depth.saturating_sub(1))
                        };
                        self.bound.pop();
                        return Some(format!("(CHOOSE {v} \\in P : {body})"));
                    }
                }
            }
        }
        if let Some(n) = self.name_of(Ty::Elem) {
            return Some(n);
        }
        if let Some(f) = self.name_of(Ty::ProcFun(Scalar::Elem))
            && let Some(n) = self.name_of(Ty::Elem)
        {
            return Some(format!("{f}[{n}]"));
        }
        (!self.symmetric).then(|| "(CHOOSE e \\in P : TRUE)".to_owned())
    }

    /// A quantifier or comprehension domain of elements or integers.
    fn binder_domain(&mut self, depth: u32) -> (Ty, String) {
        if self.random.chance(55) {
            let set = if depth > 0 && self.random.chance(30) {
                self.expr(Ty::SetElem, depth - 1)
            } else {
                "P".to_owned()
            };
            (Ty::Elem, set)
        } else {
            let set = if depth > 0 && self.random.chance(30) {
                self.expr(Ty::SetInt, depth - 1)
            } else {
                self.pick(&["0..2", "0..1", "1..2", "{0, 2}"])
            };
            (Ty::Int, set)
        }
    }

    fn leaf(&mut self, ty: Ty) -> String {
        if !self.random.chance(20)
            && let Some(n) = self.name_of(ty)
        {
            return n;
        }
        match ty {
            Ty::Bool => self.pick(&["TRUE", "FALSE"]),
            Ty::Int => self.pick(&["0", "1", "2", "0", "1", "2", "3"]),
            Ty::Elem => self.elem(0).unwrap_or_else(|| "p".to_owned()),
            Ty::SetElem => {
                if self.has_elem()
                    && self.random.chance(30)
                    && let Some(e) = self.elem(0)
                {
                    format!("{{{e}}}")
                } else {
                    self.pick(&["{}", "P"])
                }
            }
            Ty::SetInt => self.pick(&["{}", "{0}", "{1, 2}", "0..2"]),
            Ty::ProcFun(v) | Ty::IndexFun(v) => {
                let domain = if matches!(ty, Ty::ProcFun(_)) {
                    "P"
                } else {
                    "1..2"
                };
                let x = self.fresh();
                if let Some(value) = self.constant_scalar(v) {
                    format!("[{x} \\in {domain} |-> {value}]")
                } else {
                    // Only a variable can supply the value.
                    self.name_of(ty)
                        .unwrap_or_else(|| format!("[{x} \\in {domain} |-> {x}]"))
                }
            }
            Ty::Rec => {
                let a = self.pick(&["TRUE", "FALSE"]);
                let b = self.random.below(3);
                format!("[a |-> {a}, b |-> {b}]")
            }
            Ty::Seq => self.pick(&["<<>>", "<<0>>", "<<1>>", "<<1, 0>>"]),
        }
    }

    fn constant_scalar(&mut self, v: Scalar) -> Option<String> {
        match v {
            Scalar::Bool => Some(self.pick(&["TRUE", "FALSE"])),
            Scalar::Int => Some(self.pick(&["0", "1", "2"])),
            Scalar::Elem => self.elem(0),
            Scalar::SetElem => Some(self.pick(&["{}", "P"])),
        }
    }

    /// An expression of `ty` with at most `depth` nested operators.
    fn expr(&mut self, ty: Ty, depth: u32) -> String {
        if depth == 0 || self.random.chance(25) {
            return self.leaf(ty);
        }
        let d = depth - 1;
        // Constructs that work at every type.
        match self.random.below(14) {
            0 => {
                let c = self.expr(Ty::Bool, d);
                let a = self.expr(ty, d);
                let b = self.expr(ty, d);
                return format!("(IF {c} THEN {a} ELSE {b})");
            }
            1 if self.random.chance(12) => {
                let c = self.expr(Ty::Bool, d);
                let a = self.expr(ty, d);
                let b = self.expr(ty, d);
                if self.random.chance(85) {
                    return format!("(CASE {c} -> {a} [] OTHER -> {b})");
                }
                let c2 = self.expr(Ty::Bool, d);
                return format!("(CASE {c} -> {a} [] {c2} -> {b})");
            }
            2 if self.random.chance(50) => {
                let name = self.fresh();
                let value = self.expr(ty, d);
                if self.random.chance(30) {
                    // A `LET` operator with a parameter.
                    let x = self.fresh();
                    let (xt, set) = self.binder_domain(0);
                    let at = if xt == Ty::Elem {
                        self.elem(0)
                    } else {
                        Some(self.expr(Ty::Int, 0))
                    };
                    let _ = set;
                    if let Some(at) = at {
                        self.bound.push((x.clone(), xt));
                        let body = self.expr(ty, d);
                        self.bound.pop();
                        return format!("(LET {name}({x}) == {body} IN {name}({at}))");
                    }
                }
                self.bound.push((name.clone(), ty));
                let body = self.expr(ty, d);
                self.bound.pop();
                return format!("(LET {name} == {value} IN {body})");
            }
            3 if matches!(ty, Ty::Int | Ty::Bool) && self.random.chance(40) => {
                let x = self.fresh();
                let at = self.expr(ty, d);
                self.bound.push((x.clone(), ty));
                let body = self.expr(ty, d);
                self.bound.pop();
                return format!("Apply(LAMBDA {x} : {body}, {at})");
            }
            _ => {}
        }
        self.operator(ty, d)
    }

    /// An application of an operator of the result type.
    #[allow(clippy::too_many_lines, reason = "one arm per type")]
    fn operator(&mut self, ty: Ty, d: u32) -> String {
        // A function or record read of this type.
        if matches!(ty, Ty::Bool | Ty::Int | Ty::Elem | Ty::SetElem) && self.random.chance(20) {
            let v = match ty {
                Ty::Bool => Scalar::Bool,
                Ty::Int => Scalar::Int,
                Ty::Elem => Scalar::Elem,
                _ => Scalar::SetElem,
            };
            if self.has_elem()
                && self.random.chance(60)
                && let Some(f) = self.name_of(Ty::ProcFun(v))
                && let Some(e) = self.elem(d)
            {
                return format!("{f}[{e}]");
            }
            if let Some(f) = self.name_of(Ty::IndexFun(v)) {
                // Mostly in the domain; sometimes a computed index.
                let i = if self.random.chance(75) {
                    self.pick(&["1", "2"])
                } else {
                    self.expr(Ty::Int, d)
                };
                return format!("{f}[{i}]");
            }
        }
        match ty {
            Ty::Bool => self.boolean(d),
            Ty::Int => match self.random.below(9) {
                0 => format!("({} + {})", self.expr(Ty::Int, d), self.expr(Ty::Int, d)),
                1 => format!("({} - {})", self.expr(Ty::Int, d), self.expr(Ty::Int, d)),
                2 => {
                    let op = self.pick(&["%", "\\div", "*"]);
                    let right = if self.random.chance(85) {
                        self.pick(&["2", "3"])
                    } else {
                        // May be zero or negative.
                        self.expr(Ty::Int, d)
                    };
                    format!("({} {op} {right})", self.expr(Ty::Int, d))
                }
                3 => {
                    let t = if self.random.chance(50) {
                        Ty::SetElem
                    } else {
                        Ty::SetInt
                    };
                    format!("Cardinality({})", self.expr(t, d))
                }
                4 => format!("Len({})", self.expr(Ty::Seq, d)),
                5 => format!("{}.b", self.expr(Ty::Rec, d)),
                6 => {
                    let q = self.expr(Ty::Seq, d);
                    if self.random.chance(75) {
                        format!("(IF Len({q}) > 0 THEN Head({q}) ELSE 0)")
                    } else {
                        format!("Head({q})")
                    }
                }
                7 => {
                    let v = self.fresh();
                    let set = self.expr(Ty::SetInt, d);
                    self.bound.push((v.clone(), Ty::Int));
                    let body = self.expr(Ty::Bool, d);
                    self.bound.pop();
                    if self.random.chance(65) {
                        format!(
                            "(IF \\E {v} \\in {set} : {body} THEN CHOOSE {v} \\in {set} : {body} ELSE 0)"
                        )
                    } else {
                        format!("(CHOOSE {v} \\in {set} : {body})")
                    }
                }
                _ => self.leaf(Ty::Int),
            },
            Ty::Elem => self.elem(d).unwrap_or_else(|| "p".to_owned()),
            Ty::SetElem | Ty::SetInt => {
                let member = if ty == Ty::SetElem { Ty::Elem } else { Ty::Int };
                match self.random.below(5) {
                    0 => {
                        let op = self.pick(&["\\cup", "\\cap", "\\"]);
                        format!("({} {op} {})", self.expr(ty, d), self.expr(ty, d))
                    }
                    1 => {
                        let v = self.fresh();
                        let set = self.expr(ty, d);
                        self.bound.push((v.clone(), member));
                        let body = self.expr(Ty::Bool, d);
                        self.bound.pop();
                        format!("{{{v} \\in {set} : {body}}}")
                    }
                    2 if member == Ty::Int => {
                        let v = self.fresh();
                        let set = self.expr(ty, d);
                        self.bound.push((v.clone(), member));
                        let body = self.expr(Ty::Int, d);
                        self.bound.pop();
                        format!("{{({body}) % 3 : {v} \\in {set}}}")
                    }
                    3 if member == Ty::Int || self.has_elem() => {
                        let a = self.expr(member, d);
                        let b = self.expr(member, d);
                        format!("{{{a}, {b}}}")
                    }
                    _ => self.leaf(ty),
                }
            }
            Ty::ProcFun(v) | Ty::IndexFun(v) => {
                let (index, domain) = if matches!(ty, Ty::ProcFun(_)) {
                    (Ty::Elem, "P")
                } else {
                    (Ty::Int, "1..2")
                };
                match self.random.below(3) {
                    0 => {
                        let x = self.fresh();
                        self.bound.push((x.clone(), index));
                        let body = self.value_of(v, d);
                        self.bound.pop();
                        body.map_or_else(
                            || self.leaf(ty),
                            |body| format!("[{x} \\in {domain} |-> {body}]"),
                        )
                    }
                    1 => {
                        let f = self.expr(ty, d);
                        let at = if index == Ty::Int {
                            Some(if self.random.chance(80) {
                                self.pick(&["1", "2"])
                            } else {
                                self.expr(Ty::Int, d)
                            })
                        } else if self.has_elem() {
                            self.elem(d)
                        } else {
                            None
                        };
                        let value = if self.random.chance(35) && v == Scalar::Int {
                            Some("(@ + 1) % 3".to_owned())
                        } else if self.random.chance(35) && v == Scalar::Bool {
                            Some("~@".to_owned())
                        } else {
                            self.value_of(v, d)
                        };
                        match (at, value) {
                            (Some(at), Some(value)) => format!("[{f} EXCEPT ![{at}] = {value}]"),
                            _ => f,
                        }
                    }
                    _ => self.leaf(ty),
                }
            }
            Ty::Rec => match self.random.below(3) {
                0 => {
                    let a = self.expr(Ty::Bool, d);
                    let b = self.expr(Ty::Int, d);
                    format!("[a |-> {a}, b |-> ({b}) % 3]")
                }
                1 => {
                    let r = self.expr(Ty::Rec, d);
                    if self.random.chance(50) {
                        format!("[{r} EXCEPT !.b = (@ + 1) % 3]")
                    } else {
                        format!("[{r} EXCEPT !.a = {}]", self.expr(Ty::Bool, d))
                    }
                }
                _ => self.leaf(ty),
            },
            Ty::Seq => match self.random.below(5) {
                0 => {
                    let q = self.expr(Ty::Seq, d);
                    let x = self.expr(Ty::Int, d);
                    if self.random.chance(80) {
                        format!("(IF Len({q}) < 2 THEN Append({q}, ({x}) % 2) ELSE {q})")
                    } else {
                        format!("Append({q}, ({x}) % 2)")
                    }
                }
                1 => {
                    let q = self.expr(Ty::Seq, d);
                    if self.random.chance(75) {
                        format!("(IF Len({q}) > 0 THEN Tail({q}) ELSE {q})")
                    } else {
                        format!("Tail({q})")
                    }
                }
                2 => format!("<<({}) % 2>>", self.expr(Ty::Int, d)),
                3 => {
                    let q = self.expr(Ty::Seq, d);
                    format!("SubSeq({q}, 2, Len({q}))")
                }
                _ => self.leaf(ty),
            },
        }
    }

    fn value_of(&mut self, v: Scalar, d: u32) -> Option<String> {
        match v {
            Scalar::Elem => self.elem(d),
            Scalar::Int => Some(format!("({}) % 3", self.expr(Ty::Int, d))),
            _ => Some(self.expr(v.ty(), d)),
        }
    }

    fn boolean(&mut self, d: u32) -> String {
        match self.random.below(12) {
            0 => format!("~{}", self.expr(Ty::Bool, d)),
            1 => {
                let op = self.pick(&["/\\", "\\/", "=>", "<=>"]);
                format!(
                    "({} {op} {})",
                    self.expr(Ty::Bool, d),
                    self.expr(Ty::Bool, d)
                )
            }
            2 => {
                let op = self.pick(&["<", "<=", ">", ">=", "=", "#"]);
                format!("({} {op} {})", self.expr(Ty::Int, d), self.expr(Ty::Int, d))
            }
            3 | 4 => {
                let types: Vec<Ty> = self.vars.iter().map(|(_, t)| *t).collect();
                let mut t = types[self.random.below(types.len())];
                if t == Ty::Elem && !self.has_elem() {
                    t = Ty::Int;
                }
                let op = self.pick(&["=", "#"]);
                format!("({} {op} {})", self.expr(t, d), self.expr(t, d))
            }
            5 => {
                if self.has_elem()
                    && self.random.chance(60)
                    && let Some(e) = self.elem(d)
                {
                    let s = self.expr(Ty::SetElem, d);
                    let op = self.pick(&["\\in", "\\notin"]);
                    format!("({e} {op} {s})")
                } else {
                    let x = self.expr(Ty::Int, d);
                    format!("({x} \\in {})", self.expr(Ty::SetInt, d))
                }
            }
            6 => {
                let t = if self.random.chance(50) {
                    Ty::SetElem
                } else {
                    Ty::SetInt
                };
                format!("({} \\subseteq {})", self.expr(t, d), self.expr(t, d))
            }
            7..=9 => {
                let q = self.pick(&["\\A", "\\E"]);
                let v = self.fresh();
                let (t, set) = self.binder_domain(d);
                self.bound.push((v.clone(), t));
                let body = self.expr(Ty::Bool, d);
                self.bound.pop();
                format!("({q} {v} \\in {set} : {body})")
            }
            10 => {
                let r = self.expr(Ty::Rec, d);
                format!("{r}.a")
            }
            _ => self.leaf(Ty::Bool),
        }
    }

    /// The conjunct that gives `var` its next value.
    fn assign(&mut self, var: &str, ty: Ty) -> String {
        let value = |g: &mut Self| -> String {
            match ty {
                Ty::Int => {
                    let e = g.expr(Ty::Int, 3);
                    // Sometimes left unreduced, to leave the layout.
                    if g.random.chance(90) {
                        format!("({e}) % 3")
                    } else {
                        e
                    }
                }
                Ty::Elem => g.elem(2).unwrap_or_else(|| var.to_owned()),
                _ => g.expr(ty, 3),
            }
        };
        match self.random.below(10) {
            0 => {
                // A choice from a set.
                let set = match ty {
                    Ty::Int => self.expr(Ty::SetInt, 2),
                    Ty::Elem => self.expr(Ty::SetElem, 2),
                    _ => ty.domain(),
                };
                format!("{var}' \\in {set}")
            }
            1 => {
                let c = self.expr(Ty::Bool, 2);
                let v = value(self);
                format!("IF {c} THEN {var}' = {v} ELSE UNCHANGED {var}")
            }
            2 => {
                let c = self.expr(Ty::Bool, 2);
                let v = value(self);
                let w = value(self);
                if self.random.chance(90) {
                    format!("IF {c} THEN {var}' = {v} ELSE {var}' = {w}")
                } else if self.random.chance(50) {
                    format!("CASE {c} -> {var}' = {v} [] OTHER -> {var}' = {w}")
                } else {
                    format!("CASE {c} -> {var}' = {v} [] ~({c}) -> {var}' = {w}")
                }
            }
            3 => {
                let v = value(self);
                let w = value(self);
                format!("\\/ {var}' = {v}\n          \\/ {var}' = {w}")
            }
            4 => {
                let name = self.fresh();
                let v = value(self);
                format!("LET {name} == {v} IN {var}' = {name}")
            }
            _ => {
                let v = value(self);
                format!("{var}' = {v}")
            }
        }
    }

    /// The body of one action as conjuncts.
    fn action(&mut self) -> Vec<String> {
        let mut conjuncts = Vec::new();
        for _ in 0..self.random.below(3) {
            let guard = self.expr(Ty::Bool, 3);
            conjuncts.push(guard);
        }
        let vars = self.vars.clone();
        let mut unchanged = Vec::new();
        let mut assigned: Vec<(String, Ty)> = Vec::new();
        for (var, ty) in &vars {
            if self.random.chance(40) {
                unchanged.push(var.clone());
                continue;
            }
            // Read an earlier primed variable now and then.
            let earlier = assigned
                .iter()
                .find(|(_, t)| t == ty)
                .map(|(n, _)| n.clone());
            match earlier {
                Some(earlier) if self.random.chance(15) => {
                    conjuncts.push(format!("{var}' = {earlier}'"));
                }
                _ => conjuncts.push(self.assign(var, *ty)),
            }
            assigned.push((var.clone(), *ty));
        }
        if !assigned.is_empty() && self.random.chance(10) {
            let (var, _) = &assigned[self.random.below(assigned.len())];
            conjuncts.push(format!("{var}' # {var}"));
        }
        match unchanged.as_slice() {
            [] => {}
            [one] => conjuncts.push(format!("UNCHANGED {one}")),
            many => conjuncts.push(format!("UNCHANGED <<{}>>", many.join(", "))),
        }
        if conjuncts.is_empty() {
            conjuncts.push("TRUE".to_owned());
        }
        conjuncts
    }
}

fn block(conjuncts: &[String]) -> String {
    let mut text = String::new();
    for c in conjuncts {
        let _ = writeln!(text, "    /\\ {c}");
    }
    text
}

/// The variable types of a model, at most 3000 layout states in all.
fn variables(random: &mut Random) -> Vec<(String, Ty)> {
    const SCALARS: [Scalar; 4] = [Scalar::Bool, Scalar::Int, Scalar::Elem, Scalar::SetElem];
    let wanted = 2 + random.below(3);
    let mut vars = Vec::new();
    let mut size = 1_usize;
    for _ in 0..wanted * 4 {
        if vars.len() == wanted {
            break;
        }
        let ty = match random.below(11) {
            0 => Ty::Bool,
            1 | 2 => Ty::Int,
            3 => Ty::Elem,
            4 => Ty::SetElem,
            5 => Ty::SetInt,
            6 => Ty::ProcFun(SCALARS[random.below(4)]),
            7 => Ty::IndexFun(SCALARS[random.below(4)]),
            8 => Ty::Rec,
            _ => Ty::Seq,
        };
        if size.saturating_mul(ty.size()) > 3000 {
            continue;
        }
        size *= ty.size();
        vars.push((format!("x{}", vars.len()), ty));
    }
    vars
}

/// A status table of interchangeable processes, the shape `occupancy` admits.
fn status_table(seed: u64, mut random: Random) -> Model {
    const STATUS: [&str; 3] = ["\"idle\"", "\"busy\"", "\"done\""];
    let name = format!("Gen{seed}");
    let mut actions = String::new();
    let mut names = Vec::new();
    for a in 0..=random.below(2) {
        let from = STATUS[random.below(3)];
        let to = STATUS[random.below(3)];
        let guard = match random.below(4) {
            0 => format!(
                "\n    /\\ \\A q \\in P : t[q] # {}",
                STATUS[random.below(3)]
            ),
            1 => format!(
                "\n    /\\ \\E q \\in P : t[q] = {}",
                STATUS[random.below(3)]
            ),
            _ => String::new(),
        };
        let _ = writeln!(
            actions,
            "A{a}(p) ==\n    /\\ t[p] = {from}{guard}\n    /\\ t' = [t EXCEPT ![p] = {to}]"
        );
        names.push(format!("A{a}(p)"));
    }
    let init = STATUS[random.below(3)];
    let (x, y) = (STATUS[random.below(3)], STATUS[random.below(3)]);
    let invariant = if random.chance(50) {
        format!("\\A p, q \\in P : ~(t[p] = {x} /\\ t[q] = {y})")
    } else {
        format!("\\E p \\in P : t[p] # {x}")
    };
    let module = format!(
        "---- MODULE {name} ----\nCONSTANT P\nVARIABLE t\n\
         TypeOK == t \\in [P -> {{{}}}]\nInit == t = [p \\in P |-> {init}]\n\
         {actions}Next == \\E p \\in P : {}\nInv == {invariant}\n====\n",
        STATUS.join(", "),
        names.join(" \\/ ")
    );
    let deadlock = if random.chance(50) {
        "CHECK_DEADLOCK FALSE\n"
    } else {
        ""
    };
    let config = format!(
        "CONSTANT P = {{p1, p2, p3, p4}}\nINIT Init\nNEXT Next\n\
         INVARIANT TypeOK\nINVARIANT Inv\n{deadlock}"
    );
    Model {
        shape: "table",
        name,
        module,
        config,
    }
}

/// The model of `seed`.
#[allow(clippy::too_many_lines, reason = "one model, part by part")]
pub fn model(seed: u64) -> Model {
    let mut random = Random(seed);
    match random.below(100) {
        0..4 => return status_table(seed, random),
        4..14 => return shapes::family(seed, random),
        14..20 => return shapes::whole(seed, random),
        20..28 => return shapes::proof(seed, random),
        28..34 => return shapes::patterns(seed, random),
        _ => {}
    }
    let symmetric = random.chance(20);
    let vars = variables(&mut random);
    let mut generator = Generator {
        random,
        vars: vars.clone(),
        bound: Vec::new(),
        symmetric,
        state: false,
        next_name: 0,
    };
    let g = &mut generator;
    let name = format!("Gen{seed}");

    let mut init = Vec::new();
    for (var, ty) in &vars {
        let conjunct = match ty {
            Ty::Elem if symmetric => format!("{var} \\in P"),
            Ty::ProcFun(Scalar::Elem) | Ty::IndexFun(Scalar::Elem) if symmetric => {
                format!("{var} \\in {}", ty.domain())
            }
            _ if g.random.chance(35) => format!("{var} \\in {}", ty.domain()),
            _ => format!("{var} = {}", g.expr(*ty, 1)),
        };
        init.push(conjunct);
    }

    g.state = true;
    let mut actions = String::new();
    let mut disjuncts = Vec::new();
    for a in 0..=g.random.below(2) {
        if g.random.chance(35) {
            g.bound.push(("p".to_owned(), Ty::Elem));
            let body = block(&g.action());
            g.bound.pop();
            let _ = write!(actions, "A{a}(p) ==\n{body}");
            let domain = if g.random.chance(75) {
                "P".to_owned()
            } else {
                g.expr(Ty::SetElem, 1)
            };
            disjuncts.push(format!("\\E p \\in {domain} : A{a}(p)"));
        } else {
            let body = block(&g.action());
            let _ = write!(actions, "A{a} ==\n{body}");
            disjuncts.push(format!("A{a}"));
        }
    }
    let mut next = String::new();
    for d in &disjuncts {
        let _ = writeln!(next, "    \\/ {d}");
    }

    let invariant = if g.random.chance(50) {
        format!("{} \\/ {}", g.expr(Ty::Bool, 3), g.expr(Ty::Bool, 3))
    } else {
        g.expr(Ty::Bool, 3)
    };
    let first = vars.first().map_or("", |(v, _)| v.as_str());
    let invariant = if g.random.chance(97) {
        format!("({first} = {first}) /\\ ({invariant})")
    } else {
        invariant
    };
    let constraint = g.random.chance(15).then(|| g.expr(Ty::Bool, 2));
    let constraint = constraint.map(|c| format!("({first} = {first}) /\\ ({c})"));

    let typeok = block(
        &vars
            .iter()
            .map(|(v, t)| format!("{v} \\in {}", t.domain()))
            .collect::<Vec<_>>(),
    );
    let names = vars
        .iter()
        .map(|(v, _)| v.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    let constraint_text = constraint
        .as_ref()
        .map_or_else(String::new, |c| format!("Bound == {c}\n"));
    let module = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\n\
         CONSTANT P\nVARIABLES {names}\n\
         Perms == Permutations(P)\n\
         Apply(F(_), v) == F(v)\n\
         TypeOK ==\n{typeok}Init ==\n{init}{actions}Next ==\n{next}\
         Inv == {invariant}\n{constraint_text}====\n",
        init = block(&init),
    );
    let mut config = "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\n".to_owned();
    config.push_str("INVARIANT TypeOK\nINVARIANT Inv\n");
    if constraint.is_some() {
        config.push_str("CONSTRAINT Bound\n");
    }
    if symmetric {
        config.push_str("SYMMETRY Perms\n");
    }
    if g.random.chance(60) {
        config.push_str("CHECK_DEADLOCK FALSE\n");
    }
    Model {
        shape: "general",
        name,
        module,
        config,
    }
}
