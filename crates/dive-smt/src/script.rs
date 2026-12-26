//! SMT-LIB text: declarations, shared definitions and Boolean and integer
//! terms named by their symbol or literal.

use std::collections::HashMap;
use std::fmt::Write as _;

use dive_symbolic::term::{ArithOp, CmpOp};
use num_bigint::{BigInt, Sign};

/// A Boolean or integer term: a symbol or a literal.
pub(crate) type Name = String;

/// The text of one transcript so far.
#[derive(Default)]
pub(crate) struct Script {
    text: String,
    nodes: HashMap<(usize, String), Name>,
    /// Active integer binders, outermost first. A shared expression must
    /// be applied to these arguments wherever it is referenced.
    parameters: Vec<Name>,
    quantified: bool,
    literals: HashMap<Name, BigInt>,
    fresh: usize,
}

impl Script {
    /// The text written since the last call.
    pub(crate) fn take(&mut self) -> String {
        std::mem::take(&mut self.text)
    }

    pub(crate) fn declare(&mut self, sort: &str) -> Name {
        self.fresh += 1;
        let name = format!("c{}", self.fresh);
        let _ = writeln!(self.text, "(declare-const {name} {sort})");
        name
    }

    pub(crate) fn assert(&mut self, condition: &str) {
        if condition != "true" {
            let _ = writeln!(self.text, "(assert {condition})");
        }
    }

    fn node(&mut self, sort: &str, expression: String) -> Name {
        let key = (self.parameters.len(), expression);
        if let Some(name) = self.nodes.get(&key) {
            return name.clone();
        }
        let symbol = format!("n{}", self.nodes.len());
        let mut formals = String::new();
        for parameter in &self.parameters {
            let _ = write!(formals, "({parameter} Int)");
        }
        let _ = writeln!(
            self.text,
            "(define-fun {symbol} ({formals}) {sort} {})",
            key.1
        );
        let name = if self.parameters.is_empty() {
            symbol
        } else {
            format!("({symbol} {})", self.parameters.join(" "))
        };
        self.nodes.insert(key, name.clone());
        name
    }

    pub(crate) fn begin_integer(&mut self) -> Name {
        self.quantified = true;
        let variable = format!("q{}", self.parameters.len());
        self.parameters.push(variable.clone());
        variable
    }

    pub(crate) fn end_integer(&mut self) {
        self.parameters.pop();
    }

    /// Close a predicate after leaving the binder. Any surrounding
    /// binders remain parameters of this expression.
    pub(crate) fn quantify(&mut self, variable: &str, all: bool, body: &str) -> Name {
        if Self::known(body).is_some() {
            return body.to_owned();
        }
        let op = if all { "forall" } else { "exists" };
        self.node("Bool", format!("({op} (({variable} Int)) {body})"))
    }

    pub(crate) fn logic(&self) -> &'static str {
        if self.quantified { "NIA" } else { "QF_NIA" }
    }

    pub(crate) fn truth(value: bool) -> Name {
        value.to_string()
    }

    pub(crate) fn known(condition: &str) -> Option<bool> {
        match condition {
            "true" => Some(true),
            "false" => Some(false),
            _ => None,
        }
    }

    pub(crate) fn not(&mut self, a: &str) -> Name {
        match Self::known(a) {
            Some(value) => Self::truth(!value),
            None => self.node("Bool", format!("(not {a})")),
        }
    }

    pub(crate) fn and(&mut self, a: &str, b: &str) -> Name {
        match (Self::known(a), Self::known(b)) {
            (Some(false), _) | (_, Some(false)) => Self::truth(false),
            (Some(true), _) => b.to_owned(),
            (_, Some(true)) => a.to_owned(),
            _ if a == b => a.to_owned(),
            _ => self.node("Bool", format!("(and {a} {b})")),
        }
    }

    pub(crate) fn or(&mut self, a: &str, b: &str) -> Name {
        match (Self::known(a), Self::known(b)) {
            (Some(true), _) | (_, Some(true)) => Self::truth(true),
            (Some(false), _) => b.to_owned(),
            (_, Some(false)) => a.to_owned(),
            _ if a == b => a.to_owned(),
            _ => self.node("Bool", format!("(or {a} {b})")),
        }
    }

    pub(crate) fn any<'a>(&mut self, items: impl IntoIterator<Item = &'a Name>) -> Name {
        let mut out = Self::truth(false);
        for item in items {
            out = self.or(&out, item);
        }
        out
    }

    pub(crate) fn int(&mut self, value: &BigInt) -> Name {
        let text = if value.sign() == Sign::Minus {
            format!("(- {})", -value)
        } else {
            value.to_string()
        };
        self.literals.insert(text.clone(), value.clone());
        text
    }

    /// The value of an integer term, when it is a literal.
    pub(crate) fn literal(&self, name: &str) -> Option<&BigInt> {
        self.literals.get(name)
    }

    /// `op` applied to `args`, folding literals. Division rounds down, as
    /// TLA+'s does. The remainder is SMT-LIB's, which agrees with TLA+ for a
    /// positive divisor only.
    pub(crate) fn arith(&mut self, op: ArithOp, args: &[Name]) -> Result<Name, String> {
        let known: Option<Vec<BigInt>> = args.iter().map(|a| self.literal(a).cloned()).collect();
        if let Some(values) = known {
            let folded = match (op, values.as_slice()) {
                (ArithOp::Add, [a, b]) => Some(a + b),
                (ArithOp::Sub, [a, b]) => Some(a - b),
                (ArithOp::Mul, [a, b]) => Some(a * b),
                (ArithOp::Neg, [a]) => Some(-a),
                _ => None,
            };
            if let Some(value) = folded {
                return Ok(self.int(&value));
            }
        }
        let symbol = match op {
            ArithOp::Add => "+",
            ArithOp::Sub | ArithOp::Neg => "-",
            ArithOp::Mul => "*",
            ArithOp::Div => {
                let [a, b] = args else {
                    return Err("division without two operands".to_owned());
                };
                // SMT-LIB's `div` rounds up for a negative divisor.
                let positive = self.literal(b).is_some_and(|b| *b > BigInt::from(0));
                let text = if positive {
                    format!("(div {a} {b})")
                } else {
                    format!("(ite (> {b} 0) (div {a} {b}) (div (- {a}) (- {b})))")
                };
                return Ok(self.node("Int", text));
            }
            ArithOp::Mod => "mod",
            ArithOp::Pow => return Err("exponentiation".to_owned()),
        };
        Ok(self.node("Int", format!("({symbol} {})", args.join(" "))))
    }

    /// The comparison `a op b`; `None` is equality.
    pub(crate) fn compare(&mut self, op: Option<CmpOp>, a: &str, b: &str) -> Name {
        if let (Some(x), Some(y)) = (self.literal(a), self.literal(b)) {
            return Self::truth(match op {
                None => x == y,
                Some(CmpOp::Lt) => x < y,
                Some(CmpOp::Le) => x <= y,
                Some(CmpOp::Gt) => x > y,
                Some(CmpOp::Ge) => x >= y,
            });
        }
        let symbol = match op {
            None => "=",
            Some(CmpOp::Lt) => "<",
            Some(CmpOp::Le) => "<=",
            Some(CmpOp::Gt) => ">",
            Some(CmpOp::Ge) => ">=",
        };
        self.node("Bool", format!("({symbol} {a} {b})"))
    }

    pub(crate) fn ite_int(&mut self, c: &str, a: &str, b: &str) -> Name {
        match Self::known(c) {
            Some(true) => a.to_owned(),
            Some(false) => b.to_owned(),
            None if a == b => a.to_owned(),
            None => self.node("Int", format!("(ite {c} {a} {b})")),
        }
    }
}
