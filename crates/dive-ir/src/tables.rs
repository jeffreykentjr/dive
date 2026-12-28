//! Constant operators given by a table of values, as a configuration's
//! `F(1) = 2` gives them (TLC's `OpRcdValue`).

use crate::{
    BuiltinOp, CaseArm, Def, DefId, DefKind, DefScope, Effects, Expr, ExprId, Ir, JunctionKind,
    Level, LocalRef, Node, Origin, Param, Slot, SlotInfo, SlotKind, Symbol, analysis,
};

/// A value in an [`OperatorTable`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    /// `TRUE` or `FALSE`.
    Bool(bool),
    /// A natural number, in decimal digits.
    Num(Box<str>),
    /// A string's contents.
    Str(Box<str>),
    /// A set of values.
    Set(Vec<Self>),
    /// A value the IR has no expression for, as the definition of this name.
    /// Its body is a placeholder: the model binds the definition to the value.
    Named(String),
}

/// An operator that is defined for the listed arguments only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorTable {
    /// The name of the definition to add. One that is not an identifier
    /// cannot meet a name of the specification.
    pub name: String,
    /// The operator the table is for, for messages.
    pub operator: String,
    /// Where the operator is declared.
    pub origin: Origin,
    /// The number of arguments.
    pub arity: u32,
    /// The arguments and the value of each row. The first match counts.
    pub rows: Vec<(Vec<Entry>, Entry)>,
}

impl Ir {
    /// A copy of this IR whose root module also defines each of `tables`, as
    /// `Table(a, b) == CASE 1 = a /\ 2 = b -> 3 [] ...`. The literal is the
    /// left operand, as TLC compares a row with the arguments.
    #[must_use]
    pub fn with_operator_tables(&self, tables: &[OperatorTable]) -> Self {
        let mut out = self.clone();
        for table in tables {
            out.add_operator_table(table);
        }
        analysis::compute_effects(&mut out);
        analysis::compute_hashes(&mut out);
        out
    }

    /// The operator whose table the `CASE` expression `e` is, for a message.
    #[must_use]
    pub fn operator_of_table(&self, e: ExprId) -> Option<&str> {
        self.tables.get(&e).map(String::as_str)
    }

    fn add_operator_table(&mut self, table: &OperatorTable) {
        let at = table.origin;
        let mut arms = Vec::with_capacity(table.rows.len());
        for (args, value) in &table.rows {
            let mut tests = Vec::with_capacity(args.len());
            for (slot, arg) in (0..).zip(args) {
                let literal = self.entry(arg, at);
                let param = self.constant(
                    Expr::Local(LocalRef {
                        up: 0,
                        slot: Slot(slot),
                    }),
                    at,
                );
                let args = [literal, param].into();
                tests.push(self.constant(
                    Expr::Builtin {
                        op: BuiltinOp::Eq,
                        args,
                    },
                    at,
                ));
            }
            let guard = match tests[..] {
                [test] => test,
                _ => self.constant(
                    Expr::Junction {
                        kind: JunctionKind::And,
                        bulleted: true,
                        items: tests.into(),
                    },
                    at,
                ),
            };
            let value = self.entry(value, at);
            arms.push(CaseArm { guard, value });
        }
        let body = self.constant(
            Expr::Case {
                arms: arms.into(),
                other: None,
            },
            at,
        );
        self.tables.insert(body, table.operator.clone());
        let names = (1..=table.arity).map(|i| format!("a{i}"));
        self.define(table.name.clone(), names.collect(), body, at);
    }

    /// `value` as an expression.
    fn entry(&mut self, value: &Entry, at: Origin) -> ExprId {
        let expr = match value {
            Entry::Bool(b) => Expr::Bool(*b),
            Entry::Num(n) => Expr::Num(n.clone()),
            Entry::Str(s) => Expr::Str(s.clone()),
            Entry::Set(items) => {
                let items: Vec<ExprId> = items.iter().map(|item| self.entry(item, at)).collect();
                Expr::SetEnum(items.into())
            }
            Entry::Named(name) => {
                let def = if let Some(Symbol::Def(def)) = self.lookup(self.root, name) {
                    def
                } else {
                    let body = self.constant(Expr::Bool(true), at);
                    self.define(name.clone(), Vec::new(), body, at)
                };
                Expr::Def(def)
            }
        };
        self.constant(expr, at)
    }

    /// Adds a constant-level expression.
    fn constant(&mut self, expr: Expr, origin: Origin) -> ExprId {
        let id = ExprId::from_index(self.exprs.len());
        self.exprs.push(Node {
            expr,
            origin,
            level: Level::Constant,
            effects: Effects::default(),
        });
        // No node of the specification's syntax tree is this expression's.
        if !self.sema_nodes.is_empty() {
            self.sema_nodes.push(u32::MAX);
        }
        id
    }

    /// Adds a definition to the root module.
    fn define(&mut self, name: String, params: Vec<String>, body: ExprId, origin: Origin) -> DefId {
        let id = DefId::from_index(self.defs.len());
        let frame = params.iter().map(|name| SlotInfo {
            name: name.clone(),
            kind: SlotKind::Param,
        });
        self.defs.push(Def {
            name: name.clone(),
            module: self.root,
            kind: DefKind::Operator,
            scope: DefScope::TopLevel,
            depth: 0,
            frame: frame.collect(),
            params: params
                .into_iter()
                .map(|name| Param { name, arity: 0 })
                .collect(),
            body,
            recursive: false,
            local: false,
            std: None,
            source: None,
            origin,
            level: Level::Constant,
            effects: Effects::default(),
            hash: 0,
        });
        self.modules[self.root.index()]
            .context
            .push((name, Symbol::Def(id)));
        id
    }
}
