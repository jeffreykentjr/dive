//! `F(1) = 2` in a configuration: the values of a constant operator, or of a
//! definition it replaces, for the listed arguments (TLC's `OpRcdValue`).
//!
//! The rows of an operator become a definition, and the configuration
//! `F <- that definition`. Every engine then reads the table as it reads any
//! operator a configuration substitutes. An application that no row matches
//! is an evaluation error, as in TLC.

use std::collections::BTreeMap;
use std::sync::Arc;

use dive_config::{ConfigValue, ConstantEntry, ModelConfig, Name, Spanned};
use dive_ir::tables::{Entry, OperatorTable};
use dive_ir::{DefKind, Ir, Symbol};

/// `ir` and `cfg` with each table written as a definition, or `None` when the
/// configuration has no table this applies to. What is left in the
/// configuration is what the binder reports or refuses: rows of different
/// lengths, rows of the wrong number of arguments, and an operator that has
/// a value or a replacement too. Binding does this itself; an engine that
/// reads the configuration beside the bound model needs both.
///
/// ```
/// # fn tables(ir: std::sync::Arc<dive_ir::Ir>, cfg: dive_config::ModelConfig) {
/// let (ir, cfg) =
///     dive_model::with_operator_tables(&ir, &cfg).unwrap_or((ir, cfg));
/// # let _ = (ir, cfg); }
/// ```
#[must_use]
pub fn with_operator_tables(ir: &Arc<Ir>, cfg: &ModelConfig) -> Option<(Arc<Ir>, ModelConfig)> {
    type Row<'a> = (&'a [Spanned<ConfigValue>], &'a Spanned<ConfigValue>);
    let mut rows: BTreeMap<&str, Vec<Row<'_>>> = BTreeMap::new();
    for entry in cfg.assignments() {
        rows.entry(&entry.name.text)
            .or_default()
            .push((entry.args, entry.value));
    }
    let replaced = cfg.substitutions();
    let arity_differs =
        |rows: &[Row<'_>]| rows.iter().any(|(args, _)| args.len() != rows[0].0.len());
    if rows
        .values()
        .any(|rows| !rows[0].0.is_empty() && arity_differs(rows))
    {
        return None;
    }
    let mut tables = Vec::new();
    let mut named: BTreeMap<String, Spanned<ConfigValue>> = BTreeMap::new();
    for (name, rows) in rows {
        let arity = rows[0].0.len();
        if arity == 0 || arity_differs(&rows) || replaced.contains_key(name) {
            continue;
        }
        let (origin, takes) = match ir.lookup(ir.root(), name) {
            Some(Symbol::Decl(decl)) if !ir.decl(decl).variable => {
                let decl = ir.decl(decl);
                (decl.origin, decl.arity as usize)
            }
            Some(Symbol::Def(def)) => {
                let def = ir.def(def);
                if def.kind != DefKind::Operator
                    || def.std.is_some()
                    || def.params.iter().any(|param| param.arity != 0)
                {
                    continue;
                }
                (def.origin, def.params.len())
            }
            _ => continue,
        };
        if takes != arity {
            continue;
        }
        let Ok(arity) = u32::try_from(arity) else {
            continue;
        };
        let mut entry = |value: &Spanned<ConfigValue>| self::entry(name, value, &mut named);
        let rows = rows
            .iter()
            .map(|&(args, value)| (args.iter().map(&mut entry).collect(), entry(value)))
            .collect();
        tables.push(OperatorTable {
            name: format!("{name}$table"),
            operator: name.to_owned(),
            origin,
            arity,
            rows,
        });
    }
    if tables.is_empty() {
        return None;
    }
    let out = substituted(cfg, &tables, named);
    // A replay binds the IR that has the tables already.
    let missing = |table: &OperatorTable| ir.lookup(ir.root(), &table.name).is_none();
    let ir = if tables.iter().any(missing) {
        Arc::new(ir.with_operator_tables(&tables))
    } else {
        ir.clone()
    };
    Some((ir, out))
}

/// `cfg` with each table replaced by `operator <- its definition`, and the
/// values in `named` assigned.
fn substituted(
    cfg: &ModelConfig,
    tables: &[OperatorTable],
    named: BTreeMap<String, Spanned<ConfigValue>>,
) -> ModelConfig {
    let mut out = cfg.clone();
    for table in tables {
        let of_table = |entry: &ConstantEntry| {
            matches!(
                entry,
                ConstantEntry::Assignment { name, module: None, .. } if name.text == table.operator
            )
        };
        let Some(at) = out.constants.iter().position(of_table) else {
            continue;
        };
        let ConstantEntry::Assignment { name, .. } = out.constants[at].clone() else {
            continue;
        };
        let target = Name {
            text: table.name.clone(),
            span: name.span,
        };
        out.constants[at] = ConstantEntry::Substitution {
            name,
            module: None,
            target,
        };
        out.constants.retain(|entry| !of_table(entry));
    }
    for (text, value) in named {
        out.constants.push(ConstantEntry::Assignment {
            name: Name {
                text,
                span: value.span,
            },
            args: Vec::new(),
            module: None,
            value,
        });
    }
    out
}

/// `value` in the table of `operator`. A negative number or a model value has
/// no expression: a definition stands for it, which the configuration in
/// `named` gives the value.
fn entry(
    operator: &str,
    value: &Spanned<ConfigValue>,
    named: &mut BTreeMap<String, Spanned<ConfigValue>>,
) -> Entry {
    let natural = |digits: String| (!digits.starts_with('-')).then(|| Entry::Num(digits.into()));
    let expression = match &value.value {
        ConfigValue::Bool(b) => Some(Entry::Bool(*b)),
        ConfigValue::String(s) => Some(Entry::Str(s.as_str().into())),
        ConfigValue::Int(i) => natural(i.to_string()),
        ConfigValue::BigInt(i) => natural(i.to_string()),
        ConfigValue::Set(items) => Some(Entry::Set(
            items
                .iter()
                .map(|item| entry(operator, item, named))
                .collect(),
        )),
        ConfigValue::ModelValue(_) => None,
    };
    expression.unwrap_or_else(|| {
        let known = named
            .iter()
            .find(|(_, other)| other.value == value.value)
            .map(|(name, _)| name.clone());
        Entry::Named(known.unwrap_or_else(|| {
            let name = format!("{operator}$value{}", named.len() + 1);
            named.insert(name.clone(), value.clone());
            name
        }))
    })
}
