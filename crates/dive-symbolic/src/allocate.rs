//! The static variable order.
//!
//! Allocation walks the layout types, sizes every field, chooses the
//! cluster axis, sorts the leaves by a key built from Python `repr`s and
//! declares the bits in that order. Every later number depends on it.
//!
//! Ported from `scripts/symbolic/engine.py` (`allocate`), with its refusals
//! in its order.

use std::collections::HashSet;

use crate::bdd::Bit;
use crate::dialect;
use crate::error::{Error, require, require_index_permutation};
use crate::model::{Cx, Leaf, Path, Types};
use crate::ordered::OrderedMap;
use crate::pyrepr::{self, Key};
use crate::value::{Atom, Function, Members, Sequence, Value};

/// The most fields a layout may have before allocation gives up.
pub const FIELD_LIMIT: usize = 16384;

/// How tables that share an inner axis are ordered.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TableOrder {
    /// Keep the inner index together: the search order.
    Inner,
    /// Keep one owner's fields together: the direct-induction order.
    Outer,
}

/// The allocation choices of one bind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// Ablation: allocate each variable whole, in declaration order.
    pub order_by_path: bool,
    /// The table order; none under value-permutation symmetry.
    pub table_order: Option<TableOrder>,
    /// The most state bits the layout may use.
    pub state_bit_limit: u32,
    /// Whether an invariant whose diagram is large may be bound as several
    /// entries of [`Model::properties`](crate::model::Model::properties) with
    /// its name. Only for a search that reads each of them on every row.
    pub conjuncts: bool,
}

/// One field found by the walk: the variable's position among the state
/// variables, its path, and its scalar alternatives (none for a set member).
struct Found {
    var: usize,
    path: Path,
    choices: Option<Vec<Key>>,
}

/// The walk of the layout types: the fields in walk order and the inner
/// domains with their weights, in first-seen order (Python's `Counter`).
struct Walk<'p> {
    permuted: &'p HashSet<&'p str>,
    limit: u32,
    planned_bits: u64,
    fields_visited: usize,
    leaves: Vec<Found>,
    domains: OrderedMap<Vec<Key>, u64>,
}

/// Whether `key` is one of the permuted model values.
fn is_permuted(permuted: &HashSet<&str>, key: &Key) -> bool {
    matches!(key, Key::Model(name) if permuted.contains(name.as_str()))
}

/// Whether `key` holds a permuted model value below its top level, as a
/// member of a set, a component of a tuple or a field of a record. Swapping
/// index bits renames only a whole key, so such a layout needs value
/// permutation.
fn nests_permuted(permuted: &HashSet<&str>, key: &Key) -> bool {
    let holds = |item: &Key| is_permuted(permuted, item) || nests_permuted(permuted, item);
    match key {
        Key::Subset(items) | Key::Tuple(items) => items.iter().any(holds),
        Key::Record(fields) => fields.iter().any(|(_, item)| holds(item)),
        _ => false,
    }
}

/// An inferred powerset's domain lists all member bit positions. The
/// member kinds are checked when an operation compares actual sets.
fn member_keys(cx: &mut Cx<'_>, domain: &Value) -> Result<Vec<Key>, Error> {
    if cx.model.grown_layout
        && let Value::Members(set) = domain
        && set.items.values().all(|when| cx.manager.is_true(when))
        && crate::ops::split_members(set.items.keys()).is_ok()
    {
        return pyrepr::sorted(set.items.keys().cloned());
    }
    dialect::static_set(cx, domain)
}

/// The index keys of a function or set domain, in `repr` order.
///
/// # Errors
///
/// The [`static_set`](crate::dialect::Dialect::static_set) hook's refusal,
/// and a request for value permutation when the domain holds some of the
/// permuted model values but not all, or holds one inside a key.
fn indices(cx: &mut Cx<'_>, permuted: &HashSet<&str>, bound: &Value) -> Result<Vec<Key>, Error> {
    let mut seen = HashSet::new();
    let keys: Vec<Key> = match bound {
        Value::FunctionSpace(space) => dialect::static_set(cx, &space.domain)?,
        Value::PowerSet(set) => member_keys(cx, &set.domain)?,
        _ => {
            return Err(Error::Bug(
                "index domain without a set or function".to_owned(),
            ));
        }
    }
    .into_iter()
    .filter(|key| seen.insert(key.clone()))
    .collect();
    let touches = keys.iter().any(|key| is_permuted(permuted, key));
    let covers = permuted
        .iter()
        .all(|atom| seen.contains(&Key::Model((*atom).to_owned())));
    require_index_permutation(!touches || covers, "asymmetric finite index domain")?;
    require_index_permutation(
        !keys.iter().any(|key| nests_permuted(permuted, key)),
        "permuted atoms inside an index key",
    )?;
    pyrepr::sorted(keys)
}

/// The number of bits a scalar field with `choices` alternatives takes.
fn width(choices: usize) -> u32 {
    let top = choices.saturating_sub(1);
    top.bit_width().max(1)
}

/// Inferred scalar slots store observed alternatives by identity (ADR
/// 0172). An integer sentinel and a later message record can share storage
/// even when comparing them in an expression would be unspecified. Keep
/// the ordinary checks for declared sets, index domains and record fields.
fn scalar_choices(cx: &mut Cx<'_>, bound: &Value) -> Result<Vec<Key>, Error> {
    if cx.dialect.as_any().is::<crate::path::InferredPathDialect>()
        && let Value::Members(set) = bound
        && set
            .items
            .keys()
            .any(|key| matches!(key, Key::Int(_) | Key::BigInt(_)))
        && set.items.keys().any(|key| matches!(key, Key::Record(_)))
        && set.items.iter().all(|(key, when)| {
            cx.manager.is_true(when) && matches!(key, Key::Int(_) | Key::BigInt(_) | Key::Record(_))
        })
    {
        crate::ops::comparable([set.items.keys().filter(|key| matches!(key, Key::Record(_)))])?;
        return pyrepr::sorted(set.items.keys().cloned());
    }
    dialect::static_set(cx, bound)
}

impl Walk<'_> {
    fn exceeds(&self, name: &str) -> Result<(), Error> {
        require(
            self.planned_bits <= u64::from(self.limit),
            &format!(
                "finite layout exceeds {} state bits at {name} ({} bits so far)",
                self.limit, self.planned_bits
            ),
        )
    }

    /// Python's `describe`: checks the size while it walks, because nested
    /// functions can expand overwhelmingly before the first bit exists.
    fn describe(
        &mut self,
        cx: &mut Cx<'_>,
        var: usize,
        name: &str,
        bound: &Value,
        path: &Path,
        inner_domain: &[Key],
    ) -> Result<(), Error> {
        self.fields_visited += 1;
        require(
            self.fields_visited <= FIELD_LIMIT,
            "finite layout exceeds 16384 fields",
        )?;
        match bound {
            Value::FunctionSpace(space) => {
                let keys = indices(cx, self.permuted, bound)?;
                for key in &keys {
                    let mut inner = path.clone();
                    inner.push(key.clone());
                    cx.nested(|cx| self.describe(cx, var, name, &space.codomain, &inner, &keys))?;
                }
                Ok(())
            }
            Value::RecordSpace(space) => {
                let keys: Vec<Key> = space.0.iter().map(|(key, _)| key.clone()).collect();
                for (key, field) in &space.0 {
                    let mut inner = path.clone();
                    inner.push(key.clone());
                    cx.nested(|cx| self.describe(cx, var, name, field, &inner, &keys))?;
                }
                Ok(())
            }
            Value::PowerSet(_) => {
                let keys = indices(cx, self.permuted, bound)?;
                self.planned_bits += keys.len() as u64;
                self.exceeds(name)?;
                for key in &keys {
                    let mut inner = path.clone();
                    inner.push(key.clone());
                    self.leaves.push(Found {
                        var,
                        path: inner,
                        choices: None,
                    });
                }
                let weight = keys.len() as u64;
                *self.domains.get_or_insert_with(keys, || 0) += weight;
                Ok(())
            }
            Value::SparseSpace(space) => {
                require(
                    self.permuted.is_empty(),
                    "value-permutation symmetry with a sparse layout",
                )?;
                for (key, choices) in &space.0 {
                    let mut inner = path.clone();
                    inner.push(key.clone());
                    let mut codes = vec![Key::Tuple(Vec::new())];
                    codes.extend(choices.iter().map(|item| Key::Tuple(vec![item.clone()])));
                    self.scalar(name, var, codes, &inner, inner_domain)?;
                }
                Ok(())
            }
            Value::SeqSpace(space) => {
                require(
                    self.permuted.is_empty(),
                    "value-permutation symmetry with a structural sequence layout",
                )?;
                let lengths = (0..=space.capacity)
                    .map(|length| {
                        i64::try_from(length)
                            .map(Key::Int)
                            .map_err(|_| Error::Bug("a sequence capacity beyond 2^63".to_owned()))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.scalar(name, var, lengths, &sequence_path(path, 0)?, inner_domain)?;
                if space.capacity > 0 {
                    let element = dialect::static_set(cx, &space.element)?;
                    for position in 1..=space.capacity {
                        let field = sequence_path(path, position)?;
                        self.scalar(name, var, element.clone(), &field, inner_domain)?;
                    }
                }
                Ok(())
            }
            _ => {
                let choices = scalar_choices(cx, bound)?;
                self.scalar(name, var, choices, path, inner_domain)
            }
        }
    }

    /// The scalar field at `path` over `choices`.
    fn scalar(
        &mut self,
        name: &str,
        var: usize,
        choices: Vec<Key>,
        path: &Path,
        inner_domain: &[Key],
    ) -> Result<(), Error> {
        require(!choices.is_empty(), "empty scalar domain")?;
        require_index_permutation(
            !choices
                .iter()
                .any(|key| is_permuted(self.permuted, key) || nests_permuted(self.permuted, key)),
            "permuted atoms in a scalar field",
        )?;
        self.planned_bits += u64::from(width(choices.len()));
        self.exceeds(name)?;
        *self.domains.get_or_insert_with(inner_domain.to_vec(), || 0) += 1;
        self.leaves.push(Found {
            var,
            path: path.clone(),
            choices: Some(choices),
        });
        Ok(())
    }
}

/// The path of a structural sequence field's length (`position` 0) or of
/// its value at `position`.
///
/// # Errors
///
/// [`Error::Bug`] for a position beyond 2^63.
pub fn sequence_path(path: &Path, position: usize) -> Result<Path, Error> {
    let mut inner = path.clone();
    inner.push(Key::Int(i64::try_from(position).map_err(|_| {
        Error::Bug("a sequence position beyond 2^63".to_owned())
    })?));
    Ok(inner)
}

/// The first of the most used non-empty domains in first-seen order:
/// Python's `max(..., key=domains.get)`.
fn most_used<'a>(domains: impl Iterator<Item = (&'a Vec<Key>, &'a u64)>) -> Vec<Key> {
    let mut best: Option<(&Vec<Key>, u64)> = None;
    for (domain, &uses) in domains {
        if best.is_none_or(|(_, most)| uses > most) {
            best = Some((domain, uses));
        }
    }
    best.map(|(domain, _)| domain.clone()).unwrap_or_default()
}

/// The model values in a key: the key itself, or those of a record's fields.
fn model_values<'k>(key: &'k Key, out: &mut Vec<&'k str>) {
    match key {
        Key::Model(name) => out.push(name),
        Key::Record(fields) => {
            for (_, field) in fields {
                model_values(field, out);
            }
        }
        _ => {}
    }
}

/// A leaf's place in the order: the Python `sort_key` (with `order` inside
/// it) as one tuple. Under `order_by_path` only `var` and `reprs` differ.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct SortKey {
    owner: String,
    group: i64,
    role: i64,
    outer: String,
    var: usize,
    reprs: Vec<String>,
}

/// What `order` needs besides the leaf.
struct Ordering<'a> {
    clusters: &'a [Key],
    atoms: &'a [String],
    whole_domains: bool,
    cluster_record_fields: bool,
    shared_tables: &'a HashSet<usize>,
    owner_indexed: &'a HashSet<usize>,
    order_by_path: bool,
}

fn position(clusters: &[Key], key: &Key) -> Option<i64> {
    clusters
        .iter()
        .position(|cluster| cluster == key)
        .and_then(|at| i64::try_from(at).ok())
}

impl Ordering<'_> {
    /// Python's `sort_key(leaf)`, and the group and role `order` gives.
    fn key(&self, leaf: &Found) -> Result<(SortKey, i64, i64), Error> {
        let inner = leaf.path.get(1..).unwrap_or_default();
        let mut group = inner
            .iter()
            .rev()
            .find_map(|key| position(self.clusters, key))
            .unwrap_or(-1);
        if self.whole_domains {
            group = -1;
            'keys: for key in inner.iter().rev() {
                let mut atoms = Vec::new();
                model_values(key, &mut atoms);
                for atom in atoms {
                    if let Some(at) = position(self.clusters, &Key::Model(atom.to_owned())) {
                        group = at;
                        break 'keys;
                    }
                }
            }
        }
        if self.cluster_record_fields && group < 0 {
            for key in inner {
                if let Key::Record(fields) = key {
                    group = fields
                        .iter()
                        .find_map(|(_, value)| position(self.clusters, value))
                        .unwrap_or(-1);
                    if group >= 0 {
                        break;
                    }
                }
            }
        }
        let roles: Vec<usize> = inner
            .iter()
            .filter_map(|key| match key {
                Key::Model(name) => self.atoms.iter().position(|atom| atom == name),
                _ => None,
            })
            .collect();
        require_index_permutation(roles.len() <= 1, "multiple permuted indices in one path")?;
        let role = roles
            .first()
            .and_then(|&role| i64::try_from(role).ok())
            .unwrap_or(-1);
        let second = || -> Result<String, Error> {
            match leaf.path.get(1) {
                Some(key) => pyrepr::repr(key),
                None => Err(Error::refusal("tuple index out of range")),
            }
        };
        let reprs = pyrepr::path_reprs(&leaf.path)?;
        if self.order_by_path {
            let key = SortKey {
                owner: String::new(),
                group: 0,
                role: 0,
                outer: String::new(),
                var: leaf.var,
                reprs,
            };
            return Ok((key, group, role));
        }
        let outer = if self.shared_tables.contains(&leaf.var) {
            second()?
        } else {
            String::new()
        };
        let owner = if self.owner_indexed.contains(&leaf.var) {
            second()?
        } else {
            String::new()
        };
        let key = SortKey {
            owner,
            group,
            role,
            outer,
            var: leaf.var,
            reprs,
        };
        Ok((key, group, role))
    }
}

/// A slot of a permuted model value's fields: the variable, its path with
/// that value's own index left out, and the bit of the field.
type Relative = (usize, Vec<Option<Key>>, u32);

/// Allocates the bits of `types` and builds the current-state values.
///
/// The fields are walked in the order of the state variables, each sized as
/// it is reached. Bits of paths that share the most used inner index are
/// placed near one another; tables over one outer domain, a permuted model
/// value's fields and, for direct induction, one owner's fields are kept
/// together as the Python engine keeps them.
///
/// # Errors
///
/// A refusal of a layout with more than [`FIELD_LIMIT`] fields or more than
/// `plan.state_bit_limit` bits, of an empty scalar domain, of a domain that
/// is not a constant set; a request for value permutation when the layout
/// cannot be permuted by swapping indices; a stop.
#[allow(
    clippy::too_many_lines,
    reason = "one function, step for step with engine.py's allocate"
)]
pub fn allocate(
    cx: &mut Cx<'_>,
    types: &Types,
    group_atoms: &[String],
    plan: &Plan,
) -> Result<(), Error> {
    let permuted: HashSet<&str> = group_atoms.iter().map(String::as_str).collect();
    let mut walk = Walk {
        permuted: &permuted,
        limit: plan.state_bit_limit,
        planned_bits: 0,
        fields_visited: 0,
        leaves: Vec::new(),
        domains: OrderedMap::new(),
    };
    let names = cx.model.names.clone();
    for (index, name) in names.iter().enumerate() {
        let Some((_, bound)) = types.iter().find(|(var, _)| var.index() == index) else {
            // Python's KeyError, for a dialect whose layout misses a variable.
            return Err(Error::refusal(pyrepr::str_repr(name)?));
        };
        let path = vec![Key::Model(name.clone())];
        walk.describe(cx, index, name, bound, &path, &[])?;
    }
    let Walk {
        leaves, domains, ..
    } = walk;
    let mut clusters = most_used(domains.iter().filter(|(domain, _)| !domain.is_empty()));
    let mut atoms: Vec<String> = group_atoms.to_vec();
    atoms.sort();

    // In a sparse network, messages often contain the same participants
    // that index other local-state fields. Keep related bits near one
    // another instead of separating the entire network from its endpoints.
    let whole_domains = !cx.model.whole_domains.is_empty();
    if whole_domains {
        clusters = most_used(domains.iter().filter(|(domain, _)| {
            !domain.is_empty() && domain.iter().all(|key| matches!(key, Key::Model(_)))
        }));
    }

    // Several labeled tables can describe one object at the same pair of
    // indices. Keep those fields together inside the primary group when the
    // tables share their whole outer domain, so coincidentally shared keys
    // cannot associate unrelated layouts. Refined domains have their own
    // order.
    let mut outer_domains: OrderedMap<usize, Vec<Key>> = OrderedMap::new();
    if plan.table_order.is_some()
        && !clusters.is_empty()
        && atoms.is_empty()
        && !cx.model.refining
        && !plan.order_by_path
    {
        for (var, bound) in types.iter() {
            let Value::FunctionSpace(space) = bound else {
                continue;
            };
            if !matches!(space.codomain, Value::FunctionSpace(_) | Value::PowerSet(_)) {
                continue;
            }
            let inner = indices(cx, &permuted, &space.codomain)?;
            let outer = indices(cx, &permuted, bound)?;
            if inner == clusters && outer.iter().all(|key| !inner.contains(key)) {
                outer_domains.insert(var.index(), outer);
            }
        }
    }
    let mut uses: OrderedMap<&Vec<Key>, usize> = OrderedMap::new();
    for domain in outer_domains.values() {
        *uses.get_or_insert_with(domain, || 0) += 1;
    }
    let shared_tables: HashSet<usize> = outer_domains
        .iter()
        .filter(|(_, domain)| uses.get(domain).is_some_and(|&count| count > 1))
        .map(|(&var, _)| var)
        .collect();

    // Direct induction checks obligations over all encoded states. With many
    // owners, keep one owner's cross-key conditions adjacent. If the inner
    // axis is a singleton, search also benefits from placing each owner's
    // membership bit beside its fields.
    let wide_axes: Vec<&Vec<Key>> = outer_domains
        .iter()
        .filter(|(var, domain)| {
            shared_tables.contains(var)
                && (plan.table_order == Some(TableOrder::Outer) || clusters.len() == 1)
                && domain.len() > clusters.len()
        })
        .map(|(_, domain)| domain)
        .collect();
    let mut owner_indexed = HashSet::new();
    if !wide_axes.is_empty() {
        for (var, bound) in types.iter() {
            if !matches!(bound, Value::FunctionSpace(_) | Value::PowerSet(_)) {
                continue;
            }
            let keys = indices(cx, &permuted, bound)?;
            if wide_axes.contains(&&keys) {
                owner_indexed.insert(var.index());
            }
        }
    }

    let ordering = Ordering {
        clusters: &clusters,
        atoms: &atoms,
        whole_domains,
        cluster_record_fields: cx.dialect.cluster_record_fields(),
        shared_tables: &shared_tables,
        owner_indexed: &owner_indexed,
        order_by_path: plan.order_by_path,
    };
    let mut keyed = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        let (key, group, role) = ordering.key(&leaf)?;
        keyed.push((key, group, role, leaf));
    }
    // A stable sort, as Python's.
    keyed.sort_by(|left, right| left.0.cmp(&right.0));

    // Record relative path identities as well as bit positions, so that a
    // permutation of outer or inner function indices moves the right fields.
    let mut role_fields: Vec<OrderedMap<Relative, Bit>> = vec![OrderedMap::new(); atoms.len()];
    for (_, group, role, leaf) in keyed {
        let bits = leaf
            .choices
            .as_ref()
            .map_or(1, |choices| width(choices.len()));
        let mut fields = Vec::with_capacity(bits as usize);
        for bit in 0..bits {
            let at = Bit(cx.model.width);
            if at.0 >= cx.manager.pairs() {
                return Err(Error::Bug(format!(
                    "the layout needs bit {} beyond the manager's {}",
                    at.0,
                    cx.manager.pairs()
                )));
            }
            cx.model.width += 1;
            cx.model.groups.push(group);
            if let Ok(role) = usize::try_from(role) {
                let ident = &atoms[role];
                let relative: Vec<Option<Key>> = leaf.path[1..]
                    .iter()
                    .map(|k| match k {
                        Key::Model(name) if name == ident => None,
                        _ => Some(k.clone()),
                    })
                    .collect();
                role_fields[role].insert((leaf.var, relative, bit), at);
            }
            fields.push(at);
        }
        let choices = leaf.choices.map(|mut choices| {
            let codes = 1_usize << bits;
            choices.extend((choices.len()..codes).map(Key::Padding));
            choices
        });
        cx.model.layout.insert(
            leaf.path,
            Leaf {
                bits: fields,
                choices,
            },
        );
    }
    cx.model.roles = Vec::new();
    if let Some(first) = role_fields.first() {
        // Keep the common slot order independent of the bit order. Every
        // index domain holds all permuted values or none and a function's
        // codomain is shared, so the base dialect always passes this check;
        // it stays as Python has it.
        let slots: Vec<Relative> = first.keys().cloned().collect();
        for fields in &role_fields {
            require(
                fields.len() == slots.len() && slots.iter().all(|slot| fields.contains_key(slot)),
                "asymmetric finite layout",
            )?;
            let lane = slots
                .iter()
                .filter_map(|slot| fields.get(slot).copied())
                .collect();
            cx.model.roles.push(lane);
        }
    }

    cx.model.records.clear();
    let mut state = OrderedMap::new();
    for (var, bound) in types.iter() {
        let name = cx.model.names.get(var.index()).cloned().ok_or_else(|| {
            Error::Bug(format!("state variable {} is outside the document", var.0))
        })?;
        let value = build(cx, bound, &vec![Key::Model(name)])?;
        state.insert(*var, value);
    }
    cx.model.state = state;
    Ok(())
}

/// The current-state value of the field at `path` bounded by `bound`.
fn build(cx: &mut Cx<'_>, bound: &Value, path: &Path) -> Result<Value, Error> {
    cx.nested(|cx| match bound {
        Value::FunctionSpace(space) => {
            let mut function = Function::default();
            for key in dialect::static_set(cx, &space.domain)? {
                let mut inner = path.clone();
                inner.push(key.clone());
                let value = build(cx, &space.codomain, &inner)?;
                function.0.insert(key, value);
            }
            Ok(function.into())
        }
        Value::RecordSpace(space) => {
            // A witness writes the field at this path as a record.
            cx.model.records.push(path.clone());
            let mut function = Function::default();
            for (key, field) in &space.0 {
                let mut inner = path.clone();
                inner.push(key.clone());
                let value = build(cx, field, &inner)?;
                function.0.insert(key.clone(), value);
            }
            Ok(function.into())
        }
        Value::PowerSet(set) => {
            let mut members = Members::default();
            for key in member_keys(cx, &set.domain)? {
                let mut inner = path.clone();
                inner.push(key.clone());
                let bit = leaf(cx, &inner)?
                    .bits
                    .first()
                    .copied()
                    .ok_or_else(|| Error::Bug("a set member's field has no bit".to_owned()))?;
                let member = cx.manager.current(bit)?;
                members.items.insert(key, member);
            }
            Ok(members.into())
        }
        Value::SparseSpace(space) => {
            let mut slots = crate::value::SparseFunction::default();
            for key in space.0.keys() {
                let mut inner = path.clone();
                inner.push(key.clone());
                let codes = scalar(cx, &inner)?;
                slots
                    .0
                    .insert(key.clone(), crate::eval::sparse::slot(cx, codes)?);
            }
            Ok(Value::Sparse(std::rc::Rc::new(slots)))
        }
        Value::SeqSpace(space) => {
            let len = scalar(cx, &sequence_path(path, 0)?)?;
            let mut slots = Vec::with_capacity(space.capacity);
            for position in 1..=space.capacity {
                slots.push(scalar(cx, &sequence_path(path, position)?)?.into());
            }
            Ok(Sequence { len, slots }.into())
        }
        _ => Ok(scalar(cx, path)?.into()),
    })
}

/// The current-state value of the scalar field at `path`.
fn scalar(cx: &mut Cx<'_>, path: &Path) -> Result<Atom, Error> {
    let field = leaf(cx, path)?.clone();
    let mut currents = Vec::with_capacity(field.bits.len());
    for &bit in &field.bits {
        currents.push(cx.manager.current(bit)?);
    }
    let mut atom = Atom::default();
    for (code, key) in field.choices.unwrap_or_default().into_iter().enumerate() {
        let when = cx.manager.encoding(&currents, code as u64)?;
        atom.0.insert(key, when);
    }
    Ok(atom)
}

fn leaf<'m>(cx: &'m Cx<'_>, path: &Path) -> Result<&'m Leaf, Error> {
    cx.model
        .layout
        .get(path)
        .ok_or_else(|| Error::Bug("a layout path has no field".to_owned()))
}
