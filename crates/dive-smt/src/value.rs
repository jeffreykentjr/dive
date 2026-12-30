//! Symbolic values: per kind, the condition under which the value has that
//! kind, and its content.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::rc::Rc;

use dive_symbolic::datum::Datum;
use num_bigint::BigInt;

use crate::script::{Name, Script};

/// A member of a symbolic set or a field of a symbolic function: present when
/// `guard` holds.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Elem {
    pub(crate) guard: Name,
    pub(crate) value: Rc<Value>,
    /// The member, when it is a constant.
    pub(crate) datum: Option<Datum>,
}

/// The entries of a function: key to presence and value.
pub(crate) type Entries = BTreeMap<Datum, (Name, Rc<Value>)>;

/// The domains of one record set or Cartesian product. Even an empty
/// product checks membership in each component up to the first mismatch.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Product {
    pub(crate) guard: Name,
    pub(crate) record: bool,
    /// After a statically empty domain, only the remaining keys are
    /// needed. Their domains are built but never enumerated.
    pub(crate) fields: Rc<Vec<(Datum, Option<Value>)>>,
}

/// A value with one guarded alternative per kind; the guards are disjoint.
#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Value {
    pub(crate) boolean: Option<(Name, Name)>,
    pub(crate) int: Option<(Name, Name)>,
    /// Strings and model values, each with the condition of being it.
    pub(crate) atoms: BTreeMap<Datum, Name>,
    /// Functions, records, tuples and sequences.
    pub(crate) fun: Option<(Name, Rc<Entries>)>,
    pub(crate) set: Option<(Name, Rc<Vec<Elem>>)>,
    /// A conditional expression can select products with different domains.
    pub(crate) products: Vec<Product>,
}

impl Value {
    pub(crate) fn boolean(truth: Name) -> Self {
        Self {
            boolean: Some((Script::truth(true), truth)),
            ..Self::default()
        }
    }

    pub(crate) fn int(term: Name) -> Self {
        Self {
            int: Some((Script::truth(true), term)),
            ..Self::default()
        }
    }

    pub(crate) fn fun(entries: Entries) -> Self {
        Self {
            fun: Some((Script::truth(true), Rc::new(entries))),
            ..Self::default()
        }
    }

    pub(crate) fn set(elems: Vec<Elem>) -> Self {
        Self {
            set: Some((Script::truth(true), Rc::new(elems))),
            ..Self::default()
        }
    }

    /// The value of a constant.
    pub(crate) fn constant(script: &mut Script, datum: &Datum) -> Self {
        let yes = Script::truth(true);
        let entry = |script: &mut Script, value: &Datum| {
            (Script::truth(true), Rc::new(Self::constant(script, value)))
        };
        match datum {
            Datum::Bool(flag) => Self::boolean(Script::truth(*flag)),
            Datum::Int(number) => Self::int(script.int(number)),
            Datum::Str(_) | Datum::Model(_) => Self {
                atoms: BTreeMap::from([(datum.clone(), yes)]),
                ..Self::default()
            },
            Datum::Tuple(items) => Self::fun(
                items
                    .iter()
                    .zip(1_u64..)
                    .map(|(x, at)| (Datum::Int(BigInt::from(at)), entry(script, x)))
                    .collect(),
            ),
            Datum::Record(fields) => Self::fun(
                fields
                    .iter()
                    .map(|(k, x)| (Datum::Str(k.clone()), entry(script, x)))
                    .collect(),
            ),
            Datum::Function(pairs) => Self::fun(
                pairs
                    .iter()
                    .map(|(k, x)| (k.clone(), entry(script, x)))
                    .collect(),
            ),
            Datum::Set(items) => Self::set(
                items
                    .iter()
                    .map(|x| Elem {
                        guard: Script::truth(true),
                        value: Rc::new(Self::constant(script, x)),
                        datum: Some(x.clone()),
                    })
                    .collect(),
            ),
        }
    }

    /// The integer this value is, when it can be of no other kind.
    pub(crate) fn integer_only(&self) -> Option<Name> {
        let (guard, term) = self.int.as_ref()?;
        (Script::known(guard) == Some(true)).then(|| term.clone())
    }

    /// The constant this value is, when it depends on nothing.
    pub(crate) fn datum(&self, script: &Script) -> Option<Datum> {
        let decide = |name: &str| Script::known(name);
        let mut found = Vec::new();
        if let Some((guard, truth)) = &self.boolean
            && decide(guard) != Some(false)
        {
            found.push(Datum::Bool(decide(guard).and(decide(truth))?));
        }
        if let Some((guard, term)) = &self.int
            && decide(guard) != Some(false)
        {
            decide(guard)?;
            found.push(Datum::Int(script.literal(term)?.clone()));
        }
        for (atom, guard) in &self.atoms {
            if decide(guard)? {
                found.push(atom.clone());
            }
        }
        if let Some((guard, entries)) = &self.fun
            && decide(guard)?
        {
            let mut pairs = Vec::new();
            for (key, (present, value)) in entries.iter() {
                if decide(present)? {
                    pairs.push((key.clone(), value.datum(script)?));
                }
            }
            found.push(Datum::function(pairs)?);
        }
        if let Some((guard, elems)) = &self.set
            && decide(guard)?
        {
            let mut members = Vec::new();
            for elem in elems.iter() {
                if decide(&elem.guard)? {
                    members.push(elem.value.datum(script)?);
                }
            }
            found.push(Datum::set(members));
        }
        if found.len() == 1 { found.pop() } else { None }
    }

    /// Every symbol the value reads.
    pub(crate) fn symbols(&self, out: &mut BTreeSet<Name>) {
        let mut add = |name: &str| {
            if name.starts_with('c') || name.starts_with('n') {
                out.insert(name.to_owned());
            }
        };
        for (guard, term) in self.boolean.iter().chain(&self.int) {
            add(guard);
            add(term);
        }
        for guard in self.atoms.values() {
            add(guard);
        }
        if let Some((guard, entries)) = &self.fun {
            add(guard);
            for (present, value) in entries.values() {
                if present.starts_with('c') || present.starts_with('n') {
                    out.insert(present.clone());
                }
                value.symbols(out);
            }
        }
        if let Some((guard, elems)) = &self.set {
            if guard.starts_with('c') || guard.starts_with('n') {
                out.insert(guard.clone());
            }
            for elem in elems.iter() {
                if elem.guard.starts_with('c') || elem.guard.starts_with('n') {
                    out.insert(elem.guard.clone());
                }
                elem.value.symbols(out);
            }
        }
    }

    /// The value in the model `model`, which gives each symbol's value in
    /// SMT-LIB text.
    pub(crate) fn decode(&self, script: &Script, model: &BTreeMap<Name, String>) -> Option<Datum> {
        let text = |name: &str| model.get(name).map_or(name, String::as_str).to_owned();
        let holds = |name: &str| text(name) == "true";
        if let Some((guard, truth)) = &self.boolean
            && holds(guard)
        {
            return Some(Datum::Bool(holds(truth)));
        }
        if let Some((guard, term)) = &self.int
            && holds(guard)
        {
            let value = text(term);
            if let Some(known) = script.literal(&value) {
                return Some(Datum::Int(known.clone()));
            }
            let digits = value
                .strip_prefix("(-")
                .and_then(|rest| rest.strip_suffix(')'));
            return match digits {
                Some(digits) => digits.trim().parse::<BigInt>().ok().map(|n| Datum::Int(-n)),
                None => value.parse().ok().map(Datum::Int),
            };
        }
        if let Some((atom, _)) = self.atoms.iter().find(|(_, guard)| holds(guard)) {
            return Some(atom.clone());
        }
        if let Some((guard, entries)) = &self.fun
            && holds(guard)
        {
            let mut pairs = Vec::new();
            for (key, (present, value)) in entries.iter() {
                if holds(present) {
                    pairs.push((key.clone(), value.decode(script, model)?));
                }
            }
            return Datum::function(pairs);
        }
        if let Some((guard, elems)) = &self.set
            && holds(guard)
        {
            let mut members = Vec::new();
            for elem in elems.iter() {
                if holds(&elem.guard) {
                    members.push(elem.value.decode(script, model)?);
                }
            }
            return Some(Datum::set(members));
        }
        None
    }
}
