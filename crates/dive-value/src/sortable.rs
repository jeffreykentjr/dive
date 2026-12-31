//! Whether a set can be put in order without comparing values of different
//! kinds (ADR 0172).
//!
//! TLA+ says nothing about `1 = "a"`, so no order of `{1, "a"}` means
//! anything, and TLC stops when it has to sort that set. The same holds at any
//! depth: `{<<1, 3>>, <<"a", 2>>}` and `{{1, "a"}, {3}}` have no order either.
//!
//! Strings, model values and the fields of records are ordered by name, and
//! TLC takes the order of the names from their first use in the module. That
//! is one order for the whole set, at every depth. A set has an order when at
//! least one order of the names sorts it, in which every two elements are told
//! apart by two values of one kind: `{[a |-> 1, b |-> 2], [a |-> "x", b |-> 1]}`
//! is sorted when `b` comes before `a`. Both evaluators read a set in the
//! canonical order, with the names in the order of their characters, so such
//! an order gives them no result: `a` comes first there, and `1` before `"x"`
//! means nothing. [`SortOrder::Other`] tells this case apart.
//!
//! Both evaluators describe their values as [`Parts`] and ask
//! [`Parts::sort_order`], so that they decide alike.
//!
//! # The search
//!
//! The elements are never compared pair by pair. Functions with one domain are
//! split by the value of one argument after another; a split is good when the
//! values it tells apart have an order themselves. For records, the names that
//! are still undecided choose the argument, and the search tries each of them.
//! Every failure keeps the choices it depends on, so that a choice that had no
//! part in it is not tried again. A field on which no undecided pair mixes
//! kinds needs no choice.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::rc::Rc;

use crate::Int;

/// Whether a set has an order that compares only values of one kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SortOrder {
    /// The canonical order sorts it, with the names in the order of their
    /// characters.
    Exists,
    /// The canonical order compares two values of different kinds, and some
    /// other order of the names sorts it.
    Other,
    /// Every order of the names compares two values of different kinds.
    Missing,
    /// The search was too long to tell.
    Unknown,
}

/// What is known about the order of a set, kept with it
/// ([`crate::Set::keep_known_order`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Known {
    /// The canonical order compares only values of one kind.
    Canonical,
    /// It does not, and this is what the search found.
    Searched(SortOrder),
}

/// A value described in [`Parts`]. Two of one `Parts` are equal exactly when
/// they describe equal values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Part(u32);

/// A name's place in [`Parts::names`].
type Name = u32;

/// The name `""`, which is also the value `<<>>`.
const EMPTY_NAME: Name = 0;

#[derive(Clone, PartialEq, Eq, Hash)]
enum Node {
    Model(Name),
    Bool(bool),
    Int(Int),
    Str(Name),
    /// `""` and `<<>>`, one value that is a string and a function.
    Empty,
    /// A function over `lo..`, not empty.
    Seq(i64, Rc<[Part]>),
    /// Any other function: its arguments, sorted as parts, and their values.
    Fcn(Rc<[Part]>, Rc<[Part]>),
    /// The elements, sorted as parts.
    Set(Rc<[Part]>),
    /// A set whose elements are not listed, such as `Nat`.
    Unlisted(u64),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Bool,
    Int,
    Str,
    Set,
    Fcn,
}

/// The values of a set, described for [`Parts::sort_order`].
///
/// ```
/// use dive_value::{Int, sortable::{Parts, SortOrder}};
///
/// // {<<1, 3>>, <<"a", 2>>}
/// let mut parts = Parts::default();
/// let (one, a) = (parts.int(Int::Small(1)), parts.string("a"));
/// let (two, three) = (parts.int(Int::Small(2)), parts.int(Int::Small(3)));
/// let pairs = vec![parts.sequence(1, vec![one, three]), parts.sequence(1, vec![a, two])];
/// assert_eq!(parts.sort_order(&[pairs]), SortOrder::Missing);
///
/// // {<<3, 1>>, <<2, "a">>}: the first components decide.
/// let pairs = vec![parts.sequence(1, vec![three, one]), parts.sequence(1, vec![two, a])];
/// assert_eq!(parts.sort_order(&[pairs]), SortOrder::Exists);
/// ```
pub struct Parts {
    nodes: Vec<Node>,
    index: HashMap<Node, Part>,
    names: Vec<Box<str>>,
    name_index: HashMap<Box<str>, Name>,
}

impl Default for Parts {
    fn default() -> Self {
        Self {
            nodes: Vec::new(),
            index: HashMap::new(),
            names: vec!["".into()],
            name_index: HashMap::from([("".into(), EMPTY_NAME)]),
        }
    }
}

impl Parts {
    fn add(&mut self, node: Node) -> Part {
        if let Some(&part) = self.index.get(&node) {
            return part;
        }
        let part = Part(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node.clone());
        self.index.insert(node, part);
        part
    }

    fn name(&mut self, text: &str) -> Name {
        if let Some(&name) = self.name_index.get(text) {
            return name;
        }
        let name = Name::try_from(self.names.len()).unwrap_or(Name::MAX);
        self.names.push(text.into());
        self.name_index.insert(text.into(), name);
        name
    }

    /// A model value.
    pub fn model(&mut self, name: &str) -> Part {
        let name = self.name(name);
        self.add(Node::Model(name))
    }

    /// A boolean.
    pub fn boolean(&mut self, value: bool) -> Part {
        self.add(Node::Bool(value))
    }

    /// An integer.
    pub fn int(&mut self, value: Int) -> Part {
        self.add(Node::Int(value))
    }

    /// A string.
    pub fn string(&mut self, text: &str) -> Part {
        if text.is_empty() {
            return self.add(Node::Empty);
        }
        let name = self.name(text);
        self.add(Node::Str(name))
    }

    /// A function over `lo..lo + n - 1`: a tuple when `lo` is 1.
    pub fn sequence(&mut self, lo: i64, values: Vec<Part>) -> Part {
        if values.is_empty() {
            return self.add(Node::Empty);
        }
        self.add(Node::Seq(lo, values.into()))
    }

    /// A function from its pairs of argument and value.
    pub fn function(&mut self, mut pairs: Vec<(Part, Part)>) -> Part {
        let mut ints: Vec<(i64, Part)> = Vec::new();
        for &(key, value) in &pairs {
            match self.node(key) {
                Node::Int(Int::Small(k)) => ints.push((*k, value)),
                _ => break,
            }
        }
        if ints.len() == pairs.len() {
            ints.sort_unstable();
            let next = |w: &[(i64, Part)]| w[0].0.checked_add(1) == Some(w[1].0);
            if ints.windows(2).all(next) {
                let lo = ints.first().map_or(1, |first| first.0);
                return self.sequence(lo, ints.into_iter().map(|(_, value)| value).collect());
            }
        }
        pairs.sort_unstable();
        let (keys, values): (Vec<Part>, Vec<Part>) = pairs.into_iter().unzip();
        self.add(Node::Fcn(keys.into(), values.into()))
    }

    /// A set from its elements, or from the written elements of a set whose
    /// size depends on an equality TLA+ leaves open.
    pub fn set(&mut self, mut elems: Vec<Part>) -> Part {
        elems.sort_unstable();
        elems.dedup();
        self.add(Node::Set(elems.into()))
    }

    /// A set whose elements cannot be listed, such as `Nat`. Sets with
    /// different `id`s differ.
    pub fn unlisted(&mut self, id: u64) -> Part {
        self.add(Node::Unlisted(id))
    }

    fn node(&self, part: Part) -> &Node {
        &self.nodes[part.0 as usize]
    }

    /// TLC's type of a model value: the first UTF-16 unit of a name whose
    /// second is `_` and that has more. TLC compares a typed one only with
    /// model values of its type and untyped ones.
    fn model_type(&self, name: Name) -> Option<u16> {
        let mut units = self.names[name as usize].encode_utf16();
        let (first, second) = (units.next()?, units.next()?);
        (second == u16::from(b'_') && units.next().is_some()).then_some(first)
    }

    /// Which one order of the names sorts every one of `lists`, each the
    /// elements of a set or the arguments of a function in any order.
    #[must_use]
    pub fn sort_order(&mut self, lists: &[Vec<Part>]) -> SortOrder {
        // The canonical order of names first: most sets need no search.
        if Search::new(self, true).check(lists).is_ok() {
            return SortOrder::Exists;
        }
        match Search::new(self, false).solve(lists, 0) {
            Ok(()) => SortOrder::Other,
            Err(Stop::Mixed(_)) => SortOrder::Missing,
            Err(Stop::Ask(_) | Stop::Spent) => SortOrder::Unknown,
        }
    }
}

/// A set of choices, one bit for each depth of [`Search::solve`].
type Choices = u128;

/// Why a list is not known to have an order.
enum Stop {
    /// Two values of different kinds decide, given these choices.
    Mixed(Choices),
    /// It depends on which of some names comes first.
    Ask(Ask),
    /// The search is too long.
    Spent,
}

struct Ask {
    /// The names, one of which comes first.
    all: Vec<Name>,
    /// Those worth trying, the best first.
    tries: Vec<Name>,
    /// The choices because of which the others fail.
    why: Choices,
}

type Sorted<T = ()> = Result<T, Stop>;

/// The least work a search may do, in values visited.
const WORK: u64 = 1 << 22;

/// One order of the names, known in part.
struct Search<'a> {
    parts: &'a mut Parts,
    /// Whether the names are in the order of their characters.
    by_text: bool,
    /// The pairs of names of which the first is known to come before the
    /// second, with the choices that follows from.
    before: HashMap<(Name, Name), Choices>,
    /// The names in `before`.
    placed: Vec<Name>,
    /// Sets whose elements are known to have an order (or not) whatever is
    /// still unknown.
    settled: HashMap<Part, bool>,
    /// Whether an answer about two names was used.
    used: bool,
    /// The choices the answers about names used.
    trace: Choices,
    left: u64,
}

impl<'a> Search<'a> {
    fn new(parts: &'a mut Parts, by_text: bool) -> Self {
        let left = if by_text {
            u64::MAX
        } else {
            WORK.saturating_add(256 * parts.nodes.len() as u64)
        };
        Self {
            parts,
            by_text,
            before: HashMap::new(),
            placed: Vec::new(),
            settled: HashMap::new(),
            used: false,
            trace: 0,
            left,
        }
    }

    fn spend(&mut self, work: usize) -> Sorted {
        self.left = self.left.checked_sub(work as u64).ok_or(Stop::Spent)?;
        Ok(())
    }

    /// Tries the names a list asks about, one after another, as the first of
    /// them. A failure that does not depend on the choice made here would
    /// come back with every other one.
    fn solve(&mut self, lists: &[Vec<Part>], depth: u32) -> Sorted {
        let ask = match self.check(lists) {
            Err(Stop::Ask(ask)) => ask,
            done => return done,
        };
        let Some(bit) = Choices::checked_shl(1, depth) else {
            return Err(Stop::Spent);
        };
        let mut why = ask.why;
        for &first in &ask.tries {
            let earlier = ask
                .all
                .iter()
                .find_map(|&other| self.before.get(&(other, first)));
            if let Some(&because) = earlier {
                why |= because;
                continue;
            }
            let (before, placed) = (self.before.clone(), self.placed.clone());
            for &other in ask.all.iter().filter(|&&other| other != first) {
                self.place(first, other, bit);
            }
            let found = self.solve(lists, depth + 1);
            (self.before, self.placed) = (before, placed);
            match found {
                Err(Stop::Mixed(because)) if because & bit != 0 => why |= because & !bit,
                done => return done,
            }
        }
        Err(Stop::Mixed(why))
    }

    /// Puts `a` before `b`, and with it everything before `a` before
    /// everything after `b`.
    fn place(&mut self, a: Name, b: Name, bit: Choices) {
        for name in [a, b] {
            if !self.placed.contains(&name) {
                self.placed.push(name);
            }
        }
        let known = |s: &Self, x: Name, y: Name| {
            if x == y {
                Some(0)
            } else {
                s.before.get(&(x, y)).copied()
            }
        };
        let mut found = Vec::new();
        for &x in &self.placed {
            let Some(left) = known(self, x, a) else {
                continue;
            };
            for &y in &self.placed {
                if let Some(right) = known(self, b, y)
                    && !self.before.contains_key(&(x, y))
                {
                    found.push(((x, y), left | right | bit));
                }
            }
        }
        self.before.extend(found);
    }

    /// Whether `a` comes before `b`, when that is known.
    fn comes_before(&mut self, a: Name, b: Name) -> Option<bool> {
        self.used = true;
        if self.by_text {
            let names = &self.parts.names;
            return Some(names[a as usize] < names[b as usize]);
        }
        let (answer, why) = match self.before.get(&(a, b)) {
            Some(&why) => (true, why),
            None => (false, *self.before.get(&(b, a))?),
        };
        self.trace |= why;
        Some(answer)
    }

    /// The name of `names` that is known to come first, if one is.
    fn first(&mut self, names: &[Name]) -> Option<Name> {
        self.used = true;
        if self.by_text {
            let text = |name: &Name| &self.parts.names[*name as usize];
            return names.iter().copied().min_by(|a, b| text(a).cmp(text(b)));
        }
        names.iter().copied().find(|&name| {
            let mut why = 0;
            let first = names.iter().filter(|&&other| other != name).all(|&other| {
                self.before
                    .get(&(name, other))
                    .map(|because| why |= because)
                    .is_some()
            });
            if first {
                self.trace |= why;
            }
            first
        })
    }

    /// The question which of `all` comes first.
    fn ask(&self, all: Vec<Name>) -> Stop {
        let mut tries = all.clone();
        tries.sort_by(|&a, &b| self.parts.names[a as usize].cmp(&self.parts.names[b as usize]));
        Stop::Ask(Ask { all, tries, why: 0 })
    }

    fn check(&mut self, lists: &[Vec<Part>]) -> Sorted {
        lists.iter().try_for_each(|list| self.list(list.clone()))
    }

    /// Runs `f`, with the choices it used about names in its failure.
    fn traced(&mut self, f: impl FnOnce(&mut Self) -> Sorted) -> Sorted {
        let outer = std::mem::replace(&mut self.trace, 0);
        let result = f(self);
        let trace = self.trace;
        self.trace |= outer;
        result.map_err(|stop| match stop {
            Stop::Mixed(why) => Stop::Mixed(why | trace),
            other => other,
        })
    }

    /// Whether every two of `values` can be compared.
    fn list(&mut self, mut values: Vec<Part>) -> Sorted {
        values.sort_unstable();
        values.dedup();
        self.spend(values.len())?;
        if values.len() < 2 {
            return Ok(());
        }
        let (mut kind, mut empty, mut other) = (None, false, false);
        let mut model_type = None;
        for &value in &values {
            let this = match self.parts.node(value) {
                Node::Model(name) => {
                    match self.parts.model_type(*name) {
                        Some(t) if model_type.is_some_and(|u| u != t) => {
                            return Err(Stop::Mixed(0));
                        }
                        Some(t) => model_type = Some(t),
                        None => {}
                    }
                    continue;
                }
                Node::Empty => {
                    (empty, other) = (true, true);
                    continue;
                }
                Node::Bool(_) => Kind::Bool,
                Node::Int(_) => Kind::Int,
                Node::Str(_) => Kind::Str,
                Node::Set(_) | Node::Unlisted(_) => Kind::Set,
                Node::Seq(..) | Node::Fcn(..) => Kind::Fcn,
            };
            other = true;
            if kind.is_some_and(|kind| kind != this) {
                return Err(Stop::Mixed(0));
            }
            kind = Some(this);
        }
        if (empty && !matches!(kind, None | Some(Kind::Str | Kind::Fcn)))
            || (model_type.is_some() && other)
        {
            return Err(Stop::Mixed(0));
        }
        match kind {
            Some(Kind::Set) => self.sets(&values),
            Some(Kind::Fcn) => self.functions(&values),
            _ => Ok(()),
        }
    }

    /// Whether the elements of a set have an order, once for each set.
    fn elements(&mut self, set: Part, elems: &[Part]) -> Sorted {
        if let Some(&sorted) = self.settled.get(&set) {
            return if sorted { Ok(()) } else { Err(Stop::Mixed(0)) };
        }
        let outer = std::mem::replace(&mut self.used, false);
        let result = self.list(elems.to_vec());
        if self.by_text || !self.used {
            match &result {
                Ok(()) => {
                    self.settled.insert(set, true);
                }
                Err(Stop::Mixed(0)) => {
                    self.settled.insert(set, false);
                }
                Err(_) => {}
            }
        }
        self.used |= outer;
        result
    }

    /// Sets are sorted before their sizes are compared, and those of one size
    /// element by element.
    fn sets(&mut self, values: &[Part]) -> Sorted {
        let is_set = |value: &&Part| !matches!(self.parts.node(**value), Node::Model(_));
        if values.iter().filter(is_set).count() < 2 {
            // Beside model values its elements are not compared.
            return Ok(());
        }
        let mut sets: Vec<Rc<[Part]>> = Vec::with_capacity(values.len());
        for &value in values {
            if let Node::Set(elems) = self.parts.node(value) {
                let elems = Rc::clone(elems);
                self.elements(value, &elems)?;
                sets.push(elems);
            }
        }
        sets.sort_by_key(|set| set.len());
        for group in sets.chunk_by(|a, b| a.len() == b.len()) {
            self.one_size(group)?;
        }
        Ok(())
    }

    /// Different sets of one size, each of which has an order.
    fn one_size(&mut self, sets: &[Rc<[Part]>]) -> Sorted {
        if sets.len() < 2 {
            return Ok(());
        }
        let size = sets[0].len();
        if size > 1 {
            // Where any two elements compare, those that stand side by side do.
            let all: Vec<Part> = sets.iter().flat_map(|set| set.iter().copied()).collect();
            match self.list(all) {
                Ok(()) => return Ok(()),
                Err(Stop::Spent) => return Err(Stop::Spent),
                Err(_) => {}
            }
        }
        let columns: Vec<usize> = (0..size).collect();
        self.traced(|s| {
            let mut rows = Vec::with_capacity(sets.len());
            for set in sets {
                rows.push(Rc::from(s.sorted(set.to_vec())?));
            }
            s.columns(rows, &columns)
        })
    }

    /// Rows compared column by column, in the order `columns`.
    fn columns(&mut self, rows: Vec<Rc<[Part]>>, columns: &[usize]) -> Sorted {
        let mut groups = vec![rows];
        for &column in columns {
            let mut next = Vec::new();
            for group in groups {
                self.spend(group.len())?;
                if group.iter().any(|row| row[column] != group[0][column]) {
                    self.list(group.iter().map(|row| row[column]).collect())?;
                }
                split(group, column, &mut next);
            }
            if next.is_empty() {
                break;
            }
            groups = next;
        }
        Ok(())
    }

    /// Functions are compared by size, then by their arguments in order, then
    /// by their values in the order of the arguments.
    fn functions(&mut self, values: &[Part]) -> Sorted {
        // Each with its size, and its domain as the first argument of an
        // interval or as a list.
        type Domain = Result<i64, Rc<[Part]>>;
        let mut functions: Vec<(usize, Domain, Rc<[Part]>)> = Vec::with_capacity(values.len());
        for &value in values {
            match self.parts.node(value) {
                Node::Seq(lo, row) => functions.push((row.len(), Ok(*lo), Rc::clone(row))),
                Node::Fcn(keys, row) => {
                    functions.push((row.len(), Err(Rc::clone(keys)), Rc::clone(row)));
                }
                _ => {}
            }
        }
        functions.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
        for group in functions.chunk_by(|a, b| a.0 == b.0) {
            let domains: Vec<&Domain> = group
                .chunk_by(|a, b| a.1 == b.1)
                .map(|same| &same[0].1)
                .collect();
            if domains.len() > 1 && domains.iter().any(|domain| domain.is_err()) {
                let mut sets = Vec::with_capacity(domains.len());
                for domain in domains {
                    let keys = match domain {
                        Err(keys) => Rc::clone(keys),
                        Ok(lo) => (*lo..)
                            .take(group[0].0)
                            .map(|key| self.parts.int(Int::Small(key)))
                            .collect(),
                    };
                    self.list(keys.to_vec())?;
                    sets.push(keys);
                }
                self.one_size(&sets)?;
            }
            for same in group.chunk_by(|a, b| a.1 == b.1) {
                if same.len() < 2 {
                    continue;
                }
                let rows: Vec<Rc<[Part]>> = same.iter().map(|f| Rc::clone(&f.2)).collect();
                match &same[0].1 {
                    Ok(_) => {
                        let columns: Vec<usize> = (0..same[0].0).collect();
                        self.columns(rows, &columns)?;
                    }
                    Err(keys) => self.one_domain(rows, keys)?,
                }
            }
        }
        Ok(())
    }

    fn one_domain(&mut self, rows: Vec<Rc<[Part]>>, keys: &[Part]) -> Sorted {
        let names: Option<Vec<Name>> = keys
            .iter()
            .map(|&key| match self.parts.node(key) {
                Node::Str(name) => Some(*name),
                Node::Empty => Some(EMPTY_NAME),
                _ => None,
            })
            .collect();
        if let Some(names) = names {
            return self.records(rows, &names);
        }
        self.list(keys.to_vec())?;
        self.spend(rows.len().saturating_mul(keys.len()))?;
        let mut any = true;
        for column in varying(&rows, keys.len()) {
            match self.list(rows.iter().map(|row| row[column]).collect()) {
                Ok(()) => {}
                Err(Stop::Spent) => return Err(Stop::Spent),
                Err(_) => any = false,
            }
        }
        if any {
            // Whichever argument comes first.
            return Ok(());
        }
        self.traced(|s| {
            let mut columns = Vec::with_capacity(keys.len());
            for key in s.sorted(keys.to_vec())? {
                columns.extend(keys.iter().position(|&k| k == key));
            }
            s.columns(rows, &columns)
        })
    }

    /// Records with the fields `names`: the first field on which two of them
    /// differ decides.
    fn records(&mut self, rows: Vec<Rc<[Part]>>, names: &[Name]) -> Sorted {
        let mut groups = vec![rows];
        while let Some(rows) = groups.pop() {
            self.spend(rows.len().saturating_mul(names.len()))?;
            let columns = varying(&rows, names.len());
            // What each field that differs gives when it comes first.
            let mut found = Vec::with_capacity(columns.len());
            for &column in &columns {
                match self.list(rows.iter().map(|row| row[column]).collect()) {
                    Err(Stop::Spent) => return Err(Stop::Spent),
                    result => found.push((column, result)),
                }
            }
            if found.iter().all(|(_, result)| result.is_ok()) {
                continue;
            }
            let mut why = 0;
            let mut failing = 0;
            for (_, result) in &found {
                if let Err(Stop::Mixed(because)) = result {
                    why |= because;
                    failing += 1;
                }
            }
            if failing == found.len() {
                return Err(Stop::Mixed(why));
            }
            let all: Vec<Name> = columns.iter().map(|&column| names[column]).collect();
            let outer = std::mem::replace(&mut self.trace, 0);
            let first = self.first(&all);
            let trace = self.trace;
            self.trace |= outer;
            if let Some(first) = first {
                for (column, result) in found {
                    if names[column] != first {
                        continue;
                    }
                    result.map_err(|stop| match stop {
                        Stop::Mixed(because) => Stop::Mixed(because | trace),
                        other => other,
                    })?;
                    split(rows, column, &mut groups);
                    break;
                }
                continue;
            }
            // Fields without a mixed pair first, then those that ask again.
            let names_by_text = &self.parts.names;
            let text = |name: &Name| names_by_text[*name as usize].clone();
            let mut good: Vec<Name> = Vec::new();
            let mut open: Vec<Name> = Vec::new();
            for (column, result) in &found {
                match result {
                    Ok(()) => good.push(names[*column]),
                    Err(Stop::Mixed(_)) => {}
                    Err(_) => open.push(names[*column]),
                }
            }
            good.sort_by_key(text);
            open.sort_by_key(text);
            good.extend(open);
            return Err(Stop::Ask(Ask {
                all,
                tries: good,
                why,
            }));
        }
        Ok(())
    }

    /// `values`, every two of which can be compared, in order.
    fn sorted(&mut self, mut values: Vec<Part>) -> Sorted<Vec<Part>> {
        if values.len() < 2 {
            return Ok(values);
        }
        let right = self.sorted(values.split_off(values.len() / 2))?;
        let left = self.sorted(values)?;
        let mut out = Vec::with_capacity(left.len() + right.len());
        let (mut i, mut j) = (0, 0);
        while i < left.len() && j < right.len() {
            if self.compare(left[i], right[j])?.is_gt() {
                out.push(right[j]);
                j += 1;
            } else {
                out.push(left[i]);
                i += 1;
            }
        }
        out.extend_from_slice(&left[i..]);
        out.extend_from_slice(&right[j..]);
        Ok(out)
    }

    fn compare_names(&mut self, a: Name, b: Name) -> Sorted<Ordering> {
        if a == b {
            return Ok(Ordering::Equal);
        }
        match self.comes_before(a, b) {
            Some(true) => Ok(Ordering::Less),
            Some(false) => Ok(Ordering::Greater),
            None => Err(self.ask(vec![a, b])),
        }
    }

    /// The order of two values that can be compared.
    fn compare(&mut self, a: Part, b: Part) -> Sorted<Ordering> {
        self.spend(1)?;
        if a == b {
            return Ok(Ordering::Equal);
        }
        let (x, y) = (self.parts.node(a).clone(), self.parts.node(b).clone());
        match (&x, &y) {
            (Node::Model(x), Node::Model(y)) | (Node::Str(x), Node::Str(y)) => {
                self.compare_names(*x, *y)
            }
            (Node::Model(_), _) | (Node::Empty, Node::Seq(..) | Node::Fcn(..)) => {
                Ok(Ordering::Less)
            }
            (_, Node::Model(_)) | (Node::Seq(..) | Node::Fcn(..), Node::Empty) => {
                Ok(Ordering::Greater)
            }
            (Node::Empty, Node::Str(y)) => self.compare_names(EMPTY_NAME, *y),
            (Node::Str(x), Node::Empty) => self.compare_names(*x, EMPTY_NAME),
            (Node::Bool(x), Node::Bool(y)) => Ok(x.cmp(y)),
            (Node::Int(x), Node::Int(y)) => Ok(x.cmp(y)),
            (Node::Set(x), Node::Set(y)) => self.compare_lists(x, y),
            (Node::Seq(lo, x), Node::Seq(other, y)) if x.len() == y.len() && lo == other => {
                self.compare_rows(x, y)
            }
            (Node::Fcn(keys, x), Node::Fcn(others, y)) if keys == others => {
                let differ: Vec<usize> = (0..x.len()).filter(|&i| x[i] != y[i]).collect();
                let first = if let [only] = differ[..] {
                    only
                } else {
                    let keys = self.sorted(differ.iter().map(|&i| keys[i]).collect())?;
                    let Some(first) = differ.iter().find(|&&i| others[i] == keys[0]) else {
                        return Ok(Ordering::Equal);
                    };
                    *first
                };
                self.compare(x[first], y[first])
            }
            (Node::Seq(..) | Node::Fcn(..), Node::Seq(..) | Node::Fcn(..)) => {
                let (x, y) = (self.domain(&x), self.domain(&y));
                self.compare_lists(&x, &y)
            }
            // Two sets that are not listed, or no two of one kind.
            _ => Ok(a.cmp(&b)),
        }
    }

    fn domain(&mut self, function: &Node) -> Rc<[Part]> {
        match function {
            Node::Seq(lo, row) => (*lo..)
                .take(row.len())
                .map(|key| self.parts.int(Int::Small(key)))
                .collect(),
            Node::Fcn(keys, _) => Rc::clone(keys),
            _ => Rc::from([]),
        }
    }

    fn compare_lists(&mut self, x: &[Part], y: &[Part]) -> Sorted<Ordering> {
        let by_size = x.len().cmp(&y.len());
        if by_size.is_ne() {
            return Ok(by_size);
        }
        let x = self.sorted(x.to_vec())?;
        let y = self.sorted(y.to_vec())?;
        self.compare_rows(&x, &y)
    }

    fn compare_rows(&mut self, x: &[Part], y: &[Part]) -> Sorted<Ordering> {
        for (&a, &b) in x.iter().zip(y) {
            let order = self.compare(a, b)?;
            if order.is_ne() {
                return Ok(order);
            }
        }
        Ok(Ordering::Equal)
    }
}

/// The columns in which not all of `rows` are equal.
fn varying(rows: &[Rc<[Part]>], columns: usize) -> Vec<usize> {
    (0..columns)
        .filter(|&column| rows.iter().any(|row| row[column] != rows[0][column]))
        .collect()
}

/// Adds to `out` the groups of `rows` that are equal in `column`, without the
/// single ones.
fn split(mut rows: Vec<Rc<[Part]>>, column: usize, out: &mut Vec<Vec<Rc<[Part]>>>) {
    rows.sort_by_key(|row| row[column]);
    out.extend(
        rows.chunk_by(|a, b| a[column] == b[column])
            .filter(|group| group.len() > 1)
            .map(<[_]>::to_vec),
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A value for the tests, whose order is found by trying every order of
    /// the names.
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    enum V {
        Model(&'static str),
        Int(i64),
        Str(&'static str),
        Set(Vec<V>),
        Fcn(Vec<(V, V)>),
    }

    fn set(mut elems: Vec<V>) -> V {
        elems.sort();
        elems.dedup();
        V::Set(elems)
    }

    fn tuple(values: Vec<V>) -> V {
        V::Fcn((1..).map(V::Int).zip(values).collect())
    }

    fn record(fields: &[&'static str], values: Vec<V>) -> V {
        let mut pairs: Vec<(V, V)> = fields.iter().map(|&f| V::Str(f)).zip(values).collect();
        pairs.sort();
        V::Fcn(pairs)
    }

    fn part(parts: &mut Parts, v: &V) -> Part {
        match v {
            V::Model(name) => parts.model(name),
            V::Int(i) => parts.int(Int::Small(*i)),
            V::Str(text) => parts.string(text),
            V::Set(elems) => {
                let elems = elems.iter().map(|e| part(parts, e)).collect();
                parts.set(elems)
            }
            V::Fcn(pairs) => {
                let pairs = pairs
                    .iter()
                    .map(|(k, x)| (part(parts, k), part(parts, x)))
                    .collect();
                parts.function(pairs)
            }
        }
    }

    fn answer(elems: &[V]) -> SortOrder {
        let mut parts = Parts::default();
        let list = elems.iter().map(|e| part(&mut parts, e)).collect();
        parts.sort_order(&[list])
    }

    struct Mixed;

    /// The definition: the comparison of two values under one order of the
    /// names, which fails for two kinds.
    fn compare(a: &V, b: &V, names: &[&str]) -> Result<Ordering, Mixed> {
        let at = |name: &str| names.iter().position(|n| *n == name);
        if a == b {
            return Ok(Ordering::Equal);
        }
        match (a, b) {
            (V::Model(x), V::Model(y)) | (V::Str(x), V::Str(y)) => Ok(at(x).cmp(&at(y))),
            (V::Model(_), _) => Ok(Ordering::Less),
            (_, V::Model(_)) => Ok(Ordering::Greater),
            (V::Int(x), V::Int(y)) => Ok(x.cmp(y)),
            (V::Set(x), V::Set(y)) => {
                let (x, y) = (sorted(x, names)?, sorted(y, names)?);
                let by_size = x.len().cmp(&y.len());
                if by_size.is_ne() {
                    return Ok(by_size);
                }
                each(x.iter().zip(&y), names)
            }
            (V::Fcn(x), V::Fcn(y)) => {
                let by_size = x.len().cmp(&y.len());
                if by_size.is_ne() {
                    return Ok(by_size);
                }
                let keys = |f: &[(V, V)]| f.iter().map(|p| p.0.clone()).collect::<Vec<V>>();
                let (kx, ky) = (sorted(&keys(x), names)?, sorted(&keys(y), names)?);
                let by_domain = each(kx.iter().zip(&ky), names)?;
                if by_domain.is_ne() {
                    return Ok(by_domain);
                }
                let value = |f: &[(V, V)], k: &V| f.iter().find(|p| p.0 == *k).map(|p| p.1.clone());
                for k in &kx {
                    if let (Some(a), Some(b)) = (value(x, k), value(y, k)) {
                        let order = compare(&a, &b, names)?;
                        if order.is_ne() {
                            return Ok(order);
                        }
                    }
                }
                Ok(Ordering::Equal)
            }
            _ => Err(Mixed),
        }
    }

    fn each<'a>(
        pairs: impl Iterator<Item = (&'a V, &'a V)>,
        names: &[&str],
    ) -> Result<Ordering, Mixed> {
        for (a, b) in pairs {
            let order = compare(a, b, names)?;
            if order.is_ne() {
                return Ok(order);
            }
        }
        Ok(Ordering::Equal)
    }

    fn sorted(elems: &[V], names: &[&str]) -> Result<Vec<V>, Mixed> {
        for (i, a) in elems.iter().enumerate() {
            for b in &elems[i + 1..] {
                compare(a, b, names)?;
            }
        }
        let mut out = elems.to_vec();
        out.sort_by(|a, b| compare(a, b, names).unwrap_or(Ordering::Equal));
        Ok(out)
    }

    fn orders(names: &[&'static str]) -> Vec<Vec<&'static str>> {
        if names.is_empty() {
            return vec![Vec::new()];
        }
        let mut out = Vec::new();
        for i in 0..names.len() {
            let mut rest = names.to_vec();
            let first = rest.remove(i);
            for mut order in orders(&rest) {
                order.insert(0, first);
                out.push(order);
            }
        }
        out
    }

    struct Random(u64);

    impl Random {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            usize::try_from((self.0 >> 33) % n as u64).unwrap_or(0)
        }

        fn scalar(&mut self) -> V {
            match self.below(8) {
                0..=4 => V::Int(i64::try_from(self.below(3)).unwrap_or(0)),
                5 => V::Str("p"),
                6 => V::Str("q"),
                _ => V::Model("C"),
            }
        }

        fn value(&mut self, depth: usize) -> V {
            if depth == 0 {
                return self.scalar();
            }
            let n = self.below(3);
            match self.below(6) {
                0 => self.scalar(),
                1 => tuple((0..=n).map(|_| self.value(depth - 1)).collect()),
                2 => set((0..n).map(|_| self.value(depth - 1)).collect()),
                3 => {
                    let keys = set((0..2).map(|_| self.value(depth - 1)).collect());
                    let V::Set(keys) = keys else { return keys };
                    V::Fcn(keys.into_iter().map(|k| (k, self.scalar())).collect())
                }
                _ => {
                    let fields = [&["p", "q"][..], &["p", "q", "r"], &["q", "r"]][self.below(3)];
                    record(
                        fields,
                        fields.iter().map(|_| self.value(depth - 1)).collect(),
                    )
                }
            }
        }
    }

    #[test]
    fn the_search_agrees_with_every_order_of_the_names() {
        let orders = orders(&["C", "p", "q", "r"]);
        let mut random = Random(7);
        let (mut exist, mut missing, mut searched) = (0, 0, 0);
        for round in 0..20_000 {
            let depth = 1 + round % 3;
            let records = round % 2 == 0;
            let elems: Vec<V> = (0..2 + random.below(3))
                .map(|_| {
                    if records {
                        let values = (0..3).map(|_| random.value(depth - 1)).collect();
                        record(&["p", "q", "r"], values)
                    } else {
                        random.value(depth)
                    }
                })
                .collect();
            let V::Set(elems) = set(elems) else { continue };
            let works = |names: &Vec<&str>| sorted(&elems, names).is_ok();
            let found = orders.iter().filter(|names| works(names)).count();
            let expected = if works(&vec!["C", "p", "q", "r"]) {
                exist += 1;
                SortOrder::Exists
            } else if found > 0 {
                searched += 1;
                SortOrder::Other
            } else {
                missing += 1;
                SortOrder::Missing
            };
            assert_eq!(answer(&elems), expected, "{elems:?}");
        }
        assert!(
            exist > 2_000 && missing > 2_000 && searched > 100,
            "{exist} {missing} {searched}"
        );
    }

    /// Each pair of these records has a field that tells them apart, but no
    /// one order of the fields serves all three.
    #[test]
    fn one_order_of_the_fields_serves_the_whole_set() {
        let fields = ["p", "q", "r"];
        let (one, two, a) = (V::Int(1), V::Int(2), V::Str("a"));
        let rows = [
            vec![one.clone(), one.clone(), a.clone()],
            vec![a.clone(), two.clone(), one.clone()],
            vec![two.clone(), a, two],
        ];
        let elems: Vec<V> = rows.map(|row| record(&fields, row)).to_vec();
        assert_eq!(answer(&elems), SortOrder::Missing);
        for skipped in 0..3 {
            let mut pair = elems.clone();
            pair.remove(skipped);
            assert_ne!(answer(&pair), SortOrder::Missing, "{pair:?}");
        }
    }

    /// `p` must come first inside, and `q` outside.
    #[test]
    fn a_name_has_one_place_at_every_depth() {
        let inner = |x: V, y: i64| record(&["p", "q"], vec![x, V::Int(y)]);
        let deep = |x: V, y: i64| record(&["p", "q"], vec![V::Int(0), inner(x, y)]);
        let outer = |x: i64, y: V| record(&["p", "q"], vec![V::Int(x), y]);
        let a = V::Str("a");
        // q before p for the first two, p before q for the others.
        let first = [deep(V::Int(1), 1), deep(a.clone(), 2)];
        let second = [outer(1, V::Int(1)), outer(2, a)];
        assert_eq!(answer(&first), SortOrder::Other);
        assert_eq!(answer(&second), SortOrder::Exists);
        let both = tuple_sets(&first, &second);
        assert_eq!(answer(&both), SortOrder::Missing);
    }

    fn tuple_sets(first: &[V], second: &[V]) -> Vec<V> {
        let tagged = |tag: i64, v: &V| tuple(vec![V::Int(tag), v.clone()]);
        let mut out: Vec<V> = first.iter().map(|v| tagged(1, v)).collect();
        out.extend(second.iter().map(|v| tagged(2, v)));
        out
    }

    /// `"a"` and `<<1>>` have no order, though `<<>>` has one with each.
    #[test]
    fn the_empty_sequence_does_not_join_two_kinds() {
        let (a, empty) = (V::Str("a"), V::Str(""));
        let one = tuple(vec![V::Int(1)]);
        assert_eq!(answer(&[a.clone(), empty.clone()]), SortOrder::Exists);
        assert_eq!(answer(&[one.clone(), empty.clone()]), SortOrder::Exists);
        assert_eq!(answer(&[a, empty.clone(), one]), SortOrder::Missing);
        assert_eq!(answer(&[V::Int(1), empty]), SortOrder::Missing);
    }

    #[test]
    fn a_typed_model_value_compares_with_model_values_only() {
        let (typed, same, other) = (V::Model("A_x"), V::Model("A_y"), V::Model("B_x"));
        assert_eq!(answer(&[typed.clone(), same]), SortOrder::Exists);
        assert_eq!(answer(&[typed.clone(), V::Model("C")]), SortOrder::Exists);
        assert_eq!(answer(&[typed.clone(), other]), SortOrder::Missing);
        assert_eq!(answer(&[typed, V::Int(1)]), SortOrder::Missing);
        assert_eq!(answer(&[V::Model("C"), V::Int(1)]), SortOrder::Exists);
    }

    /// Many fields and no order: the search ends without trying every order.
    #[test]
    fn a_set_with_many_fields_is_decided() {
        const FIELDS: [&str; 12] = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"];
        let row = |i: usize, mix: &dyn Fn(usize) -> bool| {
            let value = |f: usize| {
                if mix(f) {
                    V::Str("x")
                } else {
                    V::Int(i64::try_from(i * (f + 1) % 5).unwrap_or(0))
                }
            };
            record(&FIELDS, (0..FIELDS.len()).map(value).collect())
        };
        // Every field mixes kinds in some pair.
        let none: Vec<V> = (0..12).map(|i| row(i + 1, &|f| f == i)).collect();
        assert_eq!(answer(&none), SortOrder::Missing);
        // The last field never does, and tells five groups apart.
        let some: Vec<V> = (0..5).map(|i| row(i, &|f| f == i)).collect();
        assert_eq!(answer(&some), SortOrder::Other);
    }

    /// Sets that share their parts are read once.
    #[test]
    fn shared_parts_are_decided_once() {
        let mut parts = Parts::default();
        let mut elems = Vec::new();
        for _ in 0..200 {
            let next = parts.set(elems.clone());
            elems.push(next);
        }
        assert_eq!(parts.sort_order(&[elems]), SortOrder::Exists);
    }
}
