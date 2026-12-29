//! The configured permutation group.
//!
//! Ported from `scripts/symbolic/engine.py` (`finite_group`, `rename_value`).

use std::collections::BTreeSet;

use crate::error::{Error, require};
use crate::input::Symmetry;
use crate::ordered::OrderedMap;
use crate::pyrepr::{self, Key};

/// A verified permutation group on model values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    /// The permuted model values.
    pub atoms: Vec<String>,
    /// Every permutation, identity included, sorted.
    pub permutations: Vec<Vec<usize>>,
    /// Generators chosen from `permutations`, in sorted order: each one is
    /// the least permutation the earlier ones do not generate.
    pub generators: Vec<Vec<usize>>,
}

impl Group {
    /// The renaming of model values `permutation` stands for: atom `i`
    /// becomes atom `permutation[i]`. An index outside the atoms leaves its
    /// atom out; no permutation of a verified group has one.
    ///
    /// ```
    /// use dive_symbolic::input::Symmetry;
    /// use dive_symbolic::symmetry::group::finite_group;
    ///
    /// # fn main() -> Result<(), dive_symbolic::Error> {
    /// let group = finite_group(&Symmetry {
    ///     atoms: vec!["p".to_owned(), "q".to_owned()],
    ///     maps: vec![vec![1, 0]],
    /// })?;
    /// let swap = group.mapping(&[1, 0]);
    /// assert_eq!(swap.get(&"p".to_owned()).map(String::as_str), Some("q"));
    /// # Ok(())
    /// # }
    /// ```
    #[must_use]
    pub fn mapping(&self, permutation: &[usize]) -> OrderedMap<String, String> {
        self.atoms
            .iter()
            .zip(permutation)
            .filter_map(|(atom, &image)| {
                self.atoms
                    .get(image)
                    .map(|target| (atom.clone(), target.clone()))
            })
            .collect()
    }
}

/// `perm^-1`: `inverse[perm[i]] = i`. A list that is not a permutation of
/// its indices has no inverse.
#[must_use]
pub fn inverse(permutation: &[usize]) -> Option<Vec<usize>> {
    (0..permutation.len())
        .map(|i| permutation.iter().position(|&image| image == i))
        .collect()
}

/// The most permutations a group may have: those of six model values, or of
/// four and of three others.
const PERMUTATIONS: usize = 720;

/// Verifies the exporter's permutation set and selects generators.
///
/// The identity and the declared maps must be permutations of two or more
/// distinct model values, at most 720 of them, and every product of a generator with an element
/// generated so far must be declared: the set is then closed under
/// composition, a group.
///
/// ```
/// use dive_symbolic::input::Symmetry;
/// use dive_symbolic::symmetry::group::finite_group;
///
/// # fn main() -> Result<(), dive_symbolic::Error> {
/// // Two disjoint transpositions and their product: the Klein group.
/// let group = finite_group(&Symmetry {
///     atoms: ["p", "q", "a", "b"].map(str::to_owned).to_vec(),
///     maps: vec![vec![1, 0, 2, 3], vec![0, 1, 3, 2], vec![1, 0, 3, 2]],
/// })?;
/// assert_eq!(group.permutations.len(), 4);
/// assert_eq!(group.generators, [vec![0, 1, 3, 2], vec![1, 0, 2, 3]]);
/// # Ok(())
/// # }
/// ```
///
/// # Errors
///
/// The refusals `expected two or more distinct symmetry atoms`, `symmetry
/// group exceeds 720 permutations`, `invalid finite permutation` and
/// `configured permutations do not form a group`, in that order.
pub fn finite_group(declaration: &Symmetry) -> Result<Group, Error> {
    let atoms = declaration.atoms.clone();
    let distinct: BTreeSet<&String> = atoms.iter().collect();
    require(
        1 < atoms.len() && distinct.len() == atoms.len(),
        "expected two or more distinct symmetry atoms",
    )?;
    let identity: Vec<usize> = (0..atoms.len()).collect();
    let mut group: BTreeSet<Vec<usize>> = BTreeSet::from([identity.clone()]);
    group.extend(declaration.maps.iter().cloned());
    require(
        group.len() <= PERMUTATIONS,
        "symmetry group exceeds 720 permutations",
    )?;
    require(
        group.iter().all(|perm| {
            let mut sorted = perm.clone();
            sorted.sort_unstable();
            sorted == identity
        }),
        "invalid finite permutation",
    )?;
    let mut generators: Vec<Vec<usize>> = Vec::new();
    let mut subgroup: BTreeSet<Vec<usize>> = BTreeSet::from([identity]);
    for perm in &group {
        if subgroup.contains(perm) {
            continue;
        }
        generators.push(perm.clone());
        let mut pending: Vec<Vec<usize>> = subgroup.iter().cloned().collect();
        while let Some(current) = pending.pop() {
            for generator in &generators {
                // Both are permutations of the same indices, so every index
                // is in range.
                let composed: Vec<usize> = current
                    .iter()
                    .filter_map(|&i| generator.get(i).copied())
                    .collect();
                require(
                    group.contains(&composed),
                    "configured permutations do not form a group",
                )?;
                if subgroup.insert(composed.clone()) {
                    pending.push(composed);
                }
            }
        }
    }
    Ok(Group {
        atoms,
        permutations: group.into_iter().collect(),
        generators,
    })
}

/// `key` with its model values renamed by `mapping`.
///
/// A model value is renamed; a record's field values, a tuple's components
/// and a set's members are renamed, and record field names, which are TLA+
/// strings, are kept. A set's members are sorted again. Strings, integers,
/// Booleans and padding stay fixed.
///
/// ```
/// use dive_symbolic::ordered::OrderedMap;
/// use dive_symbolic::pyrepr::Key;
/// use dive_symbolic::symmetry::group::rename_value;
///
/// let mapping: OrderedMap<String, String> = [("p".to_owned(), "q".to_owned())].into_iter().collect();
/// let record = Key::Record(vec![("sender".to_owned(), Key::Model("p".to_owned()))]);
/// assert_eq!(
///     rename_value(&record, &mapping)?,
///     Key::Record(vec![("sender".to_owned(), Key::Model("q".to_owned()))])
/// );
/// assert_eq!(rename_value(&Key::Str("p".to_owned()), &mapping)?, Key::Str("p".to_owned()));
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// [`pyrepr::sorted`]'s, for a set's members.
pub fn rename_value(key: &Key, mapping: &OrderedMap<String, String>) -> Result<Key, Error> {
    Ok(match key {
        Key::Model(name) => Key::Model(mapping.get(name).unwrap_or(name).clone()),
        Key::Record(fields) => Key::Record(
            fields
                .iter()
                .map(|(field, item)| Ok((field.clone(), rename_value(item, mapping)?)))
                .collect::<Result<_, Error>>()?,
        ),
        Key::Tuple(items) => Key::Tuple(
            items
                .iter()
                .map(|item| rename_value(item, mapping))
                .collect::<Result<_, Error>>()?,
        ),
        Key::Str(_) | Key::Int(_) | Key::BigInt(_) | Key::Bool(_) | Key::Padding(_) => key.clone(),
        Key::Subset(items) => Key::Subset(pyrepr::sorted(
            items
                .iter()
                .map(|item| rename_value(item, mapping))
                .collect::<Result<Vec<_>, _>>()?,
        )?),
    })
}
