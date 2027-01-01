//! What a plan does with a predicate that has no value in some state.
//!
//! A specification can violate a property whatever the value of a part that
//! cannot be evaluated: `~([]<>(n = 0) \/ []<>(1 \div n = 0))` is false on every
//! behavior that returns to `n = 0`.

use dive_eval::{EvalError, St};
use dive_model::Model;

use super::{AtomKind, Plan};
use crate::formula::{Atom, Formula, FormulaError, Node};

/// What an atom is where the specification gives it no value.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) enum Missing {
    /// An error.
    #[default]
    Fails,
    /// An error, unless one of these atoms has the value beside it. `[]<>A \/
    /// []<>B` is `[]<>(A \/ B)`, which TLC evaluates from the left: `B` is not
    /// read where `A` is true.
    Unread(Vec<(usize, bool)>),
    /// This value.
    Is(bool),
}

/// The most nodes that [`unread`] visits. Shared nodes count each time.
const MAX_VISITS: usize = 10_000;

impl Plan {
    /// The value of atom `index` at `st`, where it raises `error`, or `None`
    /// when that is an error of the plan too.
    pub(crate) fn missing(
        &self,
        model: &Model,
        index: usize,
        st: &St,
        error: &EvalError,
    ) -> Option<bool> {
        if !error.is_of_specification() {
            return None;
        }
        match self.missing.get(index)? {
            Missing::Fails => None,
            Missing::Is(value) => Some(*value),
            Missing::Unread(earlier) => earlier
                .iter()
                .any(|&(atom, value)| {
                    self.atoms[atom]
                        .evaluate(model, st)
                        .is_ok_and(|found| found == value)
                })
                .then_some(false),
        }
    }

    /// This plan with the atoms from `first` on that `[]<>A \/ []<>B` does not
    /// read where an earlier disjunct is true.
    pub(super) fn with_unread(mut self, first: usize) -> Self {
        let mut missing = unread(&self.formula, self.atoms.len());
        for (index, missing) in missing.iter_mut().enumerate() {
            let Missing::Unread(earlier) = missing else {
                continue;
            };
            // A label of a state knows no step.
            let step = self.atoms[index].kind == AtomKind::Action;
            earlier.retain(|&(atom, _)| step || self.atoms[atom].kind == AtomKind::State);
            if index < first || earlier.is_empty() {
                *missing = Missing::Fails;
            }
        }
        if missing.iter().any(|missing| *missing != Missing::Fails) {
            self.missing = missing;
        }
        self
    }

    /// The plan of the words that satisfy this one whatever the atoms without a
    /// value are. An atom that occurs both negated and not negated is there
    /// twice.
    pub(crate) fn certain(&self) -> Result<Self, FormulaError> {
        let (formula, places) = certain(&self.formula, self.atoms.len())?;
        Ok(Self {
            formula,
            atoms: places
                .iter()
                .map(|&(atom, _)| self.atoms[atom].clone())
                .collect(),
            missing: places.iter().map(|&(_, is)| Missing::Is(is)).collect(),
        })
    }
}

/// `formula` with other atoms: each is one of the `atoms` of `formula` and the
/// value to take for it where it is missing, which makes the part of the
/// formula it occurs in false. Negation is the only operator that is not
/// monotone, so the result is true only where no missing value matters.
fn certain(formula: &Formula, atoms: usize) -> Result<(Formula, Vec<(usize, bool)>), FormulaError> {
    // Node `2 * i` is node `i`, and the next one is node `i` under a negation.
    let nodes = formula.nodes();
    let mut used = vec![false; 2 * nodes.len()];
    used[2 * formula.root()] = true;
    for copy in parents_first(nodes.len()) {
        if !used[copy] {
            continue;
        }
        let same = |c: usize| 2 * c + copy % 2;
        match &nodes[copy / 2] {
            Node::Bool(_) | Node::Atom(_) => {}
            Node::Not(c) => used[same(*c) ^ 1] = true,
            Node::Always(c) | Node::Eventually(c) => used[same(*c)] = true,
            Node::And(cs) | Node::Or(cs) => cs.iter().for_each(|c| used[same(*c)] = true),
        }
    }
    let mut places = Vec::new();
    let mut known = vec![[None; 2]; atoms];
    let copies = used
        .iter()
        .enumerate()
        .map(|(copy, used)| {
            let same = |c: &usize| 2 * c + copy % 2;
            match &nodes[copy / 2] {
                Node::Atom(atom) if *used => {
                    let index = *known[atom.index][copy % 2].get_or_insert_with(|| {
                        places.push((atom.index, copy % 2 == 1));
                        places.len() - 1
                    });
                    Node::Atom(Atom { index, ..*atom })
                }
                // No parent reads this copy.
                Node::Atom(_) => Node::Bool(false),
                Node::Bool(value) => Node::Bool(*value),
                Node::Not(c) => Node::Not(same(c) ^ 1),
                Node::Always(c) => Node::Always(same(c)),
                Node::Eventually(c) => Node::Eventually(same(c)),
                Node::And(cs) => Node::And(cs.iter().map(same).collect()),
                Node::Or(cs) => Node::Or(cs.iter().map(same).collect()),
            }
        })
        .collect();
    Ok((Formula::new(copies, 2 * formula.root())?, places))
}

/// The copies of `nodes` nodes, those of a parent before those of its children.
fn parents_first(nodes: usize) -> impl Iterator<Item = usize> {
    (0..2 * nodes).rev()
}

/// For each of `atoms`, the literals of which one is enough to leave it unread
/// at every place where it occurs in `formula`.
fn unread(formula: &Formula, atoms: usize) -> Vec<Missing> {
    let mut walk = Walk {
        nodes: formula.nodes(),
        found: vec![None; atoms],
        visits: 0,
    };
    walk.part(formula.root(), true);
    if walk.visits > MAX_VISITS {
        return Vec::new();
    }
    walk.found
        .into_iter()
        .map(|earlier| earlier.map_or(Missing::Fails, Missing::Unread))
        .collect()
}

struct Walk<'a> {
    nodes: &'a [Node],
    /// The literals that come before every occurrence of an atom so far.
    found: Vec<Option<Vec<(usize, bool)>>>,
    visits: usize,
}

impl Walk<'_> {
    fn visit(&mut self) -> bool {
        self.visits += 1;
        self.visits <= MAX_VISITS
    }

    /// `node` without its negations, and whether it is meant positively.
    fn bare(&self, mut node: usize, mut positive: bool) -> (usize, bool) {
        while let Node::Not(child) = self.nodes[node] {
            (node, positive) = (child, !positive);
        }
        (node, positive)
    }

    fn part(&mut self, node: usize, positive: bool) {
        if !self.visit() {
            return;
        }
        let (node, positive) = self.bare(node, positive);
        let nodes = self.nodes;
        match &nodes[node] {
            Node::Or(_) if positive => self.disjunction(node, positive),
            Node::And(_) if !positive => self.disjunction(node, positive),
            Node::And(children) | Node::Or(children) => {
                for &child in children {
                    self.part(child, positive);
                }
            }
            Node::Always(child) | Node::Eventually(child) => self.part(*child, positive),
            Node::Atom(atom) => self.occurs(atom.index, &[]),
            Node::Bool(_) | Node::Not(_) => {}
        }
    }

    fn disjunction(&mut self, node: usize, positive: bool) {
        let mut disjuncts = Vec::new();
        self.disjuncts(node, positive, &mut disjuncts);
        let mut earlier = Vec::new();
        for (node, positive) in disjuncts {
            let Some((body, positive)) = self.recurring(node, positive) else {
                self.part(node, positive);
                continue;
            };
            let mut atoms = Vec::new();
            if !self.boolean(body, &mut atoms) {
                self.part(body, positive);
                continue;
            }
            for atom in atoms {
                self.occurs(atom, &earlier);
            }
            let (literal, value) = self.bare(body, positive);
            if let Node::Atom(atom) = &self.nodes[literal] {
                earlier.push((atom.index, value));
            }
        }
    }

    fn disjuncts(&mut self, node: usize, positive: bool, out: &mut Vec<(usize, bool)>) {
        if !self.visit() {
            return;
        }
        let (node, positive) = self.bare(node, positive);
        let nodes = self.nodes;
        match (&nodes[node], positive) {
            (Node::Or(children), true) | (Node::And(children), false) => {
                for &child in children {
                    self.disjuncts(child, positive, out);
                }
            }
            _ => out.push((node, positive)),
        }
    }

    /// `P` when `node` means `[]<>P`.
    fn recurring(&self, node: usize, positive: bool) -> Option<(usize, bool)> {
        let (node, positive) = self.bare(node, positive);
        let ((Node::Always(child), true) | (Node::Eventually(child), false)) =
            (&self.nodes[node], positive)
        else {
            return None;
        };
        let (node, positive) = self.bare(*child, positive);
        match (&self.nodes[node], positive) {
            (Node::Eventually(child), true) | (Node::Always(child), false) => {
                Some((*child, positive))
            }
            _ => None,
        }
    }

    /// Whether `node` has no temporal operator, with its atoms.
    fn boolean(&mut self, node: usize, atoms: &mut Vec<usize>) -> bool {
        if !self.visit() {
            return false;
        }
        let nodes = self.nodes;
        match &nodes[node] {
            Node::Bool(_) => true,
            Node::Atom(atom) => {
                atoms.push(atom.index);
                true
            }
            Node::Not(child) => self.boolean(*child, atoms),
            Node::And(children) | Node::Or(children) => {
                children.iter().all(|&child| self.boolean(child, atoms))
            }
            Node::Always(_) | Node::Eventually(_) => false,
        }
    }

    fn occurs(&mut self, atom: usize, earlier: &[(usize, bool)]) {
        match &mut self.found[atom] {
            Some(common) => common.retain(|literal| earlier.contains(literal)),
            none => *none = Some(earlier.to_vec()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: usize = 0;
    const B: usize = 1;

    /// A formula over two atoms, built from the inside out.
    struct Build(Vec<Node>);

    impl Build {
        fn new() -> Self {
            let atom = |index| {
                Node::Atom(Atom {
                    kind: AtomKind::State,
                    index,
                })
            };
            Self(vec![atom(A), atom(B)])
        }

        fn add(&mut self, node: Node) -> usize {
            self.0.push(node);
            self.0.len() - 1
        }

        fn recurring(&mut self, body: usize) -> usize {
            let eventually = self.add(Node::Eventually(body));
            self.add(Node::Always(eventually))
        }

        fn persistent(&mut self, body: usize) -> usize {
            let always = self.add(Node::Always(body));
            self.add(Node::Eventually(always))
        }

        fn unread(self, root: usize) -> Result<Vec<Missing>, FormulaError> {
            Ok(unread(&Formula::new(self.0, root)?, 2))
        }
    }

    #[test]
    fn a_later_recurring_disjunct_is_not_read_where_an_earlier_one_is_true()
    -> Result<(), FormulaError> {
        let mut build = Build::new();
        let (a, b) = (build.recurring(A), build.recurring(B));
        let root = build.add(Node::Or(vec![a, b]));
        assert_eq!(
            build.unread(root)?,
            [Missing::Unread(vec![]), Missing::Unread(vec![(A, true)])]
        );
        // The same formula as the negation of a conjunction.
        let mut build = Build::new();
        let not = build.add(Node::Not(A));
        let (a, b) = (build.persistent(not), build.persistent(B));
        let both = build.add(Node::And(vec![a, b]));
        let root = build.add(Node::Not(both));
        assert_eq!(build.unread(root)?[B], Missing::Unread(vec![(A, true)]));
        Ok(())
    }

    #[test]
    fn a_part_that_is_read_elsewhere_too_is_read() -> Result<(), FormulaError> {
        let mut build = Build::new();
        let (a, b) = (build.recurring(A), build.recurring(B));
        let either = build.add(Node::Or(vec![a, b]));
        let root = build.add(Node::And(vec![either, B]));
        assert_eq!(build.unread(root)?[B], Missing::Unread(vec![]));
        // `<>[]A \/ <>[]B` and `[]<>A /\ []<>B` have no such order.
        let mut build = Build::new();
        let (a, b) = (build.persistent(A), build.persistent(B));
        let root = build.add(Node::Or(vec![a, b]));
        assert_eq!(build.unread(root)?[B], Missing::Unread(vec![]));
        let mut build = Build::new();
        let (a, b) = (build.recurring(A), build.recurring(B));
        let root = build.add(Node::And(vec![a, b]));
        assert_eq!(build.unread(root)?[B], Missing::Unread(vec![]));
        Ok(())
    }

    /// On every word of two positions, with every value of `A` and `B` and `B`
    /// missing at every subset of them: where the certain formula is true, the
    /// formula is true for all values of the missing ones.
    #[test]
    fn the_certain_formula_is_true_only_where_no_missing_value_matters() -> Result<(), FormulaError>
    {
        let mut build = Build::new();
        let (a, not) = (build.recurring(A), build.add(Node::Not(B)));
        let (b, c) = (build.recurring(B), build.persistent(not));
        let either = build.add(Node::Or(vec![a, b]));
        let both = build.add(Node::And(vec![either, c]));
        let root = build.add(Node::Not(both));
        let mut found = 0;
        for root in [a, b, c, either, both, root] {
            found += compare(&Formula::new(build.0.clone(), root)?)?;
        }
        assert!(
            found > 0,
            "no word satisfies a formula with a missing value"
        );
        Ok(())
    }

    /// How many words with a missing value satisfy the certain formula.
    fn compare(formula: &Formula) -> Result<usize, FormulaError> {
        let pair = |bits: usize| [bits & 1 != 0, bits & 2 != 0];
        let truth = |formula: &Formula, rows: &[Vec<bool>], back| {
            Ok::<_, FormulaError>(formula.evaluate_word(rows, rows, back, 1_000)?[0])
        };
        let (certain, places) = certain(formula, 2)?;
        let mut found = 0;
        for bits in 0..64 {
            let (a, b, gone) = (pair(bits), pair(bits >> 2), pair(bits >> 4));
            for back in [0, 1] {
                let row = |i: usize| {
                    let value = |&(atom, is): &(usize, bool)| match atom {
                        A => a[i],
                        _ if gone[i] => is,
                        _ => b[i],
                    };
                    places.iter().map(value).collect()
                };
                let sure = truth(&certain, &[row(0), row(1)], back)?;
                let mut always = true;
                for other in (0..4).map(pair) {
                    let row = |i: usize| vec![a[i], if gone[i] { other[i] } else { b[i] }];
                    always &= truth(formula, &[row(0), row(1)], back)?;
                }
                assert!(!sure || always, "{bits} {back}");
                // Without a missing value the two agree.
                assert!(gone != [false; 2] || sure == always, "{bits} {back}");
                found += usize::from(sure && gone != [false; 2]);
            }
        }
        Ok(found)
    }
}
