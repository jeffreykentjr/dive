//! Canonical TLA+ values (ADR 0181 s.1).

use num_bigint::BigInt;

/// A TLA+ value in canonical form: a function on `1..n` is a [`Datum::Tuple`],
/// a non-empty function on strings is a [`Datum::Record`], and set members,
/// record fields and function keys are sorted and unique.
///
/// The constructors [`Datum::set`], [`Datum::record`] and [`Datum::function`]
/// keep that form; build compound values with them, so that equal values are
/// equal `Datum`s. The empty function is the empty tuple.
///
/// ```
/// use dive_symbolic::datum::Datum;
///
/// let one = Datum::Int(1.into());
/// let pair = Datum::function(vec![(one.clone(), Datum::Bool(true))]);
/// assert_eq!(pair, Some(Datum::Tuple(vec![Datum::Bool(true)])));
/// assert_eq!(Datum::set(vec![one.clone(), one.clone()]), Datum::Set(vec![one]));
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Datum {
    /// `TRUE` or `FALSE`.
    Bool(bool),
    /// An integer.
    Int(BigInt),
    /// A string.
    Str(String),
    /// A model value, by name.
    Model(String),
    /// A sequence or tuple.
    Tuple(Vec<Datum>),
    /// A record, by field name.
    Record(Vec<(String, Datum)>),
    /// A set, in `Datum` order.
    Set(Vec<Datum>),
    /// Any other function, as pairs in key order.
    Function(Vec<(Datum, Datum)>),
}

impl Datum {
    /// The set of `members`.
    #[must_use]
    pub fn set(mut members: Vec<Self>) -> Self {
        members.sort_unstable();
        members.dedup();
        Self::Set(members)
    }

    /// The record with these fields, or `None` when one name has two values.
    #[must_use]
    pub fn record(fields: Vec<(String, Self)>) -> Option<Self> {
        Self::function(
            fields
                .into_iter()
                .map(|(name, value)| (Self::Str(name), value))
                .collect(),
        )
    }

    /// The function with these argument and value pairs, or `None` when one
    /// argument has two values.
    #[must_use]
    pub fn function(mut pairs: Vec<(Self, Self)>) -> Option<Self> {
        pairs.sort_unstable();
        pairs.dedup();
        if pairs.windows(2).any(|two| two[0].0 == two[1].0) {
            return None;
        }
        // Integer keys sort numerically, so the keys of `1..n` are in place.
        let sequence = pairs
            .iter()
            .zip(1_u64..)
            .all(|((key, _), at)| matches!(key, Self::Int(key) if *key == BigInt::from(at)));
        if sequence {
            return Some(Self::Tuple(
                pairs.into_iter().map(|(_, value)| value).collect(),
            ));
        }
        if pairs.iter().all(|(key, _)| matches!(key, Self::Str(_))) {
            return Some(Self::Record(
                pairs
                    .into_iter()
                    .filter_map(|(key, value)| match key {
                        Self::Str(name) => Some((name, value)),
                        _ => None,
                    })
                    .collect(),
            ));
        }
        Some(Self::Function(pairs))
    }
}

#[cfg(test)]
mod tests {
    use super::Datum;

    fn int(value: i64) -> Datum {
        Datum::Int(value.into())
    }

    fn text(value: &str) -> Datum {
        Datum::Str(value.to_owned())
    }

    #[test]
    fn sets_are_sorted_and_unique() {
        assert_eq!(
            Datum::set(vec![int(2), int(-1), int(2)]),
            Datum::Set(vec![int(-1), int(2)])
        );
    }

    #[test]
    fn a_function_on_one_to_n_is_a_tuple() {
        let pairs = vec![(int(2), text("b")), (int(1), text("a"))];
        assert_eq!(
            Datum::function(pairs),
            Some(Datum::Tuple(vec![text("a"), text("b")]))
        );
        assert_eq!(Datum::function(Vec::new()), Some(Datum::Tuple(Vec::new())));
        assert_eq!(Datum::record(Vec::new()), Some(Datum::Tuple(Vec::new())));
    }

    #[test]
    fn a_function_on_strings_is_a_record() {
        let pairs = vec![(text("b"), int(2)), (text("a"), int(1))];
        let record = Datum::Record(vec![("a".into(), int(1)), ("b".into(), int(2))]);
        assert_eq!(Datum::function(pairs), Some(record.clone()));
        assert_eq!(
            Datum::record(vec![("b".into(), int(2)), ("a".into(), int(1))]),
            Some(record)
        );
    }

    #[test]
    fn other_domains_stay_functions() {
        for keys in [[int(0), int(1)], [int(1), int(3)], [int(1), text("a")]] {
            let pairs: Vec<_> = keys.into_iter().map(|key| (key, int(0))).collect();
            assert_eq!(
                Datum::function(pairs.clone()),
                Some(Datum::Function(pairs))
            );
        }
    }

    #[test]
    fn one_argument_has_one_value() {
        assert_eq!(Datum::function(vec![(int(1), int(1)), (int(1), int(2))]), None);
        assert_eq!(
            Datum::function(vec![(int(1), int(1)), (int(1), int(1))]),
            Some(Datum::Tuple(vec![int(1)]))
        );
    }
}
