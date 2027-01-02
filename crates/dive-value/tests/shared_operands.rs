//! A set built from one operand twice, as `v \X v` is, answers as one built
//! from two equal operands does, and a long chain of such sets is read in a
//! time that grows with its length (#2932).

use dive_value::{Ctx, Interner, Value, tlc};

type Build = fn(Value, Value, Ctx) -> dive_value::Result<Value>;

const BUILDS: [Build; 6] = [
    |a, b, ctx| Ok(Value::product(vec![a, b], ctx)),
    |a, b, ctx| Ok(Value::fcn_set(a, b, ctx)),
    |a, b, ctx| {
        let names = Interner::new();
        Value::record_set(vec![(names.intern("a"), a), (names.intern("b"), b)], ctx)
    },
    |a, b, ctx| Ok(Value::product(vec![a, Value::Int(5), b], ctx)),
    |a, b, ctx| {
        let empty = Value::set_raw(Vec::new(), ctx);
        Ok(Value::product(vec![a, b, empty], ctx))
    },
    |a, b, ctx| {
        let pair = Value::product(vec![a, b], ctx);
        Ok(Value::fcn_set(pair.clone(), pair, ctx))
    },
];

/// Values to build from, each made anew at every call.
fn operand(index: usize, ctx: Ctx) -> Option<Value> {
    let one = |v| Value::set_raw(vec![v], ctx);
    Some(match index {
        0 => Value::set_raw(Vec::new(), ctx),
        1 => one(Value::Int(1)),
        2 => Value::set_raw(vec![Value::Int(2), Value::Int(1), Value::Int(2)], ctx),
        3 => Value::interval(1.into(), 2.into(), ctx),
        4 => Value::interval(2.into(), 1.into(), ctx),
        5 => Value::interval(0.into(), i32::MAX.into(), ctx),
        6 => Value::nat(ctx),
        7 => Value::Int(3),
        8 => Value::set_raw(vec![Value::Int(1), Value::Bool(true)], ctx),
        9 => Value::subset(one(Value::Int(1)), ctx),
        10 => Value::subset(Value::nat(ctx), ctx),
        11 => Value::product(vec![one(Value::Int(1)), Value::nat(ctx)], ctx),
        12 => Value::tuple(vec![Value::Int(1)]),
        _ => return None,
    })
}

/// What the walks over the operands of `value` say.
fn answers(value: &Value, ctx: Ctx) -> Vec<String> {
    let Value::Set(set) = value else {
        return Vec::new();
    };
    let stream = set
        .concrete_element_stream(ctx)
        .map(|s| s.map(|s| s.take(40).collect::<Vec<_>>()));
    vec![
        format!("{:?}", tlc::is_empty(value, ctx)),
        format!("{}", set.is_infinite()),
        format!("{:?}", set.size(ctx)),
        format!("{stream:?}"),
        format!("{:?}", value.materialized_for_equality(ctx)),
        format!("{:?}", set.elements(ctx)),
    ]
}

#[test]
fn an_operand_used_twice_answers_as_two_equal_ones() -> dive_value::Result<()> {
    let mut compared = 0;
    for ctx in [Ctx::tlc(), Ctx::dive()] {
        for (b, build) in BUILDS.iter().enumerate() {
            for index in 0.. {
                let (Some(shared), Some(left), Some(right)) = (
                    operand(index, ctx),
                    operand(index, ctx),
                    operand(index, ctx),
                ) else {
                    break;
                };
                let shared = build(shared.clone(), shared, ctx)?;
                let separate = build(left, right, ctx)?;
                assert_eq!(
                    answers(&shared, ctx),
                    answers(&separate, ctx),
                    "form {b}, operand {index}, {ctx:?}"
                );
                compared += 1;
            }
        }
    }
    assert_eq!(compared, 2 * 6 * 13);
    Ok(())
}

#[test]
fn a_long_chain_reads_each_operand_once() -> dive_value::Result<()> {
    let ctx = Ctx::dive();
    for (first, empty) in [(1, false), (0, true), (6, false)] {
        for build in &BUILDS[..3] {
            let mut value = operand(first, ctx).unwrap_or(Value::Int(0));
            for _ in 0..50 {
                value = build(value.clone(), value, ctx)?;
            }
            let Value::Set(set) = &value else {
                continue;
            };
            // A set of functions has an element also where its operands do not.
            let functions = set.as_fcn_set().is_some();
            assert_eq!(tlc::is_empty(&value, ctx), Ok(empty && !functions));
            assert_eq!(set.is_infinite(), first == 6);
            assert_eq!(set.size(ctx).is_ok(), first != 6);
        }
    }
    Ok(())
}

/// `last`, and 60 times a tuple of the value before, twice.
fn nested(last: i64) -> Value {
    (0..60).fold(Value::Int(last), |v, _| Value::tuple(vec![v.clone(), v]))
}

/// The text of a nested tuple has 2^60 parts.
#[test]
fn an_error_shows_a_placeholder_for_a_long_text() {
    let ctx = Ctx::dive();
    assert!(dive_value::print::error_text(&nested(1), ctx).len() < 1 << 10);
}

/// Two equal tuples that share no part, in one set.
#[test]
fn the_shapes_of_two_nested_tuples_are_read_once() {
    for ctx in [Ctx::dive(), Ctx::tlc()] {
        for (other, size) in [(nested(1), 1), (nested(2), 2)] {
            let set = Value::set(vec![nested(1), other], ctx);
            let Ok(Value::Set(set)) = set else {
                unreachable!("{set:?}")
            };
            assert_eq!(set.size(ctx), Ok(size));
        }
        let mixed = (0..60).fold(Value::Bool(true), |v, _| Value::tuple(vec![v.clone(), v]));
        // TLC cannot compare the leaves.
        assert!(Value::set(vec![nested(1), mixed], ctx).is_err() || ctx == Ctx::dive());
    }
}
