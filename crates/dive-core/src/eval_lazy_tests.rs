#![allow(clippy::unwrap_used, reason = "bounded inputs")]

use std::cell::Cell;
use std::rc::Rc;
use std::sync::Arc;

use super::{Bind, Built, Code, Handle, Machine, Node, SetOp};
use crate::{Opts, Store, memo::Memo};

thread_local! {
    /// How often a filter's check has searched the list it reads.
    pub(super) static SEARCHES: Cell<usize> = const { Cell::new(0) };
}

/// A search reads the whole of an unbuilt list, so one for each element would
/// make the check quadratic.
#[test]
fn a_check_searches_its_list_once() {
    let store = Arc::new(Store::default());
    let mut m = Machine::new(store, 0, Opts::default(), Memo::default());
    let frame = m.enter(1);
    let mut elements: Vec<Handle> = (1..=500).map(|i| Handle::int(i).unwrap()).collect();
    elements.push(m.heap.string("a").unwrap());
    let list = m.written_set(elements).unwrap();
    assert!(m.written(list).is_some(), "the list is left unbuilt");
    let three = m.heap.set_enum(&[Handle::int(3).unwrap()]);
    let seven = m.heap.set_enum(&[Handle::int(7).unwrap()]);
    let code = Code {
        nodes: vec![Node::Slot(0), Node::Const(seven), Node::NotIn(0, 1)],
        ..Default::default()
    };
    let bind = Bind {
        slots: Box::new([0]),
        tuple: false,
        domain: 0,
        eligible: None,
    };
    let value = |v| Rc::new(Built::Value(v));
    let domain = Rc::new(Built::Op(SetOp::Minus, value(list), value(three)));
    SEARCHES.with(|count| count.set(0));
    m.check_filter(&code, &bind, 2, &domain, &mut false)
        .unwrap();
    assert_eq!(SEARCHES.with(Cell::get), 1);
    m.leave(frame);
}
