//! Successor and initial-state generation with TLC's `getNextStates` rules.
//!
//! The continuation list (TLC's `ActionItemList`) is a stack of nodes in the
//! machine, linked by index; a call pushes its items and truncates them on
//! return, so `\A` and `[A]_v` can run two continuations from one tail. The
//! successor buffer is `Machine::s1`, bound and unbound in place: each
//! emitted successor is a snapshot of it (§8.2). Bindings of frame slots
//! are saved and restored around every generator scope, so a continuation
//! always runs with the bindings it was created under.

use self::members::Members;
use crate::Error;
use crate::eval::{Decided, Machine, Open};
use crate::handle::Handle;
use crate::plan::{Bind, Code, G, GNode, Node, P, Raw, Unch};

mod composition;
mod constructive;
mod framed_choices;
mod members;

const NONE: u32 = u32::MAX;

/// The stack a thread running successor generation reserves. It is address
/// space; pages are used only as the stack grows.
pub const WORKER_STACK: usize = 1 << 30;

std::thread_local! {
    /// The stack size declared for this thread ([`declare_stack`]).
    static THREAD_STACK: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// Declares that the current thread has a stack of `bytes`. Successor
/// generation on it then refuses by name once it nests through three
/// quarters of that stack, instead of exhausting it: a rule whose
/// continuation runs more than once, such as `\/`, `\E` or `x' \in S`,
/// nests the rest of the action inside it, so a long chain of them, as in
/// the body of a conjunct `\A` over a large set, grows the stack with each
/// element. The last quarter is left for the evaluation the deepest rule runs
/// and for the frames below generation. On a thread that declares nothing,
/// generation has no budget.
pub fn declare_stack(bytes: usize) {
    THREAD_STACK.with(|stack| stack.set(Some(bytes)));
}

/// The stack successor generation may use on this thread, in bytes.
fn generation_budget() -> Option<usize> {
    THREAD_STACK
        .with(std::cell::Cell::get)
        .map(|bytes| bytes / 4 * 3)
}

/// Spawns `f` on a scoped thread with a [`WORKER_STACK`] stack, declared
/// with [`declare_stack`].
///
/// # Errors
/// The thread could not be created.
pub fn spawn_worker<'scope, T: Send + 'scope>(
    scope: &'scope std::thread::Scope<'scope, '_>,
    f: impl FnOnce() -> T + Send + 'scope,
) -> std::io::Result<std::thread::ScopedJoinHandle<'scope, T>> {
    std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn_scoped(scope, move || {
            declare_stack(WORKER_STACK);
            f()
        })
}

/// A pending item of the continuation list.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Item {
    /// A conjunct: its generator and its boolean form.
    Conj(G, P),
    /// The remaining variables of an `UNCHANGED` (a `GNode::Unchanged` or
    /// `GNode::StepBox`), from index `from`.
    Unch { g: G, from: u32 },
    /// An `\A` body under one later binding, whose slot values start at
    /// `vals` in `Machine::cvals`, and whether a branch has reached it.
    Under { g: G, vals: u32, reached: bool },
    /// `<<A>>_v`'s `CHANGED v`: `v = v'`, which must be false, and the
    /// `GNode::StepAngle` it comes from.
    Changed(P, G),
    /// The items after it belong to the frame at `base`, at this call depth:
    /// a lazy operand used as an action has been generated in its caller's
    /// frame, or the action of a recursive call in its own.
    Frame { base: u32, depth: u32 },
}

/// A conjunct that assigns nothing: its generator, or its boolean form once
/// every variable is assigned.
#[derive(Clone, Copy, Debug)]
enum Test {
    Node(G),
    Bool(P),
}

/// A node of the continuation stack.
#[derive(Clone, Copy, Debug)]
pub struct ContNode {
    item: Item,
    next: u32,
}

/// Where emitted states go.
pub trait Sink {
    /// Receives the successor in `m.s1` (complete or not). Returning an
    /// error of kind [`crate::ErrorKind::Stop`] ends the enumeration.
    ///
    /// # Errors
    /// Stop, or any error of the sink's own checks.
    fn emit(&mut self, m: &mut Machine, code: &Code) -> Result<(), Error>;

    /// Whether actual Next traversal uses constructive index ordering. This
    /// does not affect separately evaluated predicates or ENABLED queries.
    fn constructive(&self) -> bool {
        false
    }

    /// Whether this sink owns an exhaustive Core search. Finite-generation
    /// shortcuts that skip rejected assignments are local to that search.
    fn exhaustive(&self) -> bool {
        false
    }

    /// Chooses an index below the positive bound for constructive traversal.
    ///
    /// # Errors
    /// An ordinary sink has no random-index owner.
    fn generation_index(&mut self, _: u64) -> Result<u64, Error> {
        Err(Error::unsupported(
            "constructive generation has no index chooser",
        ))
    }
}

/// Drops what is generated, for a test that is only run for its errors.
struct Nowhere;

impl Sink for Nowhere {
    fn emit(&mut self, _: &mut Machine, _: &Code) -> Result<(), Error> {
        Ok(())
    }
}

/// An effect in an arm that an open condition may or may not select.
const OPEN_EFFECT: &str = "an arm of IF or CASE with an effect (Print, PrintT, TLCSet, RandomElement) under a condition that compares values whose equality TLA+ leaves open";

/// Whether the test `g` ([`tests_only`]) may do more than read a register.
fn generator_acts(code: &Code, g: G) -> bool {
    let acts = |p: &P| code.acts(*p);
    let of = |binds: &[Bind]| binds.iter().any(|b| code.acts(b.domain));
    match code.gnodes.get(g as usize) {
        Some(GNode::Guard(p) | GNode::LabelGuard(p, _)) => acts(p),
        Some(GNode::Conj(items) | GNode::LabelArm(items, _)) => {
            items.iter().any(|&(g, _)| generator_acts(code, g))
        }
        Some(GNode::Disj(items)) => items.iter().any(|&g| generator_acts(code, g)),
        Some(GNode::Exists { binds, body, .. } | GNode::Forall { binds, body, .. }) => {
            of(binds) || generator_acts(code, *body)
        }
        Some(GNode::Scope { body, .. }) => generator_acts(code, *body),
        Some(GNode::Implies { lhs, rhs }) => acts(lhs) || generator_acts(code, *rhs),
        Some(GNode::If { cond, then, other }) => {
            acts(cond) || generator_acts(code, *then) || generator_acts(code, *other)
        }
        Some(GNode::Case { arms, other }) => {
            arms.iter()
                .any(|(p, g)| acts(p) || generator_acts(code, *g))
                || other.is_some_and(|g| generator_acts(code, g))
        }
        Some(GNode::LateAction { value, .. }) => acts(value),
        _ => false,
    }
}

/// Whether generator node `g` sets no variable: guards under connectives,
/// quantifiers and scopes. Unlike a [`Machine::plain`] node it may continue
/// more than once.
fn tests_only(code: &Code, g: G) -> bool {
    match code.gnodes.get(g as usize) {
        Some(GNode::Guard(_) | GNode::LabelGuard(..)) => true,
        Some(GNode::Conj(items) | GNode::LabelArm(items, _)) => {
            items.iter().all(|&(g, _)| tests_only(code, g))
        }
        Some(GNode::Disj(items)) => items.iter().all(|&g| tests_only(code, g)),
        Some(
            GNode::Exists { body, .. }
            | GNode::Forall { body, .. }
            | GNode::Scope { body, .. }
            | GNode::Implies { rhs: body, .. },
        ) => tests_only(code, *body),
        Some(GNode::If { then, other, .. }) => tests_only(code, *then) && tests_only(code, *other),
        Some(GNode::Case { arms, other }) => {
            arms.iter().all(|&(_, g)| tests_only(code, g))
                && other.is_none_or(|g| tests_only(code, g))
        }
        _ => false,
    }
}

impl Machine {
    fn push_cont(&mut self, item: Item, next: u32) -> u32 {
        #[allow(
            clippy::cast_possible_truncation,
            reason = "continuation stacks are small"
        )]
        let at = self.conts.len() as u32;
        self.conts.push(ContNode { item, next });
        at
    }

    /// Notes that a branch evaluates the `\A` body of the item at `at`.
    fn reach(&mut self, at: u32) {
        if let Some(ContNode {
            item: Item::Under { reached, .. },
            ..
        }) = self.conts.get_mut(at as usize)
        {
            *reached = true;
        }
    }

    /// Continues with `next` in the frame at `base`, at the call depth
    /// `depth`.
    #[allow(
        clippy::cast_possible_truncation,
        reason = "frame slots are u32 and calls are bounded"
    )]
    fn push_frame(&mut self, base: usize, depth: usize, next: u32) -> u32 {
        let (base, depth) = (base as u32, depth as u32);
        self.push_cont(Item::Frame { base, depth }, next)
    }

    /// Makes the frame at `base` current, at the call depth `depth`, and
    /// returns the frame and depth that were.
    fn switch_frame(&mut self, base: usize, depth: usize) -> (usize, usize) {
        (
            std::mem::replace(&mut self.base, base),
            std::mem::replace(&mut self.depth, depth),
        )
    }

    fn save(&mut self, slots: impl Iterator<Item = u32>) -> usize {
        let mark = self.saved.len();
        for s in slots {
            let v = self.slot(s);
            self.saved.push(v);
        }
        mark
    }

    fn restore(&mut self, mark: usize, slots: impl Iterator<Item = u32>) {
        for (k, s) in slots.enumerate() {
            let v = self.saved.get(mark + k).copied().unwrap_or(Handle::EMPTY);
            self.set_slot(s, v);
        }
        self.saved.truncate(mark);
    }

    fn bind_var(&mut self, var: u16, v: Handle) {
        if let Some(x) = self.s1.get_mut(usize::from(var)) {
            *x = v;
            self.assigned += 1;
        }
    }

    fn unbind_var(&mut self, var: u16) {
        if let Some(x) = self.s1.get_mut(usize::from(var)) {
            *x = Handle::EMPTY;
            self.assigned -= 1;
        }
    }

    /// Clears the successor buffer.
    pub fn clear_buffer(&mut self) {
        self.s1.iter_mut().for_each(|x| *x = Handle::EMPTY);
        self.assigned = 0;
    }

    /// Runs one action (or initial predicate) from `self.s0`, emitting every
    /// successor into `sink`. The caller has entered the action's frame.
    ///
    /// # Errors
    /// Evaluation errors, refusals, and the sink's stop.
    pub fn run_action(&mut self, code: &Code, g: G, sink: &mut dyn Sink) -> Result<(), Error> {
        self.clear_buffer();
        let mark = self.conts.len();
        let r = self.gen_node(code, g, NONE, sink);
        self.conts.truncate(mark);
        r
    }

    /// Runs a compiled action with its bound arguments and restores the caller's frame.
    /// Exhaustive search may skip a disabled frame after proving its leading string test false.
    ///
    /// # Errors
    /// As [`Self::run_action`].
    pub fn run_bound_action(
        &mut self,
        code: &Code,
        action: &crate::plan::Action,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        if sink.exhaustive() && self.inactive_split(code, action) {
            self.clear_buffer();
            return Ok(());
        }
        let old = self.enter(action.frame);
        for &(slot, value) in &action.preset {
            if let Some(to) = self.frame.get_mut(self.base + slot as usize) {
                *to = value;
            }
        }
        let result = self.run_action(code, action.g, sink);
        self.leave(old);
        result
    }

    /// Runs actual Next traversal with bounded randomized disjunction and
    /// existential ordering. The sink stops after its first admitted complete
    /// row; continuing searches remaining alternatives. `choose(n)` must return
    /// a value below the positive `n`. Ordinary predicate/ENABLED evaluation
    /// never inherits these operational choices.
    ///
    /// # Errors
    /// The ordinary generation errors, unsupported indexed domains or an
    /// out-of-range caller index.
    pub fn run_action_generation(
        &mut self,
        code: &Code,
        g: G,
        sink: &mut dyn Sink,
        choose: &mut dyn FnMut(u64) -> u64,
    ) -> Result<(), Error> {
        struct Constructive<'a> {
            sink: &'a mut dyn Sink,
            choose: &'a mut dyn FnMut(u64) -> u64,
        }
        impl Sink for Constructive<'_> {
            fn emit(&mut self, machine: &mut Machine, code: &Code) -> Result<(), Error> {
                self.sink.emit(machine, code)
            }
            fn constructive(&self) -> bool {
                true
            }
            fn generation_index(&mut self, bound: u64) -> Result<u64, Error> {
                Ok((self.choose)(bound))
            }
        }
        self.run_action(code, g, &mut Constructive { sink, choose })
    }

    /// `ENABLED A` in the current state `s0`, or in the `initial` state being
    /// built in `s1` (TLC's `Tool.enabled`): runs
    /// `A` with a fresh successor buffer and stops at the first successor,
    /// complete or not. The stop passes through the loops that chose it; one
    /// whose elements a permutation can move first tries the others
    /// ([`Self::chosen`]), as one that fails may come first. The buffer and
    /// the continuation stack of an enclosing generation are saved and restored
    /// around it. The initial state has level 1, though `TLCGet("level")` is 0
    /// around the query.
    ///
    /// # Errors
    /// Evaluation errors and refusals inside `A`.
    pub(crate) fn enabled(&mut self, code: &Code, g: G, initial: bool) -> Result<Handle, Error> {
        struct First;
        impl Sink for First {
            fn emit(&mut self, m: &mut Machine, _: &Code) -> Result<(), Error> {
                m.found = true;
                Err(Error::stop())
            }
        }
        let mut saved = std::mem::take(&mut self.s1);
        self.s1 = vec![Handle::EMPTY; saved.len()];
        if initial {
            std::mem::swap(&mut self.s0, &mut saved);
        }
        let assigned = self.assigned;
        let level = self.level;
        if initial {
            self.level = 1;
        }
        let outer = std::mem::take(&mut self.found);
        self.in_enabled += 1;
        let r = self.run_action(code, g, &mut First);
        self.in_enabled -= 1;
        let found = self.take_found(&r);
        self.found = outer;
        self.level = level;
        if initial {
            std::mem::swap(&mut self.s0, &mut saved);
        }
        self.s1 = saved;
        self.assigned = assigned;
        match r {
            Err(_) if found => Ok(Handle::TRUE),
            Err(e) => Err(e),
            Ok(()) => Ok(Handle::FALSE),
        }
    }

    /// Whether a loop over the elements of an action goes on after one that
    /// ended with `r`: not when an `ENABLED` has its successor.
    fn goes_on(&mut self, r: Result<(), Error>) -> Result<bool, Error> {
        if self.take_found(&r) {
            Ok(false)
        } else {
            r.map(|()| true)
        }
    }

    /// The end of a loop over the elements of an action, which gives an
    /// `ENABLED` that has its successor (`all` is `false`) its stop back.
    fn chosen(&mut self, all: Result<bool, Error>) -> Result<(), Error> {
        if all? {
            return Ok(());
        }
        self.found = true;
        Err(Error::stop())
    }

    /// Runs `step`, which binds an element and continues the action, for each
    /// element of `c`, the members of `set`. An element and the continuation's
    /// transients are freed once it returns: an `Init` over a large set would
    /// otherwise hold every candidate state until the level ends. Only when no
    /// thunk was forced to a transient meanwhile, whose slot may hold a value
    /// built after the mark; the cursor's own state predates the mark.
    fn each_choice(
        &mut self,
        c: &mut Members,
        set: Handle,
        mut step: impl FnMut(&mut Self, Handle) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let mut decided: Option<Decided> = None;
        loop {
            let before = self.heap.mark();
            let Some(e) = self.next_member(c)? else {
                return self.chosen(Ok(decided.is_none()));
            };
            let forced = self.thunk_mark();
            if let Some(decided) = &mut decided {
                self.attempt(decided, |m| step(m, e))?;
            } else {
                let r = step(self, e);
                if !self.goes_on(r)? {
                    if !self.order_moves(&[set]) {
                        return self.chosen(Ok(false));
                    }
                    decided = Some(self.decided());
                }
            }
            if self.thunks_released(forced) {
                self.heap.rollback(before);
            }
        }
    }

    /// Runs the continuation `acts`. A run of boolean conjuncts, `\A` bodies
    /// under their later bindings and `CHANGED` items is evaluated in a loop,
    /// as the tail calls of their generator rules, so a conjunct `\A` over a
    /// large domain needs no stack frame per element (#1654).
    fn cont(&mut self, code: &Code, mut acts: u32, sink: &mut dyn Sink) -> Result<(), Error> {
        loop {
            if acts == NONE {
                return sink.emit(self, code);
            }
            if self.warn && self.assigned == self.s1.len() {
                return self.fast(code, acts, sink);
            }
            let Some(&c) = self.conts.get(acts as usize) else {
                return Err(Error::internal("continuation out of range"));
            };
            match c.item {
                Item::Conj(g, _) => {
                    if !self.plain(code, g) {
                        return self.gen_node(code, g, c.next, sink);
                    }
                    let held = match self.holds(code, g, &*sink) {
                        Err(e) if crate::eq3::is_open(&e) => {
                            self.run_holds(code, Test::Node(g), c.next, e, &*sink)?
                        }
                        r => r?,
                    };
                    if !held {
                        return Ok(());
                    }
                }
                Item::Unch { g, from } => return self.unchanged(code, g, from, c.next, sink),
                Item::Changed(same, g) => {
                    let free = self.last(c.next) && self.free_subscript(code, g)?;
                    if !free && !self.changed(code, same)? {
                        return Ok(());
                    }
                }
                Item::Frame { base, depth } => {
                    let old = self.switch_frame(base as usize, depth as usize);
                    let r = self.cont(code, c.next, sink);
                    self.switch_frame(old.0, old.1);
                    return r;
                }
                Item::Under { g, vals, .. } => {
                    self.reach(acts);
                    let binds = forall_binds(code, g)?;
                    let slots: Vec<u32> =
                        binds.iter().flat_map(|b| b.slots.iter().copied()).collect();
                    let body = match code.gnodes.get(g as usize) {
                        Some(GNode::Forall { body, .. }) => *body,
                        _ => return Err(Error::internal("continuation of a non-\\A node")),
                    };
                    let mark = self.save(slots.iter().copied());
                    for (k, &s) in slots.iter().enumerate() {
                        let v = self
                            .cvals
                            .get(vals as usize + k)
                            .copied()
                            .unwrap_or(Handle::EMPTY);
                        self.set_slot(s, v);
                    }
                    if !self.plain(code, body) {
                        let r = self.gen_node(code, body, c.next, sink);
                        self.restore(mark, slots.iter().copied());
                        return r;
                    }
                    let held = self.holds(code, body, &*sink);
                    self.restore(mark, slots.iter().copied());
                    if !held? {
                        return Ok(());
                    }
                }
            }
            acts = c.next;
        }
    }

    /// Whether the open test `first` and the tests that directly follow it
    /// in `acts` hold together. They are one test, strong-Kleene in its
    /// conjuncts (ADR 0172), however the source groups them: a false one
    /// decides it whatever `error`, `first`'s, leaves open.
    #[cold]
    #[inline(never)]
    fn run_holds(
        &mut self,
        code: &Code,
        first: Test,
        acts: u32,
        error: Error,
        sink: &dyn Sink,
    ) -> Result<bool, Error> {
        if !self.kleene() || sink.constructive() {
            return Err(error);
        }
        let mut run = vec![first];
        let mut next = acts;
        while let Some(&ContNode {
            item: Item::Conj(g, p),
            next: rest,
        }) = self.conts.get(next as usize)
        {
            if matches!(first, Test::Bool(_)) {
                run.push(Test::Bool(p));
            } else if !self.leading_tests(code, g, &mut run) {
                break;
            }
            next = rest;
        }
        let error = if run.len() == 1 {
            error
        } else {
            match self.all_hold(code, &run, sink) {
                Err(e) if crate::eq3::is_open(&e) => e,
                r => return r,
            }
        };
        self.settle_jointly(error, |m| m.all_hold(code, &run, sink), |_, b| shown(b))
    }

    /// Adds the tests `g` starts with to `run`. Returns whether `g` is
    /// nothing else.
    fn leading_tests(&self, code: &Code, g: G, run: &mut Vec<Test>) -> bool {
        if self.plain(code, g) {
            run.push(Test::Node(g));
            return true;
        }
        match code.gnodes.get(g as usize) {
            Some(GNode::Conj(items)) => items
                .iter()
                .all(|&(gi, _)| self.leading_tests(code, gi, run)),
            _ => false,
        }
    }

    /// The strong-Kleene conjunction of `run`.
    fn all_hold(&mut self, code: &Code, run: &[Test], sink: &dyn Sink) -> Result<bool, Error> {
        let mut open = Open::default();
        for &test in run {
            let held = self.kleene_try(&mut open, |m| match test {
                Test::Node(g) => m.holds(code, g, sink),
                Test::Bool(p) => m.eval_bool(code, p),
            });
            match held {
                Ok(Some(false)) => return Ok(false),
                Ok(_) => {}
                Err(e) => {
                    return self.settle_failure(
                        &mut open,
                        e,
                        |m| m.all_hold(code, run, sink),
                        |_, b| shown(b),
                    );
                }
            }
        }
        open.error().map_or(Ok(true), Err)
    }

    /// Whether no item is pending from `acts` on.
    fn last(&self, mut acts: u32) -> bool {
        while let Some(&ContNode {
            item: Item::Frame { .. },
            next,
        }) = self.conts.get(acts as usize)
        {
            acts = next;
        }
        acts == NONE
    }

    /// Whether generator node `g` only tests: a guard, or a conjunction,
    /// `\A`, `IF`, `CASE`, `=>`, label test or `LET`/operator scope of such
    /// nodes. Its rule continues at most once, with the state unchanged, so
    /// [`Self::holds`] can run it without the continuation. Not under a
    /// debugger, which observes each step.
    fn plain(&self, code: &Code, g: G) -> bool {
        self.debugger.is_none() && self.plain_at(code, g, self.base)
    }

    /// [`Self::plain`] for a node of the frame at `base`.
    fn plain_at(&self, code: &Code, g: G, base: usize) -> bool {
        match code.gnodes.get(g as usize) {
            Some(GNode::Guard(_) | GNode::LabelGuard(..)) => true,
            Some(GNode::Conj(items) | GNode::LabelArm(items, _)) => {
                items.iter().all(|&(gi, _)| self.plain_at(code, gi, base))
            }
            Some(
                GNode::Forall { body, .. }
                | GNode::Scope { body, .. }
                | GNode::Implies { rhs: body, .. },
            ) => self.plain_at(code, *body, base),
            Some(GNode::If { then, other, .. }) => {
                self.plain_at(code, *then, base) && self.plain_at(code, *other, base)
            }
            Some(GNode::Case { arms, other }) => {
                arms.iter().all(|&(_, gi)| self.plain_at(code, gi, base))
                    && other.is_none_or(|o| self.plain_at(code, o, base))
            }
            Some(GNode::LateAction { arg, .. }) => match self.late_action(code, base, *arg) {
                Ok(Some((base, g))) => self.plain_at(code, g, base),
                Ok(None) => true,
                Err(_) => false,
            },
            _ => false,
        }
    }

    /// Whether the [`Self::plain`] node `g` continues: its rule in
    /// [`Self::gen_node_inner`] run with the continuation cut off, evaluating
    /// and charging what the rule does, in its order.
    #[allow(clippy::too_many_lines, reason = "one arm per generator rule")]
    fn holds(&mut self, code: &Code, g: G, sink: &dyn Sink) -> Result<bool, Error> {
        if self.fuel != u64::MAX {
            self.charge(1)?;
        }
        match code.gnodes.get(g as usize) {
            Some(GNode::Guard(p)) => self.eval_bool(code, *p),
            Some(GNode::LateAction { arg, value }) => {
                let Some((base, g)) = self.late_action(code, self.base, *arg)? else {
                    return self.eval_bool(code, *value);
                };
                let old = std::mem::replace(&mut self.base, base);
                let r = self.holds(code, g, sink);
                self.base = old;
                r
            }
            Some(GNode::LabelGuard(p, test)) => {
                if self.fuel == u64::MAX && self.debugger.is_none() && sink.exhaustive() {
                    self.label_matches(code, *p, *test)
                } else {
                    self.eval_bool(code, *p)
                }
            }
            Some(GNode::LabelArm(_, test))
                if self.fuel == u64::MAX
                    && self.debugger.is_none()
                    && sink.exhaustive()
                    && self
                        .known_label(*test, self.slot(test.slot))
                        .is_some_and(|value| value != test.label) =>
            {
                Ok(false)
            }
            Some(GNode::Conj(items) | GNode::LabelArm(items, _)) => {
                let kleene = self.kleene();
                let mut open = Open::default();
                for &(gi, _) in items {
                    let held = if kleene {
                        self.kleene_try(&mut open, |m| m.holds(code, gi, sink))
                    } else {
                        self.holds(code, gi, sink).map(Some)
                    };
                    match held {
                        Ok(Some(false)) => return Ok(false),
                        Ok(_) => {}
                        Err(e) => {
                            return self.settle_failure(
                                &mut open,
                                e,
                                |m| m.holds(code, g, sink),
                                |_, b| shown(b),
                            );
                        }
                    }
                }
                open.error().map_or(Ok(true), Err)
            }
            Some(GNode::If { cond, then, other }) => {
                let mut open = Open::default();
                let c = if self.kleene() {
                    self.kleene_try(&mut open, |m| m.eval_bool(code, *cond))
                        .map_err(Error::beside_others)?
                } else {
                    Some(self.eval_bool(code, *cond)?)
                };
                match c {
                    Some(true) => self.holds(code, *then, sink),
                    Some(false) => self.holds(code, *other, sink),
                    None if generator_acts(code, *then) || generator_acts(code, *other) => {
                        Err(Error::unsupported(OPEN_EFFECT))
                    }
                    // An open condition decides nothing when both branches
                    // give the same answer.
                    None => {
                        let mut branches = Open::default();
                        let t = self
                            .kleene_try(&mut branches, |m| m.holds(code, *then, sink))
                            .map_err(Error::beside_others)?;
                        let o = self
                            .kleene_try(&mut branches, |m| m.holds(code, *other, sink))
                            .map_err(Error::beside_others)?;
                        match (t, o) {
                            (Some(t), Some(o)) if t == o => Ok(t),
                            (Some(_), Some(_)) => Err(open.error().unwrap_or_else(|| {
                                Error::internal("an open condition without an error")
                            })),
                            _ => Err(crate::eq3::undecided(
                                "an IF whose condition and branches are open",
                            )),
                        }
                    }
                }
            }
            Some(GNode::Implies { lhs, rhs }) => {
                let mut open = Open::default();
                let l = if self.kleene() {
                    self.kleene_try(&mut open, |m| m.eval_bool(code, *lhs))
                        .map_err(Error::beside_others)?
                } else {
                    Some(self.eval_bool(code, *lhs)?)
                };
                match l {
                    Some(true) => self.holds(code, *rhs, sink),
                    Some(false) => Ok(true),
                    // `U => TRUE` is TRUE.
                    None => match self
                        .kleene_try(&mut open, |m| m.holds(code, *rhs, sink))
                        .map_err(Error::beside_others)?
                    {
                        Some(true) => Ok(true),
                        _ => Err(open.error().unwrap_or_else(|| {
                            Error::internal("an open implication without an error")
                        })),
                    },
                }
            }
            Some(GNode::Case { arms, other }) => {
                if sink.constructive() {
                    return Err(Error::unsupported(
                        "constructive generation of CASE actions",
                    ));
                }
                for &(p, gi) in arms {
                    match self.eval_bool(code, p) {
                        Ok(true) => return self.holds(code, gi, sink),
                        Ok(false) => {}
                        // A later guard or the selected arm may fail under
                        // one reading. Settle the entire test before an
                        // enclosing disjunction can decide past it (#2881).
                        Err(e) if self.kleene() && crate::eq3::is_open(&e) => {
                            if generator_acts(code, g) {
                                return Err(Error::unsupported(OPEN_EFFECT));
                            }
                            return self.settle_case_test(e, |m| m.holds(code, g, sink));
                        }
                        Err(e) => return Err(e.beside_others()),
                    }
                }
                match other {
                    Some(o) => self.holds(code, *o, sink),
                    None => Err(Error::eval(
                        "TLC encountered a CASE with no conditions true",
                    )),
                }
            }
            Some(GNode::Scope { reset, body }) => {
                let mark = self.save(reset.iter().copied());
                for &s in reset {
                    self.set_slot(s, Handle::EMPTY);
                }
                let r = self.holds(code, *body, sink);
                self.restore(mark, reset.iter().copied());
                r
            }
            Some(GNode::Forall { binds, body, .. }) => {
                self.charge(binds.iter().map(|b| b.slots.len()).sum())?;
                let slots: Vec<u32> = binds.iter().flat_map(|b| b.slots.iter().copied()).collect();
                let mark = self.save(slots.iter().copied());
                let r = (|| {
                    let mut contexts: Vec<Vec<Handle>> = Vec::new();
                    self.forall_bindings(code, binds, &mut |machine| {
                        machine.charge(slots.len() + 1)?;
                        contexts.push(slots.iter().map(|&s| machine.slot(s)).collect());
                        Ok(true)
                    })?;
                    for ctx in contexts.iter().skip(1) {
                        self.charge(ctx.len() + 1)?;
                    }
                    // The generator runs the first binding, then the others
                    // from the last, as it pushed them.
                    let order = contexts.iter().take(1).chain(contexts.iter().skip(1).rev());
                    let kleene = self.kleene();
                    let mut open = Open::default();
                    let mut decided: Option<Decided> = None;
                    for ctx in order {
                        for (&s, &v) in slots.iter().zip(ctx) {
                            self.set_slot(s, v);
                        }
                        let mut test = |m: &mut Self| {
                            if kleene {
                                m.kleene_try(&mut open, |m| m.holds(code, *body, sink))
                            } else {
                                m.holds(code, *body, sink).map(Some)
                            }
                        };
                        if let Some(decided) = &mut decided {
                            self.attempt(decided, test)?;
                        } else if test(self)? == Some(false) {
                            if !contexts.iter().any(|ctx| self.order_moves(ctx)) {
                                return Ok(false);
                            }
                            decided = Some(self.decided());
                        }
                    }
                    if decided.is_some() {
                        return Ok(false);
                    }
                    open.error().map_or(Ok(true), Err)
                })();
                self.restore(mark, slots.iter().copied());
                // Another binding may decide.
                r.or_else(|e| self.past_part(e, |m| m.holds(code, g, sink), |_, b| shown(b)))
            }
            _ => Err(Error::internal("a generator node that is not plain")),
        }
    }

    /// TLC's `getNextStatesAllAssigned`: the pending items are evaluated as
    /// booleans; an `UNCHANGED` item leaves the shortcut.
    fn fast(&mut self, code: &Code, acts: u32, sink: &mut dyn Sink) -> Result<(), Error> {
        let mut cur = acts;
        while cur != NONE {
            let Some(&c) = self.conts.get(cur as usize) else {
                return Err(Error::internal("continuation out of range"));
            };
            match c.item {
                Item::Conj(_, p) => {
                    let held = match self.eval_bool(code, p) {
                        Err(e) if crate::eq3::is_open(&e) => {
                            self.run_holds(code, Test::Bool(p), c.next, e, &*sink)?
                        }
                        r => r?,
                    };
                    if !held {
                        return Ok(());
                    }
                }
                Item::Unch { g, from } => return self.unchanged(code, g, from, c.next, sink),
                Item::Frame { base, depth } => {
                    let old = self.switch_frame(base as usize, depth as usize);
                    let r = self.fast(code, c.next, sink);
                    self.switch_frame(old.0, old.1);
                    return r;
                }
                Item::Changed(same, _) => {
                    if !self.changed(code, same)? {
                        return Ok(());
                    }
                }
                Item::Under { g, vals, .. } => {
                    self.reach(cur);
                    let (binds, body_p) = match code.gnodes.get(g as usize) {
                        Some(GNode::Forall { binds, body_p, .. }) => (binds, *body_p),
                        _ => return Err(Error::internal("continuation of a non-\\A node")),
                    };
                    let slots: Vec<u32> =
                        binds.iter().flat_map(|b| b.slots.iter().copied()).collect();
                    let mark = self.save(slots.iter().copied());
                    for (k, &s) in slots.iter().enumerate() {
                        let v = self
                            .cvals
                            .get(vals as usize + k)
                            .copied()
                            .unwrap_or(Handle::EMPTY);
                        self.set_slot(s, v);
                    }
                    let b = self.eval_bool(code, body_p);
                    self.restore(mark, slots.iter().copied());
                    if !b? {
                        return Ok(());
                    }
                }
            }
            cur = c.next;
        }
        sink.emit(self, code)
    }

    /// TLC's `CHANGED` item: `v` evaluated in `s0` and in `s1` (as the
    /// current state) differ.
    fn changed(&mut self, code: &Code, same: P) -> Result<bool, Error> {
        Ok(!self.eval_bool(code, same)?)
    }

    /// D-060: inside `ENABLED`, whether the subscript of the
    /// `GNode::StepAngle` `g` is, or has as a tuple component, a variable
    /// the partial successor leaves unassigned. In TLA+ its primed value is
    /// then unconstrained, so a value different from the current one exists
    /// and the subscript can change. The caller asks only at the last
    /// pending item, where nothing else reads that primed value.
    fn free_subscript(&mut self, code: &Code, g: G) -> Result<bool, Error> {
        if self.in_enabled == 0 || !self.heap.store.semantics().free_primes {
            return Ok(false);
        }
        let Some(GNode::StepAngle { free, plain, .. }) = code.gnodes.get(g as usize) else {
            return Ok(false);
        };
        let unassigned = free
            .iter()
            .any(|&v| self.s1.get(usize::from(v)).is_some_and(|h| h.is_empty()));
        if unassigned {
            self.eval(code, *plain)?;
        }
        Ok(unassigned)
    }

    fn unchanged(
        &mut self,
        code: &Code,
        g: G,
        from: u32,
        rest: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let items: &[Unch] = match code.gnodes.get(g as usize) {
            Some(GNode::Unchanged(v) | GNode::StepBox { vars: v, .. }) => v,
            _ => return Err(Error::internal("UNCHANGED continuation of another node")),
        };
        let Some(&item) = items.get(from as usize) else {
            return self.cont(code, rest, sink);
        };
        let mark = self.conts.len();
        let next = if (from as usize + 1) < items.len() {
            self.push_cont(Item::Unch { g, from: from + 1 }, rest)
        } else {
            rest
        };
        let r = match item {
            Unch::Var { var, at } => {
                let old = self
                    .s0
                    .get(usize::from(var))
                    .copied()
                    .unwrap_or(Handle::EMPTY);
                let cur = self
                    .s1
                    .get(usize::from(var))
                    .copied()
                    .unwrap_or(Handle::EMPTY);
                if cur.is_empty() {
                    // `ENABLED` in an initial predicate, before the variable
                    // has a value.
                    if old.is_empty() {
                        return Err(crate::eval::eval_err("read of an unassigned variable"));
                    }
                    self.bind_var(var, old);
                    let r = self.cont(code, next, sink);
                    self.unbind_var(var);
                    r
                } else if self.demand_equals(cur, old)? {
                    self.cont(code, next, sink)
                } else {
                    // TLC prints warning 2143 here (`Tool.java:1676`).
                    if !self.warnings.contains(&(var, at)) {
                        self.warnings.push((var, at));
                    }
                    Ok(())
                }
            }
            // `verifyUnchanged`: `e` in `s0` and in `s1` as the current
            // state.
            Unch::Verify(same) => {
                if self.eval_bool(code, same)? {
                    self.cont(code, next, sink)
                } else {
                    Ok(())
                }
            }
        };
        self.conts.truncate(mark);
        r
    }

    fn gen_node(&mut self, code: &Code, g: G, acts: u32, sink: &mut dyn Sink) -> Result<(), Error> {
        let here = std::ptr::addr_of!(acts).addr();
        if self.gen_depth == 0 {
            self.gen_base = here;
            self.gen_budget = generation_budget();
        } else if let Some(budget) = self.gen_budget
            && self.gen_base.abs_diff(here) > budget
        {
            return Err(Error::unsupported(format!(
                "Core successor-generation stack budget ({} MiB): {} generator rules nest, \
                 each continuing into the rest of the action",
                budget >> 20,
                self.gen_depth
            )));
        }
        self.gen_depth += 1;
        let r = if self.debugger.is_some() {
            self.gen_node_observed(code, g, acts, sink)
        } else {
            self.gen_node_inner(code, g, acts, sink)
        };
        self.gen_depth -= 1;
        r
    }

    #[inline(never)]
    fn gen_node_observed(
        &mut self,
        code: &Code,
        g: G,
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let Some(observer) = &self.debugger else {
            return self.gen_node_inner(code, g, acts, sink);
        };
        let instruction = crate::debug::Instruction::Generator(g);
        let guard = crate::debug::Guard::enter(observer, instruction, code, self)?;
        let result = self.gen_node_inner(code, g, acts, sink);
        let returned = match &result {
            Ok(()) => crate::debug::Returned::Generated,
            Err(error) => crate::debug::Returned::Failed(error),
        };
        guard.returned(instruction, code, self, returned)?;
        result
    }

    #[allow(clippy::too_many_lines, reason = "one arm per generator rule")]
    fn gen_node_inner(
        &mut self,
        code: &Code,
        g: G,
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        if self.fuel != u64::MAX {
            self.charge(1)?;
        }
        // A test is strong-Kleene in its open operands (ADR 0172): a
        // binding or conjunct that depends on an equality TLA+ leaves open
        // does not stop the action when the others decide the test.
        if self.kleene() && !sink.constructive() && self.plain(code, g) {
            let held = match self.holds(code, g, &*sink) {
                Err(e) if crate::eq3::is_open(&e) => {
                    self.run_holds(code, Test::Node(g), acts, e, &*sink)?
                }
                r => r?,
            };
            return if held {
                self.cont(code, acts, sink)
            } else {
                Ok(())
            };
        }
        let Some(node) = code.gnodes.get(g as usize) else {
            return Err(Error::internal("generator node out of range"));
        };
        match node {
            GNode::Composition { first, then, reset } => {
                if sink.constructive() {
                    return Err(Error::unsupported(
                        "constructive generation of action composition",
                    ));
                }
                if acts != NONE || self.assigned != 0 {
                    return Err(Error::unsupported(
                        "action composition with pending conjuncts or preassigned variables",
                    ));
                }
                self.composition(code, *first, *then, reset, sink)
            }
            GNode::LabelArm(_, test)
                if self.fuel == u64::MAX
                    && self.debugger.is_none()
                    && sink.exhaustive()
                    && self
                        .known_label(*test, self.slot(test.slot))
                        .is_some_and(|value| value != test.label) =>
            {
                Ok(())
            }
            GNode::Conj(items) | GNode::LabelArm(items, _) => {
                let Some((&(first, _), rest)) = items.split_first() else {
                    return self.cont(code, acts, sink);
                };
                let mark = self.conts.len();
                let mut head = acts;
                for &(gi, pi) in rest.iter().rev() {
                    head = self.push_cont(Item::Conj(gi, pi), head);
                }
                let r = self.gen_node(code, first, head, sink);
                self.conts.truncate(mark);
                r
            }
            GNode::Disj(items) => {
                if sink.constructive() {
                    return self.generation_disjunction(code, items, acts, sink);
                }
                if self.kleene() && items.iter().all(|&gi| self.plain(code, gi)) {
                    return self.kleene_disjunction(code, items, acts, sink);
                }
                for &gi in items {
                    self.gen_node(code, gi, acts, sink)?;
                }
                Ok(())
            }
            GNode::Exists { binds, body, .. } => {
                self.charge(binds.iter().map(|b| b.slots.len()).sum())?;
                let slots: Vec<u32> = binds.iter().flat_map(|b| b.slots.iter().copied()).collect();
                let mark = self.save(slots.iter().copied());
                let r = if sink.constructive() {
                    self.generation_exists(code, binds, *body, acts, sink)
                } else if self.unbounded.is_some() && self.in_enabled == 0 && self.fuel == u64::MAX
                {
                    // Simulation draws one member of each infinite domain;
                    // the members are this path's witnesses. `ENABLED` is a
                    // Boolean, which no draw decides.
                    let path = self.path_mark();
                    let r = self.sampled_units(code, binds).and_then(|units| {
                        self.each_unit_binding(binds, &units, &mut |machine| {
                            let r = machine.gen_node(code, *body, acts, sink);
                            machine.goes_on(r)
                        })
                    });
                    self.path_reset(path);
                    self.chosen(r)
                } else if self.kleene() && self.plain(code, *body) {
                    self.kleene_exists(code, binds, *body, acts, sink)
                } else {
                    let r = self.existential_bindings(code, binds, &mut |machine| {
                        let r = machine.gen_node(code, *body, acts, sink);
                        machine.goes_on(r)
                    });
                    self.chosen(r)
                };
                self.restore(mark, slots.iter().copied());
                r
            }
            GNode::Forall { binds, body, .. } => {
                self.charge(binds.iter().map(|b| b.slots.len()).sum())?;
                let slots: Vec<u32> = binds.iter().flat_map(|b| b.slots.iter().copied()).collect();
                let mark = self.save(slots.iter().copied());
                let r = (|| {
                    let mut contexts: Vec<Vec<Handle>> = Vec::new();
                    self.forall_bindings(code, binds, &mut |machine| {
                        machine.charge(slots.len() + 1)?;
                        contexts.push(slots.iter().map(|&s| machine.slot(s)).collect());
                        Ok(true)
                    })?;
                    if contexts.is_empty() {
                        return self.cont(code, acts, sink);
                    }
                    // A binding that fails its test ends the branch before
                    // the later ones. Where the body sets variables, what a
                    // binding does depends on the earlier ones, so it cannot
                    // be tried alone.
                    let moves =
                        contexts.len() > 1 && contexts.iter().any(|ctx| self.order_moves(ctx));
                    if moves && !tests_only(code, *body) {
                        return Err(self.permuted_order("a \\A that sets variables"));
                    }
                    let cmark = self.conts.len();
                    let vmark = self.cvals.len();
                    let mut later = Vec::new();
                    let result = (|| {
                        let mut head = acts;
                        for ctx in contexts.iter().skip(1) {
                            self.charge(ctx.len() + 1)?;
                            #[allow(
                                clippy::cast_possible_truncation,
                                reason = "small value stacks"
                            )]
                            let at = self.cvals.len() as u32;
                            self.cvals.extend_from_slice(ctx);
                            head = self.push_cont(
                                Item::Under {
                                    g,
                                    vals: at,
                                    reached: false,
                                },
                                head,
                            );
                            if moves {
                                later.push((head, ctx));
                            }
                        }
                        for (&s, &v) in slots.iter().zip(&contexts[0]) {
                            self.set_slot(s, v);
                        }
                        self.gen_node(code, *body, head, sink)
                    })();
                    // A binding that some branch reached has been evaluated.
                    later.retain(|&(at, _)| {
                        !matches!(
                            self.conts.get(at as usize),
                            Some(ContNode {
                                item: Item::Under { reached: true, .. },
                                ..
                            })
                        )
                    });
                    self.conts.truncate(cmark);
                    self.cvals.truncate(vmark);
                    result?;
                    if !later.is_empty() {
                        let mut decided = self.decided();
                        for (_, ctx) in later {
                            self.attempt(&mut decided, |m| {
                                for (&s, &v) in slots.iter().zip(ctx) {
                                    m.set_slot(s, v);
                                }
                                m.gen_node(code, *body, NONE, &mut Nowhere)
                            })?;
                        }
                    }
                    Ok(())
                })();
                self.restore(mark, slots.iter().copied());
                r
            }
            GNode::If { cond, then, other } => {
                let holds = self.eval_bool(code, *cond);
                if holds.map_err(Error::beside_others)? {
                    self.gen_node(code, *then, acts, sink)
                } else {
                    self.gen_node(code, *other, acts, sink)
                }
            }
            GNode::Case { arms, other } => {
                if sink.constructive() {
                    return Err(Error::unsupported(
                        "constructive generation of CASE actions",
                    ));
                }
                for &(p, gi) in arms {
                    let holds = self.eval_bool(code, p);
                    if holds.map_err(Error::beside_others)? {
                        return self.gen_node(code, gi, acts, sink);
                    }
                }
                match other {
                    Some(o) => self.gen_node(code, *o, acts, sink),
                    None => Err(Error::eval(
                        "TLC encountered a CASE with no conditions true",
                    )),
                }
            }
            GNode::Implies { lhs, rhs } => {
                let holds = self.eval_bool(code, *lhs);
                if holds.map_err(Error::beside_others)? {
                    self.gen_node(code, *rhs, acts, sink)
                } else {
                    self.cont(code, acts, sink)
                }
            }
            GNode::LateTarget { arg, arms, other } => {
                let arm = self
                    .late_variable(code, *arg)?
                    .and_then(|var| arms.get(usize::from(var)))
                    .unwrap_or(other);
                self.gen_node(code, *arm, acts, sink)
            }
            GNode::LateAction { arg, value } => {
                let Some((base, g)) = self.late_action(code, self.base, *arg)? else {
                    return if self.eval_bool(code, *value)? {
                        self.cont(code, acts, sink)
                    } else {
                        Ok(())
                    };
                };
                let mark = self.conts.len();
                let head = self.push_frame(self.base, self.depth, acts);
                let old = std::mem::replace(&mut self.base, base);
                let r = self.gen_node(code, g, head, sink);
                self.base = old;
                self.conts.truncate(mark);
                r
            }
            GNode::Call(call) => self.in_action_call(code, *call, |m, body, base, depth| {
                let mark = m.conts.len();
                let head = m.push_frame(base, depth, acts);
                let r = m.gen_node(code, body, head, sink);
                m.conts.truncate(mark);
                r
            }),
            GNode::Assign { var, rhs } => {
                let cur = self
                    .s1
                    .get(usize::from(*var))
                    .copied()
                    .unwrap_or(Handle::EMPTY);
                let r = match self.eval_component(code, *rhs) {
                    // A successor must be one state under every reading.
                    Err(e) if cur.is_empty() && crate::eq3::is_open(&e) => {
                        return Err(crate::eq3::state_identity(&e));
                    }
                    r => r?,
                };
                if cur.is_empty() {
                    self.bind_var(*var, r);
                    let res = self.cont(code, acts, sink);
                    self.unbind_var(*var);
                    res
                } else if self.demand_equals(cur, r)? {
                    self.cont(code, acts, sink)
                } else {
                    Ok(())
                }
            }
            GNode::AssignIn { var, set } => self.assign_in(code, *var, *set, acts, sink),
            GNode::AssignInRaw { var, set, raw } => {
                self.assign_in_raw(code, *var, *set, raw, acts, sink)
            }
            GNode::Unchanged(_) => self.unchanged(code, g, 0, acts, sink),
            GNode::StepBox { action, .. } => {
                // Constructive generation can choose the stuttering step also
                // where the action is enabled.
                if sink.constructive() && sink.generation_index(2)? == 1 {
                    self.unchanged(code, g, 0, acts, sink)?;
                    return self.gen_node(code, *action, acts, sink);
                }
                self.gen_node(code, *action, acts, sink)?;
                self.unchanged(code, g, 0, acts, sink)
            }
            GNode::StepAngle { action, same, .. } => {
                let mark = self.conts.len();
                let head = self.push_cont(Item::Changed(*same, g), acts);
                let r = self.gen_node(code, *action, head, sink);
                self.conts.truncate(mark);
                r
            }
            GNode::FcnAction { binds, arg, body } => {
                self.fcn_action(code, binds, *arg, *body, acts, sink)
            }
            GNode::Scope { reset, body } => {
                let mark = self.save(reset.iter().copied());
                for &s in reset {
                    self.set_slot(s, Handle::EMPTY);
                }
                let r = self.gen_node(code, *body, acts, sink);
                self.restore(mark, reset.iter().copied());
                r
            }
            GNode::LabelGuard(p, test) => {
                let matched =
                    if self.fuel == u64::MAX && self.debugger.is_none() && sink.exhaustive() {
                        self.label_matches(code, *p, *test)?
                    } else {
                        self.eval_bool(code, *p)?
                    };
                if matched {
                    self.cont(code, acts, sink)
                } else {
                    Ok(())
                }
            }
            GNode::Guard(p) => {
                if self.eval_bool(code, *p)? {
                    self.cont(code, acts, sink)
                } else {
                    Ok(())
                }
            }
        }
    }

    /// `\E` over a test body, strong-Kleene in its bindings (ADR 0172):
    /// each binding whose test holds continues; a binding whose test depends
    /// on an equality TLA+ leaves open stops the action only when no
    /// binding holds.
    fn kleene_exists(
        &mut self,
        code: &Code,
        binds: &[Bind],
        body: G,
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let mut open = Open::default();
        let mut held = false;
        let mut of_test = false;
        let all = self.existential_bindings(code, binds, &mut |machine| {
            let test = machine.kleene_try(&mut open, |m| m.holds(code, body, &*sink));
            of_test = test.is_err();
            if test? != Some(true) {
                return Ok(true);
            }
            held = true;
            let r = machine.cont(code, acts, sink);
            machine.goes_on(r)
        });
        let some = |m: &mut Self| {
            let mut any = false;
            let mut inner = Open::default();
            m.existential_bindings(code, binds, &mut |machine| {
                any |=
                    machine.kleene_try(&mut inner, |m| m.holds(code, body, &*sink))? == Some(true);
                Ok(!any)
            })?;
            if any {
                return Ok(true);
            }
            inner.error().map_or(Ok(false), Err)
        };
        match all {
            // Another binding may decide.
            Err(e) if of_test => {
                return self.past_part(e, some, |_, b| shown(b)).map(|_| ());
            }
            all => self.chosen(all)?,
        }
        match open.error() {
            Some(e) if !held && crate::eq3::is_open(&e) && !crate::eq3::reading_active() => {
                // No binding holds as dive evaluates. When one holds under
                // every identification the action continues once, as the
                // continuation does not see the bound names.
                if self.settle_jointly(e, some, |_, b| shown(b))? {
                    self.cont(code, acts, sink)
                } else {
                    Ok(())
                }
            }
            Some(e) if !held => Err(e),
            _ => Ok(()),
        }
    }

    /// A disjunction of tests, strong-Kleene in its disjuncts (ADR 0172):
    /// each disjunct that holds continues, as TLC's rule does; one that
    /// depends on an equality TLA+ leaves open stops the action only when
    /// no disjunct holds.
    fn kleene_disjunction(
        &mut self,
        code: &Code,
        items: &[G],
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let mut open = Open::default();
        let mut held = false;
        for &gi in items {
            match self.kleene_try(&mut open, |m| m.holds(code, gi, &*sink)) {
                Ok(Some(true)) => {
                    held = true;
                    self.cont(code, acts, sink)?;
                }
                Ok(_) => {}
                // Another disjunct may decide.
                Err(e) => {
                    return self
                        .past_part(e, |m| m.some_holds(code, items, &*sink), |_, b| shown(b))
                        .map(|_| ());
                }
            }
        }
        match open.error() {
            Some(e) if !held && crate::eq3::is_open(&e) && !crate::eq3::reading_active() => {
                // As for `\E`: the action continues once when some
                // disjunct holds under every identification.
                let some = |m: &mut Self| m.some_holds(code, items, &*sink);
                if self.settle_jointly(e, some, |_, b| shown(b))? {
                    self.cont(code, acts, sink)
                } else {
                    Ok(())
                }
            }
            Some(e) if !held => Err(e),
            _ => Ok(()),
        }
    }

    /// The strong-Kleene disjunction of the tests `items`.
    fn some_holds(&mut self, code: &Code, items: &[G], sink: &dyn Sink) -> Result<bool, Error> {
        let mut open = Open::default();
        for &gi in items {
            if self.kleene_try(&mut open, |m| m.holds(code, gi, sink))? == Some(true) {
                return Ok(true);
            }
        }
        open.error().map_or(Ok(false), Err)
    }

    fn bound_value(&self, var: u16) -> Handle {
        self.s1
            .get(usize::from(var))
            .copied()
            .unwrap_or(Handle::EMPTY)
    }

    /// Check evaluated axes in source order. Unknown operands must go
    /// through the ordinary cursor, including any error it would raise.
    fn empty_choice(
        &self,
        code: &Code,
        set: P,
        value: Handle,
        depth: u8,
    ) -> Result<Option<bool>, Error> {
        if depth >= 64 || !value.is_compound() {
            return Ok(None);
        }
        let view = self.heap.view(value);
        match code.nodes.get(set as usize) {
            Some(Node::RecSet(fields, order))
                if view.kind == crate::node::Kind::RecSet && view.data.len() == order.len() * 2 =>
            {
                for &field in order {
                    let axis = view.data[order.len() + field];
                    match self.empty_choice(code, fields[field].1, axis, depth + 1)? {
                        Some(false) => {}
                        result => return Ok(result),
                    }
                }
                Ok(Some(false))
            }
            Some(Node::Product(parts))
                if view.kind == crate::node::Kind::Product && view.data.len() == parts.len() =>
            {
                for (&p, &axis) in parts.iter().zip(view.data) {
                    match self.empty_choice(code, p, axis, depth + 1)? {
                        Some(false) => {}
                        result => return Ok(result),
                    }
                }
                Ok(Some(false))
            }
            _ if depth != 0 => Ok(self.heap.product_empty(value)?.0),
            _ => Ok(None),
        }
    }

    fn assign_in(
        &mut self,
        code: &Code,
        var: u16,
        set: P,
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let cur = self.bound_value(var);
        // A primed definition's site over a filter is streamed as its body
        // is, without building the set to cache it.
        let set = match code.nodes.get(set as usize) {
            Some(Node::Memo { site, body })
                if cur.is_empty()
                    && code.sites.get(*site as usize).is_some_and(|s| s.candidate)
                    && matches!(code.nodes.get(*body as usize), Some(Node::Filter { .. })) =>
            {
                *body
            }
            _ => set,
        };
        // A filter is streamed: its bound set's elements, filtered, without
        // building the set.
        if cur.is_empty()
            && let Some(Node::Filter { bind, pred, subset }) = code.nodes.get(set as usize)
        {
            // A proven `SUBSET F` rewrite streams the subsets of `F`: they
            // are the filter's elements, in its order.
            if let Some((c, base)) = self.subset_cursor(code, *subset)? {
                return self.each_in(c, base, code, var, acts, sink);
            }
            // Enumerated without normalizing, so that a symbolic domain's
            // candidates are built one at a time.
            let dom = self.eval(code, bind.domain)?;
            if self.written(dom).is_some() {
                // An unbuilt domain (ADR 0172 rule 1) is filtered whole
                // first, as the validator filters it, so an open predicate
                // stops before any state.
                let s = self.filter(code, bind, *pred, *subset)?;
                return self.each_written(code, var, s, acts, sink);
            }
            let path = self.path_mark();
            let c = self.bound_cursor(dom)?;
            let mut c = self.members(c, sink)?;
            let mark = self.save(bind.slots.iter().copied());
            // A rejected candidate is freed too, as in `Machine::filter`.
            let r = self.each_choice(&mut c, dom, |m, e| {
                m.bind_one(bind, e)?;
                if !m.eval_bool(code, *pred)? {
                    return Ok(());
                }
                m.bind_var(var, e);
                let r = m.cont(code, acts, sink);
                m.unbind_var(var);
                r
            });
            self.restore(mark, bind.slots.iter().copied());
            self.path_reset(path);
            return r;
        }
        let s = self.eval(code, set)?;
        if !cur.is_empty() {
            return if self.member(cur, s)? {
                self.cont(code, acts, sink)
            } else {
                Ok(())
            };
        }
        if !s.is_compound() {
            return Err(Error::eval("The right side of \\IN is not a set"));
        }
        if self.empty_choice(code, set, s, 0)? == Some(true) {
            return Ok(());
        }
        if !self.heap.is_finite(s) {
            return self.assign_sampled(code, var, s, acts, sink);
        }
        if self.written(s).is_some() {
            return self.each_written(code, var, s, acts, sink);
        }
        let mut c = self.work_cursor(s)?;
        if self.opts.framed_function_choices
            && self.heap.kind(s) == Some(crate::node::Kind::FcnSet)
            && !self.heap.store.semantics().tlc_comparisons
            && !self.heap.store.semantics().tlc_exploration
            && code.debugger.is_none()
            && self.fuel == u64::MAX
            && self.warn
            && self.assigned + 1 == self.s1.len()
            && sink.exhaustive()
        {
            self.restrict_function_choices(code, var, acts, &mut c)?;
        }
        self.each_in(c, s, code, var, acts, sink)
    }

    /// `x' \in S` over an infinite `S`: one drawn member under a sampler,
    /// else TLC's "not enumerable" error.
    fn assign_sampled(
        &mut self,
        code: &Code,
        var: u16,
        s: Handle,
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let Some(member) = self.sample_member(s)? else {
            return Err(Error::eval("The right side of \\IN is not enumerable"));
        };
        self.bind_var(var, member);
        let r = self.cont(code, acts, sink);
        self.unbind_var(var);
        r
    }
}

impl Machine {
    /// `x' \in s` for a finite `s`: `\E y \in s : x' = y`, which binds an
    /// unbuilt enumeration's elements as written (ADR 0172 rule 1).
    fn each_written(
        &mut self,
        code: &Code,
        var: u16,
        s: Handle,
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let (c, set) = match self.written(s) {
            Some(elems) => {
                let set = self.heap.set_sorted(&elems);
                (self.heap.cursor(set)?, set)
            }
            None => (self.work_cursor(s)?, s),
        };
        self.each_in(c, set, code, var, acts, sink)
    }

    /// Binds `var` to each element of `c`, a cursor over `set`, in turn and
    /// runs the continuation. Constructive generation takes the elements in a
    /// seeded order.
    fn each_in(
        &mut self,
        c: crate::heap::Cursor,
        set: Handle,
        code: &Code,
        var: u16,
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let mut c = self.members(c, sink)?;
        self.each_choice(&mut c, set, |m, e| {
            m.bind_var(var, e);
            let r = m.cont(code, acts, sink);
            m.unbind_var(var);
            r
        })
    }

    /// `x' \in S` over a set whose TLC `elements()` may repeat elements
    /// (§6). The normalized set is enumerated, in the run's value order.
    /// TLC walks either its unnormalized enumeration or the normalized one,
    /// depending on the set object's history, so where the two may differ
    /// in length or order (or TLC's cannot be computed) the canonical
    /// enumeration stands: a documented `--compat=tlc` gap in the states
    /// generated and in which successor comes first.
    fn assign_in_raw(
        &mut self,
        code: &Code,
        var: u16,
        set: P,
        raw: &Raw,
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let cur = self.bound_value(var);
        let s = self.eval(code, set)?;
        if !cur.is_empty() {
            return if self.member(cur, s)? {
                self.cont(code, acts, sink)
            } else {
                Ok(())
            };
        }
        if !s.is_compound() {
            return Err(Error::eval("The right side of \\IN is not a set"));
        }
        if self.empty_choice(code, set, s, 0)? == Some(true) {
            return Ok(());
        }
        if !self.heap.is_finite(s) {
            return self.assign_sampled(code, var, s, acts, sink);
        }
        if self.written(s).is_some() {
            return self.each_written(code, var, s, acts, sink);
        }
        // TLC's sequence is computed only to raise the errors TLC raises
        // while walking it; its length and order are not reproduced.
        match self.raw_elems(code, raw) {
            Ok(_) => {}
            Err(error) if error.kind() == crate::ErrorKind::Unsupported => {}
            Err(error) => return Err(error),
        }
        let c = self.work_cursor(s)?;
        self.each_in(c, s, code, var, acts, sink)
    }

    fn finite_elems(&mut self, h: Handle) -> Result<Vec<Handle>, Error> {
        if !h.is_compound() || !self.heap.view(h).kind.is_set() {
            return Err(Error::eval("enumerating a value that is not a set"));
        }
        if !self.heap.is_finite(h) {
            return Err(Error::unsupported(
                "TLC's enumeration of a lazily represented set with an infinite part (core)",
            ));
        }
        let n = self.work_norm(h)?;
        self.work_elements(n)
    }

    fn distinct(&mut self, elems: &[Handle]) -> usize {
        let mut v = elems.to_vec();
        let set = self.heap.set_from(&mut v);
        self.heap.view(set).len()
    }

    /// TLC's `elements()` sequence of a lazily represented set, repeats
    /// included (the order within a part is normalized; only the length is
    /// observable here).
    #[allow(clippy::too_many_lines, reason = "one arm per lazy set class")]
    fn raw_elems(&mut self, code: &Code, raw: &Raw) -> Result<Vec<Handle>, Error> {
        match raw {
            Raw::Leaf(p) => {
                let h = self.eval(code, *p)?;
                self.finite_elems(h)
            }
            Raw::Cup(a, b) => {
                let mut x = self.raw_elems(code, a)?;
                x.extend(self.raw_elems(code, b)?);
                Ok(x)
            }
            Raw::Union(items) => {
                // The enumerated set of sets is normalized first: equal
                // members are listed once.
                let mut members: Vec<(Handle, Vec<Handle>)> = Vec::new();
                for r in items {
                    let elems = self.raw_elems(code, r)?;
                    let mut v = elems.clone();
                    let set = self.heap.set_from(&mut v);
                    if let Some((_, other)) = members.iter().find(|(m, _)| self.heap.eq(*m, set)) {
                        if other.len() != elems.len() {
                            return Err(Error::unsupported(
                                "UNION of equal sets that TLC enumerates differently (core)",
                            ));
                        }
                        continue;
                    }
                    members.push((set, elems));
                }
                Ok(members.into_iter().flat_map(|(_, e)| e).collect())
            }
            Raw::UnionOf(p) => {
                let outer = self.eval(code, *p)?;
                let members = self.finite_elems(outer)?;
                if members.len() == 1 {
                    // A lone member is never compared while the outer set
                    // is normalized, so TLC may still hold it lazily.
                    return Err(Error::unsupported(
                        "UNION of a one-member set whose member TLC may represent lazily (core)",
                    ));
                }
                let mut x = Vec::new();
                for m in members {
                    x.extend(self.finite_elems(m)?);
                }
                Ok(x)
            }
            Raw::Filter { bind, pred, inner } => {
                let elems = self.raw_elems(code, inner)?;
                let mark = self.save(bind.slots.iter().copied());
                let r = (|| {
                    let mut out = Vec::new();
                    for e in elems {
                        self.bind_one(bind, e)?;
                        if self.eval_bool(code, *pred)? {
                            out.push(e);
                        }
                    }
                    Ok(out)
                })();
                self.restore(mark, bind.slots.iter().copied());
                r
            }
            Raw::Cap(ra, rb, pa, pb) => {
                let a = self.eval(code, *pa)?;
                let (walk, other) = if self.heap.is_finite(a) {
                    (ra, *pb)
                } else {
                    (rb, *pa)
                };
                let elems = self.raw_elems(code, walk)?;
                let o = self.eval(code, other)?;
                let mut out = Vec::new();
                for e in elems {
                    if self.member(e, o)? {
                        out.push(e);
                    }
                }
                Ok(out)
            }
            Raw::Minus(ra, pb) => {
                let elems = self.raw_elems(code, ra)?;
                let o = self.eval(code, *pb)?;
                let mut out = Vec::new();
                for e in elems {
                    if !self.member(e, o)? {
                        out.push(e);
                    }
                }
                Ok(out)
            }
            Raw::Odometer(parts, p) => {
                let mut repeats = false;
                for r in parts {
                    let elems = self.raw_elems(code, r)?;
                    repeats |= self.distinct(&elems) != elems.len();
                }
                let h = self.eval(code, *p)?;
                let elems = self.finite_elems(h)?;
                if repeats && !elems.is_empty() {
                    return Err(Error::unsupported(
                        "x' \\in a set of functions, records or tuples over a lazily represented set whose enumeration repeats elements (core)",
                    ));
                }
                Ok(elems)
            }
        }
    }

    /// `f[a]` as an action over an unmaterialized function constructor
    /// (`Tool.java:1263-1289`, `getFcnContext` `:3997-4074`): the domains
    /// are evaluated, then the argument; the argument is checked against
    /// the domains and bound to the parameters; the body is enumerated.
    fn fcn_action(
        &mut self,
        code: &Code,
        binds: &[Bind],
        arg: P,
        body: G,
        acts: u32,
        sink: &mut dyn Sink,
    ) -> Result<(), Error> {
        let mut domains = Vec::with_capacity(binds.len());
        for b in binds {
            domains.push(self.eval(code, b.domain)?);
        }
        let a = self.eval(code, arg)?;
        let slots: Vec<u32> = binds.iter().flat_map(|b| b.slots.iter().copied()).collect();
        let mark = self.save(slots.iter().copied());
        let r = (|| {
            let params: usize = binds
                .iter()
                .map(|b| if b.tuple { 1 } else { b.slots.len() })
                .sum();
            if params == 1 {
                let (Some(b), Some(&d)) = (binds.first(), domains.first()) else {
                    return Err(Error::internal("a function action without parameters"));
                };
                if !self.member(a, d)? {
                    return Err(Error::eval(
                        "In applying a function, the argument is not in its domain",
                    ));
                }
                self.bind_one(b, a)?;
            } else {
                let elems = self.tuple_elems(a).ok_or_else(|| {
                    Error::eval("Attempted to apply a function to an argument not in its domain")
                })?;
                let mut k = 0usize;
                for (b, &d) in binds.iter().zip(&domains) {
                    if b.tuple {
                        let e = *elems.get(k).ok_or_else(|| {
                            Error::eval("a function argument has too few components")
                        })?;
                        k += 1;
                        if !self.member(e, d)? {
                            return Err(Error::eval(
                                "In applying a function, an argument is not in its domain",
                            ));
                        }
                        self.bind_one(b, e)?;
                    } else {
                        for &s in &b.slots {
                            let e = *elems.get(k).ok_or_else(|| {
                                Error::eval("a function argument has too few components")
                            })?;
                            k += 1;
                            if !self.member(e, d)? {
                                return Err(Error::eval(
                                    "In applying a function, an argument is not in its domain",
                                ));
                            }
                            self.set_slot(s, e);
                        }
                    }
                }
            }
            self.gen_node(code, body, acts, sink)
        })();
        self.restore(mark, slots.iter().copied());
        r
    }

    /// The components of a tuple (TLC's `toTuple`: a function over
    /// `1..n`).
    fn tuple_elems(&self, h: Handle) -> Option<Vec<Handle>> {
        if !h.is_compound() {
            return None;
        }
        let v = self.heap.view(h);
        (v.kind == crate::node::Kind::IntFcn && (v.lo == 1 || v.data.is_empty()))
            .then(|| v.data.to_vec())
    }
}

fn forall_binds(code: &Code, g: G) -> Result<&[Bind], Error> {
    match code.gnodes.get(g as usize) {
        Some(GNode::Forall { binds, .. }) => Ok(binds),
        _ => Err(Error::internal("continuation of a non-\\A node")),
    }
}

/// A Boolean as TLA+ writes it, for a joint settlement's message.
fn shown(b: bool) -> String {
    if b { "TRUE" } else { "FALSE" }.to_owned()
}

#[cfg(test)]
mod stack_budget_tests {
    use super::{WORKER_STACK, declare_stack, generation_budget, spawn_worker};

    #[test]
    fn the_generation_budget_follows_the_declared_thread_stack() {
        std::thread::scope(|scope| {
            let undeclared = scope.spawn(generation_budget).join().ok().flatten();
            assert_eq!(undeclared, None);
            let declared = scope
                .spawn(|| {
                    declare_stack(8 << 20);
                    generation_budget()
                })
                .join()
                .ok()
                .flatten();
            assert_eq!(declared, Some(6 << 20));
            let worker = spawn_worker(scope, generation_budget)
                .ok()
                .and_then(|thread| thread.join().ok())
                .flatten();
            assert_eq!(worker, Some(WORKER_STACK / 4 * 3));
        });
    }
}
