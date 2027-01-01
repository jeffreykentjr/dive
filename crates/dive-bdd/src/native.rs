//! The in-house back end.
//!
//! Nodes live in one arena and are named by 31-bit indices; an edge is an
//! index with a complement bit. Index 0 is the true terminal. As in CUDD, a
//! high edge is never complemented, which makes the representation canonical.
//!
//! There are two node stores, and the interpreter is compiled for each. A
//! manager starts on the plain one: a vector of nodes and a vector of bucket
//! heads with one owner. The first image that asks for more than one thread
//! moves the nodes, index for index, to the shared one, whose arena and
//! unique table are made of atomics. The threads of an image each run their
//! own interpreter on it, find or insert nodes with a compare-and-swap on
//! the bucket head, and share one computed cache, so each finds what the
//! others computed. Everything else, collection included, runs on one thread
//! with exclusive access to whichever store the manager has.
//!
//! A thread links a node into its bucket only after it has written the
//! node's fields, and the compare-and-swap that links it releases them to
//! every thread that later reads the bucket head. A thread only follows
//! edges it made itself, found in a bucket, read from the cache or was given
//! when the round began, and a result enters the cache only after its node
//! is linked, so a thread never reads a node another thread is still
//! writing. A thread that loses the race for a bucket head looks
//! through the nodes linked ahead of it before it tries again, so the table
//! never holds a node twice.
//!
//! Operations are a small interpreter over an explicit task stack and a value
//! stack, so recursion depth is bounded by heap, not by the thread stack, and
//! a budget or cancellation abort only has to clear two vectors. Nodes are
//! reclaimed by mark-and-sweep from the live handles, and only between
//! operations, so an operation never has to protect its intermediate results.

use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::atomic::Ordering::{AcqRel, Acquire, Relaxed, Release};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

use num_bigint::BigUint;

use crate::dag::{self, Dag, IdMap};
use crate::{
    BddError, BddManager, BddNode, CancelHook, Config, ImageAction, PredicateNodes, Stats, Union,
    Var,
};

const TRUE: u32 = 0;
const FALSE: u32 = 1;
/// Level of the terminal: below every variable.
const TERMINAL: u32 = u32::MAX;
/// `var` of a free arena slot.
const FREE: u32 = u32::MAX - 1;
/// Largest number of variables; keeps levels clear of the two markers.
const MAX_VARS: usize = 1 << 24;
/// Largest arena: an edge is an index and a complement bit in 32 bits.
const MAX_NODES: usize = 1 << 31;
/// Entry of the substitution table for a variable that is kept.
const KEEP: u32 = u32::MAX;
/// Collect garbage once this many nodes are in use, at the earliest.
const MIN_GC_TRIGGER: usize = 1 << 20;
/// Distinct quantified variable sets kept before the table is reset.
const MAX_CUBES: usize = 1 << 12;
/// Bound retained composition keys to 2 MiB of level/edge pairs. Wider
/// substitutions still work, with a fresh tag for each call.
const MAX_COMPOSITIONS: usize = 256;
const MAX_COMPOSITION_WIDTH: usize = 1024;
/// Bytes a node costs: its record and its unique-table slot.
const NODE_BYTES: usize = 24;
const MIN_CACHE_LOG2: u8 = 12;
/// Most threads of an image.
const MAX_IMAGE_THREADS: usize = 1 << 12;
/// Interpreter steps of an image for each of its threads: about a
/// millisecond, many times what starting a thread costs.
const THREAD_STEPS: u64 = 1 << 14;
/// Interpreter steps of the first image that runs on several threads. The
/// store that threads share makes every later operation slower by about a
/// sixth, so a manager moves to it only for an image that two threads repay.
const SHARE_STEPS: u64 = 1 << 16;
const INITIAL_CACHE_LOG2: u8 = 16;
const DEFAULT_MAX_CACHE_LOG2: u8 = 22;
/// Collections a manager with a node budget runs before each further one
/// doubles its collection threshold ([`grown_threshold`]) and, with it, the
/// largest size of the computed cache.
const PATIENCE: u64 = 8;
/// Most threads that each add the planned computed cache to the largest size
/// of the shared one.
const MAX_CACHE_SHARES: usize = 4;
/// Tasks between two polls of the cancellation hook.
const POLL_MASK: u32 = (1 << 12) - 1;
/// Nodes per arena segment.
const SEGMENT_LOG2: u32 = 16;
const SEGMENT: usize = 1 << SEGMENT_LOG2;
/// Segments of the largest arena.
const SEGMENTS: usize = MAX_NODES >> SEGMENT_LOG2;
/// Arena slots an interpreter claims at a time.
const BLOCK: u32 = 1 << 10;
/// Most nodes an image thread reserves in the store's count at a time.
const COUNT_BATCH: usize = 64;

const OP_AND: u32 = 1;
const OP_XOR: u32 = 2;
const OP_ITE: u32 = 3;
const OP_EXIST: u32 = 4;
const OP_AND_EXISTS: u32 = 5;
const OP_RENAME: u32 = 6;
const OP_COMPOSE: u32 = 7;
/// `and_exists` whose result nodes are relabeled as they are built. The
/// renaming's tag sits above the low four bits of the cache entry's `op`.
const OP_IMAGE: u32 = 8;
const OP_MASK: u32 = 0xF;
/// Largest renaming tag that fits beside `OP_IMAGE`.
const MAX_IMAGE_ID: u32 = (1 << 28) - 1;

/// One slot of the plain arena.
#[derive(Clone, Copy)]
struct PlainNode {
    var: u32,
    low: u32,
    high: u32,
    /// Next node in the unique-table bucket, or next free slot.
    next: u32,
}

/// The node arena and unique table of a manager whose images run on one
/// thread: plain memory, one owner.
struct Plain {
    nodes: Vec<PlainNode>,
    /// Unique table: head node of each bucket, 0 for none.
    buckets: Vec<u32>,
    free_head: u32,
    in_use: usize,
    peak: usize,
    budget: usize,
}

impl Plain {
    fn rebuild_buckets(&mut self, size: usize) {
        self.buckets.clear();
        self.buckets.resize(size, 0);
        let mask = size - 1;
        for index in 1..self.nodes.len() {
            let node = self.nodes[index];
            if node.var == FREE {
                continue;
            }
            let bucket = slot(hash3(node.var, node.low, node.high), mask);
            self.nodes[index].next = self.buckets[bucket];
            // The arena never exceeds MAX_NODES, so the index fits.
            self.buckets[bucket] = u32::try_from(index).unwrap_or(0);
        }
    }
}

/// One slot of the shared arena. A slot is written by the thread that claimed
/// it and read by others only after it is linked into a bucket.
struct Node {
    var: AtomicU32,
    low: AtomicU32,
    high: AtomicU32,
    /// Next node in the unique-table bucket, or next free slot.
    next: AtomicU32,
}

impl Node {
    const fn free() -> Self {
        Self {
            var: AtomicU32::new(FREE),
            low: AtomicU32::new(TRUE),
            high: AtomicU32::new(TRUE),
            next: AtomicU32::new(0),
        }
    }
}

/// A segment table built in place, for the conversion that cannot fail.
#[cold]
#[inline(never)]
fn no_segments() -> Box<[OnceLock<Box<[Node; SEGMENT]>>; SEGMENTS]> {
    Box::new(std::array::from_fn(|_| OnceLock::new()))
}

/// What reading a slot of a missing segment yields: a terminal.
static NO_NODE: Node = Node {
    var: AtomicU32::new(TERMINAL),
    low: AtomicU32::new(TRUE),
    high: AtomicU32::new(TRUE),
    next: AtomicU32::new(0),
};

#[derive(Clone, Copy)]
struct NodeRec {
    var: u32,
    low: u32,
    high: u32,
}

/// The node arena and the unique table that image threads share.
struct Store {
    /// Segments of `SEGMENT` slots, made when a block in them is claimed.
    segments: Box<[OnceLock<Box<[Node; SEGMENT]>>; SEGMENTS]>,
    /// Slots the arena may grow to: the budget and some room for the blocks
    /// that interpreters have claimed and not filled.
    capacity: usize,
    /// Unique table: head node of each bucket, 0 for none.
    buckets: Vec<AtomicU32>,
    /// First slot no interpreter has claimed; a multiple of `BLOCK`.
    bump: AtomicU32,
    /// Heads of the free-slot chains a collection left, `BLOCK` slots each.
    free_chains: Mutex<Vec<u32>>,
    in_use: AtomicUsize,
    peak: AtomicUsize,
    budget: usize,
    /// An image thread wants garbage collected: the others stop at their
    /// next action.
    pause: AtomicBool,
}

impl Store {
    fn new(budget: usize) -> Self {
        let slots = (budget + 64 * ix(BLOCK)).min(MAX_NODES);
        let segments: Box<[OnceLock<_>]> = (0..SEGMENTS).map(|_| OnceLock::new()).collect();
        let store = Self {
            segments: segments.try_into().unwrap_or_else(|_| no_segments()),
            capacity: slots.div_ceil(SEGMENT) * SEGMENT,
            buckets: (0..1 << 10).map(|_| AtomicU32::new(0)).collect(),
            bump: AtomicU32::new(BLOCK),
            free_chains: Mutex::new(Vec::new()),
            in_use: AtomicUsize::new(0),
            peak: AtomicUsize::new(0),
            budget,
            pause: AtomicBool::new(false),
        };
        store.node_in_new_segment(0).var.store(TERMINAL, Relaxed);
        store
    }

    #[inline]
    fn node(&self, index: u32) -> &Node {
        // An index has 31 bits, so the mask changes nothing.
        match self.segments[ix(index >> SEGMENT_LOG2) & (SEGMENTS - 1)].get() {
            Some(segment) => &segment[ix(index) & (SEGMENT - 1)],
            None => &NO_NODE,
        }
    }

    /// The slot at `index`, whose segment is made if it is missing.
    fn node_in_new_segment(&self, index: u32) -> &Node {
        let segment = &self.segments[ix(index >> SEGMENT_LOG2) & (SEGMENTS - 1)];
        if segment.get().is_none() {
            let slots: Box<[Node]> = (0..SEGMENT).map(|_| Node::free()).collect();
            if let Ok(slots) = slots.try_into() {
                // Another thread may have made it meanwhile: that one stays.
                let _ = segment.set(slots);
            }
        }
        self.node(index)
    }

    #[inline]
    fn var(&self, index: u32) -> u32 {
        self.node(index).var.load(Relaxed)
    }

    #[inline]
    fn rec(&self, index: u32) -> NodeRec {
        let node = self.node(index);
        NodeRec {
            var: node.var.load(Relaxed),
            low: node.low.load(Relaxed),
            high: node.high.load(Relaxed),
        }
    }

    /// The node `(var, low, high)` in the bucket chain from `index` up to,
    /// and not including, `until`.
    #[inline]
    fn find(&self, mut index: u32, until: u32, var: u32, low: u32, high: u32) -> Option<u32> {
        while index != until && index != 0 {
            let node = self.node(index);
            if node.var.load(Relaxed) == var
                && node.low.load(Relaxed) == low
                && node.high.load(Relaxed) == high
            {
                return Some(index);
            }
            index = node.next.load(Relaxed);
        }
        None
    }

    /// A slot for a new node: one the interpreter `st` has claimed, else a
    /// chain of free slots, else a fresh block of the arena.
    fn claim(&self, st: &mut Local) -> Result<u32, Abort> {
        if st.returned != 0 {
            return Ok(std::mem::take(&mut st.returned));
        }
        if st.free == 0 && st.block_next == st.block_end {
            if let Some(chain) = self.free_chains().pop() {
                st.free = chain;
            } else {
                let start = self.bump.fetch_add(BLOCK, Relaxed);
                if ix(start) + ix(BLOCK) > self.capacity {
                    self.bump.fetch_sub(BLOCK, Relaxed);
                    return Err(Abort::Crowded);
                }
                self.node_in_new_segment(start);
                st.block_next = start;
                st.block_end = start + BLOCK;
            }
        }
        if st.free != 0 {
            let index = st.free;
            st.free = self.node(index).next.load(Relaxed);
            return Ok(index);
        }
        let index = st.block_next;
        st.block_next += 1;
        Ok(index)
    }

    /// Take back every slot the interpreter `st` has claimed and not used,
    /// as chains that any interpreter can claim. An interpreter that is not
    /// running holds no room that another one needs.
    fn release(&self, st: &mut Local) {
        let mut chains = Vec::new();
        let (mut head, mut length) = (0, 0);
        let mut give = |index: u32| {
            self.node(index).next.store(head, Relaxed);
            head = index;
            length += 1;
            if length == BLOCK {
                chains.push(head);
                (head, length) = (0, 0);
            }
        };
        if st.returned != 0 {
            give(st.returned);
        }
        let mut index = st.free;
        while index != 0 {
            let next = self.node(index).next.load(Relaxed);
            give(index);
            index = next;
        }
        for index in (st.block_next..st.block_end).rev() {
            give(index);
        }
        if head != 0 {
            chains.push(head);
        }
        st.forget_slots();
        if !chains.is_empty() {
            self.free_chains().extend(chains);
        }
    }

    /// Room for `threads` interpreters to hold a claimed block each on top
    /// of the budget, so that the arena never runs out before the budget.
    fn make_blocks_for(&mut self, threads: usize) {
        let slots = (self.budget + (threads + 64) * ix(BLOCK)).min(MAX_NODES);
        self.capacity = self.capacity.max(slots.div_ceil(SEGMENT) * SEGMENT);
    }

    fn free_chains(&self) -> std::sync::MutexGuard<'_, Vec<u32>> {
        self.free_chains
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    fn rebuild_buckets(&mut self, size: usize) {
        self.buckets = (0..size).map(|_| AtomicU32::new(0)).collect();
        let mask = size - 1;
        for index in 1..*self.bump.get_mut() {
            let node = self.node(index);
            let var = node.var.load(Relaxed);
            if var == FREE {
                continue;
            }
            let hash = hash3(var, node.low.load(Relaxed), node.high.load(Relaxed));
            let bucket = &self.buckets[slot(hash, mask)];
            node.next.store(bucket.load(Relaxed), Relaxed);
            bucket.store(index, Relaxed);
        }
    }
}

/// What one interpreter owns: its stacks, the substitution it is running and
/// the arena slots it has claimed.
struct Local {
    tasks: Vec<Task>,
    values: Vec<u32>,
    /// Per-variable table of the running rename (variable) or compose (edge).
    table: Vec<u32>,
    /// Deepest level the running rename or compose changes.
    table_max: u32,
    /// Distinguishes the cache entries of different renames and composes.
    call_id: u32,
    /// The running `and_exists` relabels its result with `table`.
    relabel: bool,
    cancel: Option<CancelHook>,
    /// Tasks this interpreter has run.
    ticks: u64,
    /// Head of a claimed chain of free slots, 0 for none.
    free: u32,
    /// A claimed slot that lost the race for its node, 0 for none.
    returned: u32,
    /// Claimed slots that were never used: `block_next..block_end`.
    block_next: u32,
    block_end: u32,
    /// Nodes this interpreter has reserved in the store's count and not made.
    allowance: usize,
}

impl Local {
    fn new(var_count: usize, cancel: Option<CancelHook>) -> Self {
        Self {
            tasks: Vec::new(),
            values: Vec::new(),
            table: vec![KEEP; var_count],
            table_max: 0,
            call_id: 0,
            relabel: false,
            cancel,
            ticks: 0,
            free: 0,
            returned: 0,
            block_next: 0,
            block_end: 0,
            allowance: 0,
        }
    }

    /// Forget the claimed slots: a collection has taken them back.
    fn forget_slots(&mut self) {
        self.free = 0;
        self.returned = 0;
        self.block_next = 0;
        self.block_end = 0;
    }
}

/// How an interpreter reaches the nodes and its computed cache.
trait Home {
    /// The variable of the node at `index`.
    fn var(&self, index: u32) -> u32;

    fn rec(&self, index: u32) -> NodeRec;

    /// The high child of the node at `index`.
    fn high(&self, index: u32) -> u32;

    /// The result of `op` on `(a, b, c)`, if the computed cache holds it.
    fn cached(&self, op: u32, a: u32, b: u32, c: u32) -> Option<u32>;

    /// Keep the result of `op` on `(a, b, c)` in the computed cache.
    fn remember(&mut self, op: u32, a: u32, b: u32, c: u32, result: u32);

    /// The index of the node `(var, low, high)`, which is made if the unique
    /// table does not hold it. `high` is a regular edge.
    fn node(&mut self, local: &mut Local, var: u32, low: u32, high: u32) -> Result<u32, Abort>;
}

/// A plain store and the cache of its one interpreter.
struct Single {
    store: Plain,
    cache: Vec<CacheEntry>,
    max_cache: usize,
}

impl Home for Single {
    #[inline]
    fn var(&self, index: u32) -> u32 {
        self.store.nodes[ix(index)].var
    }

    #[inline]
    fn rec(&self, index: u32) -> NodeRec {
        let node = &self.store.nodes[ix(index)];
        NodeRec {
            var: node.var,
            low: node.low,
            high: node.high,
        }
    }

    #[inline]
    fn high(&self, index: u32) -> u32 {
        self.store.nodes[ix(index)].high
    }

    #[inline]
    fn cached(&self, op: u32, a: u32, b: u32, c: u32) -> Option<u32> {
        let cache = &self.cache;
        let entry = &cache[cache_slot(cache_hash(op, a, b, c), cache.len())];
        (entry.op == op && entry.a == a && entry.b == b && entry.c == c).then_some(entry.result)
    }

    #[inline]
    fn remember(&mut self, op: u32, a: u32, b: u32, c: u32, result: u32) {
        let cache = &mut self.cache;
        let at = cache_slot(cache_hash(op, a, b, c), cache.len());
        cache[at] = CacheEntry {
            a,
            b,
            c,
            op,
            result,
        };
    }

    fn node(&mut self, _local: &mut Local, var: u32, low: u32, high: u32) -> Result<u32, Abort> {
        let store = &mut self.store;
        let bucket = slot(hash3(var, low, high), store.buckets.len() - 1);
        let mut index = store.buckets[bucket];
        while index != 0 {
            let node = &store.nodes[ix(index)];
            if node.var == var && node.low == low && node.high == high {
                return Ok(index);
            }
            index = node.next;
        }
        if store.in_use >= store.budget {
            return Err(Abort::Budget);
        }
        let record = PlainNode {
            var,
            low,
            high,
            next: store.buckets[bucket],
        };
        let index = if store.free_head == 0 {
            let index = u32::try_from(store.nodes.len())
                .ok()
                .filter(|&index| ix(index) < MAX_NODES)
                .ok_or(Abort::Budget)?;
            store.nodes.push(record);
            index
        } else {
            let index = store.free_head;
            store.free_head = store.nodes[ix(index)].next;
            store.nodes[ix(index)] = record;
            index
        };
        store.buckets[bucket] = index;
        store.in_use += 1;
        store.peak = store.peak.max(store.in_use);
        if store.in_use > store.buckets.len() {
            store.rebuild_buckets(store.buckets.len() * 2);
        }
        // Keep about one cache entry per node: results are reused across
        // operations, between one frontier's image and the next.
        if store.in_use > self.cache.len() && self.cache.len() < self.max_cache {
            grow_cache(&mut self.cache, self.max_cache);
        }
        Ok(index)
    }
}

/// How an interpreter reaches the shared store and its cache: alone, or as
/// one of the threads of an image.
trait Reach {
    /// No other interpreter is running.
    const ALONE: bool;

    fn store(&self) -> &Store;

    fn slots(&self) -> &[Slot];

    /// Count one new node, unless the budget is spent.
    fn count(&mut self, local: &mut Local) -> Result<(), Abort>;

    /// Take back the count of a node that was not inserted after all.
    fn uncount(&mut self, local: &mut Local);

    /// Let the tables follow the node count, where that is possible.
    fn settle(&mut self);
}

impl<R: Reach> Home for R {
    #[inline]
    fn var(&self, index: u32) -> u32 {
        self.store().var(index)
    }

    #[inline]
    fn rec(&self, index: u32) -> NodeRec {
        self.store().rec(index)
    }

    #[inline]
    fn high(&self, index: u32) -> u32 {
        self.store().node(index).high.load(Relaxed)
    }

    #[inline]
    fn cached(&self, op: u32, a: u32, b: u32, c: u32) -> Option<u32> {
        let slots = self.slots();
        let slot = &slots[cache_slot(cache_hash(op, a, b, c), slots.len())];
        let (ab, cop) = (pair(a, b), pair(c, op));
        if R::ALONE {
            (slot.ab.load(Relaxed) == ab && slot.cop.load(Relaxed) == cop)
                .then(|| low_half(slot.tail.load(Relaxed)))
        } else {
            slot.get(ab, cop)
        }
    }

    #[inline]
    fn remember(&mut self, op: u32, a: u32, b: u32, c: u32, result: u32) {
        let slots = self.slots();
        let slot = &slots[cache_slot(cache_hash(op, a, b, c), slots.len())];
        let (ab, cop) = (pair(a, b), pair(c, op));
        if R::ALONE {
            slot.ab.store(ab, Relaxed);
            slot.cop.store(cop, Relaxed);
            slot.tail.store(u64::from(result), Relaxed);
        } else {
            slot.put(ab, cop, result);
        }
    }

    fn node(&mut self, local: &mut Local, var: u32, low: u32, high: u32) -> Result<u32, Abort> {
        let store = self.store();
        let at = slot(hash3(var, low, high), store.buckets.len() - 1);
        let mut head = store.buckets[at].load(Acquire);
        if let Some(index) = store.find(head, 0, var, low, high) {
            return Ok(index);
        }
        self.count(local)?;
        let store = self.store();
        let index = match store.claim(local) {
            Ok(index) => index,
            Err(abort) => {
                self.uncount(local);
                return Err(abort);
            }
        };
        let node = store.node(index);
        node.var.store(var, Relaxed);
        node.low.store(low, Relaxed);
        node.high.store(high, Relaxed);
        let bucket = &store.buckets[at];
        loop {
            node.next.store(head, Relaxed);
            if R::ALONE {
                bucket.store(index, Relaxed);
                break;
            }
            // The release makes the three fields visible to whoever reads
            // the bucket from now on.
            match bucket.compare_exchange(head, index, AcqRel, Acquire) {
                Ok(_) => break,
                Err(now) => {
                    // Other threads linked nodes in front of `head`. If one
                    // of them is this node, the slot goes back unused.
                    if let Some(found) = store.find(now, head, var, low, high) {
                        node.var.store(FREE, Relaxed);
                        local.returned = index;
                        self.uncount(local);
                        return Ok(found);
                    }
                    head = now;
                }
            }
        }
        self.settle();
        Ok(index)
    }
}

/// The shared store and the whole cache, between two images: the tables can
/// grow during an operation.
struct Alone {
    store: Store,
    cache: Vec<Slot>,
    /// Largest size of the cache: `planned_cache`, or more once images have
    /// run on several threads.
    max_cache: usize,
    /// Largest size of the cache that the configuration plans for one thread.
    planned_cache: usize,
}

impl Reach for Alone {
    const ALONE: bool = true;

    #[inline]
    fn store(&self) -> &Store {
        &self.store
    }

    #[inline]
    fn slots(&self) -> &[Slot] {
        &self.cache
    }

    #[inline]
    fn count(&mut self, _local: &mut Local) -> Result<(), Abort> {
        let budget = self.store.budget;
        let in_use = self.store.in_use.get_mut();
        if *in_use >= budget {
            return Err(Abort::Budget);
        }
        *in_use += 1;
        let in_use = *in_use;
        let peak = self.store.peak.get_mut();
        *peak = (*peak).max(in_use);
        Ok(())
    }

    fn uncount(&mut self, _local: &mut Local) {
        *self.store.in_use.get_mut() -= 1;
    }

    #[inline]
    fn settle(&mut self) {
        let in_use = *self.store.in_use.get_mut();
        if in_use > self.store.buckets.len() {
            self.store.rebuild_buckets(self.store.buckets.len() * 2);
        }
        // Keep about one cache entry per node: results are reused across
        // operations, between one frontier's image and the next.
        if in_use > self.cache.len() && self.cache.len() < self.max_cache {
            grow_slots(&mut self.cache, self.max_cache);
        }
    }
}

/// One thread of an image: the store and the cache are shared and keep
/// their sizes.
struct Shared<'a> {
    store: &'a Store,
    cache: &'a [Slot],
}

impl Shared<'_> {
    /// Give the reserved nodes that were not made back to the store's count.
    fn report(&self, local: &mut Local) {
        if local.allowance > 0 {
            self.store.in_use.fetch_sub(local.allowance, Relaxed);
            local.allowance = 0;
        }
    }

    /// Reserve some nodes in the store's count, which never passes the
    /// budget: fewer at a time as the budget runs out, so that one thread
    /// does not hold what another needs.
    fn reserve(&self, local: &mut Local) -> Result<(), Abort> {
        let store = self.store;
        let mut in_use = store.in_use.load(Relaxed);
        loop {
            if in_use >= store.budget {
                return Err(Abort::Budget);
            }
            let take = ((store.budget - in_use) / 16).clamp(1, COUNT_BATCH);
            match store
                .in_use
                .compare_exchange_weak(in_use, in_use + take, Relaxed, Relaxed)
            {
                Ok(_) => {
                    store.peak.fetch_max(in_use + take, Relaxed);
                    local.allowance = take;
                    return Ok(());
                }
                Err(now) => in_use = now,
            }
        }
    }
}

impl Reach for Shared<'_> {
    const ALONE: bool = false;

    #[inline]
    fn store(&self) -> &Store {
        self.store
    }

    #[inline]
    fn slots(&self) -> &[Slot] {
        self.cache
    }

    #[inline]
    fn count(&mut self, local: &mut Local) -> Result<(), Abort> {
        if local.allowance == 0 {
            self.reserve(local)?;
        }
        local.allowance -= 1;
        Ok(())
    }

    fn uncount(&mut self, local: &mut Local) {
        local.allowance += 1;
    }

    #[inline]
    fn settle(&mut self) {}
}

/// Double `cache`, up to `max_cache` entries.
fn grow_cache(cache: &mut Vec<CacheEntry>, max_cache: usize) {
    // In place, so that the old and the new table are never both
    // resident. A slot grows with the hash, so an entry moves up or stays;
    // walking down from the top, it never lands on one not yet moved.
    let old = cache.len();
    let size = (old * 2).min(max_cache);
    cache.resize(size, CacheEntry::default());
    for index in (0..old).rev() {
        let entry = cache[index];
        if entry.op != 0 {
            let hash = cache_hash(entry.op, entry.a, entry.b, entry.c);
            let at = cache_slot(hash, size);
            if at != index {
                cache[index] = CacheEntry::default();
                cache[at] = entry;
            }
        }
    }
}

#[derive(Clone, Copy, Default)]
struct CacheEntry {
    a: u32,
    b: u32,
    c: u32,
    /// 0 marks an empty entry.
    op: u32,
    result: u32,
}

/// Where the computed cache keeps the result of `op` on `(a, b, c)`.
#[inline]
fn cache_hash(op: u32, a: u32, b: u32, c: u32) -> u64 {
    hash3(a, b, c ^ op.rotate_left(28))
}

/// An entry of the computed cache on the shared store. The threads of an
/// image read and write the same entries, so each finds what the others
/// computed.
///
/// `BUSY` in `tail` is a lock that is tried once and never waited for: a
/// thread that does not get it has a miss, or drops the result it wanted to
/// keep. A thread reads the result only while it holds the lock, and
/// only a thread that holds it writes any of the three words, so the operands
/// and the result a reader sees are those of one write.
#[derive(Default)]
struct Slot {
    /// Operands `a` and `b`.
    ab: AtomicU64,
    /// Operand `c` and, in the high half, the operation: 0 marks an empty
    /// slot.
    cop: AtomicU64,
    /// The result and the lock.
    tail: AtomicU64,
}

const BUSY: u64 = 1 << 32;

impl Slot {
    /// The result for these operands, read by one of several threads.
    #[inline]
    fn get(&self, ab: u64, cop: u64) -> Option<u32> {
        // Other operands are a miss whatever is being written.
        if self.ab.load(Relaxed) != ab {
            return None;
        }
        let tail = self.lock()?;
        let hit = self.ab.load(Relaxed) == ab && self.cop.load(Relaxed) == cop;
        self.tail.store(tail, Release);
        hit.then(|| low_half(tail))
    }

    /// Keep a result, written by one of several threads.
    #[inline]
    fn put(&self, ab: u64, cop: u64, result: u32) {
        if self.lock().is_some() {
            self.ab.store(ab, Relaxed);
            self.cop.store(cop, Relaxed);
            self.tail.store(u64::from(result), Release);
        }
    }

    /// Take the lock if it is free. Returns `tail` as it was: storing a
    /// value without `BUSY` gives the lock back.
    #[inline]
    fn lock(&self) -> Option<u64> {
        let tail = self.tail.load(Relaxed);
        (tail & BUSY == 0
            && self
                .tail
                .compare_exchange(tail, tail | BUSY, Acquire, Relaxed)
                .is_ok())
        .then_some(tail)
    }

    /// The entry, read by the store's only owner.
    fn entry(&mut self) -> CacheEntry {
        let (ab, cop) = (*self.ab.get_mut(), *self.cop.get_mut());
        CacheEntry {
            a: low_half(ab),
            b: low_half(ab >> 32),
            c: low_half(cop),
            op: low_half(cop >> 32),
            result: low_half(*self.tail.get_mut()),
        }
    }

    fn of(entry: CacheEntry) -> Self {
        Self {
            ab: AtomicU64::new(pair(entry.a, entry.b)),
            cop: AtomicU64::new(pair(entry.c, entry.op)),
            tail: AtomicU64::new(u64::from(entry.result)),
        }
    }
}

/// Two words as one, `low` in the low half.
#[inline]
const fn pair(low: u32, high: u32) -> u64 {
    (low as u64) | ((high as u64) << 32)
}

/// The low half of `word`.
#[inline]
#[allow(
    clippy::cast_possible_truncation,
    reason = "the truncation is the point"
)]
const fn low_half(word: u64) -> u32 {
    word as u32
}

/// The collection threshold after the `runs`th collection of a manager that
/// holds `budget` nodes and collected from `threshold`.
///
/// A collection also throws out the computed results that mention garbage.
/// Once garbage has passed the threshold again and again, the manager spends
/// most of its time computing those results again, and has budget left to
/// keep them. So the threshold doubles, to at most `highest`: five eighths of
/// the node budget. A manager with few collections, or without a budget,
/// keeps its plan.
fn grown_threshold(threshold: usize, runs: u64, highest: usize) -> usize {
    if runs < PATIENCE {
        return threshold;
    }
    threshold.saturating_mul(2).min(highest).max(threshold)
}

/// The largest computed cache for images on `threads` threads of a manager
/// that plans `planned` slots for one thread and holds `budget` nodes.
///
/// The threads work on different actions at once, so the results they want to
/// find again are live together. In a cache sized for one of them they push
/// each other's out and compute them again, which on a large image costs far
/// more than the threads save. The cache only grows with the nodes in use, so
/// a small model pays nothing. Under a node budget the cache takes at most
/// three eighths of the bytes of the budget's nodes, unless one thread's plan
/// is larger.
fn threaded_cache_slots(planned: usize, threads: usize, budget: usize) -> usize {
    planned
        .saturating_mul(threads.clamp(1, MAX_CACHE_SHARES))
        .min((budget / 8 * 3).min(1 << 30))
        .max(planned)
}

/// Double `cache`, up to `max_cache` slots, as `grow_cache` does.
fn grow_slots(cache: &mut Vec<Slot>, max_cache: usize) {
    let old = cache.len();
    let size = (old * 2).min(max_cache);
    cache.resize_with(size, Slot::default);
    for index in (0..old).rev() {
        let entry = cache[index].entry();
        if entry.op != 0 {
            let at = cache_slot(cache_hash(entry.op, entry.a, entry.b, entry.c), size);
            if at != index {
                cache[index] = Slot::default();
                cache[at] = Slot::of(entry);
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Abort {
    Budget,
    /// The arena has no unclaimed block left although the node count is
    /// within the budget: a collection makes room.
    Crowded,
    Canceled,
    /// A rename by relabeling met a variable out of order.
    Unordered,
    Internal(&'static str),
}

/// One pending step. A `*Build` step combines the two results below it on the
/// value stack into a node; the other suffixes are described at their use.
#[derive(Clone, Copy)]
enum Task {
    And(u32, u32),
    AndBuild(u32, u32),
    Xor(u32, u32),
    XorBuild(u32, u32),
    Ite(u32, u32, u32),
    IteBuild(u32, u32, u32),
    /// Complement the result on top of the value stack.
    Not,
    /// Put a known result on the value stack.
    Push(u32),
    Exist(u32, u32),
    ExistBuild(u32, u32),
    /// The low branch of a quantified level is done.
    ExistMid(u32, u32),
    /// Both branches are done; the low result is carried.
    ExistOr(u32, u32, u32),
    /// The disjunction is on the stack, complemented.
    ExistDone(u32, u32),
    /// The result is on the stack; only the cache entry is missing.
    ExistKeep(u32, u32),
    AndExists(u32, u32, u32),
    AndExistsBuild(u32, u32, u32),
    /// A kept level whose high cofactor is already known. Only the low
    /// result needs to come back on the value stack.
    AndExistsHigh(u32, u32, u32, u32),
    AndExistsMid(u32, u32, u32),
    AndExistsOr(u32, u32, u32, u32),
    AndExistsDone(u32, u32, u32),
    AndExistsKeep(u32, u32, u32),
    Rename(u32),
    RenameBuild(u32),
    /// Rename the result on top of the value stack.
    RenameTop,
    Compose(u32),
    ComposeBuild(u32),
    ComposeDone(u32),
}

/// `u32` to index. Lossless on the 32- and 64-bit targets dive supports.
#[inline]
const fn ix(value: u32) -> usize {
    value as usize
}

#[inline]
#[allow(
    clippy::cast_possible_truncation,
    reason = "the hash is masked to a table size that fits usize"
)]
const fn slot(hash: u64, mask: usize) -> usize {
    (hash as usize) & mask
}

/// The slot of `hash` in a cache of `len` entries. The cache need not hold a
/// power of two, so that it can use the memory planned for it exactly.
#[inline]
#[allow(
    clippy::cast_possible_truncation,
    reason = "the product shifted right by 64 bits is below `len`"
)]
const fn cache_slot(hash: u64, len: usize) -> usize {
    ((hash as u128 * len as u128) >> 64) as usize
}

#[inline]
fn hash3(a: u32, b: u32, c: u32) -> u64 {
    let mut h = (u64::from(a) | (u64::from(b) << 32)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^= h >> 29;
    h = (h ^ u64::from(c)).wrapping_mul(0xC2B2_AE3D_27D4_EB4F);
    h ^ (h >> 32)
}

/// An interpreter at work: its own state and the way it reaches the store.
struct Run<H> {
    home: H,
    st: Local,
}

impl<H: Home> Run<H> {
    #[inline]
    fn level(&self, edge: u32) -> u32 {
        self.home.var(edge >> 1)
    }

    /// The node `edge` points to.
    #[inline]
    fn rec(&self, edge: u32) -> NodeRec {
        self.home.rec(edge >> 1)
    }

    /// Cofactors of `edge`, whose node is `node`, for the variable at
    /// `level`, which is at or above the edge's own level.
    #[inline]
    fn split(node: NodeRec, edge: u32, level: u32) -> (u32, u32) {
        if node.var == level {
            let complement = edge & 1;
            (node.low ^ complement, node.high ^ complement)
        } else {
            (edge, edge)
        }
    }

    #[inline]
    fn cofactors(&self, edge: u32, level: u32) -> (u32, u32) {
        Self::split(self.rec(edge), edge, level)
    }

    /// The rest of a positive cube below its top variable.
    #[inline]
    fn cube_rest(&self, cube: u32) -> u32 {
        self.home.high(cube >> 1)
    }

    /// Drop the leading cube variables above `level`.
    #[inline]
    fn cube_from(&self, mut cube: u32, level: u32) -> u32 {
        while self.level(cube) < level {
            cube = self.cube_rest(cube);
        }
        cube
    }

    fn make(&mut self, var: u32, low: u32, high: u32) -> Result<u32, Abort> {
        if low == high {
            return Ok(low);
        }
        let complement = high & 1;
        let index = self
            .home
            .node(&mut self.st, var, low ^ complement, high ^ complement)?;
        Ok((index << 1) | complement)
    }

    #[inline]
    fn cached(&self, op: u32, a: u32, b: u32, c: u32) -> Option<u32> {
        self.home.cached(op, a, b, c)
    }

    #[inline]
    fn remember(&mut self, op: u32, a: u32, b: u32, c: u32, result: u32) {
        self.home.remember(op, a, b, c, result);
    }

    #[inline]
    fn pop(&mut self) -> Result<u32, Abort> {
        self.st
            .values
            .pop()
            .ok_or(Abort::Internal("value stack underflow"))
    }

    /// Pop the high and low results of a `*Build` step and make the node.
    #[inline]
    fn build(&mut self, var: u32) -> Result<u32, Abort> {
        let high = self.pop()?;
        let low = self.pop()?;
        self.make(var, low, high)
    }

    /// Run `task` to completion and return its result.
    fn execute(&mut self, task: Task) -> Result<u32, Abort> {
        self.st.tasks.clear();
        self.st.values.clear();
        self.st.tasks.push(task);
        let result = self.drain();
        if result.is_err() {
            self.st.tasks.clear();
            self.st.values.clear();
        }
        result
    }

    /// One logical step for cancellation and the image scheduler. A
    /// combined task still accounts for both of its steps.
    #[inline]
    fn tick(&mut self) -> Result<(), Abort> {
        self.st.ticks = self.st.ticks.wrapping_add(1);
        if self.st.ticks & u64::from(POLL_MASK) == 0
            && let Some(cancel) = &self.st.cancel
            && cancel()
        {
            return Err(Abort::Canceled);
        }
        Ok(())
    }

    fn drain(&mut self) -> Result<u32, Abort> {
        while let Some(task) = self.st.tasks.pop() {
            self.tick()?;
            self.step(task)?;
        }
        let result = self.pop()?;
        if self.st.values.is_empty() {
            Ok(result)
        } else {
            Err(Abort::Internal("value stack not empty"))
        }
    }

    fn step(&mut self, task: Task) -> Result<(), Abort> {
        match task {
            Task::And(f, g) => self.and(f, g)?,
            Task::Push(value) => self.st.values.push(value),
            Task::AndBuild(f, g) => {
                let result = self.build(self.level(f).min(self.level(g)))?;
                self.remember(OP_AND, f, g, 0, result);
                self.st.values.push(result);
            }
            Task::Xor(f, g) => self.xor(f, g),
            Task::XorBuild(f, g) => {
                let result = self.build(self.level(f).min(self.level(g)))?;
                self.remember(OP_XOR, f, g, 0, result);
                self.st.values.push(result);
            }
            Task::Ite(f, g, h) => self.ite(f, g, h),
            Task::IteBuild(f, g, h) => {
                let var = self.level(f).min(self.level(g)).min(self.level(h));
                let result = self.build(var)?;
                self.remember(OP_ITE, f, g, h, result);
                self.st.values.push(result);
            }
            Task::Not => {
                let value = self.pop()?;
                self.st.values.push(value ^ 1);
            }
            Task::Exist(..)
            | Task::ExistBuild(..)
            | Task::ExistMid(..)
            | Task::ExistOr(..)
            | Task::ExistDone(..)
            | Task::ExistKeep(..)
            | Task::AndExistsKeep(..)
            | Task::AndExists(..)
            | Task::AndExistsBuild(..)
            | Task::AndExistsHigh(..)
            | Task::AndExistsMid(..)
            | Task::AndExistsOr(..)
            | Task::AndExistsDone(..) => self.quantifier_step(task)?,
            Task::Rename(f) => self.walk(f, OP_RENAME),
            Task::RenameBuild(f) => {
                let var = self.st.table[ix(self.level(f))];
                let var = if var == KEEP { self.level(f) } else { var };
                let high = self.pop()?;
                let low = self.pop()?;
                // Relabeling is only a substitution while the new variable
                // stays above everything below it.
                if var >= self.level(low) || var >= self.level(high) {
                    return Err(Abort::Unordered);
                }
                let result = self.make(var, low, high)?;
                self.remember(OP_RENAME, f, self.st.call_id, 0, result);
                self.st.values.push(result);
            }
            Task::RenameTop => {
                let value = self.pop()?;
                self.walk(value, OP_RENAME);
            }
            Task::Compose(f) => self.walk(f, OP_COMPOSE),
            Task::ComposeBuild(f) => {
                let high = self.pop()?;
                let low = self.pop()?;
                let var = self.level(f);
                let replacement = match self.st.table[ix(var)] {
                    KEEP => self.make(var, FALSE, TRUE)?,
                    edge => edge,
                };
                self.st.tasks.push(Task::ComposeDone(f));
                self.st.tasks.push(Task::Ite(replacement, high, low));
            }
            Task::ComposeDone(f) => {
                let result = self.pop()?;
                self.remember(OP_COMPOSE, f, self.st.call_id, 0, result);
                self.st.values.push(result);
            }
        }
        Ok(())
    }

    fn quantifier_step(&mut self, task: Task) -> Result<(), Abort> {
        match task {
            Task::Exist(f, cube) => self.exist(f, cube)?,
            Task::ExistBuild(f, cube) => {
                let result = self.build(self.level(f))?;
                self.remember(OP_EXIST, f, cube, 0, result);
                self.st.values.push(result);
            }
            Task::ExistMid(f, cube) => {
                let low = self.pop()?;
                if low == TRUE {
                    self.remember(OP_EXIST, f, cube, 0, TRUE);
                    self.st.values.push(TRUE);
                } else {
                    let (_, f1) = self.cofactors(f, self.level(f));
                    self.st.tasks.push(Task::ExistOr(f, cube, low));
                    self.st.tasks.push(Task::Exist(f1, self.cube_rest(cube)));
                }
            }
            Task::ExistOr(f, cube, low) => {
                let high = self.pop()?;
                if let Some(result) = self.disjoin(low, high, Task::ExistDone(f, cube)) {
                    self.remember(OP_EXIST, f, cube, 0, result);
                    self.st.values.push(result);
                }
            }
            Task::ExistDone(f, cube) => {
                let result = self.pop()? ^ 1;
                self.remember(OP_EXIST, f, cube, 0, result);
                self.st.values.push(result);
            }
            Task::ExistKeep(f, cube) => {
                let result = self.pop()?;
                self.remember(OP_EXIST, f, cube, 0, result);
                self.st.values.push(result);
            }
            Task::AndExists(f, g, cube) => self.and_exists(f, g, cube)?,
            Task::AndExistsBuild(f, g, cube) | Task::AndExistsHigh(f, g, cube, _) => {
                let high = if let Task::AndExistsHigh(_, _, _, high) = task {
                    self.tick()?;
                    high
                } else {
                    self.pop()?
                };
                let low = self.pop()?;
                let top = self.level(f).min(self.level(g));
                let var = if self.st.relabel {
                    let var = self.label(top);
                    if var >= self.level(low) || var >= self.level(high) {
                        return Err(Abort::Unordered);
                    }
                    var
                } else {
                    top
                };
                let result = self.make(var, low, high)?;
                self.remember(self.product_op(), f, g, cube, result);
                self.st.values.push(result);
            }
            Task::AndExistsMid(f, g, cube) => {
                let low = self.pop()?;
                if low == TRUE {
                    self.remember(self.product_op(), f, g, cube, TRUE);
                    self.st.values.push(TRUE);
                } else {
                    let top = self.level(f).min(self.level(g));
                    let (_, f1) = self.cofactors(f, top);
                    let (_, g1) = self.cofactors(g, top);
                    self.st.tasks.push(Task::AndExistsOr(f, g, cube, low));
                    self.st
                        .tasks
                        .push(Task::AndExists(f1, g1, self.cube_rest(cube)));
                }
            }
            Task::AndExistsOr(f, g, cube, low) => {
                let high = self.pop()?;
                if let Some(result) = self.disjoin(low, high, Task::AndExistsDone(f, g, cube)) {
                    self.remember(self.product_op(), f, g, cube, result);
                    self.st.values.push(result);
                }
            }
            Task::AndExistsDone(f, g, cube) => {
                let result = self.pop()? ^ 1;
                self.remember(self.product_op(), f, g, cube, result);
                self.st.values.push(result);
            }
            Task::AndExistsKeep(f, g, cube) => {
                let result = self.pop()?;
                self.remember(self.product_op(), f, g, cube, result);
                self.st.values.push(result);
            }
            _ => return Err(Abort::Internal("not a quantifier task")),
        }
        Ok(())
    }

    /// The conjunction when it needs no recursion.
    #[inline]
    fn and_trivial(f: u32, g: u32) -> Option<u32> {
        if f == g || g == TRUE {
            Some(f)
        } else if f == TRUE {
            Some(g)
        } else if f == FALSE || g == FALSE || f == g ^ 1 {
            Some(FALSE)
        } else {
            None
        }
    }

    fn and(&mut self, f: u32, g: u32) -> Result<(), Abort> {
        if let Some(result) = Self::and_trivial(f, g) {
            self.st.values.push(result);
            return Ok(());
        }
        let (f, g) = if f < g { (f, g) } else { (g, f) };
        if let Some(result) = self.cached(OP_AND, f, g, 0) {
            self.st.values.push(result);
            return Ok(());
        }
        let (nf, ng) = (self.rec(f), self.rec(g));
        let top = nf.var.min(ng.var);
        let (f0, f1) = Self::split(nf, f, top);
        let (g0, g1) = Self::split(ng, g, top);
        // Settle trivial branches here; most of the tasks they would cost
        // are spent on them.
        match (Self::and_trivial(f0, g0), Self::and_trivial(f1, g1)) {
            (Some(low), Some(high)) => {
                let result = self.make(top, low, high)?;
                self.remember(OP_AND, f, g, 0, result);
                self.st.values.push(result);
            }
            (Some(low), None) => {
                self.st.values.push(low);
                self.st.tasks.push(Task::AndBuild(f, g));
                self.st.tasks.push(Task::And(f1, g1));
            }
            (None, Some(high)) => {
                self.st.tasks.push(Task::AndBuild(f, g));
                self.st.tasks.push(Task::Push(high));
                self.st.tasks.push(Task::And(f0, g0));
            }
            (None, None) => {
                self.st.tasks.push(Task::AndBuild(f, g));
                self.st.tasks.push(Task::And(f1, g1));
                self.st.tasks.push(Task::And(f0, g0));
            }
        }
        Ok(())
    }

    fn xor(&mut self, f: u32, g: u32) {
        // Complement bits factor out: work on regular edges.
        let complement = (f ^ g) & 1;
        let (f, g) = (f & !1, g & !1);
        let (f, g) = if f < g { (f, g) } else { (g, f) };
        if f == g {
            return self.st.values.push(FALSE ^ complement);
        }
        if f == TRUE {
            return self.st.values.push(g ^ 1 ^ complement);
        }
        if let Some(result) = self.cached(OP_XOR, f, g, 0) {
            return self.st.values.push(result ^ complement);
        }
        let (nf, ng) = (self.rec(f), self.rec(g));
        let top = nf.var.min(ng.var);
        let (f0, f1) = Self::split(nf, f, top);
        let (g0, g1) = Self::split(ng, g, top);
        if complement == 1 {
            self.st.tasks.push(Task::Not);
        }
        self.st.tasks.push(Task::XorBuild(f, g));
        self.st.tasks.push(Task::Xor(f1, g1));
        self.st.tasks.push(Task::Xor(f0, g0));
    }

    fn ite(&mut self, f: u32, mut g: u32, mut h: u32) {
        if f == TRUE {
            return self.st.values.push(g);
        }
        if f == FALSE {
            return self.st.values.push(h);
        }
        if g == f {
            g = TRUE;
        } else if g == f ^ 1 {
            g = FALSE;
        }
        if h == f {
            h = FALSE;
        } else if h == f ^ 1 {
            h = TRUE;
        }
        if g == h {
            return self.st.values.push(g);
        }
        // Two-operand forms.
        if g == TRUE {
            self.st.tasks.push(Task::Not);
            return self.st.tasks.push(Task::And(f ^ 1, h ^ 1));
        }
        if g == FALSE {
            return self.st.tasks.push(Task::And(f ^ 1, h));
        }
        if h == FALSE {
            return self.st.tasks.push(Task::And(f, g));
        }
        if h == TRUE {
            self.st.tasks.push(Task::Not);
            return self.st.tasks.push(Task::And(f, g ^ 1));
        }
        if g == h ^ 1 {
            return self.st.tasks.push(Task::Xor(f, h));
        }
        // Canonical triple: regular condition and regular then-branch.
        let (f, g, h) = if f & 1 == 1 { (f ^ 1, h, g) } else { (f, g, h) };
        let complement = g & 1;
        let (g, h) = (g ^ complement, h ^ complement);
        if let Some(result) = self.cached(OP_ITE, f, g, h) {
            return self.st.values.push(result ^ complement);
        }
        let (nf, ng, nh) = (self.rec(f), self.rec(g), self.rec(h));
        let top = nf.var.min(ng.var).min(nh.var);
        let (f0, f1) = Self::split(nf, f, top);
        let (g0, g1) = Self::split(ng, g, top);
        let (h0, h1) = Self::split(nh, h, top);
        if complement == 1 {
            self.st.tasks.push(Task::Not);
        }
        self.st.tasks.push(Task::IteBuild(f, g, h));
        self.st.tasks.push(Task::Ite(f1, g1, h1));
        self.st.tasks.push(Task::Ite(f0, g0, h0));
    }

    /// Finish a quantified level whose two branch results are known.
    fn disjoin(&mut self, low: u32, high: u32, done: Task) -> Option<u32> {
        if let Some(result) = Self::and_trivial(low ^ 1, high ^ 1) {
            return Some(result ^ 1);
        }
        self.st.tasks.push(done);
        self.st.tasks.push(Task::And(low ^ 1, high ^ 1));
        None
    }

    /// Schedule the two branches of a level that is kept, settling trivial
    /// ones here: `low` and `high` are either a known result or the task
    /// that computes it.
    fn branch(
        &mut self,
        top: u32,
        low: Result<u32, Task>,
        high: Result<u32, Task>,
        build: Task,
    ) -> Result<Option<u32>, Abort> {
        match (low, high) {
            (Ok(low), Ok(high)) => return self.make(top, low, high).map(Some),
            (Ok(low), Err(high)) => {
                self.st.values.push(low);
                self.st.tasks.push(build);
                self.st.tasks.push(high);
            }
            (Err(low), Ok(high)) => {
                if let Task::AndExistsBuild(f, g, cube) = build {
                    self.st.tasks.push(Task::AndExistsHigh(f, g, cube, high));
                } else {
                    self.st.tasks.push(build);
                    self.st.tasks.push(Task::Push(high));
                }
                self.st.tasks.push(low);
            }
            (Err(low), Err(high)) => {
                self.st.tasks.push(build);
                self.st.tasks.push(high);
                self.st.tasks.push(low);
            }
        }
        Ok(None)
    }

    fn exist(&mut self, f: u32, cube: u32) -> Result<(), Abort> {
        if f <= FALSE {
            self.st.values.push(f);
            return Ok(());
        }
        let nf = self.rec(f);
        let top = nf.var;
        let cube = self.cube_from(cube, top);
        if cube == TRUE {
            self.st.values.push(f);
            return Ok(());
        }
        if let Some(result) = self.cached(OP_EXIST, f, cube, 0) {
            self.st.values.push(result);
            return Ok(());
        }
        let (f0, f1) = Self::split(nf, f, top);
        let settled = if self.level(cube) == top {
            let rest = self.cube_rest(cube);
            if f0 == TRUE || f1 == TRUE {
                Some(TRUE)
            } else if f0 == FALSE {
                // The other branch alone is the result.
                self.st.tasks.push(Task::ExistKeep(f, cube));
                self.st.tasks.push(Task::Exist(f1, rest));
                None
            } else if f1 == FALSE {
                self.st.tasks.push(Task::ExistKeep(f, cube));
                self.st.tasks.push(Task::Exist(f0, rest));
                None
            } else {
                self.st.tasks.push(Task::ExistMid(f, cube));
                self.st.tasks.push(Task::Exist(f0, rest));
                None
            }
        } else {
            let side = |f: u32| {
                if f <= FALSE {
                    Ok(f)
                } else {
                    Err(Task::Exist(f, cube))
                }
            };
            self.branch(top, side(f0), side(f1), Task::ExistBuild(f, cube))?
        };
        if let Some(result) = settled {
            self.remember(OP_EXIST, f, cube, 0, result);
            self.st.values.push(result);
        }
        Ok(())
    }

    /// The relational product when it needs no recursion.
    #[inline]
    fn and_exists_trivial(f: u32, g: u32) -> Option<u32> {
        if f == FALSE || g == FALSE || f == g ^ 1 {
            Some(FALSE)
        } else if f == TRUE && g == TRUE {
            Some(TRUE)
        } else {
            None
        }
    }

    fn and_exists(&mut self, f: u32, g: u32, cube: u32) -> Result<(), Abort> {
        if let Some(result) = Self::and_exists_trivial(f, g) {
            self.st.values.push(result);
            return Ok(());
        }
        // The one-operand and unquantified forms are not relabeled as they
        // are built, so a relabeling product renames their result.
        if f == TRUE || f == g {
            if self.st.relabel {
                self.st.tasks.push(Task::RenameTop);
            }
            self.st.tasks.push(Task::Exist(g, cube));
            return Ok(());
        }
        if g == TRUE {
            if self.st.relabel {
                self.st.tasks.push(Task::RenameTop);
            }
            self.st.tasks.push(Task::Exist(f, cube));
            return Ok(());
        }
        let (f, g) = if f < g { (f, g) } else { (g, f) };
        let (nf, ng) = (self.rec(f), self.rec(g));
        let top = nf.var.min(ng.var);
        let cube = self.cube_from(cube, top);
        if cube == TRUE {
            if self.st.relabel {
                self.st.tasks.push(Task::RenameTop);
            }
            self.st.tasks.push(Task::And(f, g));
            return Ok(());
        }
        let op = self.product_op();
        if let Some(result) = self.cached(op, f, g, cube) {
            self.st.values.push(result);
            return Ok(());
        }
        let (f0, f1) = Self::split(nf, f, top);
        let (g0, g1) = Self::split(ng, g, top);
        let low = Self::and_exists_trivial(f0, g0);
        let high = Self::and_exists_trivial(f1, g1);
        let settled = if self.level(cube) == top {
            let rest = self.cube_rest(cube);
            match (low, high) {
                (Some(TRUE), _) | (_, Some(TRUE)) => Some(TRUE),
                (Some(_), Some(_)) => Some(FALSE),
                // One branch is empty: the other alone is the result.
                (Some(_), None) => {
                    self.st.tasks.push(Task::AndExistsKeep(f, g, cube));
                    self.st.tasks.push(Task::AndExists(f1, g1, rest));
                    None
                }
                (None, Some(_)) => {
                    self.st.tasks.push(Task::AndExistsKeep(f, g, cube));
                    self.st.tasks.push(Task::AndExists(f0, g0, rest));
                    None
                }
                (None, None) => {
                    self.st.tasks.push(Task::AndExistsMid(f, g, cube));
                    self.st.tasks.push(Task::AndExists(f0, g0, rest));
                    None
                }
            }
        } else {
            self.branch(
                if self.st.relabel {
                    self.label(top)
                } else {
                    top
                },
                low.ok_or(Task::AndExists(f0, g0, cube)),
                high.ok_or(Task::AndExists(f1, g1, cube)),
                Task::AndExistsBuild(f, g, cube),
            )?
        };
        if let Some(result) = settled {
            self.remember(op, f, g, cube, result);
            self.st.values.push(result);
        }
        Ok(())
    }

    /// The cache operation of the running relational product.
    #[inline]
    fn product_op(&self) -> u32 {
        if self.st.relabel {
            OP_IMAGE | (self.st.call_id << 4)
        } else {
            OP_AND_EXISTS
        }
    }

    /// The variable the running renaming gives to `level`.
    #[inline]
    fn label(&self, level: u32) -> u32 {
        match self.st.table[ix(level)] {
            KEEP => level,
            var => var,
        }
    }

    /// Rename by `target`, sorted `(from, to)` level pairs, under cache tag
    /// `id`: relabel the diagram in place when that keeps it ordered, as it
    /// does for the next-to-current rename of an image; otherwise substitute.
    fn rename(&mut self, f: u32, id: u32, target: &[(u32, u32)]) -> Result<u32, Abort> {
        self.begin_renaming(id, target);
        match self.execute(Task::Rename(f)) {
            Err(Abort::Unordered) => {}
            outcome => return outcome,
        }
        self.begin_substitution(id);
        for &(from, to) in target {
            self.st.table[ix(from)] = self.make(to, FALSE, TRUE)?;
            self.st.table_max = self.st.table_max.max(from);
        }
        self.execute(Task::Compose(f))
    }

    fn begin_renaming(&mut self, id: u32, target: &[(u32, u32)]) {
        self.begin_substitution(id);
        for &(from, to) in target {
            self.st.table[ix(from)] = to;
            self.st.table_max = self.st.table_max.max(from);
        }
    }

    /// `rename(and_exists(f, g, cube), target)`, building the product with
    /// its final labels when the renaming keeps it ordered.
    fn product_renamed(
        &mut self,
        f: u32,
        g: u32,
        cube: u32,
        id: u32,
        target: &[(u32, u32)],
    ) -> Result<u32, Abort> {
        if id <= MAX_IMAGE_ID {
            self.begin_renaming(id, target);
            self.st.relabel = true;
            let outcome = self.execute(Task::AndExists(f, g, cube));
            self.st.relabel = false;
            match outcome {
                Err(Abort::Unordered) => {}
                outcome => return outcome,
            }
        }
        let product = self.execute(Task::AndExists(f, g, cube))?;
        self.rename(product, id, target)
    }

    /// The descent shared by rename and compose: both commute with
    /// complement and leave everything below `table_max` unchanged.
    fn walk(&mut self, f: u32, op: u32) {
        let complement = f & 1;
        let f = f ^ complement;
        if self.level(f) > self.st.table_max {
            return self.st.values.push(f ^ complement);
        }
        if let Some(result) = self.cached(op, f, self.st.call_id, 0) {
            return self.st.values.push(result ^ complement);
        }
        let node = self.home.rec(f >> 1);
        if complement == 1 {
            self.st.tasks.push(Task::Not);
        }
        if op == OP_RENAME {
            self.st.tasks.push(Task::RenameBuild(f));
            self.st.tasks.push(Task::Rename(node.high));
            self.st.tasks.push(Task::Rename(node.low));
        } else {
            self.st.tasks.push(Task::ComposeBuild(f));
            self.st.tasks.push(Task::Compose(node.high));
            self.st.tasks.push(Task::Compose(node.low));
        }
    }

    /// Start a rename or compose whose cache entries carry the tag `id`.
    fn begin_substitution(&mut self, id: u32) {
        self.st.table.fill(KEEP);
        self.st.table_max = 0;
        self.st.call_id = id;
    }
}

/// A store with its cache, as the engine sees them between two operations.
trait Owner: Home {
    type Store: Arena;

    fn arena(&self) -> &Self::Store;

    fn arena_mut(&mut self) -> &mut Self::Store;

    /// Drop the computed results `keep` does not hold for.
    fn retain_cached(&mut self, keep: impl Fn(&CacheEntry) -> bool);

    /// Double the largest size of the computed cache, to at most `widest`.
    fn widen_cache(&mut self, widest: usize);
}

impl Owner for Single {
    type Store = Plain;

    fn arena(&self) -> &Plain {
        &self.store
    }

    fn arena_mut(&mut self) -> &mut Plain {
        &mut self.store
    }

    fn widen_cache(&mut self, widest: usize) {
        self.max_cache = self
            .max_cache
            .saturating_mul(2)
            .min(widest)
            .max(self.max_cache);
    }

    fn retain_cached(&mut self, keep: impl Fn(&CacheEntry) -> bool) {
        for entry in &mut self.cache {
            if entry.op != 0 && !keep(entry) {
                *entry = CacheEntry::default();
            }
        }
    }
}

impl Owner for Alone {
    type Store = Store;

    fn arena(&self) -> &Store {
        &self.store
    }

    fn arena_mut(&mut self) -> &mut Store {
        &mut self.store
    }

    fn widen_cache(&mut self, widest: usize) {
        self.max_cache = self
            .max_cache
            .saturating_mul(2)
            .min(widest)
            .max(self.max_cache);
    }

    fn retain_cached(&mut self, keep: impl Fn(&CacheEntry) -> bool) {
        for slot in &mut self.cache {
            let entry = slot.entry();
            if entry.op != 0 && !keep(&entry) {
                *slot = Slot::default();
            }
        }
    }
}

/// A node store as the engine sees it between two operations.
trait Arena {
    fn rec(&self, index: u32) -> NodeRec;

    fn in_use(&self) -> usize;

    fn peak(&self) -> usize;

    fn budget(&self) -> usize;

    /// One past the last slot of the arena.
    fn end(&self) -> u32;

    /// Free every slot whose bit in `marked` is clear and size the unique
    /// table for the rest. Returns the number of nodes left.
    fn sweep(&mut self, marked: &[u64]) -> usize;
}

impl Arena for Plain {
    fn rec(&self, index: u32) -> NodeRec {
        let node = &self.nodes[ix(index)];
        NodeRec {
            var: node.var,
            low: node.low,
            high: node.high,
        }
    }

    fn in_use(&self) -> usize {
        self.in_use
    }

    fn peak(&self) -> usize {
        self.peak
    }

    fn budget(&self) -> usize {
        self.budget
    }

    fn end(&self) -> u32 {
        // The arena never exceeds MAX_NODES.
        u32::try_from(self.nodes.len()).unwrap_or(u32::MAX)
    }

    fn sweep(&mut self, marked: &[u64]) -> usize {
        let mut live = 0;
        for index in 1..self.nodes.len() {
            if marked[index / 64] & (1u64 << (index % 64)) == 0 {
                self.nodes[index].var = FREE;
            } else {
                live += 1;
            }
        }
        // Release a free tail so a shrunken diagram also shrinks the arena.
        while self.nodes.last().is_some_and(|node| node.var == FREE) {
            self.nodes.pop();
        }
        self.free_head = 0;
        for index in (1..self.nodes.len()).rev() {
            if self.nodes[index].var == FREE {
                self.nodes[index].next = self.free_head;
                self.free_head = u32::try_from(index).unwrap_or(0);
            }
        }
        if self.nodes.capacity() > self.nodes.len() * 2 {
            self.nodes.shrink_to_fit();
        }
        self.in_use = live;
        self.rebuild_buckets(live.next_power_of_two().max(1 << 10));
        live
    }
}

impl Arena for Store {
    fn rec(&self, index: u32) -> NodeRec {
        Store::rec(self, index)
    }

    fn in_use(&self) -> usize {
        self.in_use.load(Relaxed)
    }

    fn peak(&self) -> usize {
        self.peak.load(Relaxed)
    }

    fn budget(&self) -> usize {
        self.budget
    }

    fn end(&self) -> u32 {
        self.bump.load(Relaxed)
    }

    fn sweep(&mut self, marked: &[u64]) -> usize {
        let is_marked = |index: u32| marked[ix(index) / 64] & (1u64 << (index % 64)) != 0;
        let old_end = *self.bump.get_mut();
        let mut live = 0;
        let mut top = 0;
        for index in 1..old_end {
            if is_marked(index) {
                live += 1;
                top = index;
            }
        }
        // Release a free tail so a shrunken diagram also shrinks the arena.
        let end = (top / BLOCK + 1) * BLOCK;
        let first_unused = ix(end).div_ceil(SEGMENT);
        for segment in self.segments.iter_mut().skip(first_unused) {
            if segment.take().is_none() {
                break;
            }
        }
        // Slots past the new end are claimed as unused ones next time.
        let kept = u32::try_from(first_unused * SEGMENT).unwrap_or(u32::MAX);
        for index in end..old_end.min(kept) {
            self.node(index).var.store(FREE, Relaxed);
        }
        *self.bump.get_mut() = end;
        // Chain the free slots, lowest indices in the chain claimed first.
        let mut chains = Vec::new();
        let (mut head, mut length) = (0, 0);
        for index in (1..end).rev() {
            if is_marked(index) {
                continue;
            }
            let node = self.node(index);
            node.var.store(FREE, Relaxed);
            node.next.store(head, Relaxed);
            head = index;
            length += 1;
            if length == BLOCK {
                chains.push(head);
                (head, length) = (0, 0);
            }
        }
        if head != 0 {
            chains.push(head);
        }
        *self.free_chains() = chains;
        *self.in_use.get_mut() = live;
        self.rebuild_buckets(live.next_power_of_two().max(1 << 10));
        live
    }
}

/// A store, the computed cache and the interpreters that work on them.
struct Engine<H> {
    /// The interpreter of every operation outside an image, with the store
    /// and the cache.
    run: Run<H>,
    /// The state of the image threads' interpreters.
    workers: Vec<Local>,
    next_id: u32,
    /// Cache tags for repeated simultaneous substitutions. Keys contain raw
    /// (level, signed edge) pairs and never keep a diagram alive.
    compositions: HashMap<Vec<(u32, u32)>, u32>,
    gc_trigger: usize,
    gc_threshold: usize,
    /// Largest size the computed cache may be widened to once collections
    /// repeat.
    widest_cache: usize,
    /// Highest collection threshold repeated collections raise it to; zero
    /// without a node budget.
    highest_threshold: usize,
    gc_runs: u64,
}

impl Engine<Single> {
    fn new(var_count: usize, config: &Config) -> Self {
        let max_cache = config
            .planned_cache_entries(size_of::<CacheEntry>(), DEFAULT_MAX_CACHE_LOG2)
            .clamp(1 << MIN_CACHE_LOG2, 1 << 30);
        let gc_threshold = config.planned_gc_threshold(NODE_BYTES, MIN_GC_TRIGGER);
        // Three eighths of the bytes of the budget's nodes, as a plan of
        // those bytes would take. A cache size the caller set holds.
        let widest_cache = match (config.cache_log2, config.node_budget) {
            (None, Some(nodes)) => (nodes / size_of::<CacheEntry>() * 9).min(1 << 30),
            _ => max_cache,
        };
        let store = Plain {
            nodes: vec![PlainNode {
                var: TERMINAL,
                low: TRUE,
                high: TRUE,
                next: 0,
            }],
            buckets: vec![0; 1 << 10],
            free_head: 0,
            in_use: 0,
            peak: 0,
            budget: config
                .node_budget
                .unwrap_or(MAX_NODES - 1)
                .min(MAX_NODES - 1),
        };
        Self {
            run: Run {
                home: Single {
                    store,
                    cache: vec![CacheEntry::default(); (1 << INITIAL_CACHE_LOG2).min(max_cache)],
                    max_cache,
                },
                st: Local::new(var_count, config.cancel.clone()),
            },
            workers: Vec::new(),
            next_id: 0,
            compositions: HashMap::new(),
            gc_trigger: gc_threshold.min(
                config
                    .node_budget
                    .map_or(usize::MAX, |budget| budget - budget / 8),
            ),
            gc_threshold,
            widest_cache,
            highest_threshold: config
                .node_budget
                .map_or(0, |nodes| nodes.min(MAX_NODES - 1) / 8 * 5),
            gc_runs: 0,
        }
    }

    /// The same engine on a store that image threads can share. Every node
    /// keeps its index, so handles and computed results stay valid.
    fn share(&mut self) -> Engine<Alone> {
        let plain = &mut self.run.home.store;
        let store = Store::new(plain.budget);
        let mut local = std::mem::replace(&mut self.run.st, Local::new(0, None));
        let len = plain.end();
        let end = len.div_ceil(BLOCK).max(1) * BLOCK;
        for (index, from) in (0..len).zip(&plain.nodes) {
            let node = if index.is_multiple_of(1 << SEGMENT_LOG2) {
                store.node_in_new_segment(index)
            } else {
                store.node(index)
            };
            node.var.store(from.var, Relaxed);
            node.low.store(from.low, Relaxed);
            node.high.store(from.high, Relaxed);
            node.next.store(from.next, Relaxed);
        }
        store.node_in_new_segment(end - 1);
        store.bump.store(end, Relaxed);
        // The slots between the two ends were never used.
        local.block_next = len;
        local.block_end = end;
        local.free = plain.free_head;
        store.in_use.store(plain.in_use, Relaxed);
        store.peak.store(plain.peak, Relaxed);
        // The same bytes of cache hold fewer slots than entries.
        let entries = std::mem::take(&mut self.run.home.cache);
        let max_cache = (self.run.home.max_cache / size_of::<Slot>() * size_of::<CacheEntry>())
            .max(1 << MIN_CACHE_LOG2);
        let mut cache = Vec::new();
        cache.resize_with(entries.len().min(max_cache), Slot::default);
        for entry in entries {
            if entry.op != 0 {
                let at = cache_slot(cache_hash(entry.op, entry.a, entry.b, entry.c), cache.len());
                cache[at] = Slot::of(entry);
            }
        }
        let mut engine = Engine {
            run: Run {
                home: Alone {
                    store,
                    cache,
                    max_cache,
                    planned_cache: max_cache,
                },
                st: local,
            },
            workers: Vec::new(),
            next_id: self.next_id,
            compositions: std::mem::take(&mut self.compositions),
            gc_trigger: self.gc_trigger,
            gc_threshold: self.gc_threshold,
            widest_cache: self.widest_cache / size_of::<Slot>() * size_of::<CacheEntry>(),
            highest_threshold: self.highest_threshold,
            gc_runs: self.gc_runs,
        };
        *plain = Plain {
            nodes: Vec::new(),
            buckets: Vec::new(),
            free_head: 0,
            in_use: 0,
            peak: 0,
            budget: 0,
        };
        let buckets = engine.in_use().next_power_of_two().max(1 << 10);
        engine.run.home.store.rebuild_buckets(buckets);
        engine
    }
}

impl<H: Owner> Engine<H> {
    fn in_use(&self) -> usize {
        self.run.home.arena().in_use()
    }

    /// Whether enough garbage may have accumulated to collect it.
    fn due(&self) -> bool {
        self.in_use() >= self.gc_trigger
    }

    /// A cache tag no earlier rename or compose has used. Returns `true` as
    /// well when the counter wrapped and every earlier tag became invalid.
    fn fresh_id(&mut self) -> (u32, bool) {
        self.next_id = self.next_id.wrapping_add(1);
        let wrapped = self.next_id == 0;
        if wrapped {
            self.run.home.retain_cached(|_| false);
            self.compositions.clear();
            self.next_id = 1;
        }
        (self.next_id, wrapped)
    }

    fn collect(&mut self, roots: &Roots) {
        let mut marked = vec![0u64; ix(self.run.home.arena().end()) / 64 + 1];
        let mut stack: Vec<u32> = roots.lock().keys().copied().collect();
        while let Some(index) = stack.pop() {
            let word = &mut marked[ix(index) / 64];
            let bit = 1u64 << (index % 64);
            if index == 0 || *word & bit != 0 {
                continue;
            }
            *word |= bit;
            let node = self.run.home.arena().rec(index);
            stack.push(node.low >> 1);
            stack.push(node.high >> 1);
        }
        // Keep computed results whose operands and result all survive.
        let survives = |edge: u32| {
            let index = edge >> 1;
            index == 0 || marked[ix(index) / 64] & (1u64 << (index % 64)) != 0
        };
        // A reclaimed function slot can name a different substitution after
        // the sweep. Retire its tag even if the input and result both live.
        self.compositions
            .retain(|pairs, _| pairs.iter().all(|&(_, edge)| survives(edge)));
        self.run.home.retain_cached(|entry| {
            let keep = match entry.op & OP_MASK {
                OP_AND | OP_XOR | OP_EXIST => survives(entry.a) && survives(entry.b),
                OP_ITE | OP_AND_EXISTS | OP_IMAGE => {
                    survives(entry.a) && survives(entry.b) && survives(entry.c)
                }
                // The second operand is the tag of a substitution.
                OP_RENAME | OP_COMPOSE => survives(entry.a),
                _ => false,
            };
            keep && survives(entry.result)
        });
        let live = self.run.home.arena_mut().sweep(&marked);
        // The slots the interpreters had claimed are free ones now.
        self.run.st.forget_slots();
        for worker in &mut self.workers {
            worker.forget_slots();
        }
        self.gc_runs += 1;
        let threshold = grown_threshold(self.gc_threshold, self.gc_runs, self.highest_threshold);
        // Kept garbage saves work only where its results stay in the cache.
        if threshold > self.gc_threshold {
            self.run.home.widen_cache(self.widest_cache);
        }
        self.gc_threshold = threshold;
        let budget = self.run.home.arena().budget();
        self.gc_trigger = (live * 2).max(self.gc_threshold);
        if self.gc_trigger > budget {
            // Collect before the budget does it the expensive way, by
            // aborting an operation, but not on every operation.
            self.gc_trigger = (budget - budget / 8).max(live + budget / 16);
        }
    }
}

impl Engine<Alone> {
    /// Size the unique table for the nodes in use, as an operation alone on
    /// the store does while it runs: the threads of an image cannot.
    fn make_room(&mut self) {
        let wanted = self.in_use().next_power_of_two();
        if self.run.home.store.buckets.len() < wanted {
            self.run.home.store.rebuild_buckets(wanted);
        }
        let in_use = self.in_use();
        let home = &mut self.run.home;
        while in_use > home.cache.len() && home.cache.len() < home.max_cache {
            grow_slots(&mut home.cache, home.max_cache);
        }
    }

    /// One round of an image: thread `i` does `rounds[i]`, until all are
    /// done or one of the threads asks for a pause. A thread the system did
    /// not start, or one that panicked, is an error.
    fn round(
        &mut self,
        source: u32,
        jobs: &[Job],
        rounds: &[Round],
    ) -> Vec<Result<Worked, BddError>> {
        self.make_room();
        let gc_trigger = self.gc_trigger;
        let home = &mut self.run.home;
        home.store.make_blocks_for(rounds.len());
        home.store.release(&mut self.run.st);
        *home.store.pause.get_mut() = false;
        let store = &home.store;
        let cache = &home.cache[..];
        let workers = &mut self.workers;
        let worked: Vec<Result<Worked, BddError>> = std::thread::scope(|scope| {
            // The caller is one of the threads: it takes the first round
            // that has work, once the others are started.
            let mut here = None;
            let turns: Vec<_> = workers
                .iter_mut()
                .zip(rounds)
                .map(|(st, round)| {
                    if round.mine.is_empty() && round.joins.is_empty() {
                        return Turn::Idle;
                    }
                    let work = move || {
                        // The interpreter's state moves into the thread and
                        // back; a panic leaves an empty one behind.
                        let mut run = Run {
                            home: Shared { store, cache },
                            st: std::mem::replace(st, Local::new(0, None)),
                        };
                        let worked = run.work(source, jobs, round, gc_trigger);
                        *st = run.st;
                        worked
                    };
                    if here.is_none() {
                        here = Some(work);
                        return Turn::Here;
                    }
                    Turn::Thread(std::thread::Builder::new().spawn_scoped(scope, work))
                })
                .collect();
            let mut here = here.map(|mut work| work());
            turns
                .into_iter()
                .map(|turn| match turn {
                    Turn::Idle => Ok(Worked {
                        blocks: Vec::new(),
                        finished: Vec::new(),
                        abort: None,
                    }),
                    Turn::Here => here
                        .take()
                        .ok_or(BddError::Internal("an image round was lost")),
                    Turn::Thread(Ok(handle)) => handle
                        .join()
                        .map_err(|_| BddError::Internal("image thread panicked")),
                    Turn::Thread(Err(_)) => Err(BddError::ThreadUnavailable),
                })
                .collect()
        });
        if worked.iter().any(Result::is_err) {
            // Fresh interpreters next time.
            self.workers.clear();
        }
        worked
    }
}

/// One action of an image, as edges and levels.
struct Job {
    guard: u32,
    parts: Vec<JobPart>,
}

struct JobPart {
    relation: u32,
    cube: u32,
    /// Cache tag and sorted level pairs of the renaming.
    id: u32,
    target: Vec<(u32, u32)>,
}

/// Who computes one round of an image.
enum Turn<T> {
    /// Nobody: the round has no work.
    Idle,
    /// The calling thread.
    Here,
    /// A thread of its own, if the system started one.
    Thread(std::io::Result<T>),
}

/// What the last images of some actions cost, for dividing the next one
/// between threads. A deal is only a guess at a good division of the work:
/// it holds no handle, so the actions it was made for may be gone and their
/// edges taken over by other functions, and then the same guess serves those.
struct Deal {
    /// The actions that were measured.
    signature: Vec<u32>,
    /// Interpreter steps of each action's images: those of the last image,
    /// plus half of what was here before it.
    cost: Vec<u64>,
    /// Interpreter steps of the last image.
    last: u64,
}

impl Deal {
    fn new(signature: Vec<u32>, actions: usize) -> Self {
        Self {
            signature,
            cost: vec![0; actions],
            last: 0,
        }
    }

    /// Take in the steps each action took in an image.
    fn record(&mut self, spent: &[u64]) {
        for (cost, spent) in self.cost.iter_mut().zip(spent) {
            *cost = *cost / 2 + spent;
        }
        self.last = spent.iter().sum();
    }

    /// The thread of each action. Every thread gets a run of neighboring
    /// actions of about the same cost: neighbors tend to change the same
    /// variables, so the union of their images is smaller than that of
    /// scattered ones.
    fn owners(&self, threads: usize) -> Vec<usize> {
        // One more than the measure, so that actions never measured are
        // divided by number.
        let weight = |cost: &u64| u128::from(*cost) + 1;
        let total: u128 = self.cost.iter().map(weight).sum();
        let (mut thread, mut before) = (0, 0);
        self.cost
            .iter()
            .map(|cost| {
                // The thread in whose share of the total this action's
                // middle falls, and never one before the last action's.
                let middle_twice = 2 * before + weight(cost);
                while thread + 1 < threads
                    && middle_twice * wide(threads) >= 2 * total * wide(thread + 1)
                {
                    thread += 1;
                }
                before += weight(cost);
                thread
            })
            .collect()
    }
}

/// A small count as a wide integer.
const fn wide(count: usize) -> u128 {
    count as u128
}

/// The union of the images of `2^rank` neighboring actions, the first of
/// them action `index << rank`; or, with the rank `TAIL`, of every action
/// from `index` on.
///
/// An image is the union of its blocks, joined as one thread joins them: two
/// blocks of one rank into the block of the next rank that holds both, and
/// what is left over at the end from the last action down. Which images are
/// joined first therefore does not depend on how the actions are divided
/// between the threads. It matters: actions that belong together tend to be
/// neighbors from an even position on, and their images join into something
/// small.
#[derive(Clone, Copy)]
struct Block {
    union: u32,
    rank: u32,
    index: usize,
}

/// The rank of a block that reaches to the last action.
const TAIL: u32 = u32::MAX;

impl Block {
    /// The first action of the block.
    const fn start(self) -> usize {
        if self.rank == TAIL {
            self.index
        } else {
            self.index << self.rank
        }
    }

    /// Whether `self` and `right` are the two halves of a block.
    const fn pairs_with(self, right: Self) -> bool {
        self.rank != TAIL
            && self.rank == right.rank
            && self.index.is_multiple_of(2)
            && self.index + 1 == right.index
    }

    /// Whether the block is one of those left over when the images of
    /// `count` actions are joined in halves: it has no other half.
    const fn is_left_over(self, count: usize) -> bool {
        self.rank < usize::BITS
            && (count >> self.rank) & 1 == 1
            && self.index + 1 == count >> self.rank
    }

    /// Whether `tail` is everything after `self` and the two are joined
    /// next when what is left over is joined from the last action down.
    const fn folds_with(self, tail: Self, count: usize) -> bool {
        self.is_left_over(count)
            && (self.index + 1) << self.rank == tail.start()
            && (tail.rank == TAIL
                || (tail.is_left_over(count) && (tail.index + 1) << tail.rank == count))
    }

    /// The block of `self` and `right`, which are two halves or a left-over
    /// block and everything after it, joined into `union`.
    const fn merged(self, right: Self, union: u32) -> Self {
        if self.pairs_with(right) {
            self.joined(union)
        } else {
            Self {
                union,
                rank: TAIL,
                index: self.start(),
            }
        }
    }

    /// The block of two halves that have been joined into `union`.
    const fn joined(self, union: u32) -> Self {
        Self {
            union,
            rank: self.rank + 1,
            index: self.index / 2,
        }
    }

    /// The blocks to join now among `blocks` of an image of `count` actions,
    /// which are in the order of their actions, and the other blocks: every
    /// pair of halves, and the last two blocks once they are left over. The
    /// left-over blocks are a chain of joins that one thread makes at the
    /// end; here it advances while the halves before it are still joined.
    fn pair_up(blocks: &[Self], count: usize) -> (Vec<(Self, Self)>, Vec<Self>) {
        let (mut pairs, mut single) = (Vec::new(), Vec::new());
        let mut halves = blocks;
        if let [rest @ .., left, tail] = blocks
            && left.folds_with(*tail, count)
        {
            pairs.push((*left, *tail));
            halves = rest;
        }
        let mut halves = halves.iter().copied().peekable();
        while let Some(left) = halves.next() {
            match halves.next_if(|&right| left.pairs_with(right)) {
                Some(right) => pairs.push((left, right)),
                None => single.push(left),
            }
        }
        (pairs, single)
    }
}

/// What an image thread does in one round.
#[derive(Default)]
struct Round {
    /// The actions whose images it computes.
    mine: Vec<usize>,
    /// The blocks it joins after that, two by two.
    joins: Vec<(Block, Block)>,
}

/// What an image thread hands back when it stops.
struct Worked {
    /// The blocks it made, and those it was given and did not join.
    blocks: Vec<Block>,
    /// The actions it finished in this round and the steps each took.
    finished: Vec<(usize, u64)>,
    /// Why it stopped early, if an operation failed.
    abort: Option<Abort>,
}

impl Run<Shared<'_>> {
    fn or(&mut self, f: u32, g: u32) -> Result<u32, Abort> {
        Ok(self.execute(Task::And(f ^ 1, g ^ 1))? ^ 1)
    }

    fn image_of(&mut self, states: u32, job: &Job) -> Result<u32, Abort> {
        let mut image = self.execute(Task::And(states, job.guard))?;
        for part in &job.parts {
            image = self.product_renamed(image, part.relation, part.cube, part.id, &part.target)?;
        }
        Ok(image)
    }

    /// The images of `mine`, as blocks. Stops early when another thread asks
    /// for a collection. The blocks made before a failure stay in `blocks`.
    fn images(
        &mut self,
        states: u32,
        jobs: &[Job],
        mine: &[usize],
        gc_trigger: usize,
        blocks: &mut Vec<Block>,
        finished: &mut Vec<(usize, u64)>,
    ) -> Result<(), Abort> {
        for &action in mine {
            let store = self.home.store;
            if store.pause.load(Relaxed) {
                break;
            }
            // Stop for a collection, or for a larger unique table once the
            // buckets hold two nodes each.
            let in_use = store.in_use.load(Relaxed);
            if in_use >= gc_trigger || in_use > 2 * store.buckets.len() {
                store.pause.store(true, Relaxed);
                break;
            }
            let before = self.st.ticks;
            let union = self.image_of(states, &jobs[action])?;
            blocks.push(Block {
                union,
                rank: 0,
                index: action,
            });
            // Join halves while the last two blocks are a pair.
            let mut joined = Ok(());
            while let [.., left, right] = blocks[..]
                && left.pairs_with(right)
            {
                match self.or(left.union, right.union) {
                    Ok(union) => {
                        blocks.truncate(blocks.len() - 2);
                        blocks.push(left.joined(union));
                    }
                    Err(abort) => {
                        joined = Err(abort);
                        break;
                    }
                }
            }
            finished.push((action, self.st.ticks.wrapping_sub(before)));
            joined?;
        }
        Ok(())
    }

    /// One round of an image thread.
    fn work(&mut self, states: u32, jobs: &[Job], round: &Round, gc_trigger: usize) -> Worked {
        let (mut blocks, mut finished) = (Vec::new(), Vec::new());
        let mut abort = self
            .images(
                states,
                jobs,
                &round.mine,
                gc_trigger,
                &mut blocks,
                &mut finished,
            )
            .err();
        for &(left, right) in &round.joins {
            match abort.is_none().then(|| self.or(left.union, right.union)) {
                Some(Ok(union)) => blocks.push(left.merged(right, union)),
                Some(Err(failed)) => {
                    abort = Some(failed);
                    blocks.extend([left, right]);
                }
                None => blocks.extend([left, right]),
            }
        }
        self.home.report(&mut self.st);
        self.home.store.release(&mut self.st);
        if abort.is_some() {
            self.home.store.pause.store(true, Relaxed);
        }
        Worked {
            blocks,
            finished,
            abort,
        }
    }
}

/// The engine of a manager: on the plain store until an image first asks for
/// more than one thread, on the shared store from then on.
enum Engines {
    Plain(Engine<Single>),
    Shared(Engine<Alone>),
}

/// The same expression on whichever engine the manager has.
macro_rules! on_engine {
    ($engines:expr, $engine:ident => $body:expr) => {
        match $engines {
            Engines::Plain($engine) => $body,
            Engines::Shared($engine) => $body,
        }
    };
}

impl Engines {
    /// Tasks the engine's own interpreter has run.
    fn steps(&self) -> u64 {
        on_engine!(self, engine => engine.run.st.ticks)
    }

    fn in_use(&self) -> usize {
        on_engine!(self, engine => engine.in_use())
    }

    fn budget(&self) -> usize {
        on_engine!(self, engine => engine.run.home.arena().budget())
    }

    fn due(&self) -> bool {
        on_engine!(self, engine => engine.due())
    }

    fn collect(&mut self, roots: &Roots) {
        on_engine!(self, engine => engine.collect(roots));
    }

    fn fresh_id(&mut self) -> (u32, bool) {
        on_engine!(self, engine => engine.fresh_id())
    }
}

impl Dag for Engines {
    type Edge = u32;

    fn key(&self, edge: u32) -> u64 {
        u64::from(edge)
    }

    fn is_complemented(&self, edge: u32) -> bool {
        edge & 1 == 1
    }

    fn regular(&self, edge: u32) -> u32 {
        edge & !1
    }

    fn expand(&self, edge: u32) -> Option<(u32, u32, u32)> {
        let node = on_engine!(self, engine => engine.run.home.arena().rec(edge >> 1));
        (node.var != TERMINAL).then(|| {
            let complement = edge & 1;
            (node.var, node.low ^ complement, node.high ^ complement)
        })
    }
}

/// Run one operation of `$manager` between two safe points: `$body` computes
/// an edge with the interpreter `$run`. Garbage is collected before it when
/// enough has accumulated, and once more, with a single retry, if it runs
/// into the node budget.
macro_rules! operate {
    ($manager:expr, |$run:ident| $body:expr) => {{
        let manager = &mut *$manager;
        if manager.engine.due() {
            manager.engine.collect(&manager.roots);
        }
        let mut retried = false;
        let outcome = loop {
            let outcome: Result<u32, Abort> = on_engine!(&mut manager.engine, engine => {
                let $run = &mut engine.run;
                $body
            });
            if matches!(outcome, Err(Abort::Budget | Abort::Crowded)) && !retried {
                retried = true;
                let before = manager.engine.in_use();
                manager.engine.collect(&manager.roots);
                // A collection always makes room in a crowded arena.
                if manager.engine.in_use() < before || matches!(outcome, Err(Abort::Crowded)) {
                    continue;
                }
            }
            break outcome;
        };
        manager.finish(outcome)
    }};
}

/// External references per node index: the roots of garbage collection.
#[derive(Default)]
struct Roots(Mutex<IdMap<u32, u32>>);

impl Roots {
    fn lock(&self) -> std::sync::MutexGuard<'_, IdMap<u32, u32>> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn retain(&self, edge: u32) {
        if edge > FALSE {
            *self.lock().entry(edge >> 1).or_insert(0) += 1;
        }
    }

    fn release(&self, edge: u32) {
        if edge > FALSE {
            let mut roots = self.lock();
            if let Some(count) = roots.get_mut(&(edge >> 1)) {
                *count -= 1;
                if *count == 0 {
                    roots.remove(&(edge >> 1));
                }
            }
        }
    }
}

/// A function of a [`NativeManager`].
///
/// Cloning and dropping a handle only adjust a reference count. Handles of
/// the same manager are equal exactly when their functions are.
///
/// ```
/// use dive_bdd::{BddManager, Config, NativeManager, Var};
///
/// # fn main() -> Result<(), dive_bdd::BddError> {
/// let mut m = NativeManager::from_order(["a", "b"], Config::default())?;
/// let (a, b) = (m.var(Var::new(0))?, m.var(Var::new(1))?);
/// let left = m.and(&a, &b)?;
/// let right = m.and(&b, &a)?;
/// assert_eq!(left, right);
/// # Ok(())
/// # }
/// ```
pub struct NativeBdd {
    edge: u32,
    roots: Arc<Roots>,
}

impl NativeBdd {
    fn new(edge: u32, roots: &Arc<Roots>) -> Self {
        roots.retain(edge);
        Self {
            edge,
            roots: Arc::clone(roots),
        }
    }
}

impl Clone for NativeBdd {
    fn clone(&self) -> Self {
        Self::new(self.edge, &self.roots)
    }
}

impl Drop for NativeBdd {
    fn drop(&mut self) {
        self.roots.release(self.edge);
    }
}

impl PartialEq for NativeBdd {
    fn eq(&self, other: &Self) -> bool {
        self.edge == other.edge && Arc::ptr_eq(&self.roots, &other.roots)
    }
}

impl Eq for NativeBdd {}

impl Hash for NativeBdd {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.edge.hash(state);
    }
}

impl fmt::Debug for NativeBdd {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sign = if self.edge & 1 == 1 { "~" } else { "" };
        write!(f, "NativeBdd({sign}{})", self.edge >> 1)
    }
}

/// The in-house BDD manager.
///
/// ```
/// use dive_bdd::{BddManager, Config, NativeManager, Var};
///
/// # fn main() -> Result<(), dive_bdd::BddError> {
/// let mut m = NativeManager::from_order(["a", "b", "c"], Config::default())?;
/// let (a, c) = (m.var(Var::new(0))?, m.var(Var::new(2))?);
/// let f = m.xor(&a, &c)?;
/// assert_eq!(m.support(&f)?, vec![Var::new(0), Var::new(2)]);
/// assert_eq!(m.sat_count(&f, &[Var::new(0), Var::new(1), Var::new(2)])?, 4u32.into());
/// # Ok(())
/// # }
/// ```
pub struct NativeManager {
    engine: Engines,
    roots: Arc<Roots>,
    names: Vec<String>,
    by_name: HashMap<String, Var>,
    /// Quantification cubes by sorted level list. Holding them keeps the
    /// computed results that mention them across collections.
    cubes: HashMap<Vec<u32>, NativeBdd>,
    /// While an image on several threads runs: the keys of the cubes it
    /// has added to `cubes`.
    new_cubes: Option<Vec<Vec<u32>>>,
    /// Cache tags of renamings by sorted pair list, so that a renaming
    /// repeated on every image reuses its earlier results.
    renames: HashMap<Vec<(u32, u32)>, u32>,
    deal: Option<Deal>,
    /// `Config::image_thread_steps`.
    thread_steps: Option<u64>,
}

impl fmt::Debug for NativeManager {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NativeManager")
            .field("vars", &self.names.len())
            .field("stats", &self.stats())
            .finish_non_exhaustive()
    }
}

impl NativeManager {
    fn edge(&self, f: &NativeBdd) -> Result<u32, BddError> {
        if Arc::ptr_eq(&self.roots, &f.roots) {
            Ok(f.edge)
        } else {
            Err(BddError::ForeignHandle)
        }
    }

    fn level(&self, var: Var) -> Result<u32, BddError> {
        if ix(var.index()) < self.names.len() {
            Ok(var.index())
        } else {
            Err(BddError::UnknownVariable(var))
        }
    }

    fn error(&self, abort: Abort) -> BddError {
        match abort {
            Abort::Budget | Abort::Crowded => BddError::NodeBudgetExceeded {
                budget: self.engine.budget(),
            },
            Abort::Canceled => BddError::Canceled,
            Abort::Unordered => BddError::Internal("unordered rename not retried"),
            Abort::Internal(reason) => BddError::Internal(reason),
        }
    }

    /// The handle of an operation's result, or its error.
    fn finish(&self, outcome: Result<u32, Abort>) -> Result<NativeBdd, BddError> {
        match outcome {
            Ok(edge) => Ok(NativeBdd::new(edge, &self.roots)),
            Err(abort) => Err(self.error(abort)),
        }
    }

    /// The engine on the store that image threads share: the plain store is
    /// moved over the first time.
    fn shared(&mut self) -> Result<&mut Engine<Alone>, BddError> {
        if let Engines::Plain(engine) = &mut self.engine {
            let shared = engine.share();
            self.engine = Engines::Shared(shared);
        }
        match &mut self.engine {
            Engines::Shared(engine) => Ok(engine),
            Engines::Plain(_) => Err(BddError::Internal("no shared store")),
        }
    }

    /// A cache tag for a new substitution.
    fn fresh_id(&mut self) -> u32 {
        let (id, wrapped) = self.engine.fresh_id();
        if wrapped {
            self.renames.clear();
        }
        id
    }

    /// Backward image composes each new frontier with the same edge
    /// substitutions. Share computed results only for an exact match.
    fn composition_id(&mut self, replacement: &HashMap<u32, u32>) -> u32 {
        if replacement.len() > MAX_COMPOSITION_WIDTH {
            return self.fresh_id();
        }
        let mut pairs: Vec<_> = replacement
            .iter()
            .map(|(&var, &edge)| (var, edge))
            .collect();
        pairs.sort_unstable();
        if let Some(&id) = on_engine!(&self.engine, e => e.compositions.get(&pairs)) {
            return id;
        }
        let id = self.fresh_id();
        on_engine!(&mut self.engine, e => {
            if e.compositions.len() >= MAX_COMPOSITIONS {
                e.compositions.clear();
            }
            e.compositions.insert(pairs, id);
        });
        id
    }

    /// The sorted level pairs of a renaming and its cache tag. A renaming
    /// repeated on every image keeps its tag and so reuses earlier results.
    fn renaming(&mut self, pairs: &[(Var, Var)]) -> Result<(u32, Vec<(u32, u32)>), BddError> {
        let mut target = pairs
            .iter()
            .map(|&(from, to)| Ok((self.level(from)?, self.level(to)?)))
            .collect::<Result<Vec<_>, BddError>>()?;
        target.sort_unstable();
        if let Some(pair) = target.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            return Err(BddError::DuplicateVariable(
                self.names[ix(pair[0].0)].clone(),
            ));
        }
        let id = if let Some(&id) = self.renames.get(&target) {
            id
        } else {
            let id = self.fresh_id();
            if self.renames.len() >= MAX_CUBES {
                self.renames.clear();
            }
            self.renames.insert(target.clone(), id);
            id
        };
        Ok((id, target))
    }

    /// `rename(and_exists(f, g, vars), pairs)` in one pass.
    fn and_exists_rename(
        &mut self,
        f: &NativeBdd,
        g: &NativeBdd,
        vars: &[Var],
        pairs: &[(Var, Var)],
    ) -> Result<NativeBdd, BddError> {
        let (f, g) = (self.edge(f)?, self.edge(g)?);
        let cube = self.var_set(vars)?;
        let (id, target) = self.renaming(pairs)?;
        operate!(self, |engine| engine
            .product_renamed(f, g, cube, id, &target))
    }

    /// The image of `states` under `actions`, on this thread.
    fn image_here(
        &mut self,
        states: &NativeBdd,
        actions: &[ImageAction<NativeBdd>],
    ) -> Result<NativeBdd, BddError> {
        let mut union = Union::default();
        for action in actions {
            let mut image = self.and(states, &action.guard)?;
            for part in &action.parts {
                image =
                    self.and_exists_rename(&image, &part.relation, &part.quantify, &part.rename)?;
            }
            union.push(self, image)?;
        }
        union.finish(self)
    }

    /// The number of threads the next image of `deal` is worth, going by
    /// its last one.
    fn worth(&self, deal: &Deal) -> usize {
        let (each, first) = match self.thread_steps {
            Some(steps) => (steps, steps),
            None => (THREAD_STEPS, SHARE_STEPS),
        };
        if matches!(self.engine, Engines::Plain(_)) && deal.last < first {
            return 1;
        }
        deal.last.checked_div(each).map_or(usize::MAX, |threads| {
            usize::try_from(threads).unwrap_or(usize::MAX)
        })
    }

    /// `image_here`, measuring each action for the deal.
    fn image_counted(
        &mut self,
        states: &NativeBdd,
        actions: &[ImageAction<NativeBdd>],
        deal: &mut Deal,
    ) -> Result<NativeBdd, BddError> {
        let mut union = Union::default();
        let mut spent = Vec::with_capacity(actions.len());
        for action in actions {
            let before = self.engine.steps();
            let mut image = self.and(states, &action.guard)?;
            for part in &action.parts {
                image =
                    self.and_exists_rename(&image, &part.relation, &part.quantify, &part.rename)?;
            }
            spent.push(self.engine.steps().wrapping_sub(before));
            union.push(self, image)?;
        }
        deal.record(&spent);
        union.finish(self)
    }

    /// Everything that identifies `actions`: edges, variables and shape.
    fn signature(&self, actions: &[ImageAction<NativeBdd>]) -> Result<Vec<u32>, BddError> {
        let mut signature = Vec::new();
        for action in actions {
            signature.push(self.edge(&action.guard)?);
            for part in &action.parts {
                signature.push(self.edge(&part.relation)?);
                signature.extend(part.quantify.iter().map(|var| var.index()));
                signature.push(u32::MAX);
                signature.extend(part.rename.iter().flat_map(|(a, b)| [a.index(), b.index()]));
                signature.push(u32::MAX);
            }
            signature.push(u32::MAX - 1);
        }
        Ok(signature)
    }

    /// The actions as edges, cubes and renamings, with handles that keep the
    /// cubes alive.
    fn jobs(
        &mut self,
        actions: &[ImageAction<NativeBdd>],
    ) -> Result<(Vec<Job>, Vec<NativeBdd>), BddError> {
        let mut jobs = Vec::with_capacity(actions.len());
        let mut held = Vec::new();
        for action in actions {
            let mut parts = Vec::with_capacity(action.parts.len());
            for part in &action.parts {
                let cube = self.var_set(&part.quantify)?;
                held.push(NativeBdd::new(cube, &self.roots));
                let (id, target) = self.renaming(&part.rename)?;
                parts.push(JobPart {
                    relation: self.edge(&part.relation)?,
                    cube,
                    id,
                    target,
                });
            }
            jobs.push(Job {
                guard: self.edge(&action.guard)?,
                parts,
            });
        }
        Ok((jobs, held))
    }

    /// Join the blocks of an image on the threads, until one is left. Stops
    /// when a join runs into the node budget; the caller joins what is left.
    fn merge(
        &mut self,
        source: u32,
        jobs: &[Job],
        threads: usize,
        blocks: &mut Vec<(Block, NativeBdd)>,
    ) -> Result<(), BddError> {
        loop {
            blocks.sort_by_key(|(block, _)| block.start());
            let sorted: Vec<Block> = blocks.iter().map(|(block, _)| *block).collect();
            let (pairs, mut kept) = Block::pair_up(&sorted, jobs.len());
            if pairs.is_empty() {
                return Ok(());
            }
            let mut rounds: Vec<Round> = (0..threads).map(|_| Round::default()).collect();
            for (pair, halves) in pairs.into_iter().enumerate() {
                rounds[pair % threads].joins.push(halves);
            }
            if self.engine.due() {
                self.engine.collect(&self.roots);
            }
            let worked = self.shared()?.round(source, jobs, &rounds);
            let mut stopped = false;
            for worked in worked {
                let worked = worked?;
                kept.extend(worked.blocks);
                match worked.abort {
                    None => {}
                    Some(Abort::Budget | Abort::Crowded) => stopped = true,
                    Some(abort) => return Err(self.error(abort)),
                }
            }
            // The handles of the round's operands are dropped only now that
            // its results have theirs.
            *blocks = kept
                .into_iter()
                .map(|block| (block, NativeBdd::new(block.union, &self.roots)))
                .collect();
            if stopped {
                return Ok(());
            }
        }
    }

    /// The image of `states` under `actions` on `threads` threads that share
    /// the node store and the computed cache.
    ///
    /// Each thread computes the images of a run of neighboring actions with
    /// its own interpreter and joins them into blocks. Garbage is collected
    /// between rounds: a thread that sees the node count pass the trigger,
    /// or runs into the budget, asks the others to stop after their current
    /// action. The function computed does not depend on which thread owns
    /// which action.
    ///
    /// A budget error means only that the threads together did not fit: the
    /// threads' blocks are live at once, which one thread's are not.
    fn image_shared(
        &mut self,
        states: &NativeBdd,
        actions: &[ImageAction<NativeBdd>],
        threads: usize,
        deal: &mut Deal,
    ) -> Result<NativeBdd, BddError> {
        let owner = deal.owners(threads);
        let source = self.edge(states)?;
        let (jobs, _cubes) = self.jobs(actions)?;
        let var_count = self.names.len();
        let engine = self.shared()?;
        let cancel = engine.run.st.cancel.clone();
        let home = &mut engine.run.home;
        let wanted = threaded_cache_slots(home.planned_cache, threads, home.store.budget);
        home.max_cache = home.max_cache.max(wanted);
        engine
            .workers
            .resize_with(threads, || Local::new(var_count, cancel.clone()));

        let mut done = vec![false; actions.len()];
        let mut spent = vec![0; actions.len()];
        // The blocks made so far, rooted across collections.
        let mut blocks: Vec<(Block, NativeBdd)> = Vec::new();
        while done.iter().any(|done| !done) {
            if self.engine.due() {
                self.engine.collect(&self.roots);
            }
            let rounds: Vec<Round> = (0..threads)
                .map(|thread| Round {
                    mine: (0..jobs.len())
                        .filter(|&action| owner[action] == thread && !done[action])
                        .collect(),
                    joins: Vec::new(),
                })
                .collect();
            let worked = self.shared()?.round(source, &jobs, &rounds);

            let mut progressed = false;
            let mut failure = None;
            for worked in worked {
                let worked = worked?;
                for block in worked.blocks {
                    blocks.push((block, NativeBdd::new(block.union, &self.roots)));
                }
                for (action, steps) in worked.finished {
                    done[action] = true;
                    spent[action] = steps;
                    progressed = true;
                }
                failure = failure.or(worked.abort);
            }
            match failure {
                None | Some(Abort::Budget | Abort::Crowded) => {
                    if failure.is_some() {
                        self.engine.collect(&self.roots);
                    }
                    if !progressed {
                        // A round that finishes no action must not be
                        // followed by another like it. Either the threads'
                        // garbage does not fit together, or the manager is
                        // so full that every thread stopped for a collection
                        // before its first action. The caller computes the
                        // image on one thread instead.
                        return Err(self.error(Abort::Budget));
                    }
                }
                Some(abort) => return Err(self.error(abort)),
            }
        }
        deal.record(&spent);
        self.merge(source, &jobs, threads, &mut blocks)?;
        // One block, unless a join ran into the budget.
        blocks.sort_by_key(|(block, _)| block.start());
        let mut union = self.constant(false);
        while let Some((_, block)) = blocks.pop() {
            union = self.or(&block, &union)?;
        }
        Ok(union)
    }

    /// The positive cube of `vars`, as an edge that stays rooted.
    fn var_set(&mut self, vars: &[Var]) -> Result<u32, BddError> {
        let mut levels = vars
            .iter()
            .map(|&var| self.level(var))
            .collect::<Result<Vec<_>, _>>()?;
        levels.sort_unstable();
        levels.dedup();
        if let Some(cube) = self.cubes.get(&levels) {
            return Ok(cube.edge);
        }
        if self.cubes.len() >= MAX_CUBES {
            self.cubes.clear();
        }
        let cube = operate!(self, |engine| positive_cube(engine, &levels))?;
        let edge = cube.edge;
        if let Some(new) = &mut self.new_cubes {
            new.push(levels.clone());
        }
        self.cubes.insert(levels, cube);
        Ok(edge)
    }
}

/// The positive cube of sorted, distinct `levels`.
fn positive_cube<H: Home>(engine: &mut Run<H>, levels: &[u32]) -> Result<u32, Abort> {
    levels
        .iter()
        .rev()
        .try_fold(TRUE, |rest, &level| engine.make(level, FALSE, rest))
}

impl BddManager for NativeManager {
    type Bdd = NativeBdd;

    fn from_order<I, S>(names: I, config: Config) -> Result<Self, BddError>
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let names: Vec<String> = names.into_iter().map(Into::into).collect();
        if names.len() > MAX_VARS {
            return Err(BddError::TooManyVariables);
        }
        let mut by_name = HashMap::with_capacity(names.len());
        for (index, name) in names.iter().enumerate() {
            let var = Var::new(u32::try_from(index).map_err(|_| BddError::TooManyVariables)?);
            if by_name.insert(name.clone(), var).is_some() {
                return Err(BddError::DuplicateVariable(name.clone()));
            }
        }
        Ok(Self {
            engine: Engines::Plain(Engine::new(names.len(), &config)),
            roots: Arc::new(Roots::default()),
            names,
            by_name,
            cubes: HashMap::new(),
            new_cubes: None,
            renames: HashMap::new(),
            deal: None,
            thread_steps: config.image_thread_steps,
        })
    }

    fn var_count(&self) -> usize {
        self.names.len()
    }

    fn var_name(&self, var: Var) -> Option<&str> {
        self.names.get(ix(var.index())).map(String::as_str)
    }

    fn var_by_name(&self, name: &str) -> Option<Var> {
        self.by_name.get(name).copied()
    }

    fn constant(&self, value: bool) -> NativeBdd {
        NativeBdd::new(if value { TRUE } else { FALSE }, &self.roots)
    }

    fn is_true(&self, f: &NativeBdd) -> bool {
        f.edge == TRUE
    }

    fn is_false(&self, f: &NativeBdd) -> bool {
        f.edge == FALSE
    }

    fn var(&mut self, var: Var) -> Result<NativeBdd, BddError> {
        let level = self.level(var)?;
        operate!(self, |engine| engine.make(level, FALSE, TRUE))
    }

    fn not(&mut self, f: &NativeBdd) -> Result<NativeBdd, BddError> {
        Ok(NativeBdd::new(self.edge(f)? ^ 1, &self.roots))
    }

    fn and(&mut self, f: &NativeBdd, g: &NativeBdd) -> Result<NativeBdd, BddError> {
        let (f, g) = (self.edge(f)?, self.edge(g)?);
        operate!(self, |engine| engine.execute(Task::And(f, g)))
    }

    fn or(&mut self, f: &NativeBdd, g: &NativeBdd) -> Result<NativeBdd, BddError> {
        let (f, g) = (self.edge(f)?, self.edge(g)?);
        operate!(self, |engine| engine
            .execute(Task::And(f ^ 1, g ^ 1))
            .map(|edge| edge ^ 1))
    }

    fn xor(&mut self, f: &NativeBdd, g: &NativeBdd) -> Result<NativeBdd, BddError> {
        let (f, g) = (self.edge(f)?, self.edge(g)?);
        operate!(self, |engine| engine.execute(Task::Xor(f, g)))
    }

    fn equiv(&mut self, f: &NativeBdd, g: &NativeBdd) -> Result<NativeBdd, BddError> {
        let (f, g) = (self.edge(f)?, self.edge(g)?);
        operate!(self, |engine| engine.execute(Task::Xor(f, g ^ 1)))
    }

    fn ite(&mut self, f: &NativeBdd, g: &NativeBdd, h: &NativeBdd) -> Result<NativeBdd, BddError> {
        let (f, g, h) = (self.edge(f)?, self.edge(g)?, self.edge(h)?);
        operate!(self, |engine| engine.execute(Task::Ite(f, g, h)))
    }

    fn exist(&mut self, f: &NativeBdd, vars: &[Var]) -> Result<NativeBdd, BddError> {
        let f = self.edge(f)?;
        let cube = self.var_set(vars)?;
        operate!(self, |engine| engine.execute(Task::Exist(f, cube)))
    }

    fn and_exists(
        &mut self,
        f: &NativeBdd,
        g: &NativeBdd,
        vars: &[Var],
    ) -> Result<NativeBdd, BddError> {
        let (f, g) = (self.edge(f)?, self.edge(g)?);
        let cube = self.var_set(vars)?;
        operate!(self, |engine| engine.execute(Task::AndExists(f, g, cube)))
    }

    fn rename(&mut self, f: &NativeBdd, pairs: &[(Var, Var)]) -> Result<NativeBdd, BddError> {
        let f = self.edge(f)?;
        let (id, target) = self.renaming(pairs)?;
        operate!(self, |engine| engine.rename(f, id, &target))
    }

    fn compose(
        &mut self,
        f: &NativeBdd,
        substitution: &[(Var, NativeBdd)],
    ) -> Result<NativeBdd, BddError> {
        let f = self.edge(f)?;
        let mut replacement = HashMap::with_capacity(substitution.len());
        for (var, function) in substitution {
            let level = self.level(*var)?;
            if replacement.insert(level, self.edge(function)?).is_some() {
                return Err(BddError::DuplicateVariable(self.names[ix(level)].clone()));
            }
        }
        let id = self.composition_id(&replacement);
        operate!(self, |engine| {
            engine.begin_substitution(id);
            for (&level, &edge) in &replacement {
                engine.st.table[ix(level)] = edge;
                engine.st.table_max = engine.st.table_max.max(level);
            }
            engine.execute(Task::Compose(f))
        })
    }

    fn cube(&mut self, literals: &[(Var, bool)]) -> Result<NativeBdd, BddError> {
        let mut sorted = literals
            .iter()
            .map(|&(var, value)| Ok((self.level(var)?, value)))
            .collect::<Result<Vec<_>, BddError>>()?;
        sorted.sort_unstable();
        sorted.dedup();
        if sorted.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Ok(self.constant(false));
        }
        operate!(self, |engine| {
            sorted.iter().rev().try_fold(TRUE, |rest, &(level, value)| {
                if value {
                    engine.make(level, FALSE, rest)
                } else {
                    engine.make(level, rest, FALSE)
                }
            })
        })
    }

    fn node(&self, f: &NativeBdd) -> Result<BddNode<NativeBdd>, BddError> {
        let edge = self.edge(f)?;
        Ok(match self.engine.expand(edge) {
            None => BddNode::Terminal(edge == TRUE),
            Some((var, low, high)) => BddNode::Inner {
                var: Var::new(var),
                low: NativeBdd::new(low, &self.roots),
                high: NativeBdd::new(high, &self.roots),
            },
        })
    }

    fn is_complemented(&self, f: &NativeBdd) -> Result<bool, BddError> {
        Ok(self.edge(f)? & 1 == 1)
    }

    fn support(&self, f: &NativeBdd) -> Result<Vec<Var>, BddError> {
        let vars = dag::support(&self.engine, self.edge(f)?);
        Ok(vars.into_iter().map(Var::new).collect())
    }

    fn dag_size(&self, f: &NativeBdd) -> Result<usize, BddError> {
        Ok(dag::dag_size(&self.engine, self.edge(f)?))
    }

    fn dag_size_within(&self, f: &NativeBdd, limit: usize) -> Result<Option<usize>, BddError> {
        Ok(dag::dag_size_within(&self.engine, self.edge(f)?, limit))
    }

    fn sat_count(&self, f: &NativeBdd, vars: &[Var]) -> Result<BigUint, BddError> {
        let (table, width) = dag::positions(vars, self.names.len())?;
        dag::sat_count(&self.engine, self.edge(f)?, &table, width)
    }

    fn export_nodes(&self, bits: &[Var], roots: &[&NativeBdd]) -> Result<PredicateNodes, BddError> {
        let positions = dag::bit_table(bits, self.names.len())?;
        let edges = roots
            .iter()
            .map(|root| self.edge(root))
            .collect::<Result<Vec<_>, _>>()?;
        dag::export(&self.engine, &edges, &positions)
    }

    fn image(
        &mut self,
        states: &NativeBdd,
        actions: &[ImageAction<NativeBdd>],
        threads: usize,
    ) -> Result<NativeBdd, BddError> {
        if threads.min(actions.len()) < 2 {
            return self.image_here(states, actions);
        }
        let signature = self.signature(actions)?;
        let mut deal = match self.deal.take() {
            Some(deal) if deal.signature == signature => deal,
            _ => Deal::new(signature, actions.len()),
        };
        // A thread is started for its share of an image that is large
        // enough, going by the last one of the same actions: their first
        // image runs on the calling thread alone.
        let threads = threads
            .min(actions.len())
            .min(MAX_IMAGE_THREADS)
            .min(self.worth(&deal));
        let outcome = if threads > 1 {
            self.new_cubes = Some(Vec::new());
            let outcome = self.image_shared(states, actions, threads, &mut deal);
            let new_cubes = self.new_cubes.take().unwrap_or_default();
            match outcome {
                // The threads hold their partial unions at once and every
                // quantification cube from the start, which one thread does
                // not, so when they run out of budget this thread starts
                // again from what it would have had: without the cubes this
                // image added, and after a collection. The computed cache
                // is the one the threads left, so near the budget the
                // retry can still run out where a one-thread manager fits.
                Err(BddError::NodeBudgetExceeded { .. }) => {
                    for levels in &new_cubes {
                        self.cubes.remove(levels);
                    }
                    self.engine.collect(&self.roots);
                    self.image_counted(states, actions, &mut deal)
                }
                outcome => outcome,
            }
        } else {
            self.image_counted(states, actions, &mut deal)
        };
        self.deal = Some(deal);
        outcome
    }

    fn stats(&self) -> Stats {
        Stats {
            nodes: self.engine.in_use(),
            peak_nodes: on_engine!(&self.engine, engine => engine.run.home.arena().peak()),
            gc_runs: on_engine!(&self.engine, engine => engine.gc_runs),
        }
    }

    fn collect_garbage(&mut self) {
        self.engine.collect(&self.roots);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::sync::Barrier;

    use super::*;
    use crate::{ImagePart, PredicateNodes};

    const THREADS: usize = 8;
    const LAYERS: u32 = 24;
    const WIDTH: usize = 2_000;

    /// The edges one thread got, by layer and key.
    type Made = Result<Vec<Vec<u32>>, Abort>;

    /// One thread's part of the stress tests: every node of a layered family,
    /// each layer in an order of the thread's own. Node `key` of a layer has
    /// two children picked from the layer below by a fixed hash, so every
    /// thread asks for the same nodes. Returns the edges by layer and key.
    fn layers(run: &mut Run<Shared<'_>>, thread: usize) -> Made {
        let mut made: Vec<Vec<u32>> = Vec::new();
        let mut below = vec![TRUE, FALSE];
        for var in (0..LAYERS).rev() {
            let mut layer = vec![TRUE; WIDTH];
            for step in 0..WIDTH {
                let key = (step + thread * (WIDTH / THREADS)) % WIDTH;
                let hash = hash3(var, u32::try_from(key).unwrap_or(0), 7);
                let low = below[slot(hash, usize::MAX) % below.len()];
                let high = below[slot(hash >> 20, usize::MAX) % below.len()];
                layer[key] = run.make(var, low, high)?;
            }
            below.clone_from(&layer);
            below.extend([TRUE, FALSE]);
            made.push(layer);
        }
        Ok(made)
    }

    /// Eight threads insert the family at once into a store with `budget`.
    /// Checks the store afterwards: no node is in the arena twice, every node
    /// is in its bucket once, and the count is exact and never passed the
    /// budget. Returns what each thread got and the number of nodes.
    fn insert_together(budget: usize) -> (Vec<Made>, usize) {
        let mut store = Store::new(budget);
        // Few buckets: long chains and many threads on each head.
        store.rebuild_buckets(1 << 8);
        let store = &store;
        let cache: Vec<Slot> = (0..1 << MIN_CACHE_LOG2).map(|_| Slot::default()).collect();
        let cache = &cache[..];
        let barrier = &Barrier::new(THREADS);
        let made = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..THREADS)
                .map(|thread| {
                    scope.spawn(move || {
                        let mut run = Run {
                            home: Shared { store, cache },
                            st: Local::new(ix(LAYERS), None),
                        };
                        barrier.wait();
                        let made = layers(&mut run, thread);
                        run.home.report(&mut run.st);
                        store.release(&mut run.st);
                        made
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|handle| {
                    handle
                        .join()
                        .unwrap_or(Err(Abort::Internal("thread panicked")))
                })
                .collect()
        });

        let mut nodes = HashSet::new();
        for index in 1..store.bump.load(Relaxed) {
            let node = store.rec(index);
            if node.var != FREE {
                assert!(
                    nodes.insert((node.var, node.low, node.high)),
                    "node {index} is in the arena twice"
                );
            }
        }
        let mut linked = 0;
        for (at, bucket) in store.buckets.iter().enumerate() {
            let mut index = bucket.load(Relaxed);
            while index != 0 {
                let node = store.rec(index);
                let hash = hash3(node.var, node.low, node.high);
                assert_eq!(slot(hash, store.buckets.len() - 1), at);
                assert!(nodes.contains(&(node.var, node.low, node.high)));
                linked += 1;
                index = store.node(index).next.load(Relaxed);
            }
        }
        assert_eq!(linked, nodes.len());
        assert_eq!(store.in_use.load(Relaxed), nodes.len());
        assert!(store.peak.load(Relaxed) <= budget);
        (made, nodes.len())
    }

    /// Threads that insert the same nodes at once get one index per
    /// `(variable, low, high)`, and the unique table holds each node once.
    #[test]
    fn concurrent_inserts_are_canonical() -> Result<(), Abort> {
        for _ in 0..8 {
            let (made, nodes) = insert_together(1 << 20);
            let made = made.into_iter().collect::<Result<Vec<_>, _>>()?;
            for other in &made[1..] {
                assert_eq!(other, &made[0], "two threads disagree on an edge");
            }
            // The family is large enough to mean something.
            assert!(nodes > 10 * WIDTH, "{nodes} nodes");
        }
        Ok(())
    }

    /// Threads that run out of budget together stop with the table intact
    /// and never hold more nodes than the budget between them.
    #[test]
    fn concurrent_inserts_respect_the_budget() {
        for budget in [1_000, 5 * WIDTH] {
            for _ in 0..4 {
                let (made, nodes) = insert_together(budget);
                assert!(made.iter().all(|made| matches!(made, Err(Abort::Budget))));
                assert!(nodes <= budget);
                assert!(nodes > budget / 2, "{nodes} nodes of {budget}");
            }
        }
    }

    /// The result the cache tests keep for an entry.
    fn result_of(ab: u64, cop: u64) -> u32 {
        low_half(hash3(low_half(ab), low_half(ab >> 32), low_half(cop)) >> 7)
    }

    /// Threads that read and write the same few cache slots at once only
    /// ever read a result that was written with the operands they asked
    /// for, and most of what they write stays.
    #[test]
    fn concurrent_cache_reads_are_whole() {
        const SLOTS: usize = 8;
        const KEYS: u32 = 64;
        const ROUNDS: u32 = 200_000;
        let slots: Vec<Slot> = (0..SLOTS).map(|_| Slot::default()).collect();
        let slots = &slots[..];
        let barrier = &Barrier::new(THREADS);
        let hits: usize = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..THREADS)
                .map(|thread| {
                    scope.spawn(move || {
                        barrier.wait();
                        let mut hits = 0;
                        let seed = u32::try_from(thread).unwrap_or(0);
                        for round in 0..ROUNDS {
                            let key = low_half(hash3(seed, round, 3)) % KEYS;
                            let (ab, cop) = (pair(key, !key), pair(key ^ 5, OP_AND));
                            let slot = &slots[cache_slot(hash3(key, 0, 0), SLOTS)];
                            if round % 3 == 0 {
                                slot.put(ab, cop, result_of(ab, cop));
                            } else if let Some(result) = slot.get(ab, cop) {
                                assert_eq!(result, result_of(ab, cop), "a torn entry");
                                hits += 1;
                            }
                        }
                        hits
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|handle| handle.join().unwrap_or(0))
                .sum()
        });
        assert!(hits > 1_000, "{hits} hits");
        // No slot is left locked.
        assert!(slots.iter().all(|slot| slot.lock().is_some()));
    }

    /// The cache keeps its entries when it grows, and when the manager
    /// moves from the plain store to the shared one.
    #[test]
    fn cache_entries_survive_growth() {
        let mut slots: Vec<Slot> = (0..64).map(|_| Slot::default()).collect();
        let keys: Vec<(u32, u32, u32)> = (0..24).map(|key| (key, 3 * key + 1, key ^ 9)).collect();
        let place = |slots: &[Slot], &(a, b, c): &(u32, u32, u32)| {
            cache_slot(cache_hash(OP_ITE, a, b, c), slots.len())
        };
        for key in &keys {
            let at = place(&slots, key);
            slots[at] = Slot::of(CacheEntry {
                a: key.0,
                b: key.1,
                c: key.2,
                op: OP_ITE,
                result: key.0 + 100,
            });
        }
        let kept: Vec<_> = keys
            .iter()
            .filter(|key| {
                let at = place(&slots, key);
                slots[at].entry().a == key.0
            })
            .collect();
        assert!(kept.len() > keys.len() / 2);
        grow_slots(&mut slots, 100);
        assert_eq!(slots.len(), 100);
        for key in kept {
            let at = place(&slots, key);
            let (ab, cop) = (pair(key.0, key.1), pair(key.2, OP_ITE));
            assert_eq!(slots[at].get(ab, cop), Some(key.0 + 100));
        }
    }

    /// How the images of `count` actions are joined, as a term: by one
    /// thread's binary counter, or by threads that own the runs of actions
    /// that end at `ends`.
    fn joined_by_one_thread(count: usize) -> String {
        let mut pending: Vec<(String, u32)> = Vec::new();
        for action in 0..count {
            let (mut term, mut rank) = (action.to_string(), 0);
            while let Some((other, _)) = pending.pop_if(|(_, below)| *below == rank) {
                term = format!("({other} {term})");
                rank += 1;
            }
            pending.push((term, rank));
        }
        let mut result = pending.pop().map_or_else(String::new, |(term, _)| term);
        while let Some((other, _)) = pending.pop() {
            result = format!("({other} {result})");
        }
        result
    }

    fn joined_by_threads(count: usize, ends: &[usize]) -> String {
        /// A new term, as the edge of a union.
        fn term(terms: &mut Vec<String>, text: String) -> u32 {
            terms.push(text);
            u32::try_from(terms.len() - 1).unwrap_or(0)
        }
        fn join(terms: &mut Vec<String>, left: Block, right: Block) -> Block {
            let text = format!("({} {})", terms[ix(left.union)], terms[ix(right.union)]);
            left.merged(right, term(terms, text))
        }
        let mut terms: Vec<String> = Vec::new();
        let mut all = Vec::new();
        let mut start = 0;
        for &end in ends.iter().chain([&count]) {
            // One thread, as in `Run::images`.
            let mut blocks: Vec<Block> = Vec::new();
            for action in start..end {
                blocks.push(Block {
                    union: term(&mut terms, action.to_string()),
                    rank: 0,
                    index: action,
                });
                while let [.., left, right] = blocks[..]
                    && left.pairs_with(right)
                {
                    blocks.truncate(blocks.len() - 2);
                    blocks.push(join(&mut terms, left, right));
                }
            }
            all.extend(blocks);
            start = end;
        }
        // The rounds of `NativeManager::merge`.
        let mut rounds = 0;
        loop {
            all.sort_by_key(|block| block.start());
            let (pairs, single) = Block::pair_up(&all, count);
            if pairs.is_empty() {
                break;
            }
            all = single;
            for (left, right) in pairs {
                all.push(join(&mut terms, left, right));
            }
            rounds += 1;
        }
        assert_eq!(all.len(), 1, "{count} actions, threads end at {ends:?}");
        // The left-over blocks are joined beside the halves, not after them.
        assert!(rounds <= count.ilog2() + 1, "{rounds} rounds for {count}");
        terms[ix(all[0].union)].clone()
    }

    /// However the actions are divided between threads, their images are
    /// joined in the order one thread joins them.
    #[test]
    fn threads_join_images_as_one_thread_does() {
        for count in 1..40 {
            let expected = joined_by_one_thread(count);
            assert_eq!(joined_by_threads(count, &[]), expected);
            for first in 0..=count {
                assert_eq!(joined_by_threads(count, &[first]), expected);
                for second in (first..=count).step_by(3) {
                    assert_eq!(
                        joined_by_threads(count, &[first, second]),
                        expected,
                        "{count} actions, threads end at {first} and {second}"
                    );
                }
            }
        }
    }

    /// A deal gives every thread a run of neighboring actions, of about
    /// the same measured work.
    #[test]
    fn deals_follow_the_measured_work() {
        let mut deal = Deal::new(Vec::new(), 8);
        assert_eq!(deal.owners(4), [0, 0, 1, 1, 2, 2, 3, 3]);
        assert_eq!(deal.owners(8), [0, 1, 2, 3, 4, 5, 6, 7]);
        deal.record(&[900, 10, 10, 10, 10, 10, 10, 40]);
        assert_eq!(deal.last, 1_000);
        assert_eq!(deal.owners(2), [0, 1, 1, 1, 1, 1, 1, 1]);
        deal.record(&[0, 300, 300, 0, 0, 300, 300, 0]);
        assert_eq!(deal.cost, [450, 305, 305, 5, 5, 305, 305, 20]);
        for threads in 1..=8 {
            let owners = deal.owners(threads);
            assert!(owners.is_sorted(), "{owners:?}");
            assert!(owners.iter().all(|&owner| owner < threads));
            let work = |thread: usize| -> u64 {
                (0..8)
                    .filter(|&action| owners[action] == thread)
                    .map(|action| deal.cost[action])
                    .sum()
            };
            let most = (0..threads).map(work).max().unwrap_or(0);
            assert!(
                most <= 1_700 / u64::try_from(threads).unwrap_or(1) + 450,
                "{threads} threads: {owners:?}"
            );
        }
    }

    #[test]
    fn product_keeps_a_constant_high_branch_across_renaming() -> Result<(), BddError> {
        let (x, u, v) = (Var::new(0), Var::new(1), Var::new(2));
        for high in [false, true] {
            let mut m = NativeManager::from_order(["x", "u", "v"], Config::default())?;
            let (selector, hidden, kept) = (m.var(x)?, m.var(u)?, m.var(v)?);
            let terminal = m.constant(high);
            let left = m.ite(&selector, &terminal, &hidden)?;
            let right = m.ite(&selector, &terminal, &kept)?;
            // At x = FALSE the low branch computes (∃ u : u /\ v) = v.
            // At x = TRUE both operands agree. Swapping x and v makes
            // a direct relabeling unordered and requires the retry.
            assert_eq!(m.and_exists(&left, &right, &[u])?, right);
            for target in [vec![(v, u)], vec![(x, v), (v, x)]] {
                let expected = m.rename(&right, &target)?;
                assert_eq!(m.and_exists_rename(&left, &right, &[u], &target)?, expected);
            }
        }
        Ok(())
    }

    #[test]
    fn product_polls_on_both_steps_of_a_known_high_build() -> Result<(), BddError> {
        for poll in [6_u64, 7] {
            let config = Config::default().with_cancel(Arc::new(|| true));
            let mut m = NativeManager::from_order(["x", "u", "v"], config)?;
            let u = Var::new(1);
            let (selector, hidden, kept) = (m.var(Var::new(0))?, m.var(u)?, m.var(Var::new(2))?);
            let low = m.not(&selector)?;
            let left = m.and(&low, &hidden)?;
            let right = m.and(&low, &kept)?;
            m.var_set(&[u])?;
            // Root, low product, its surviving product, existence, keep,
            // then the root's high result and build.
            on_engine!(&mut m.engine, e => e.run.st.ticks = u64::from(POLL_MASK) + 1 - poll);
            assert_eq!(m.and_exists(&left, &right, &[u]), Err(BddError::Canceled));
            assert_eq!(m.and_exists(&left, &right, &[u])?, right);
        }
        Ok(())
    }

    #[test]
    fn compose_reuses_only_the_same_substitution() -> Result<(), BddError> {
        let mut m = NativeManager::from_order(["a", "b"], Config::default())?;
        let (first, second) = (Var::new(0), Var::new(1));
        let (a, b) = (m.var(first)?, m.var(second)?);
        let both = m.and(&a, &b)?;
        let swap = [(first, b.clone()), (second, a.clone())];
        assert_eq!(m.compose(&both, &swap)?, both);
        let tag = on_engine!(&m.engine, e => e.next_id);
        m.shared()?;
        m.collect_garbage();
        let reversed = [(second, a.clone()), (first, b.clone())];
        assert_eq!(m.compose(&a, &reversed)?, b);
        assert_eq!(on_engine!(&m.engine, e => e.next_id), tag);
        let negated = m.not(&b)?;
        let flipped = [(first, negated.clone()), (second, a.clone())];
        assert_eq!(m.compose(&a, &flipped)?, negated);
        Ok(())
    }

    #[test]
    fn compose_retires_tags_before_arena_slots_are_reused() -> Result<(), BddError> {
        let mut m = NativeManager::from_order(["a", "b", "c"], Config::default())?;
        let first = Var::new(0);
        let (a, b, c) = (m.var(first)?, m.var(Var::new(1))?, m.var(Var::new(2))?);
        let both = m.and(&a, &b)?;
        let not_b = m.not(&b)?;
        let old = m.and(&not_b, &c)?;
        let slot = old.edge;
        let result = m.compose(&both, &[(first, old)])?;
        assert!(m.is_false(&result));
        m.collect_garbage();
        let not_c = m.not(&c)?;
        let new = m.and(&b, &not_c)?;
        assert_eq!(new.edge, slot);
        assert_eq!(m.compose(&both, &[(first, new.clone())])?, new);
        Ok(())
    }

    #[test]
    fn compose_evicts_keys_without_reusing_their_tags() -> Result<(), BddError> {
        let names = (0..=MAX_COMPOSITIONS).map(|i| format!("x{i}"));
        let mut m = NativeManager::from_order(names, Config::default())?;
        let x = Var::new(0);
        let a = m.var(x)?;
        let count = u32::try_from(MAX_COMPOSITIONS).unwrap_or(u32::MAX);
        for i in 0..=count {
            let b = m.var(Var::new(i))?;
            assert_eq!(m.compose(&a, &[(x, b.clone())])?, b);
        }
        assert!(on_engine!(&m.engine, e => e.compositions.len()) <= MAX_COMPOSITIONS);
        let before = on_engine!(&m.engine, e => e.next_id);
        assert_eq!(m.compose(&a, &[(x, a.clone())])?, a);
        assert_ne!(on_engine!(&m.engine, e => e.next_id), before);
        Ok(())
    }

    #[test]
    fn compose_forgets_tags_on_wrap() -> Result<(), BddError> {
        let mut m = NativeManager::from_order(["a", "b"], Config::default())?;
        let x = Var::new(0);
        let (a, b) = (m.var(x)?, m.var(Var::new(1))?);
        let swap = [(x, b.clone())];
        assert_eq!(m.compose(&a, &swap)?, b);
        on_engine!(&mut m.engine, e => e.next_id = u32::MAX);
        assert_eq!(m.compose(&a, &[(x, a.clone())])?, a);
        assert_eq!(m.compose(&a, &swap)?, b);
        Ok(())
    }

    const BITS: u32 = 20;

    /// `f` as nodes, the same for the same function in any manager.
    fn exported(m: &NativeManager, f: &NativeBdd) -> Result<PredicateNodes, BddError> {
        let bits: Vec<Var> = (0..2 * BITS).map(Var::new).collect();
        m.export_nodes(&bits, &[f])
    }

    /// A manager whose every image flips one of `BITS` bits of the states,
    /// which start as `minterms` random ones.
    fn flips(
        config: Config,
        minterms: usize,
    ) -> Result<(NativeManager, NativeBdd, Vec<ImageAction<NativeBdd>>), BddError> {
        let mut m = NativeManager::from_order((0..2 * BITS).map(|v| format!("v{v}")), config)?;
        let mut states = m.constant(false);
        for minterm in 0..minterms {
            let word = hash3(u32::try_from(minterm).unwrap_or(0), 11, 13);
            let literals: Vec<(Var, bool)> = (0..BITS)
                .map(|bit| (Var::new(2 * bit), word >> bit & 1 == 1))
                .collect();
            let cube = m.cube(&literals)?;
            states = m.or(&states, &cube)?;
        }
        let mut actions = Vec::new();
        for bit in 0..BITS {
            let (now, next) = (m.var(Var::new(2 * bit))?, m.var(Var::new(2 * bit + 1))?);
            actions.push(ImageAction {
                guard: m.constant(true),
                parts: vec![ImagePart {
                    relation: m.xor(&now, &next)?,
                    quantify: vec![Var::new(2 * bit)],
                    rename: vec![(Var::new(2 * bit + 1), Var::new(2 * bit))],
                }],
            });
        }
        Ok((m, states, actions))
    }

    /// A manager that keeps collecting raises its threshold and the largest
    /// size of its cache, up to their shares of its node budget; one without
    /// a budget keeps both, and a cache size the caller set holds.
    #[test]
    fn repeated_collections_raise_the_threshold() -> Result<(), BddError> {
        let config = Config::default()
            .with_gc_threshold(1000)
            .with_memory_estimate(1 << 20);
        let budgeted = config.clone().with_node_budget(1 << 20);
        let planned = (1 << 20) / 8 * 3 / size_of::<CacheEntry>();
        let widest = (1 << 20) / size_of::<CacheEntry>() * 9;
        // A budget beyond the arena's index range still grows both.
        let beyond = config.clone().with_node_budget(usize::MAX);
        let most = (MAX_NODES - 1) / 8 * 5;
        for (config, grown, largest, cache) in [
            (beyond, 2000, most, [2 * planned, 1 << 30]),
            (budgeted.clone(), 2000, 5 << 17, [2 * planned, widest]),
            (budgeted.with_cache_log2(12), 2000, 5 << 17, [1 << 12; 2]),
            (config, 1000, 1000, [planned; 2]),
        ] {
            let mut m = NativeManager::from_order(["a"], config)?;
            let sizes = |m: &NativeManager| on_engine!(&m.engine, engine => (engine.gc_threshold, engine.run.home.max_cache));
            for _ in 1..PATIENCE {
                m.collect_garbage();
            }
            assert_eq!(sizes(&m).0, 1000);
            m.collect_garbage();
            assert_eq!(sizes(&m), (grown, cache[0]));
            for _ in 0..20 {
                m.collect_garbage();
            }
            assert_eq!(sizes(&m), (largest, cache[1]));
        }
        Ok(())
    }

    /// Small images stay on the calling thread and on the plain store
    /// however many threads are asked for, unless the configuration says
    /// otherwise.
    #[test]
    fn small_images_stay_on_the_calling_thread() -> Result<(), BddError> {
        let (mut m, states, actions) = flips(Config::default(), 2)?;
        let (mut one, same, same_actions) = flips(Config::default(), 2)?;
        let mut image = states;
        let mut expected = same;
        for _ in 0..3 {
            image = m.image(&image, &actions, 8)?;
            expected = one.image(&expected, &same_actions, 1)?;
            assert_eq!(exported(&m, &image)?, exported(&one, &expected)?);
        }
        assert!(matches!(m.engine, Engines::Plain(_)));

        let (mut m, states, actions) = flips(Config::default().with_image_thread_steps(0), 2)?;
        let (mut one, same, same_actions) = flips(Config::default(), 2)?;
        let image = m.image(&states, &actions, 8)?;
        assert!(matches!(m.engine, Engines::Shared(_)));
        let expected = one.image(&same, &same_actions, 1)?;
        assert_eq!(exported(&m, &image)?, exported(&one, &expected)?);
        Ok(())
    }

    /// Images that are large enough move to threads by themselves, after
    /// the first one, and stay what they are on one thread.
    #[test]
    fn large_images_move_to_threads() -> Result<(), BddError> {
        let (mut m, states, actions) = flips(Config::default(), 1_200)?;
        let (mut one, same, same_actions) = flips(Config::default(), 1_200)?;
        let first = m.image(&states, &actions, 4)?;
        assert!(matches!(m.engine, Engines::Plain(_)));
        let worth = m.deal.as_ref().map_or(0, |deal| m.worth(deal));
        assert!(
            worth >= 4,
            "worth {worth} threads {:?}",
            m.deal.as_ref().map(|deal| deal.last)
        );
        let second = m.image(&first, &actions, 4)?;
        assert!(matches!(m.engine, Engines::Shared(_)));
        let expected = one.image(&same, &same_actions, 1)?;
        let expected = one.image(&expected, &same_actions, 1)?;
        assert_eq!(exported(&m, &second)?, exported(&one, &expected)?);
        Ok(())
    }

    /// Each image thread adds the planned cache to the largest size, up to
    /// a limit and to what the node budget pays for.
    #[test]
    fn threads_raise_the_largest_cache() -> Result<(), BddError> {
        assert_eq!(threaded_cache_slots(1 << 20, 1, MAX_NODES), 1 << 20);
        assert_eq!(threaded_cache_slots(1 << 20, 2, MAX_NODES), 2 << 20);
        assert_eq!(
            threaded_cache_slots(1 << 20, 64, MAX_NODES),
            MAX_CACHE_SHARES << 20
        );
        assert_eq!(threaded_cache_slots(1 << 20, 4, 8 << 20), 3 << 20);
        assert_eq!(threaded_cache_slots(1 << 20, 4, 1 << 10), 1 << 20);

        let config = Config::default()
            .with_image_thread_steps(0)
            .with_cache_log2(16);
        let (mut m, states, actions) = flips(config, 4)?;
        m.image(&states, &actions, 4)?;
        let Engines::Shared(engine) = &m.engine else {
            return Err(BddError::Internal("the image ran on one thread"));
        };
        let home = &engine.run.home;
        assert_eq!(
            home.max_cache,
            threaded_cache_slots(home.planned_cache, 4, MAX_NODES)
        );
        assert!(home.max_cache > home.planned_cache);
        Ok(())
    }

    /// Two calls of one operation on the same first operands whose results
    /// share a slot of the one-thread computed cache: the second is a miss.
    #[test]
    fn plain_cache_compares_the_third_operand() {
        let mut engine = Engine::new(4, &Config::default());
        let home = &mut engine.run.home;
        let (op, a, b, c) = (OP_AND_EXISTS, 6, 8, 10);
        let len = home.cache.len();
        let at = cache_slot(cache_hash(op, a, b, c), len);
        let other = (c + 1..c + 1_000_000)
            .find(|&other| cache_slot(cache_hash(op, a, b, other), len) == at)
            .unwrap_or(c);
        assert_ne!(other, c, "no colliding third operand");
        home.remember(op, a, b, c, 42);
        assert_eq!(home.cached(op, a, b, c), Some(42));
        assert_eq!(home.cached(op, a, b, other), None);
    }

    /// A slot of the shared computed cache answers only for the operation
    /// and third operand it holds, not just for the first two operands.
    #[test]
    fn shared_cache_slot_compares_operation_and_third_operand() {
        let slot = Slot::default();
        let ab = pair(6, 8);
        slot.put(ab, pair(10, OP_AND_EXISTS), 42);
        assert_eq!(slot.get(ab, pair(10, OP_AND_EXISTS)), Some(42));
        assert_eq!(slot.get(ab, pair(12, OP_AND_EXISTS)), None);
        assert_eq!(slot.get(ab, pair(10, OP_ITE)), None);
        assert_eq!(slot.get(pair(6, 9), pair(10, OP_AND_EXISTS)), None);
    }
}
