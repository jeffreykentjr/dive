//! Stores, spill, checkpoints and distributed workers.
//!
//! One test program for the `tests/*.rs` files listed here; add a new file
//! to the list it belongs to.

#[path = "../support/agreed.rs"]
mod agreed;

#[path = "../support/core_final.rs"]
mod core_final;

#[path = "../support/memory_observations.rs"]
mod memory_observations;

#[path = "../support/refused.rs"]
mod refused;

#[path = "../disk_roles.rs"]
mod disk_roles;
#[path = "../disk_seen.rs"]
mod disk_seen;
#[path = "../distributed.rs"]
mod distributed;
#[path = "../frontier_spill.rs"]
mod frontier_spill;
#[path = "../material_capture.rs"]
mod material_capture;
#[path = "../native_checkpoint.rs"]
mod native_checkpoint;
#[path = "../native_checkpoint_keys.rs"]
mod native_checkpoint_keys;
#[path = "../native_checkpoint_runtime_effects.rs"]
mod native_checkpoint_runtime_effects;
#[path = "../native_checkpoint_runtime_names.rs"]
mod native_checkpoint_runtime_names;
#[path = "../native_checkpoint_spill.rs"]
mod native_checkpoint_spill;
#[path = "../predecessor_spill.rs"]
mod predecessor_spill;
#[path = "../storage_tuple_function.rs"]
mod storage_tuple_function;
#[path = "../stored_successor_material.rs"]
mod stored_successor_material;
#[path = "../view_normalization.rs"]
mod view_normalization;
