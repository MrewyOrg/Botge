//! Dispatches Discord commands through shared catalog and render state.
//!
//! `compose` resolves and renders inputs, `prefix` handles attached `+emote` messages,
//! `autocomplete` and `shortcuts` perform name matching, and `registration` owns the
//! command definitions. `clear` contains the separate message-cleanup workflow, `quantum`
//! the `/quantum-emote` command, and `chemistry` the `/react-emote` command that exist only when
//! their respective sidecars are configured.

#![cfg_attr(all(test, feature = "nightly-bench"), feature(test))]
#[cfg(all(test, feature = "nightly-bench"))]
extern crate test;

mod commands;

#[doc(inline)]
pub use commands::Commands;

#[cfg(test)]
use botge_storage as storage;
#[cfg(test)]
use botge_test_support as tests;

// Keep native test and benchmark allocation behavior aligned with the executable.
#[cfg(all(test, not(miri)))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
