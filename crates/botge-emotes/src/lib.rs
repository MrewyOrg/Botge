//! Provider clients, snapshot ownership and bounded media rendering.
mod emotes;
#[cfg(test)]
use botge_test_support as tests;
#[doc(inline)]
pub use emotes::{Emotes, SetChange, catalog, rendering};

// Keep native test allocation behavior aligned with the executable.
#[cfg(all(test, not(miri)))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
