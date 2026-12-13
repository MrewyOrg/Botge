//! Bounded harmonic Euclidean path-integral pool planner and sidecar client behind
//! `/path-emote`.
//!
//! Mirrors `botge-quantum` and `botge-chemistry` with pure domain modules (`catalog`, `planner`,
//! `types`) and one bounded `reqwest` adapter (`AnalysisClient`) targeting the `FastAPI` analysis
//! sidecar with a 3-second timeout, at most four in-flight requests, zero retries, and zero
//! classical fallback on sidecar errors.

mod catalog;
mod client;
mod planner;
mod types;

#[doc(inline)]
pub use catalog::{MAX_POOL_SIZE, MIN_POOL_SIZE, Pool, PoolError, fnv1a64};
#[doc(inline)]
pub use client::{AnalysisClient, ClientError};
#[doc(inline)]
pub use planner::{LatticeConfig, Plan, Worldline};
#[doc(inline)]
pub use types::{
  AnalysisError, Diagram, Frequency, Horizon, OutOfRange, PathIntegralRequest,
  PathIntegralResponse, RenderMode, Secret, Size, Slices,
};

// Keep native test allocation behavior aligned with the executable.
#[cfg(all(test, not(miri)))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
