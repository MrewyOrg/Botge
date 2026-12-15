//! Pool planners, verifiers, and the sidecar client behind `/path-emote` and `/gauge-emote`.
//!
//! Mirrors `botge-quantum` and `botge-chemistry` with pure domain modules (`catalog`, `physics`,
//! `planner`, `gauge`, `confine`, `types`) and one bounded `reqwest` adapter (`AnalysisClient`)
//! targeting the `FastAPI` analysis sidecar with a 3-second timeout, at most four in-flight
//! requests, zero retries, and zero classical fallback on sidecar errors. `Plan::resolve`
//! recomputes every deterministic worldline field from its closed form, and
//! `MosaicPlan::resolve` re-checks every sampled `SU(3)` plaquette, before anything reaches
//! rendering. `FluxTube` draws the certified strong-coupling bounds without a sidecar.

mod catalog;
mod client;
mod confine;
mod gauge;
mod physics;
mod planner;
mod types;

#[doc(inline)]
pub use catalog::{MAX_POOL_SIZE, MIN_POOL_SIZE, Pool, PoolError};
#[doc(inline)]
pub use client::{AnalysisClient, ClientError};
#[doc(inline)]
pub use confine::{Cell, Dimension, FluxTube, Length, Source, StrongCoupling};
#[doc(inline)]
pub use gauge::{
  Coupling, Mosaic, MosaicConfig, MosaicPlan, PlaquetteSample, Shape, ShapeError, WilsonRequest,
  WilsonResponse,
};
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
