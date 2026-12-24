//! Planner, closed-form verifier, and sidecar client behind `/orbit-emote`.
//!
//! Pure domain modules (`physics`, `planner`, `types`) carry the certified chaotic planar
//! three-body scenario constants verified against the Lean-exported `orbital/proofs/spec.json`
//! in unit tests (so runtime and Docker builds need zero host file I/O or external embeds).
//! `OrbitalClient` posts one bounded request to `v1/rollout` with a 25-second timeout, at most
//! four in-flight calls, zero retries, and no fabricated reply when the sidecar fails.

mod client;
mod physics;
mod planner;
mod types;

#[doc(inline)]
pub use client::{ClientError, OrbitalClient};
#[doc(inline)]
pub use physics::{
  MAX_TOKENS, MIN_TOKENS, NUM_BODIES, ScenarioSpec, certified_spec, verify_rollout,
};
#[doc(inline)]
pub use planner::{RolloutConfig, RolloutPlan, VerifiedRollout, resolve_tokens};
#[doc(inline)]
pub use types::{
  Diagram, OrbitalError, OrbitalItemRequest, OrbitalRolloutRequest, OrbitalRolloutResponse,
  OutOfRange, RenderMode, Scenario, Secret, Size,
};

// Keep native test allocation behavior aligned with the executable.
#[cfg(all(test, not(miri)))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
