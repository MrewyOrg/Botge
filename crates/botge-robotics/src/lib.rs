//! Planner, closed-form verifier, and sidecar client behind `/robot-emote`.
//!
//! Pure domain modules (`layout`, `physics`, `planner`, `types`) check the compose arm against
//! the certified slot map and kinematics. `RoboticsClient` posts one bounded request to
//! `v1/compose-rollout` with a 5-second timeout, at most four in-flight calls, zero retries, and
//! no fabricated reply when the sidecar fails.

mod client;
mod layout;
mod physics;
mod planner;
mod types;

#[doc(inline)]
pub use client::{ClientError, RoboticsClient};
#[doc(inline)]
pub use layout::{LayoutError, MAX_EMOTES, MIN_EMOTES, PlannedSlot, plan_layout};
#[doc(inline)]
pub use physics::{fk_tcp, ik_tcp, jacobian_det_3d, pitch_inertia_det, verify_rollout};
#[doc(inline)]
pub use planner::{RolloutConfig, RolloutPlan, VerifiedRollout};
#[doc(inline)]
pub use types::{
  ComposeItemRequest, ComposeRolloutRequest, ComposeRolloutResponse, Diagram, OutOfRange,
  RenderMode, RoboticsError, Secret, Size, SlotOutcome,
};

// Keep native test allocation behavior aligned with the executable.
#[cfg(all(test, not(miri)))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
