//! Rules and the sidecar client behind Botge's `/quantum-emote` command.
//!
//! The pure modules follow `quantum/docs/botge-quantum.tex`. [`Budget`] implements Proposition 4.1:
//! it caps the base and overlay emote pools so that the circuit never exceeds sixteen qubits.
//! [`Pools`] orders a catalog deterministically and slices those capped prefixes, [`Plan`] turns
//! them into an [`EntangleRequest`] and checks the measured [`Sample`], and the resulting
//! [`Selection`] names the drawn emotes in its caption. [`QuantumClient`] is the only adapter: it
//! sends one bounded request to the Q# sidecar, never retries and never falls back to classical
//! randomness. Lean 4 proofs in `quantum/proofs/lean` verify the budget bounds and export
//! `quantum/proofs/spec.json`, which this crate's unit tests check against the implementation.

mod budget;
mod caption;
mod catalog;
mod chemistry;
mod client;
mod planner;
mod quad;
mod talbot;
mod types;

#[doc(inline)]
pub use budget::{Budget, BudgetError, QuadBudget};
#[doc(inline)]
pub use catalog::{Pools, QuadPools};
#[doc(inline)]
pub use chemistry::{
  GROVER_QUBITS, GroverMaskPlan, HUCKEL_DEFAULT_SHOTS, HUCKEL_MAX_SHOTS, HUCKEL_MAX_TROTTER_STEPS,
  HUCKEL_MIN_SHOTS, HUCKEL_QUBITS, Huckel4Plan, grover_iterations,
};
#[doc(inline)]
pub use client::{ClientError, QuantumClient};
#[doc(inline)]
pub use planner::{Plan, Selection};
#[doc(inline)]
pub use quad::{
  QAOA_MAX_SCHEDULES, QAOA_MIN_SCHEDULES, QaoaPlan, QaoaSelection, QuadPlan, QuadSelection,
  signed_cyclic_displacement,
};
#[doc(inline)]
pub use talbot::{
  CURATED_TAU_CHOICES, Diagram, MAX_TALBOT_DIAGRAM_BYTES, MAX_TALBOT_PNG_BYTES,
  MAX_TALBOT_WEBP_BYTES, TALBOT_DEFAULT_BITS, TALBOT_FRAME_SHOTS, TALBOT_GRID_SIZE,
  TALBOT_SWEEP_FRAMES, TALBOT_SWEEP_SHOTS_PER_FRAME, TalbotConfig, TalbotFrameCounts, TalbotMode,
  TalbotPlan, TalbotRequest, TalbotResponse, TalbotTau, VerifiedTalbot, talbot_entropy_2d_exact,
  talbot_pr_2d_exact, talbot_prob_1d_exact,
};
#[doc(inline)]
pub use types::{
  EntangleRequest, GroverMaskRequest, GroverMaskSample, Huckel4Request, Huckel4Sample, OutOfRange,
  QaoaSample, QaoaScheduleRequest, QuadEntangleRequest, QuadSample, QuantumError, Sample, Secret,
  Size, Steps,
};

// Keep native test and benchmark allocation behavior aligned with the executable.
#[cfg(all(test, not(miri)))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
