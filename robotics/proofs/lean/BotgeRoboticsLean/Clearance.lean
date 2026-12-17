/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Tactic
public import BotgeRoboticsLean.Params
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quintic blend and rim clearance

`s'(τ) = 30 τ² (1-τ)² ≤ 15/8` on `[0, 1]`, and the transit height clears the bag rim.
-/

namespace BotgeRoboticsLean

@[expose] public section

/-- Quintic blend `s(τ) = 10τ³ - 15τ⁴ + 6τ⁵`. -/
def quintic (τ : ℝ) : ℝ := 10 * τ ^ 3 - 15 * τ ^ 4 + 6 * τ ^ 5

/-- Derivative `s'(τ) = 30τ²(1-τ)²`. -/
def quinticDeriv (τ : ℝ) : ℝ := 30 * τ ^ 2 * (1 - τ) ^ 2

theorem quintic_hasDerivAt (τ : ℝ) : HasDerivAt quintic (quinticDeriv τ) τ := by
  unfold quintic quinticDeriv
  convert HasDerivAt.add
      (HasDerivAt.sub
        (HasDerivAt.const_mul 10 (hasDerivAt_pow 3 τ))
        (HasDerivAt.const_mul 15 (hasDerivAt_pow 4 τ)))
      (HasDerivAt.const_mul 6 (hasDerivAt_pow 5 τ)) using 1
  ring

theorem thm_quintic_bounds {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    quintic 0 = 0 ∧ quintic 1 = 1 ∧ 0 ≤ quinticDeriv τ ∧ quinticDeriv τ ≤ quinticDsMax := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold quintic; norm_num
  · unfold quintic; norm_num
  · unfold quinticDeriv
    nlinarith [sq_nonneg τ, sq_nonneg (1 - τ)]
  · have hgap : τ * (1 - τ) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (τ - 1 / 2)]
    have hsq : (τ * (1 - τ)) ^ 2 ≤ (1 / 4) ^ 2 := by
      have hnonneg : 0 ≤ τ * (1 - τ) := by nlinarith
      nlinarith
    unfold quinticDeriv quinticDsMax
    nlinarith

theorem thm_lipschitz_clearance :
    clearZ - tileH / 2 - bagRimZ = rimClearanceMin ∧ 0 < rimClearanceMin := by
  constructor
  · exact clearance_identity
  · norm_num [rimClearanceMin]

end

end BotgeRoboticsLean
