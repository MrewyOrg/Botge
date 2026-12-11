/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy monotonicity and binary entropy

Calculus monotonicity of `-x log₂ x` on `(0, 1/e)` and `(1/e, ∞)`, together with `binaryEntropy`.
-/

namespace BotgeLean

@[expose] public section

/-- Derivative of `x log x` off zero. -/
theorem hasDerivAt_mul_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hid : HasDerivAt id 1 x := hasDerivAt_id x
  convert hid.mul hlog using 1
  · ext t
    rfl
  · simp only [id, one_mul, mul_inv_cancel₀ hx.ne']

/-- `-x log₂ x` decreases on `(1/e, ∞)`. -/
theorem negMulLog_anti :
    StrictAntiOn (fun x : ℝ => -(x * Real.log x) / Real.log 2)
      (Set.Ioi (Real.exp (-1))) := by
  have hsub : Set.Ioi (Real.exp (-1)) ⊆ {0}ᶜ := by
    intro t ht
    exact (lt_trans (Real.exp_pos _) ht).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (ContinuousOn.div
      (ContinuousOn.neg
        (ContinuousOn.mul continuousOn_id (Real.continuousOn_log.mono hsub)))
      continuousOn_const fun _ _ => (Real.log_pos (by norm_num)).ne') ?_
  intro x hx
  rw [interior_Ioi] at hx
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have hderiv := hasDerivAt_mul_log hx0
  have hpos : 0 < Real.log x + 1 := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hx
    rw [Real.log_exp] at hlog
    linarith
  have hneg : HasDerivAt (fun t => -(t * Real.log t)) (-(Real.log x + 1)) x :=
    hderiv.neg
  have hdiv : HasDerivAt (fun t => -(t * Real.log t) / Real.log 2)
      ((-(Real.log x + 1)) / Real.log 2) x :=
    hneg.div_const _
  rw [hdiv.deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (Real.log_pos (by norm_num))

/-- `-x log₂ x` increases on `(0, 1/e)`. -/
theorem negMulLog_mono :
    StrictMonoOn (fun x : ℝ => -(x * Real.log x) / Real.log 2)
      (Set.Ioo 0 (Real.exp (-1))) := by
  have hsub : Set.Ioo 0 (Real.exp (-1)) ⊆ {0}ᶜ := by
    intro t ht
    exact ht.1.ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (ContinuousOn.div
      (ContinuousOn.neg
        (ContinuousOn.mul continuousOn_id (Real.continuousOn_log.mono hsub)))
      continuousOn_const fun _ _ => (Real.log_pos (by norm_num)).ne') ?_
  intro x hx
  rw [interior_Ioo] at hx
  have hderiv := hasDerivAt_mul_log hx.1
  have hneg : Real.log x + 1 < 0 := by
    have hlog := Real.log_lt_log hx.1 hx.2
    rw [Real.log_exp] at hlog
    linarith
  have hnegd : HasDerivAt (fun t => -(t * Real.log t)) (-(Real.log x + 1)) x :=
    hderiv.neg
  have hdiv : HasDerivAt (fun t => -(t * Real.log t) / Real.log 2)
      ((-(Real.log x + 1)) / Real.log 2) x :=
    hnegd.div_const _
  rw [hdiv.deriv]
  exact div_pos (neg_pos.mpr hneg) (Real.log_pos (by norm_num))

/-- Shannon entropy of a two-point distribution. -/
noncomputable def binaryEntropy (q : ℝ) : ℝ :=
  -(q * Real.log q) / Real.log 2 +
    (-((1 - q) * Real.log (1 - q)) / Real.log 2)

/-- `-x log₂ x` is nonincreasing above `1/e`. -/
theorem negMulLog_anti_le {p r : ℝ} (hp : Real.exp (-1) < p) (hr : p ≤ r) :
    -(r * Real.log r) / Real.log 2 ≤ -(p * Real.log p) / Real.log 2 := by
  rcases hr.eq_or_lt with rfl | hlt
  · rfl
  · exact (negMulLog_anti (by simpa [Set.mem_Ioi] using hp)
      (by simpa [Set.mem_Ioi] using lt_trans hp hlt) hlt).le

/-- `-x log₂ x` is nondecreasing below `1/e`. -/
theorem negMulLog_mono_le {p r : ℝ} (hp : 0 < p) (hr : p ≤ r)
    (hu : r < Real.exp (-1)) :
    -(p * Real.log p) / Real.log 2 ≤ -(r * Real.log r) / Real.log 2 := by
  rcases hr.eq_or_lt with rfl | hlt
  · rfl
  · exact (negMulLog_mono ⟨hp, lt_trans hlt hu⟩ ⟨lt_trans hp hlt, hu⟩ hlt).le

end

end BotgeLean
