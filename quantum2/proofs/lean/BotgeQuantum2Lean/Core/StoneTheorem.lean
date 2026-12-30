/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Stone's theorem via Yosida approximants, energy conservation, and Ehrenfest's identity

Establishes Stone's bijection between self-adjoint operators `A : H →ₗ.[ℂ] H` and strongly
continuous one-parameter unitary groups `U : UnitaryGroup H` (`U(t) = e^{-i t A}`):

* `approxOp A hA n`: bounded self-adjoint Yosida-type approximants
  `A_n = (n²/2)(R(in) + R(-in))`, commuting pairwise and converging strongly to `A` on `D(A)`.
* `unitaryGroupOfSelfAdjoint A hA : UnitaryGroup H`: strong limit of `exp(-i t A_n)`.
* `generator_unitaryGroupOfSelfAdjoint`: `generator (unitaryGroupOfSelfAdjoint A hA) = A`.
* `unitaryGroup_eq_of_generator_eq`: uniqueness of the unitary group with given generator.
* `energy_conservation` and `ehrenfest_identity`.
* `thm_stone_unitary_group`: Lecture 2 capstone (`thm:q2-stone-unitary-group`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum2Lean.Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Helper for applying equal partial linear maps -/

omit [CompleteSpace H] in
/-- Applying two equal partial linear maps to the same underlying vector gives the same result. -/
theorem linearPMap_apply_eq_of_eq {A B : H →ₗ.[ℂ] H} (h : A = B) {x : H}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

/-! ### Strong resolvent approximants and bounded self-adjoint Yosida operators -/

theorem im_I_mul_nat_succ_ne (n : ℕ) : (Complex.I * ((n + 1 : ℕ) : ℂ)).im ≠ 0 := by
  rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.natCast_re]
  positivity

theorem im_neg_I_mul_nat_succ_ne (n : ℕ) : (-Complex.I * ((n + 1 : ℕ) : ℂ)).im ≠ 0 := by
  rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero,
    zero_mul, neg_mul, one_mul, zero_add, Complex.natCast_re, neg_ne_zero]
  positivity

/-- Strong resolvent approximant `(-i n) R(i n)` for `n ≥ 1`. -/
def resApproxPos (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) : H →L[ℂ] H :=
  (-Complex.I * ((n + 1 : ℕ) : ℂ)) •
    resolvent A hA (Complex.I * ((n + 1 : ℕ) : ℂ)) (im_I_mul_nat_succ_ne n)

/-- Strong resolvent approximant `(i n) R(-i n)` for `n ≥ 1`. -/
def resApproxNeg (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) : H →L[ℂ] H :=
  (Complex.I * ((n + 1 : ℕ) : ℂ)) •
    resolvent A hA (-Complex.I * ((n + 1 : ℕ) : ℂ)) (im_neg_I_mul_nat_succ_ne n)

theorem adjoint_resApproxPos (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    (resApproxPos A hA n).adjoint = resApproxNeg A hA n := by
  rw [resApproxPos, resApproxNeg, map_smulₛₗ, adjoint_resolvent]
  have hconj : starRingEnd ℂ (-Complex.I * ((n + 1 : ℕ) : ℂ)) =
      Complex.I * ((n + 1 : ℕ) : ℂ) := by simp
  have hconj_z : starRingEnd ℂ (Complex.I * ((n + 1 : ℕ) : ℂ)) =
      -Complex.I * ((n + 1 : ℕ) : ℂ) := by simp
  rw [hconj]
  congr 1
  have hres_eq : ∀ {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0), z = w →
      resolvent A hA z hz = resolvent A hA w hw := by
    rintro z _ hz hw rfl; rfl
  exact hres_eq _ _ hconj_z

theorem norm_resApproxPos_le_one (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    ‖resApproxPos A hA n‖ ≤ 1 := by
  rw [resApproxPos, norm_smul]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc : ‖-Complex.I * ((n + 1 : ℕ) : ℂ)‖ = ((n + 1 : ℕ) : ℝ) := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast]
  rw [hc]
  have hR := norm_resolvent_le A hA (Complex.I * ((n + 1 : ℕ) : ℂ)) (im_I_mul_nat_succ_ne n)
  have him : |(Complex.I * ((n + 1 : ℕ) : ℂ)).im| = ((n + 1 : ℕ) : ℝ) := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.natCast_re, abs_of_pos hpos]
  rw [him] at hR
  exact (mul_le_mul_of_nonneg_left hR hpos.le).trans_eq (mul_inv_cancel₀ hpos.ne')

theorem norm_resApproxNeg_le_one (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    ‖resApproxNeg A hA n‖ ≤ 1 := by
  rw [resApproxNeg, norm_smul]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc : ‖Complex.I * ((n + 1 : ℕ) : ℂ)‖ = ((n + 1 : ℕ) : ℝ) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
  rw [hc]
  have hR := norm_resolvent_le A hA (-Complex.I * ((n + 1 : ℕ) : ℂ)) (im_neg_I_mul_nat_succ_ne n)
  have him : |(-Complex.I * ((n + 1 : ℕ) : ℂ)).im| = ((n + 1 : ℕ) : ℝ) := by
    rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero,
      zero_mul, neg_mul, one_mul, zero_add, Complex.natCast_re, abs_neg, abs_of_pos hpos]
  rw [him] at hR
  exact (mul_le_mul_of_nonneg_left hR hpos.le).trans_eq (mul_inv_cancel₀ hpos.ne')

/-- Action of `resApproxPos A hA n - I` on `x ∈ A.domain`: `R(i n) (A x)`. -/
theorem resApproxPos_sub_id_on_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ)
    (x : A.domain) :
    resApproxPos A hA n (x : H) - (x : H) =
      -resolvent A hA (Complex.I * ((n + 1 : ℕ) : ℂ)) (im_I_mul_nat_succ_ne n) (A x) := by
  set z : ℂ := Complex.I * ((n + 1 : ℕ) : ℂ)
  have hz : z.im ≠ 0 := im_I_mul_nat_succ_ne n
  have hleft := resolvent_apply_shift A hA z hz x
  rw [shiftOp_apply, map_sub, map_smul] at hleft
  have hR : resApproxPos A hA n (x : H) = (-z) • resolvent A hA z hz (x : H) := by
    simp [resApproxPos, z]
  rw [hR, neg_smul]
  calc -(z • resolvent A hA z hz (x : H)) - (x : H)
      = -(z • resolvent A hA z hz (x : H)) -
          (resolvent A hA z hz (A x) - z • resolvent A hA z hz (x : H)) := by
          rw [hleft]
    _ = -resolvent A hA z hz (A x) := by abel

/-- Strong convergence `(-i n) R(i n) y → y` for every `y ∈ H`. -/
theorem tendsto_resApproxPos (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (y : H) :
    Tendsto (fun n : ℕ => resApproxPos A hA n y) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hxdist, hxdom⟩ := Metric.dense_iff.mp hA.dense_domain y (ε / 3) (by linarith)
  have hAx_bound : ∃ N : ℕ, ∀ n ≥ N, ‖A ⟨x, hxdom⟩‖ / ((n + 1 : ℕ) : ℝ) < ε / 3 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖A ⟨x, hxdom⟩‖ / (ε / 3))
    refine ⟨N, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have hN' : ‖A ⟨x, hxdom⟩‖ < (N : ℝ) * (ε / 3) := (div_lt_iff₀ (by linarith)).mp hN
    have hcast : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
    nlinarith [mul_lt_mul_of_pos_right hcast (show 0 < ε / 3 by linarith)]
  obtain ⟨N, hN⟩ := hAx_bound
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsplit : resApproxPos A hA n y - y =
      resApproxPos A hA n (y - x) + (resApproxPos A hA n x - x) + (x - y) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖resApproxPos A hA n (y - x)‖ ≤ ‖y - x‖ := by
    calc ‖resApproxPos A hA n (y - x)‖
        ≤ ‖resApproxPos A hA n‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (norm_resApproxPos_le_one A hA n) (norm_nonneg _)
      _ = ‖y - x‖ := one_mul _
  have h2 : ‖resApproxPos A hA n x - x‖ ≤ ‖A ⟨x, hxdom⟩‖ / ((n + 1 : ℕ) : ℝ) := by
    rw [resApproxPos_sub_id_on_domain A hA n ⟨x, hxdom⟩, norm_neg]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc ‖resolvent A hA (Complex.I * ((n + 1 : ℕ) : ℂ)) (im_I_mul_nat_succ_ne n) (A ⟨x, hxdom⟩)‖
        ≤ ‖resolvent A hA (Complex.I * ((n + 1 : ℕ) : ℂ)) (im_I_mul_nat_succ_ne n)‖ *
            ‖A ⟨x, hxdom⟩‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ |(Complex.I * ((n + 1 : ℕ) : ℂ)).im|⁻¹ * ‖A ⟨x, hxdom⟩‖ :=
          mul_le_mul_of_nonneg_right (norm_resolvent_le A hA _ _) (norm_nonneg _)
      _ = ‖A ⟨x, hxdom⟩‖ / ((n + 1 : ℕ) : ℝ) := by
          rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
            Complex.natCast_re, abs_of_pos hpos, div_eq_inv_mul]
  have hxy : ‖y - x‖ < ε / 3 := by
    rw [← dist_eq_norm, dist_comm]; exact hxdist
  have hxy' : ‖x - y‖ < ε / 3 := by
    rw [← dist_eq_norm]; exact hxdist
  calc ‖resApproxPos A hA n (y - x) + (resApproxPos A hA n x - x) + (x - y)‖
      ≤ ‖resApproxPos A hA n (y - x)‖ + ‖resApproxPos A hA n x - x‖ + ‖x - y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hN n hn]
    _ = ε := by ring

/-- Strong convergence `(i n) R(-i n) y → y` for every `y ∈ H`. -/
theorem tendsto_resApproxNeg (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (y : H) :
    Tendsto (fun n : ℕ => resApproxNeg A hA n y) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hxdist, hxdom⟩ := Metric.dense_iff.mp hA.dense_domain y (ε / 3) (by linarith)
  have hAx_bound : ∃ N : ℕ, ∀ n ≥ N, ‖A ⟨x, hxdom⟩‖ / ((n + 1 : ℕ) : ℝ) < ε / 3 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖A ⟨x, hxdom⟩‖ / (ε / 3))
    refine ⟨N, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have hN' : ‖A ⟨x, hxdom⟩‖ < (N : ℝ) * (ε / 3) := (div_lt_iff₀ (by linarith)).mp hN
    have hcast : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
    nlinarith [mul_lt_mul_of_pos_right hcast (show 0 < ε / 3 by linarith)]
  obtain ⟨N, hN⟩ := hAx_bound
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsplit : resApproxNeg A hA n y - y =
      resApproxNeg A hA n (y - x) + (resApproxNeg A hA n x - x) + (x - y) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖resApproxNeg A hA n (y - x)‖ ≤ ‖y - x‖ := by
    calc ‖resApproxNeg A hA n (y - x)‖
        ≤ ‖resApproxNeg A hA n‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (norm_resApproxNeg_le_one A hA n) (norm_nonneg _)
      _ = ‖y - x‖ := one_mul _
  have hsub_dom : ∀ x' : A.domain, resApproxNeg A hA n (x' : H) - (x' : H) =
      -resolvent A hA (-Complex.I * ((n + 1 : ℕ) : ℂ)) (im_neg_I_mul_nat_succ_ne n)
        (A x') := by
    intro x'
    set z : ℂ := -Complex.I * ((n + 1 : ℕ) : ℂ)
    have hz : z.im ≠ 0 := im_neg_I_mul_nat_succ_ne n
    have hleft := resolvent_apply_shift A hA z hz x'
    rw [shiftOp_apply, map_sub, map_smul] at hleft
    have hR : resApproxNeg A hA n (x' : H) = (-z) • resolvent A hA z hz (x' : H) := by
      simp [resApproxNeg, z]
    rw [hR, neg_smul]
    calc -(z • resolvent A hA z hz (x' : H)) - (x' : H)
        = -(z • resolvent A hA z hz (x' : H)) -
            (resolvent A hA z hz (A x') - z • resolvent A hA z hz (x' : H)) := by
            rw [hleft]
      _ = -resolvent A hA z hz (A x') := by abel
  have h2 : ‖resApproxNeg A hA n x - x‖ ≤ ‖A ⟨x, hxdom⟩‖ / ((n + 1 : ℕ) : ℝ) := by
    rw [hsub_dom ⟨x, hxdom⟩, norm_neg]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc ‖resolvent A hA (-Complex.I * ((n + 1 : ℕ) : ℂ)) (im_neg_I_mul_nat_succ_ne n)
            (A ⟨x, hxdom⟩)‖
        ≤ ‖resolvent A hA (-Complex.I * ((n + 1 : ℕ) : ℂ)) (im_neg_I_mul_nat_succ_ne n)‖ *
            ‖A ⟨x, hxdom⟩‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ |(-Complex.I * ((n + 1 : ℕ) : ℂ)).im|⁻¹ * ‖A ⟨x, hxdom⟩‖ :=
          mul_le_mul_of_nonneg_right (norm_resolvent_le A hA _ _) (norm_nonneg _)
      _ = ‖A ⟨x, hxdom⟩‖ / ((n + 1 : ℕ) : ℝ) := by
          rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
            neg_zero, zero_mul, neg_mul, one_mul, zero_add, Complex.natCast_re, abs_neg,
            abs_of_pos hpos, div_eq_inv_mul]
  have hxy : ‖y - x‖ < ε / 3 := by
    rw [← dist_eq_norm, dist_comm]; exact hxdist
  have hxy' : ‖x - y‖ < ε / 3 := by
    rw [← dist_eq_norm]; exact hxdist
  calc ‖resApproxNeg A hA n (y - x) + (resApproxNeg A hA n x - x) + (x - y)‖
      ≤ ‖resApproxNeg A hA n (y - x)‖ + ‖resApproxNeg A hA n x - x‖ + ‖x - y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hN n hn]
    _ = ε := by ring

/-- Bounded self-adjoint Yosida-type approximant `A_n = (n²/2)(R(i n) + R(-i n))` (`n + 1`). -/
def approxOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) : H →L[ℂ] H :=
  ((((n + 1 : ℕ) : ℂ) ^ 2) / 2) •
    (resolvent A hA (Complex.I * ((n + 1 : ℕ) : ℂ)) (im_I_mul_nat_succ_ne n) +
     resolvent A hA (-Complex.I * ((n + 1 : ℕ) : ℂ)) (im_neg_I_mul_nat_succ_ne n))

theorem adjoint_approxOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    (approxOp A hA n).adjoint = approxOp A hA n := by
  rw [approxOp, map_smulₛₗ, map_add, adjoint_resolvent, adjoint_resolvent]
  have hconj_c : starRingEnd ℂ ((((n + 1 : ℕ) : ℂ) ^ 2) / 2) =
      (((n + 1 : ℕ) : ℂ) ^ 2) / 2 := by
    rw [map_div₀, map_pow, map_natCast, map_ofNat]
  have h1 : starRingEnd ℂ (Complex.I * ((n + 1 : ℕ) : ℂ)) =
      -Complex.I * ((n + 1 : ℕ) : ℂ) := by simp
  have h2 : starRingEnd ℂ (-Complex.I * ((n + 1 : ℕ) : ℂ)) =
      Complex.I * ((n + 1 : ℕ) : ℂ) := by simp
  rw [hconj_c]
  congr 1
  simp only [h1, h2]
  rw [add_comm]

theorem approxOp_comm (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n m : ℕ) :
    Commute (approxOp A hA n) (approxOp A hA m) := by
  change approxOp A hA n ∘L approxOp A hA m = approxOp A hA m ∘L approxOp A hA n
  rw [approxOp, approxOp]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ← smul_add, smul_smul]
  rw [mul_comm]
  congr 1
  rw [resolvent_comm A hA (Complex.I * ((n + 1 : ℕ) : ℂ)) (Complex.I * ((m + 1 : ℕ) : ℂ)),
    resolvent_comm A hA (Complex.I * ((n + 1 : ℕ) : ℂ)) (-Complex.I * ((m + 1 : ℕ) : ℂ)),
    resolvent_comm A hA (-Complex.I * ((n + 1 : ℕ) : ℂ)) (Complex.I * ((m + 1 : ℕ) : ℂ)),
    resolvent_comm A hA (-Complex.I * ((n + 1 : ℕ) : ℂ)) (-Complex.I * ((m + 1 : ℕ) : ℂ))]
  abel

/-- Factor identity on `A.domain`: `A_n x = ((-i n) R(i n)) (((i n) R(-i n)) (A x))`. -/
theorem approxOp_apply_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) (x : A.domain) :
    approxOp A hA n (x : H) = resApproxPos A hA n (resApproxNeg A hA n (A x)) := by
  set a : ℂ := ((n + 1 : ℕ) : ℂ)
  have hzp : (Complex.I * a).im ≠ 0 := im_I_mul_nat_succ_ne n
  have hzm : (-Complex.I * a).im ≠ 0 := im_neg_I_mul_nat_succ_ne n
  set Rp := resolvent A hA (Complex.I * a) hzp
  set Rm := resolvent A hA (-Complex.I * a) hzm
  have hfirst := first_resolvent_identity A hA (Complex.I * a) (-Complex.I * a) hzp hzm
  have hsub : Rp - Rm = (2 * Complex.I * a) • (Rp ∘L Rm) := by
    have : Complex.I * a - (-Complex.I * a) = 2 * Complex.I * a := by ring
    rwa [this] at hfirst
  have hfact : resApproxPos A hA n ∘L resApproxNeg A hA n = (a ^ 2) • (Rp ∘L Rm) := by
    simp only [resApproxPos, resApproxNeg, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul]
    congr 1
    linear_combination -(a ^ 2) * Complex.I_mul_I
  have hRp_eq : Rp (A x) = (x : H) + (Complex.I * a) • Rp (x : H) := by
    have h := resolvent_apply_shift A hA (Complex.I * a) hzp x
    rw [shiftOp_apply, map_sub, map_smul] at h
    exact eq_add_of_sub_eq h
  have hRm_eq : Rm (A x) = (x : H) - (Complex.I * a) • Rm (x : H) := by
    have h := resolvent_apply_shift A hA (-Complex.I * a) hzm x
    rw [shiftOp_apply, map_sub, map_smul] at h
    have : (-Complex.I * a) • Rm (x : H) = -((Complex.I * a) • Rm (x : H)) := by
      rw [neg_mul, neg_smul]
    rw [this, sub_neg_eq_add] at h
    exact eq_sub_of_add_eq h
  have hdiff : (Rp - Rm) (A x) = (Complex.I * a) • (Rp (x : H) + Rm (x : H)) := by
    change Rp (A x) - Rm (A x) = _
    rw [hRp_eq, hRm_eq, smul_add]
    abel
  have hprod : (Rp ∘L Rm) (A x) = (2 : ℂ)⁻¹ • (Rp (x : H) + Rm (x : H)) := by
    have h2ia : (2 * Complex.I * a : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have heq := congrArg (fun T : H →L[ℂ] H => T (A x)) hsub
    change (Rp - Rm) (A x) = (2 * Complex.I * a) • (Rp ∘L Rm) (A x) at heq
    rw [hdiff] at heq
    have h2 : (2 * Complex.I * a) • ((2 : ℂ)⁻¹ • (Rp (x : H) + Rm (x : H))) =
        (Complex.I * a) • (Rp (x : H) + Rm (x : H)) := by
      rw [smul_smul]; congr 1; field_simp
    exact smul_right_injective H h2ia (heq.symm.trans h2.symm)
  change ((a ^ 2) / 2) • (Rp (x : H) + Rm (x : H)) =
    (resApproxPos A hA n ∘L resApproxNeg A hA n) (A x)
  rw [hfact]
  change ((a ^ 2) / 2) • (Rp (x : H) + Rm (x : H)) = (a ^ 2) • (Rp ∘L Rm) (A x)
  rw [hprod, smul_smul]
  congr 1

/-- On `A.domain`, the Yosida approximants converge strongly: `A_n x → A x`. -/
theorem tendsto_approxOp_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) :
    Tendsto (fun n : ℕ => approxOp A hA n (x : H)) atTop (𝓝 (A x)) := by
  have heq : (fun n : ℕ => approxOp A hA n (x : H)) =
      fun n => resApproxPos A hA n (resApproxNeg A hA n (A x)) :=
    funext fun n => approxOp_apply_domain A hA n x
  rw [heq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_resApproxPos A hA (A x))
    (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_resApproxNeg A hA (A x))
    (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsplit : resApproxPos A hA n (resApproxNeg A hA n (A x)) - A x =
      resApproxPos A hA n (resApproxNeg A hA n (A x) - A x) +
        (resApproxPos A hA n (A x) - A x) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖resApproxPos A hA n (resApproxNeg A hA n (A x) - A x)‖ < ε / 2 := by
    calc ‖resApproxPos A hA n (resApproxNeg A hA n (A x) - A x)‖
        ≤ ‖resApproxPos A hA n‖ * ‖resApproxNeg A hA n (A x) - A x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖resApproxNeg A hA n (A x) - A x‖ :=
          mul_le_mul_of_nonneg_right (norm_resApproxPos_le_one A hA n) (norm_nonneg _)
      _ = dist (resApproxNeg A hA n (A x)) (A x) := by rw [one_mul, dist_eq_norm]
      _ < ε / 2 := hN₂ n (le_of_max_le_right hn)
  have h2 : ‖resApproxPos A hA n (A x) - A x‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### Approximating bounded unitary groups -/

/-- Bounded unitary group `U_n(t) = exp(-i t A_n)`. -/
def approxGroup (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) (t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • approxOp A hA n)

theorem approxGroup_zero (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    approxGroup A hA n 0 = 1 := by
  simp [approxGroup]

theorem approxGroup_add (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) (s t : ℝ) :
    approxGroup A hA n (s + t) = approxGroup A hA n s ∘L approxGroup A hA n t := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hcomm : Commute ((-Complex.I * (s : ℂ)) • approxOp A hA n)
      ((-Complex.I * (t : ℂ)) • approxOp A hA n) :=
    (Commute.refl (approxOp A hA n)).smul_left _ |>.smul_right _
  have hsum : (-Complex.I * ((s + t : ℝ) : ℂ)) • approxOp A hA n =
      (-Complex.I * (s : ℂ)) • approxOp A hA n + (-Complex.I * (t : ℂ)) • approxOp A hA n := by
    rw [← add_smul]; congr 1; push_cast; ring
  rw [approxGroup, hsum, NormedSpace.exp_add_of_commute hcomm]
  rfl

theorem approxGroup_adjoint (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) (t : ℝ) :
    (approxGroup A hA n t).adjoint = approxGroup A hA n (-t) := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hstar_exp : ∀ T : H →L[ℂ] H, (NormedSpace.exp T).adjoint = NormedSpace.exp T.adjoint := by
    intro T
    exact NormedSpace.star_exp T
  rw [approxGroup, approxGroup, hstar_exp, map_smulₛₗ]
  have hstar_c : starRingEnd ℂ (-Complex.I * (t : ℂ)) = -Complex.I * ((-t : ℝ) : ℂ) := by
    simp [mul_neg]
  rw [hstar_c, adjoint_approxOp]

theorem approxGroup_norm_map (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) (t : ℝ) (ψ : H) :
    ‖approxGroup A hA n t ψ‖ = ‖ψ‖ := by
  have hinner : ⟪approxGroup A hA n t ψ, approxGroup A hA n t ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, approxGroup_adjoint]
    change ⟪ψ, (approxGroup A hA n (-t) ∘L approxGroup A hA n t) ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ
    rw [← approxGroup_add, neg_add_cancel, approxGroup_zero]
    rfl
  have hsq : ‖approxGroup A hA n t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  nlinarith [norm_nonneg (approxGroup A hA n t ψ), norm_nonneg ψ]

theorem approxGroup_comm_approxOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n m : ℕ) (t : ℝ) :
    Commute (approxGroup A hA n t) (approxOp A hA m) :=
  ((approxOp_comm A hA n m).smul_left _).exp_left

private lemma approxGroup_eq_exp_real_smul (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ)
    (s : ℝ) :
    approxGroup A hA n s = NormedSpace.exp (s • ((-Complex.I) • approxOp A hA n)) := by
  rw [approxGroup]
  congr 1
  rw [show s • ((-Complex.I) • approxOp A hA n) =
      (s : ℂ) • ((-Complex.I) • approxOp A hA n) from (Complex.coe_smul s _).symm,
    smul_smul, mul_comm]

theorem hasDerivAt_approxGroup_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ)
    (t : ℝ) (ψ : H) :
    HasDerivAt (fun s : ℝ => approxGroup A hA n s ψ)
      ((-Complex.I) • approxGroup A hA n t (approxOp A hA n ψ)) t := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hderiv_op : HasDerivAt (fun s : ℝ => approxGroup A hA n s)
      (approxGroup A hA n t * ((-Complex.I) • approxOp A hA n)) t := by
    have h := hasDerivAt_exp_smul_const ((-Complex.I) • approxOp A hA n) t
    have heq : (fun s : ℝ => NormedSpace.exp (s • ((-Complex.I) • approxOp A hA n))) =
        fun s : ℝ => approxGroup A hA n s :=
      funext fun s => (approxGroup_eq_exp_real_smul A hA n s).symm
    rw [heq, ← approxGroup_eq_exp_real_smul A hA n t] at h
    exact h
  let ev : (H →L[ℂ] H) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ
  have happ := ev.hasFDerivAt.comp_hasDerivAt t hderiv_op
  change HasDerivAt (fun s : ℝ => approxGroup A hA n s ψ)
    (approxGroup A hA n t (((-Complex.I) • approxOp A hA n) ψ)) t at happ
  simpa [map_smul] using happ

/-- Duhamel difference bound for commuting Yosida unitary groups:
`‖U_n(t) ψ - U_m(t) ψ‖ ≤ |t| * ‖A_n ψ - A_m ψ‖`. -/
theorem norm_approxGroup_sub_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (n m : ℕ) (t : ℝ) (ψ : H) :
    ‖approxGroup A hA n t ψ - approxGroup A hA m t ψ‖ ≤
      |t| * ‖approxOp A hA n ψ - approxOp A hA m ψ‖ := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  let g : ℝ → H := fun s => approxGroup A hA n (t - s) (approxGroup A hA m s ψ)
  let g' : ℝ → H := fun s =>
    Complex.I • approxGroup A hA n (t - s)
      (approxGroup A hA m s (approxOp A hA n ψ - approxOp A hA m ψ))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    let R : (H →L[ℂ] H) →L[ℝ] (H →L[ℝ] H) :=
      LinearMap.mkContinuous
        { toFun := fun T : H →L[ℂ] H => T.restrictScalars ℝ
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } 1
        fun T => by
          rw [one_mul]
          exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
            fun x => ContinuousLinearMap.le_opNorm T x
    have h1 : HasDerivAt (fun r : ℝ => (approxGroup A hA n (t - r)).restrictScalars ℝ)
        ((-(approxGroup A hA n (t - s) * ((-Complex.I) • approxOp A hA n))).restrictScalars ℝ)
        s := by
      have hlin : HasDerivAt (fun r : ℝ => t - r) (-1) s := (hasDerivAt_id s).const_sub t
      have hop : HasDerivAt (fun u : ℝ => approxGroup A hA n u)
          (approxGroup A hA n (t - s) * ((-Complex.I) • approxOp A hA n)) (t - s) := by
        have h := hasDerivAt_exp_smul_const ((-Complex.I) • approxOp A hA n) (t - s)
        have heq : (fun u : ℝ => NormedSpace.exp (u • ((-Complex.I) • approxOp A hA n))) =
            fun u : ℝ => approxGroup A hA n u :=
          funext fun u => (approxGroup_eq_exp_real_smul A hA n u).symm
        rw [heq, ← approxGroup_eq_exp_real_smul A hA n (t - s)] at h
        exact h
      have hcomp := hop.scomp s hlin
      have hres := R.hasFDerivAt.comp_hasDerivAt s hcomp
      change HasDerivAt (fun r : ℝ => (approxGroup A hA n (t - r)).restrictScalars ℝ)
        (((-1 : ℝ) • (approxGroup A hA n (t - s) *
          ((-Complex.I) • approxOp A hA n))).restrictScalars ℝ) s at hres
      simpa using hres
    have h2 := hasDerivAt_approxGroup_apply A hA m s ψ
    have hprod := h1.clm_apply h2
    refine hprod.congr_deriv ?_
    have hc1 := approxGroup_comm_approxOp A hA m n s
    have hcomm_eq : approxGroup A hA m s (approxOp A hA n ψ) =
        approxOp A hA n (approxGroup A hA m s ψ) :=
      congrArg (fun T : H →L[ℂ] H => T ψ) hc1.eq
    change -(approxGroup A hA n (t - s) ((-Complex.I) • approxOp A hA n (approxGroup A hA m s ψ))) +
        approxGroup A hA n (t - s) ((-Complex.I) • approxGroup A hA m s (approxOp A hA m ψ)) =
      Complex.I • approxGroup A hA n (t - s)
        (approxGroup A hA m s (approxOp A hA n ψ - approxOp A hA m ψ))
    rw [← hcomm_eq, map_sub, map_sub, map_smul, map_smul]
    module
  have hnorm_g' : ∀ s : ℝ, ‖g' s‖ = ‖approxOp A hA n ψ - approxOp A hA m ψ‖ := by
    intro s
    simp only [g', norm_smul, Complex.norm_I, one_mul, approxGroup_norm_map]
  have hgt : g t = approxGroup A hA m t ψ := by simp [g, approxGroup_zero]
  have hg0 : g 0 = approxGroup A hA n t ψ := by simp [g, approxGroup_zero]
  rw [norm_sub_rev, ← hgt, ← hg0]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (s := Set.univ) (x := 0) (y := t)
    (C := ‖approxOp A hA n ψ - approxOp A hA m ψ‖)
    (fun s _ => (hg_deriv s).hasDerivWithinAt)
    (fun s _ => (hnorm_g' s).le)
    convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa [Real.norm_eq_abs, sub_zero, mul_comm] using hmvt

/-! ### Construction of `unitaryGroupOfSelfAdjoint` and Stone's theorem -/

theorem cauchySeq_approxGroup (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (ψ : H) :
    CauchySeq (fun n : ℕ => approxGroup A hA n t ψ) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨x, hxdist, hxdom⟩ := Metric.dense_iff.mp hA.dense_domain ψ (ε / 3) (by linarith)
  have ht_pos : 0 < |t| + 1 := by positivity
  have hcx := (tendsto_approxOp_domain A hA ⟨x, hxdom⟩).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcx (ε / (3 * (|t| + 1))) (by positivity)
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  have hsplit : approxGroup A hA n t ψ - approxGroup A hA m t ψ =
      approxGroup A hA n t (ψ - x) +
        (approxGroup A hA n t x - approxGroup A hA m t x) +
        approxGroup A hA m t (x - ψ) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have h1 : ‖approxGroup A hA n t (ψ - x)‖ < ε / 3 := by
    rw [approxGroup_norm_map, ← dist_eq_norm, dist_comm]; exact hxdist
  have h3 : ‖approxGroup A hA m t (x - ψ)‖ < ε / 3 := by
    rw [approxGroup_norm_map, ← dist_eq_norm]; exact hxdist
  have h2 : ‖approxGroup A hA n t x - approxGroup A hA m t x‖ < ε / 3 := by
    have hdu := norm_approxGroup_sub_le A hA n m t x
    have hnm : ‖approxOp A hA n x - approxOp A hA m x‖ < ε / (3 * (|t| + 1)) := by
      simpa [dist_eq_norm] using hN n hn m hm
    calc ‖approxGroup A hA n t x - approxGroup A hA m t x‖
        ≤ |t| * ‖approxOp A hA n x - approxOp A hA m x‖ := hdu
      _ ≤ (|t| + 1) * ‖approxOp A hA n x - approxOp A hA m x‖ := by
          gcongr; linarith
      _ < (|t| + 1) * (ε / (3 * (|t| + 1))) :=
          mul_lt_mul_of_pos_left hnm ht_pos
      _ = ε / 3 := by field_simp
  calc ‖approxGroup A hA n t (ψ - x) + (approxGroup A hA n t x - approxGroup A hA m t x) +
          approxGroup A hA m t (x - ψ)‖
      ≤ ‖approxGroup A hA n t (ψ - x)‖ + ‖approxGroup A hA n t x - approxGroup A hA m t x‖ +
          ‖approxGroup A hA m t (x - ψ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

/-- Strong limit operator `U(t) = s-lim_{n→∞} exp(-i t A_n)`. -/
def limitOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ψ =>
        Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_approxGroup A hA t ψ))
      map_add' := fun ψ₁ ψ₂ => by
        have h1 := Classical.choose_spec
          (cauchySeq_tendsto_of_complete (cauchySeq_approxGroup A hA t ψ₁))
        have h2 := Classical.choose_spec
          (cauchySeq_tendsto_of_complete (cauchySeq_approxGroup A hA t ψ₂))
        have h12 := Classical.choose_spec
          (cauchySeq_tendsto_of_complete (cauchySeq_approxGroup A hA t (ψ₁ + ψ₂)))
        have hsum := h1.add h2
        simp_rw [← map_add] at hsum
        exact tendsto_nhds_unique h12 hsum
      map_smul' := fun c ψ => by
        have h1 := Classical.choose_spec
          (cauchySeq_tendsto_of_complete (cauchySeq_approxGroup A hA t ψ))
        have hc := Classical.choose_spec
          (cauchySeq_tendsto_of_complete (cauchySeq_approxGroup A hA t (c • ψ)))
        have hsm := h1.const_smul c
        simp_rw [← map_smul] at hsm
        exact tendsto_nhds_unique hc hsm }
    1 fun ψ => by
      have h := Classical.choose_spec
        (cauchySeq_tendsto_of_complete (cauchySeq_approxGroup A hA t ψ))
      have hnorm : Tendsto (fun n => ‖approxGroup A hA n t ψ‖) atTop
          (𝓝 ‖Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_approxGroup A hA t ψ))‖) :=
        h.norm
      simp_rw [approxGroup_norm_map] at hnorm
      rw [one_mul]
      exact (tendsto_nhds_unique hnorm tendsto_const_nhds).le

theorem tendsto_approxGroup_limitOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (ψ : H) :
    Tendsto (fun n : ℕ => approxGroup A hA n t ψ) atTop (𝓝 (limitOp A hA t ψ)) := by
  exact Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_approxGroup A hA t ψ))

/-- The strongly continuous one-parameter unitary group `e^{-i t A}` generated by a
self-adjoint operator `A`. -/
def unitaryGroupOfSelfAdjoint (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : UnitaryGroup H where
  toFun := limitOp A hA
  map_zero' := by
    ext ψ
    have h := tendsto_approxGroup_limitOp A hA 0 ψ
    simp_rw [approxGroup_zero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  map_add' s t := by
    ext ψ
    have h_lhs := tendsto_approxGroup_limitOp A hA (s + t) ψ
    have hs := tendsto_approxGroup_limitOp A hA s (limitOp A hA t ψ)
    have ht := tendsto_approxGroup_limitOp A hA t ψ
    have h_rhs : Tendsto (fun n => approxGroup A hA n s (approxGroup A hA n t ψ)) atTop
        (𝓝 (limitOp A hA s (limitOp A hA t ψ))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hs (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hsplit : approxGroup A hA n s (approxGroup A hA n t ψ) -
            limitOp A hA s (limitOp A hA t ψ) =
          approxGroup A hA n s (approxGroup A hA n t ψ - limitOp A hA t ψ) +
            (approxGroup A hA n s (limitOp A hA t ψ) - limitOp A hA s (limitOp A hA t ψ)) := by
        rw [map_sub]; abel
      rw [hsplit]
      have h1 : ‖approxGroup A hA n s (approxGroup A hA n t ψ - limitOp A hA t ψ)‖ < ε / 2 := by
        rw [approxGroup_norm_map, ← dist_eq_norm]; exact hN₂ n (le_of_max_le_right hn)
      have h2 : ‖approxGroup A hA n s (limitOp A hA t ψ) - limitOp A hA s (limitOp A hA t ψ)‖ <
          ε / 2 := by
        simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
      exact (norm_add_le _ _).trans_lt (by linarith)
    have h_rhs' : Tendsto (fun n => approxGroup A hA n (s + t) ψ) atTop
        (𝓝 (limitOp A hA s (limitOp A hA t ψ))) := by
      refine h_rhs.congr fun n => ?_
      rw [approxGroup_add]; rfl
    exact tendsto_nhds_unique h_lhs h_rhs'
  adjoint_eq' t := by
    ext ψ
    refine ext_inner_left ℂ fun φ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_approxGroup_limitOp A hA t φ)
      (tendsto_const_nhds (x := ψ))
    have h2 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := φ))
      (tendsto_approxGroup_limitOp A hA (-t) ψ)
    have h1' : Tendsto (fun n => ⟪φ, approxGroup A hA n (-t) ψ⟫_ℂ) atTop
        (𝓝 ⟪limitOp A hA t φ, ψ⟫_ℂ) := by
      refine h1.congr fun n => ?_
      rw [← ContinuousLinearMap.adjoint_inner_right, approxGroup_adjoint]
    exact tendsto_nhds_unique h1' h2
  strong_cont' ψ := by
    rw [Metric.continuous_iff]
    intro t ε hε
    obtain ⟨x, hxdist, hxdom⟩ := Metric.dense_iff.mp hA.dense_domain ψ (ε / 3) (by linarith)
    have hlip : ∀ s : ℝ, ‖limitOp A hA s x - limitOp A hA t x‖ ≤ |s - t| * ‖A ⟨x, hxdom⟩‖ := by
      intro s
      have hsub_n : ∀ n : ℕ, ‖approxGroup A hA n s x - approxGroup A hA n t x‖ ≤
          |s - t| * ‖approxOp A hA n x‖ := by
        intro n
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun r => approxGroup A hA n r x)
          (f' := fun r => (-Complex.I) • approxGroup A hA n r (approxOp A hA n x))
          (s := Set.univ) (x := t) (y := s) (C := ‖approxOp A hA n x‖)
          (fun r _ => (hasDerivAt_approxGroup_apply A hA n r x).hasDerivWithinAt)
          (fun r _ => by rw [norm_smul, norm_neg, Complex.norm_I, one_mul, approxGroup_norm_map])
          convex_univ (Set.mem_univ _) (Set.mem_univ _)
        simpa [Real.norm_eq_abs, mul_comm] using hmvt
      have h_lhs : Tendsto (fun n => ‖approxGroup A hA n s x - approxGroup A hA n t x‖) atTop
          (𝓝 ‖limitOp A hA s x - limitOp A hA t x‖) :=
        ((tendsto_approxGroup_limitOp A hA s x).sub (tendsto_approxGroup_limitOp A hA t x)).norm
      have h_rhs : Tendsto (fun n => |s - t| * ‖approxOp A hA n x‖) atTop
          (𝓝 (|s - t| * ‖A ⟨x, hxdom⟩‖)) :=
        ((tendsto_approxOp_domain A hA ⟨x, hxdom⟩).norm).const_mul |s - t|
      exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall hsub_n)
    refine ⟨(ε / 3) / (‖A ⟨x, hxdom⟩‖ + 1), by positivity, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hsplit : limitOp A hA s ψ - limitOp A hA t ψ =
        limitOp A hA s (ψ - x) + (limitOp A hA s x - limitOp A hA t x) +
          limitOp A hA t (x - ψ) := by
      rw [map_sub, map_sub]; abel
    rw [hsplit]
    have hnorm_lim : ∀ r φ, ‖limitOp A hA r φ‖ = ‖φ‖ := fun r φ => by
      have h := (tendsto_approxGroup_limitOp A hA r φ).norm
      simp_rw [approxGroup_norm_map] at h
      exact tendsto_nhds_unique h tendsto_const_nhds
    have h1 : ‖limitOp A hA s (ψ - x)‖ < ε / 3 := by
      rw [hnorm_lim, ← dist_eq_norm, dist_comm]; exact hxdist
    have h3 : ‖limitOp A hA t (x - ψ)‖ < ε / 3 := by
      rw [hnorm_lim, ← dist_eq_norm]; exact hxdist
    have h2 : ‖limitOp A hA s x - limitOp A hA t x‖ < ε / 3 := by
      have hd : |s - t| < (ε / 3) / (‖A ⟨x, hxdom⟩‖ + 1) := by simpa [Real.dist_eq] using hs
      calc ‖limitOp A hA s x - limitOp A hA t x‖
          ≤ |s - t| * ‖A ⟨x, hxdom⟩‖ := hlip s
        _ ≤ |s - t| * (‖A ⟨x, hxdom⟩‖ + 1) := by gcongr; linarith
        _ < ((ε / 3) / (‖A ⟨x, hxdom⟩‖ + 1)) * (‖A ⟨x, hxdom⟩‖ + 1) :=
            mul_lt_mul_of_pos_right hd (by positivity)
        _ = ε / 3 := by field_simp
    calc ‖limitOp A hA s (ψ - x) + (limitOp A hA s x - limitOp A hA t x) +
            limitOp A hA t (x - ψ)‖
        ≤ ‖limitOp A hA s (ψ - x)‖ + ‖limitOp A hA s x - limitOp A hA t x‖ +
            ‖limitOp A hA t (x - ψ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε := by linarith

/-- **Duhamel integral identity** on `A.domain`:
`U(t) x - x = -i ∫₀^t U(s) (A x) ds`. -/
theorem unitaryGroupOfSelfAdjoint_sub_eq_integral (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) :
    unitaryGroupOfSelfAdjoint A hA t (x : H) - (x : H) =
      (-Complex.I) • ∫ s in (0 : ℝ)..t, unitaryGroupOfSelfAdjoint A hA s (A x) := by
  have hftc : ∀ n : ℕ, approxGroup A hA n t (x : H) - (x : H) =
      (-Complex.I) • ∫ s in (0 : ℝ)..t, approxGroup A hA n s (approxOp A hA n (x : H)) := by
    intro n
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r => approxGroup A hA n r (x : H))
          ((-Complex.I) • approxGroup A hA n s (approxOp A hA n (x : H))) s :=
      fun s _ => hasDerivAt_approxGroup_apply A hA n s (x : H)
    have hcont : Continuous
        (fun s => (-Complex.I) • approxGroup A hA n s (approxOp A hA n (x : H))) :=
      (continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_approxGroup_apply A hA n s (approxOp A hA n (x : H))).continuousAt).const_smul _
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
    rw [approxGroup_zero, one_apply_eq_self] at hi
    rw [← hi, intervalIntegral.integral_smul]
  have h_lhs : Tendsto (fun n => approxGroup A hA n t (x : H) - (x : H)) atTop
      (𝓝 (unitaryGroupOfSelfAdjoint A hA t (x : H) - (x : H))) :=
    (tendsto_approxGroup_limitOp A hA t (x : H)).sub tendsto_const_nhds
  have h_int : Tendsto (fun n => ∫ s in (0 : ℝ)..t, approxGroup A hA n s (approxOp A hA n (x : H)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, unitaryGroupOfSelfAdjoint A hA s (A x))) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ (tendsto_approxOp_domain A hA x))
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => B) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      have hc : Continuous (fun s => approxGroup A hA n s (approxOp A hA n (x : H))) :=
        continuous_iff_continuousAt.mpr fun s =>
          (hasDerivAt_approxGroup_apply A hA n s (approxOp A hA n (x : H))).continuousAt
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun s _ => ?_
      rw [approxGroup_norm_map]
      exact hB _ (Set.mem_range_self n)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun s _ => ?_
      have h1 := tendsto_approxGroup_limitOp A hA s (A x)
      have h2 := tendsto_approxOp_domain A hA x
      rw [Metric.tendsto_atTop] at h1 h2 ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := h2 (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hsplit : approxGroup A hA n s (approxOp A hA n (x : H)) -
            unitaryGroupOfSelfAdjoint A hA s (A x) =
          approxGroup A hA n s (approxOp A hA n (x : H) - A x) +
            (approxGroup A hA n s (A x) - unitaryGroupOfSelfAdjoint A hA s (A x)) := by
        rw [map_sub]; abel
      rw [hsplit]
      have ha : ‖approxGroup A hA n s (approxOp A hA n (x : H) - A x)‖ < ε / 2 := by
        rw [approxGroup_norm_map, ← dist_eq_norm]; exact hN₂ n (le_of_max_le_right hn)
      have hb : ‖approxGroup A hA n s (A x) - unitaryGroupOfSelfAdjoint A hA s (A x)‖ <
          ε / 2 := by
        change ‖approxGroup A hA n s (A x) - limitOp A hA s (A x)‖ < ε / 2
        simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
      exact (norm_add_le _ _).trans_lt (by linarith)
  have h_rhs := h_int.const_smul (-Complex.I)
  simp_rw [← hftc] at h_rhs
  exact tendsto_nhds_unique h_lhs h_rhs

/-- **Stone's theorem (existence)**: the generator of `unitaryGroupOfSelfAdjoint A hA`
equals `A`. -/
theorem generator_unitaryGroupOfSelfAdjoint (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    UnitaryGroup.generator (unitaryGroupOfSelfAdjoint A hA) = A := by
  set U := unitaryGroupOfSelfAdjoint A hA
  have hle : A ≤ UnitaryGroup.generator U := by
    have hmem : ∀ x : A.domain,
        ∃ hdom : (x : H) ∈ (UnitaryGroup.generator U).domain,
          UnitaryGroup.generator U ⟨(x : H), hdom⟩ = A x := by
      intro x
      have hc : Continuous (fun s => U s (A x)) := U.continuous_apply (A x)
      have hderiv : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, U s (A x)) (U 0 (A x)) 0 :=
        intervalIntegral.integral_hasDerivAt_right
          (hc.intervalIntegrable 0 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
      rw [U.map_zero, one_apply_eq_self] at hderiv
      have hslope := hderiv.tendsto_slope_zero.const_smul (-Complex.I)
      have htend : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (U t (x : H) - (x : H)))
          (𝓝[≠] 0) (𝓝 (-Complex.I • A x)) := by
        refine hslope.congr fun t => ?_
        simp only [zero_add, intervalIntegral.integral_same, sub_zero]
        rw [unitaryGroupOfSelfAdjoint_sub_eq_integral A hA t x, smul_comm,
          ← Complex.ofReal_inv, Complex.coe_smul]
      exact UnitaryGroup.generator_eq_of_tendsto U htend
    refine ⟨fun x hx => (hmem ⟨x, hx⟩).1, ?_⟩
    intro x y hxy
    have hx := (hmem x).2
    have heq : y = ⟨(x : H), (hmem x).1⟩ := Subtype.ext hxy.symm
    rw [heq, hx]
  have hsym : IsSymmetric (UnitaryGroup.generator U) :=
    isSymmetric_of_isSelfAdjoint (UnitaryGroup.generator_isSelfAdjoint U)
  exact (isSelfAdjoint_maximal hA hsym hle).symm

/-- **Stone's theorem (uniqueness)**: two strongly continuous unitary groups with the same
generator coincide everywhere. -/
theorem unitaryGroup_eq_of_generator_eq {U V : UnitaryGroup H}
    (h : UnitaryGroup.generator U = UnitaryGroup.generator V) : U = V := by
  ext t ψ
  have h_on_dom : ∀ x : (UnitaryGroup.generator U).domain, U t (x : H) = V t (x : H) := by
    intro x
    let g : ℝ → H := fun s => V (t - s) (U s (x : H))
    have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      obtain ⟨hs_dom, hs_val⟩ := UnitaryGroup.map_mem_generator_domain U s x
      have hs_domV : U s (x : H) ∈ (UnitaryGroup.generator V).domain := h ▸ hs_dom
      have hs_valV : UnitaryGroup.generator V ⟨U s (x : H), hs_domV⟩ =
          U s (UnitaryGroup.generator U x) := by
        rw [← hs_val]
        exact linearPMap_apply_eq_of_eq h.symm hs_domV hs_dom
      have hd_U : Tendsto (fun r : ℝ => ((r : ℂ)⁻¹) • (U (s + r) (x : H) - U s (x : H)))
          (𝓝[≠] 0) (𝓝 (-Complex.I • U s (UnitaryGroup.generator U x))) := by
        have ht := UnitaryGroup.generator_tendsto U ⟨U s (x : H), hs_dom⟩
        rw [hs_val] at ht
        refine ht.congr fun r => ?_
        congr 1
        rw [show U r (U s (x : H)) = U (r + s) (x : H) from (U.map_add_apply r s (x : H)).symm,
          add_comm r s]
      have hd_V : Tendsto (fun r : ℝ =>
            ((r : ℂ)⁻¹) • (V (t - s - r) (U s (x : H)) - V (t - s) (U s (x : H))))
          (𝓝[≠] 0) (𝓝 (Complex.I • V (t - s) (U s (UnitaryGroup.generator U x)))) := by
        have hneg : Tendsto (fun r : ℝ => -r) (𝓝[≠] 0) (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [neg_zero] using
              (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with r hr; exact neg_ne_zero.mpr hr)
        have ht := (UnitaryGroup.generator_tendsto V ⟨U s (x : H), hs_domV⟩).comp hneg
        rw [hs_valV] at ht
        have hcomp := (((V (t - s)).continuous.tendsto _).comp ht).neg
        have hfun : (fun r : ℝ =>
            -(V (t - s) ((((-r : ℝ) : ℂ)⁻¹) • (V (-r) (U s (x : H)) - U s (x : H))))) =
            fun r : ℝ =>
              ((r : ℂ)⁻¹) •
                (V (t - s - r) (U s (x : H)) - V (t - s) (U s (x : H))) := by
          funext r
          rw [map_smul, map_sub, ← V.map_add_apply (t - s) (-r)]
          push_cast; rw [inv_neg, neg_smul, neg_neg, ← sub_eq_add_neg]
        have hlim : -(V (t - s) (-Complex.I • U s (UnitaryGroup.generator U x))) =
            Complex.I • V (t - s) (U s (UnitaryGroup.generator U x)) := by
          rw [map_smul, neg_smul, neg_neg]
        rw [← hlim]
        exact hcomp.congr fun r => congrFun hfun r
      have hslope : Tendsto (fun r : ℝ => r⁻¹ • (g (s + r) - g s)) (𝓝[≠] 0) (𝓝 0) := by
        have heq : (fun r : ℝ => r⁻¹ • (g (s + r) - g s)) =
            fun r => V (t - s - r) (((r : ℂ)⁻¹) • (U (s + r) (x : H) - U s (x : H))) +
              ((r : ℂ)⁻¹) • (V (t - s - r) (U s (x : H)) - V (t - s) (U s (x : H))) := by
          funext r
          change r⁻¹ • (V (t - (s + r)) (U (s + r) (x : H)) - V (t - s) (U s (x : H))) = _
          have hr_smul : ∀ v : H, r⁻¹ • v = ((r : ℂ)⁻¹) • v := fun v => by
            rw [← Complex.coe_smul, Complex.ofReal_inv]
          rw [show t - (s + r) = t - s - r by ring, hr_smul, map_smul, map_sub, ← smul_add]
          congr 1; abel
        rw [heq]
        have hfirst : Tendsto (fun r : ℝ =>
            V (t - s - r) (((r : ℂ)⁻¹) • (U (s + r) (x : H) - U s (x : H)))) (𝓝[≠] 0)
            (𝓝 (V (t - s) (-Complex.I • U s (UnitaryGroup.generator U x)))) := by
          set φ := -Complex.I • U s (UnitaryGroup.generator U x)
          rw [Metric.tendsto_nhds]
          intro ε hε
          have h1 := Metric.tendsto_nhds.mp hd_U (ε / 2) (half_pos hε)
          have hcontV : Tendsto (fun r : ℝ => V (t - s - r) φ) (𝓝[≠] 0) (𝓝 (V (t - s) φ)) := by
            have hc : Continuous (fun r : ℝ => V (t - s - r) φ) :=
              (V.continuous_apply φ).comp (continuous_const.sub continuous_id)
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          have h2 := Metric.tendsto_nhds.mp hcontV (ε / 2) (half_pos hε)
          filter_upwards [h1, h2] with r hr1 hr2
          rw [dist_eq_norm] at hr1 hr2 ⊢
          have hsplit : V (t - s - r) (((r : ℂ)⁻¹) • (U (s + r) (x : H) - U s (x : H))) -
                V (t - s) φ =
              V (t - s - r) (((r : ℂ)⁻¹) • (U (s + r) (x : H) - U s (x : H)) - φ) +
                (V (t - s - r) φ - V (t - s) φ) := by
            rw [map_sub]; abel
          rw [hsplit]
          have ha : ‖V (t - s - r) (((r : ℂ)⁻¹) • (U (s + r) (x : H) - U s (x : H)) - φ)‖ <
              ε / 2 := by
            rw [V.norm_map]; exact hr1
          exact (norm_add_le _ _).trans_lt (by linarith)
        have hsum := hfirst.add hd_V
        have hzero : V (t - s) (-Complex.I • U s (UnitaryGroup.generator U x)) +
            Complex.I • V (t - s) (U s (UnitaryGroup.generator U x)) = 0 := by
          rw [map_smul]; module
        rwa [hzero] at hsum
      exact hasDerivAt_iff_tendsto_slope_zero.mpr hslope
    have hconst : g t = g 0 :=
      is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
        (fun s => (hderiv s).deriv) t 0
    simpa [g, U.map_zero, V.map_zero] using hconst
  have hdense := (UnitaryGroup.generator_isSelfAdjoint U).dense_domain
  have hfun : (U t : H → H) = (V t : H → H) :=
    Continuous.ext_on hdense (U t).continuous (V t).continuous
      (fun φ hφ => h_on_dom ⟨φ, hφ⟩)
  exact congrFun hfun ψ

/-- **Energy conservation**: `⟨U(t) x, A (U(t) x)⟩ = ⟨x, A x⟩` for `x ∈ D(A)`. -/
theorem energy_conservation (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : A.domain) :
    ∃ hmem : unitaryGroupOfSelfAdjoint A hA t (x : H) ∈ A.domain,
      ⟪unitaryGroupOfSelfAdjoint A hA t (x : H),
        A ⟨unitaryGroupOfSelfAdjoint A hA t (x : H), hmem⟩⟫_ℂ = ⟪(x : H), A x⟫_ℂ := by
  set U := unitaryGroupOfSelfAdjoint A hA
  have hgen := generator_unitaryGroupOfSelfAdjoint A hA
  have hx_gen : (x : H) ∈ (UnitaryGroup.generator U).domain := hgen.symm ▸ x.2
  obtain ⟨hmem_g, hval_g⟩ := UnitaryGroup.map_mem_generator_domain U t ⟨(x : H), hx_gen⟩
  have hmem : U t (x : H) ∈ A.domain :=
    (SetLike.ext_iff.mp (congrArg LinearPMap.domain hgen) (U t (x : H))).mp hmem_g
  refine ⟨hmem, ?_⟩
  have hcomm : A ⟨U t (x : H), hmem⟩ = U t (A x) := by
    have h1 := linearPMap_apply_eq_of_eq hgen hmem_g hmem
    have h2 := linearPMap_apply_eq_of_eq hgen hx_gen x.2
    rw [← h1, hval_g, h2]
  rw [hcomm, U.inner_map_map]

/-- **Ehrenfest's identity**: for a bounded observable `B : H →L[ℂ] H` and `x ∈ D(A)`,
`d/dt ⟨U(t) x, B U(t) x⟩|_{t=0} = i (⟨A x, B x⟩ - ⟨x, B (A x)⟩)`. -/
theorem ehrenfest_identity (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (x : A.domain) :
    HasDerivAt (fun t : ℝ =>
      ⟪unitaryGroupOfSelfAdjoint A hA t (x : H), B (unitaryGroupOfSelfAdjoint A hA t (x : H))⟫_ℂ)
      (Complex.I * (⟪A x, B (x : H)⟫_ℂ - ⟪(x : H), B (A x)⟫_ℂ)) 0 := by
  set U := unitaryGroupOfSelfAdjoint A hA
  have hgen := generator_unitaryGroupOfSelfAdjoint A hA
  have hx_gen : (x : H) ∈ (UnitaryGroup.generator U).domain := hgen.symm ▸ x.2
  have hd_x : HasDerivAt (fun t : ℝ => U t (x : H)) (-Complex.I • A x) 0 := by
    refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
    have ht := UnitaryGroup.generator_tendsto U ⟨(x : H), hx_gen⟩
    have hval := linearPMap_apply_eq_of_eq hgen hx_gen x.2
    rw [hval] at ht
    refine ht.congr fun t => ?_
    simp only [zero_add, U.map_zero, one_apply_eq_self]
    rw [← Complex.coe_smul, Complex.ofReal_inv]
  have hd_Bx : HasDerivAt (fun t : ℝ => B (U t (x : H))) (-Complex.I • B (A x)) 0 := by
    have h := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd_x
    change HasDerivAt (fun t : ℝ => B (U t (x : H))) (B (-Complex.I • A x)) 0 at h
    simpa [map_smul] using h
  have hd_inner := hd_x.inner ℂ hd_Bx
  refine hd_inner.congr_deriv ?_
  rw [U.map_zero, one_apply_eq_self, inner_smul_left, inner_smul_right]
  have hconj : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  rw [hconj]
  ring

/-! ### Lecture 2 capstone -/

/-- **Theorem 0.2 (`thm:q2-stone-unitary-group`)**: Stone's bijection between self-adjoint
operators and strongly continuous one-parameter unitary groups, Bochner Laplace resolvent
identification, energy conservation, and Ehrenfest's identity. -/
theorem thm_stone_unitary_group :
    (∀ U : UnitaryGroup H,
      IsSelfAdjoint (UnitaryGroup.generator U) ∧
      ∀ (z : ℂ) (hz : 0 < z.im) (ψ : H),
        resolvent (UnitaryGroup.generator U) (UnitaryGroup.generator_isSelfAdjoint U)
          z (ne_of_gt hz) ψ = UnitaryGroup.laplacePos U z ψ) ∧
    (∀ (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A),
      UnitaryGroup.generator (unitaryGroupOfSelfAdjoint A hA) = A ∧
      (∀ V : UnitaryGroup H, UnitaryGroup.generator V = A →
        V = unitaryGroupOfSelfAdjoint A hA) ∧
      (∀ (t : ℝ) (x : A.domain),
        ∃ hmem : unitaryGroupOfSelfAdjoint A hA t (x : H) ∈ A.domain,
          ⟪unitaryGroupOfSelfAdjoint A hA t (x : H),
            A ⟨unitaryGroupOfSelfAdjoint A hA t (x : H), hmem⟩⟫_ℂ = ⟪(x : H), A x⟫_ℂ)) :=
  ⟨fun U => ⟨UnitaryGroup.generator_isSelfAdjoint U,
      fun z hz ψ => UnitaryGroup.resolvent_generator_eq_laplacePos U z hz ψ⟩,
   fun A hA => ⟨generator_unitaryGroupOfSelfAdjoint A hA,
      fun _ hV => unitaryGroup_eq_of_generator_eq
        (hV.trans (generator_unitaryGroupOfSelfAdjoint A hA).symm),
      fun t x => energy_conservation A hA t x⟩⟩

end BotgeQuantum2Lean.Core
