/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Convolution
public import BotgeAnalysisLean.SU3OSReflection
public import BotgeAnalysisLean.SU3Parseval

/-!
# `SU(3)` Matrix Boltzmann Expansion and Spatial-Slice Transfer Spectral Chain

Establishes the uniform matrix Boltzmann character expansion on `SU(3)`, proves single-plaquette
Haar character convolutions and multi-link chain/ring gluing identities, derives the exact
spectral expansion of `su3SliceTransferKernel` on periodic `L`-link slices (`L ≥ 1`), and
diagonalizes `su3TransferOp L β` on the orthonormal family of Polyakov loop characters
`polyakovCharLp`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Part 1: Matrix Boltzmann Character Expansion and Bounds -/

private theorem su3HaarPlaqWeight_su3Diag (β θ₁ θ₂ : ℝ) :
    su3HaarPlaqWeight β (su3Diag θ₁ θ₂) = Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) := by
  unfold su3HaarPlaqWeight su3CosTrace
  congr 2
  have htr : (su3Diag θ₁ θ₂).mat.trace =
      Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
        Complex.exp (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)) := by
    simp [su3Diag, SU3.mat, Matrix.trace, Fin.sum_univ_three]
  rw [htr, Complex.add_re, Complex.add_re]
  have h1 : (Complex.exp (Complex.I * (θ₁ : ℂ))).re = Real.cos θ₁ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have h2 : (Complex.exp (Complex.I * (θ₂ : ℂ))).re = Real.cos θ₂ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have h3 : (Complex.exp (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ))).re = Real.cos (θ₁ + θ₂) := by
    have he : -Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) = ((-(θ₁ + θ₂) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [he, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [h1, h2, h3]

theorem su3HaarPlaqWeight_le_exp_abs (β : ℝ) (P : SU3) :
    su3HaarPlaqWeight β P ≤ Real.exp |β| := by
  unfold su3HaarPlaqWeight
  refine Real.exp_le_exp.mpr ?_
  have hnorm : ‖P.mat.trace‖ ≤ 3 := by
    simpa [su3MatChar_one_zero, irrepDim_one_zero] using norm_su3MatChar_le 1 0 P
  have habs : |P.mat.trace.re| ≤ 3 := (Complex.abs_re_le_norm P.mat.trace).trans hnorm
  have h1 : |(β / 3) * P.mat.trace.re| ≤ |β| := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hmul : |β| / 3 * |P.mat.trace.re| ≤ |β| / 3 * 3 :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    linarith
  exact (le_abs_self _).trans h1

/-- Matrix Boltzmann character series converges pointwise at every `U : SU3`. -/
theorem su3_mat_boltzmann_hasSum (β : ℝ) (U : SU3) :
    HasSum (fun r : ℕ × ℕ => (su3CharCoeff r.1 r.2 β : ℂ) * su3MatChar r.1 r.2 U)
      (su3HaarPlaqWeight β U : ℂ) := by
  rcases SU3.exists_conj_su3Diag_alcove U with ⟨Q, ⟨θ₁, θ₂⟩, _, rfl⟩
  have hfun : (fun r : ℕ × ℕ =>
      (su3CharCoeff r.1 r.2 β : ℂ) * su3MatChar r.1 r.2 (Q * su3Diag θ₁ θ₂ * Q⁻¹)) =
      fun r => (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 θ₁ θ₂ := by
    funext r
    rw [su3MatChar_conj, su3MatChar_su3Diag]
  rw [hfun, su3HaarPlaqWeight_conj, su3HaarPlaqWeight_su3Diag, Complex.ofReal_exp]
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using
    su3_boltzmann_char_hasSum β θ₁ θ₂

/-- Exact matrix Boltzmann character expansion on `SU(3)`. -/
theorem su3_mat_boltzmann_expansion (β : ℝ) (U : SU3) :
    (su3HaarPlaqWeight β U : ℂ) =
      ∑' r : ℕ × ℕ, (su3CharCoeff r.1 r.2 β : ℂ) * su3MatChar r.1 r.2 U :=
  (su3_mat_boltzmann_hasSum β U).tsum_eq.symm

/-- Termwise norm bound on the matrix Boltzmann character series. -/
theorem norm_su3CharCoeff_mul_matChar_le (β : ℝ) (r : ℕ × ℕ) (U : SU3) :
    ‖(su3CharCoeff r.1 r.2 β : ℂ) * su3MatChar r.1 r.2 U‖ ≤
      |su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_su3MatChar_le r.1 r.2 U) (abs_nonneg _)

/-- Uniform Weierstrass convergence of the matrix Boltzmann expansion on `SU(3)`. -/
theorem su3_mat_boltzmann_tendstoUniformly (β : ℝ) :
    TendstoUniformly
      (fun (s : Finset (ℕ × ℕ)) (U : SU3) =>
        ∑ r ∈ s, (su3CharCoeff r.1 r.2 β : ℂ) * su3MatChar r.1 r.2 U)
      (fun U : SU3 => (su3HaarPlaqWeight β U : ℂ)) Filter.atTop := by
  have hu := tendstoUniformly_tsum (summable_abs_su3CharCoeff_mul_dim β)
    (f := fun (r : ℕ × ℕ) (U : SU3) => (su3CharCoeff r.1 r.2 β : ℂ) * su3MatChar r.1 r.2 U)
    (fun r U => norm_su3CharCoeff_mul_matChar_le β r U)
  have heq : (fun U : SU3 =>
      ∑' r : ℕ × ℕ, (su3CharCoeff r.1 r.2 β : ℂ) * su3MatChar r.1 r.2 U) =
      fun U : SU3 => (su3HaarPlaqWeight β U : ℂ) := by
    ext U
    exact (su3_mat_boltzmann_expansion β U).symm
  rwa [heq] at hu

/-- Upper bound `|c_{p,q}(β)| ≤ z₁(β) d_{p,q}` valid for all `β : ℝ`. -/
theorem abs_su3CharCoeff_le_plaqZ_mul_dim (p q : ℕ) (β : ℝ) :
    |su3CharCoeff p q β| ≤ su3PlaqZ β * (irrepDim p q : ℝ) := by
  have heq := (su3Haar_boltzmann_matChar_eq_charCoeff p q β).symm
  have hnorm : |su3CharCoeff p q β| = ‖(su3CharCoeff p q β : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, heq]
  have hint : Integrable
      (fun P : SU3 => (su3HaarPlaqWeight β P : ℂ) * star (su3MatChar p q P)) su3Haar :=
    ((Complex.continuous_ofReal.comp (continuous_su3HaarPlaqWeight β)).mul
      (continuous_star.comp (continuous_su3MatChar p q))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hle : ∫ P : SU3, ‖(su3HaarPlaqWeight β P : ℂ) * star (su3MatChar p q P)‖ ∂su3Haar ≤
      ∫ P : SU3, su3HaarPlaqWeight β P * (irrepDim p q : ℝ) ∂su3Haar := by
    refine integral_mono hint.norm ?_ fun P => ?_
    · exact ((continuous_su3HaarPlaqWeight β).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (su3HaarPlaqWeight_pos β P).le,
        norm_star]
      exact mul_le_mul_of_nonneg_left (norm_su3MatChar_le p q P)
        (su3HaarPlaqWeight_pos β P).le
  refine (norm_integral_le_integral_norm _).trans (hle.trans_eq ?_)
  rw [integral_mul_const]
  change su3HaarPlaqZ β * (irrepDim p q : ℝ) = su3PlaqZ β * (irrepDim p q : ℝ)
  rw [su3HaarPlaqZ_eq_su3PlaqZ]

/-- Universal unit bound `|u_{p,q}(β)| ≤ 1` for all couplings `β : ℝ`. -/
theorem abs_su3CharRatio_le_one (p q : ℕ) (β : ℝ) : |su3CharRatio p q β| ≤ 1 := by
  unfold su3CharRatio
  have hd : 0 < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  have hz : 0 < su3PlaqZ β := by rw [← su3HaarPlaqZ_eq_su3PlaqZ]; exact su3HaarPlaqZ_pos β
  rw [abs_div, abs_of_pos (mul_pos hd hz), div_le_one (mul_pos hd hz)]
  exact (abs_su3CharCoeff_le_plaqZ_mul_dim p q β).trans_eq (mul_comm _ _)

theorem su3CharCoeff_div_dim_eq (p q : ℕ) (β : ℝ) :
    su3CharCoeff p q β / (irrepDim p q : ℝ) = su3PlaqZ β * su3CharRatio p q β := by
  unfold su3CharRatio
  have hd : (irrepDim p q : ℝ) ≠ 0 := by exact_mod_cast (irrepDim_pos p q).ne'
  have hz : su3PlaqZ β ≠ 0 := by rw [← su3HaarPlaqZ_eq_su3PlaqZ]; exact (su3HaarPlaqZ_pos β).ne'
  field_simp [hd, hz]

theorem su3CharCoeff_div_dim_eq_complex (p q : ℕ) (β : ℝ) :
    (su3CharCoeff p q β : ℂ) / (irrepDim p q : ℂ) =
      ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) := by
  rw [← su3CharCoeff_div_dim_eq p q β]
  push_cast
  rfl

/-- Interchange `∫` and `∑'` over `ℕ × ℕ` with a uniform summable bound on a probability measure. -/
theorem integral_tsum_of_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (F : ℕ × ℕ → α → ℂ) (b : ℕ × ℕ → ℝ) (hb : Summable b)
    (hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F r) μ)
    (hbd : ∀ r : ℕ × ℕ, ∀ x : α, ‖F r x‖ ≤ b r) :
    ∫ x, (∑' r : ℕ × ℕ, F r x) ∂μ = ∑' r : ℕ × ℕ, ∫ x, F r x ∂μ := by
  have hint : ∀ r : ℕ × ℕ, Integrable (F r) μ := fun r =>
    Integrable.of_bound (hmeas r) (b r) (ae_of_all _ (hbd r))
  have hsum_int : Summable (fun r : ℕ × ℕ => ∫ x, ‖F r x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun r => integral_nonneg fun _ => norm_nonneg _)
      (fun r => ?_) hb
    have hconst : ∫ _ : α, b r ∂μ = b r := by
      simp [integral_const]
    calc ∫ x, ‖F r x‖ ∂μ ≤ ∫ _ : α, b r ∂μ :=
          integral_mono (hint r).norm (integrable_const _) (hbd r)
      _ = b r := hconst
  exact (integral_tsum_of_summable_integral_norm hint hsum_int).symm

/-- Summability of the spectral transfer-kernel bound for every slice length `L ≥ 1` and `β : ℝ`. -/
theorem summable_su3SliceKernel_bound {L : ℕ} (hL : 0 < L) (β : ℝ) :
    Summable (fun r : ℕ × ℕ =>
      |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ L| * (irrepDim r.1 r.2 : ℝ) ^ 2) := by
  have hz_pos : 0 < su3PlaqZ β := by rw [← su3HaarPlaqZ_eq_su3PlaqZ]; exact su3HaarPlaqZ_pos β
  have hM : Summable (fun r : ℕ × ℕ =>
      su3PlaqZ β ^ (L - 1) * (|su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ))) :=
    (summable_abs_su3CharCoeff_mul_dim β).mul_left (su3PlaqZ β ^ (L - 1))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) hM
  have hsplit : L = (L - 1) + 1 := by omega
  have hu1 : |su3CharRatio r.1 r.2 β| ≤ 1 := abs_su3CharRatio_le_one r.1 r.2 β
  have hpow_le : |su3CharRatio r.1 r.2 β| ^ L ≤ |su3CharRatio r.1 r.2 β| := by
    rw [hsplit, pow_succ]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu1)
  have hcoef : su3PlaqZ β * |su3CharRatio r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ) =
      |su3CharCoeff r.1 r.2 β| := by
    unfold su3CharRatio
    have hd : 0 < (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
    rw [abs_div, abs_of_pos (mul_pos hd hz_pos)]
    field_simp [hd.ne', hz_pos.ne']
  calc
    |(su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ L| * (irrepDim r.1 r.2 : ℝ) ^ 2
        = (su3PlaqZ β ^ L * |su3CharRatio r.1 r.2 β| ^ L) * (irrepDim r.1 r.2 : ℝ) ^ 2 := by
            rw [abs_pow, abs_mul, abs_of_pos hz_pos, mul_pow]
    _ ≤ (su3PlaqZ β ^ L * |su3CharRatio r.1 r.2 β|) * (irrepDim r.1 r.2 : ℝ) ^ 2 := by
          gcongr
    _ = su3PlaqZ β ^ (L - 1) *
          ((su3PlaqZ β * |su3CharRatio r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ)) *
            (irrepDim r.1 r.2 : ℝ)) := by
          conv_lhs => rw [hsplit, pow_succ]
          ring
    _ = su3PlaqZ β ^ (L - 1) * (|su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ)) := by
          rw [hcoef]

/-! ### Part 2: Single-Plaquette Boltzmann Character Convolutions -/

/-- Single-plaquette Boltzmann convolution `∫ w(A U) χ_{p,q}(U⁻¹ B) dU`. -/
theorem su3Haar_integral_plaqWeight_mul_matChar (p q : ℕ) (β : ℝ) (A B : SU3) :
    ∫ U : SU3, (su3HaarPlaqWeight β (A * U) : ℂ) * su3MatChar p q (U⁻¹ * B) ∂su3Haar =
      ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) * su3MatChar p q (A * B) := by
  have hser : ∀ U : SU3,
      (su3HaarPlaqWeight β (A * U) : ℂ) * su3MatChar p q (U⁻¹ * B) =
        ∑' r : ℕ × ℕ,
          (su3CharCoeff r.1 r.2 β : ℂ) *
            (su3MatChar r.1 r.2 (A * U) * su3MatChar p q (U⁻¹ * B)) :=
    fun U => by
      rw [su3_mat_boltzmann_expansion β (A * U), ← tsum_mul_right]
      refine tsum_congr fun r => ?_
      ring
  simp_rw [hser]
  let F : ℕ × ℕ → SU3 → ℂ := fun r U =>
    (su3CharCoeff r.1 r.2 β : ℂ) * (su3MatChar r.1 r.2 (A * U) * su3MatChar p q (U⁻¹ * B))
  let b : ℕ × ℕ → ℝ := fun r =>
    (|su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ)) * (irrepDim p q : ℝ)
  have hb : Summable b := (summable_abs_su3CharCoeff_mul_dim β).mul_right (irrepDim p q : ℝ)
  have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F r) su3Haar := fun r =>
    (continuous_const.mul
      (((continuous_su3MatChar r.1 r.2).comp (continuous_const.mul continuous_id)).mul
        ((continuous_su3MatChar p q).comp
          (continuous_inv.mul continuous_const)))).aestronglyMeasurable
  have hbd : ∀ r : ℕ × ℕ, ∀ U : SU3, ‖F r U‖ ≤ b r := fun r U => by
    dsimp [F, b]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_su3MatChar_le r.1 r.2 _) (norm_su3MatChar_le p q _)
        (norm_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)
  rw [integral_tsum_of_bound su3Haar F b hb hmeas hbd]
  have hterm : ∀ r : ℕ × ℕ,
      ∫ U : SU3, F r U ∂su3Haar =
        if r = (p, q) then ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) * su3MatChar p q (A * B)
        else 0 := by
    intro r
    dsimp [F]
    rw [integral_const_mul, su3_char_conv]
    by_cases hr : r = (p, q)
    · subst hr
      simp only [and_self, ↓reduceIte]
      have hdiv := su3CharCoeff_div_dim_eq_complex p q β
      linear_combination (su3MatChar p q (A * B)) * hdiv
    · have hne : ¬ (r.1 = p ∧ r.2 = q) := fun h => hr (Prod.ext h.1 h.2)
      simp only [hr, hne, ↓reduceIte, mul_zero]
  simp_rw [hterm, tsum_ite_eq]

/-- Single-plaquette Boltzmann convolution `∫ w(A U⁻¹) χ_{p,q}(U B) dU`. -/
theorem su3Haar_integral_plaqWeight_inv_mul_matChar (p q : ℕ) (β : ℝ) (A B : SU3) :
    ∫ U : SU3, (su3HaarPlaqWeight β (A * U⁻¹) : ℂ) * su3MatChar p q (U * B) ∂su3Haar =
      ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) * su3MatChar p q (A * B) := by
  let e : SU3 ≃ᵐ SU3 :=
    { toFun := fun U => U⁻¹
      invFun := fun U => U⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      measurable_toFun := continuous_inv.measurable
      measurable_invFun := continuous_inv.measurable }
  have hmp := measurePreserving_su3Haar_inv.integral_comp e.measurableEmbedding
    (fun U : SU3 => (su3HaarPlaqWeight β (A * U) : ℂ) * su3MatChar p q (U⁻¹ * B))
  simp only [inv_inv] at hmp
  rw [hmp]
  exact su3Haar_integral_plaqWeight_mul_matChar p q β A B

/-- General middle-insertion Boltzmann convolution `∫ w(A U B) χ_{p,q}(C U⁻¹ D) dU`. -/
theorem su3Haar_integral_plaqWeight_mid_matChar (p q : ℕ) (β : ℝ) (A B C D : SU3) :
    ∫ U : SU3, (su3HaarPlaqWeight β (A * U * B) : ℂ) * su3MatChar p q (C * U⁻¹ * D) ∂su3Haar =
      ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) * su3MatChar p q (A * D * C * B) := by
  let e : SU3 ≃ᵐ SU3 :=
    { toFun := fun U => B⁻¹ * U
      invFun := fun U => B * U
      left_inv := fun U => by group
      right_inv := fun U => by group
      measurable_toFun := (continuous_const.mul continuous_id).measurable
      measurable_invFun := (continuous_const.mul continuous_id).measurable }
  have hmp := (measurePreserving_su3Haar_mul_left B⁻¹).integral_comp e.measurableEmbedding
    (fun V : SU3 =>
      (su3HaarPlaqWeight β ((B * A * B) * V) : ℂ) * su3MatChar p q (V⁻¹ * (B⁻¹ * D * C)))
  have hshift :
      (fun U : SU3 => (su3HaarPlaqWeight β (A * U * B) : ℂ) * su3MatChar p q (C * U⁻¹ * D)) =
        fun U : SU3 =>
          (su3HaarPlaqWeight β ((B * A * B) * (B⁻¹ * U)) : ℂ) *
            su3MatChar p q ((B⁻¹ * U)⁻¹ * (B⁻¹ * D * C)) := by
    funext U
    congr 1
    · exact congrArg Complex.ofReal (by
        have hconj : A * U * B = B⁻¹ * ((B * A * B) * (B⁻¹ * U)) * (B⁻¹)⁻¹ := by group
        rw [hconj]
        exact su3HaarPlaqWeight_conj β B⁻¹ ((B * A * B) * (B⁻¹ * U)))
    · have hc1 : C * U⁻¹ * D = C * ((B⁻¹ * U)⁻¹ * (B⁻¹ * D)) := by group
      rw [hc1, su3MatChar_mul_comm]
      congr 1; group
  change ∫ U : SU3, (su3HaarPlaqWeight β (A * U * B) : ℂ) * su3MatChar p q (C * U⁻¹ * D)
      ∂su3Haar = _
  rw [hshift, hmp, su3Haar_integral_plaqWeight_mul_matChar]
  congr 1
  calc su3MatChar p q ((B * A * B) * (B⁻¹ * D * C))
      = su3MatChar p q (B * (A * D * C)) := by congr 1; group
    _ = su3MatChar p q (A * D * C * B) := su3MatChar_mul_comm p q B _

/-- Handle / self-gluing Boltzmann integral `∫ w(A U B U⁻¹) dU`. -/
theorem su3Haar_integral_plaqWeight_self_conj (β : ℝ) (A B : SU3) :
    ∫ U : SU3, (su3HaarPlaqWeight β (A * U * B * U⁻¹) : ℂ) ∂su3Haar =
      ∑' r : ℕ × ℕ,
        ((su3PlaqZ β * su3CharRatio r.1 r.2 β : ℝ) : ℂ) *
          su3MatChar r.1 r.2 A * su3MatChar r.1 r.2 B := by
  have hser : ∀ U : SU3,
      (su3HaarPlaqWeight β (A * U * B * U⁻¹) : ℂ) =
        ∑' r : ℕ × ℕ, (su3CharCoeff r.1 r.2 β : ℂ) * su3MatChar r.1 r.2 (A * U * B * U⁻¹) :=
    fun U => su3_mat_boltzmann_expansion β _
  simp_rw [hser]
  let F : ℕ × ℕ → SU3 → ℂ := fun r U =>
    (su3CharCoeff r.1 r.2 β : ℂ) * su3MatChar r.1 r.2 (A * U * B * U⁻¹)
  let b : ℕ × ℕ → ℝ := fun r => |su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ)
  have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F r) su3Haar := fun r =>
    (continuous_const.mul ((continuous_su3MatChar r.1 r.2).comp
      (((continuous_const.mul continuous_id).mul continuous_const).mul
        continuous_inv))).aestronglyMeasurable
  have hbd : ∀ r : ℕ × ℕ, ∀ U : SU3, ‖F r U‖ ≤ b r := fun r U =>
    norm_su3CharCoeff_mul_matChar_le β r _
  rw [integral_tsum_of_bound su3Haar F b (summable_abs_su3CharCoeff_mul_dim β) hmeas hbd]
  refine tsum_congr fun r => ?_
  dsimp [F]
  rw [integral_const_mul, su3_char_self_conv]
  have hdiv := su3CharCoeff_div_dim_eq_complex r.1 r.2 β
  calc
    (su3CharCoeff r.1 r.2 β : ℂ) *
        ((1 : ℂ) / (irrepDim r.1 r.2 : ℂ) * su3MatChar r.1 r.2 A * su3MatChar r.1 r.2 B)
        = ((su3CharCoeff r.1 r.2 β : ℂ) / (irrepDim r.1 r.2 : ℂ)) *
            su3MatChar r.1 r.2 A * su3MatChar r.1 r.2 B := by ring
    _ = ((su3PlaqZ β * su3CharRatio r.1 r.2 β : ℝ) : ℂ) *
          su3MatChar r.1 r.2 A * su3MatChar r.1 r.2 B := by rw [hdiv]

/-- Conjugate handle / self-gluing identity with inverse conjugation `∫ χ_{p,q}(A U⁻¹ B U) dU`. -/
theorem su3_char_self_conv_inv (p q : ℕ) (A B : SU3) :
    ∫ U : SU3, su3MatChar p q (A * U⁻¹ * B * U) ∂su3Haar =
      (1 : ℂ) / (irrepDim p q : ℂ) * su3MatChar p q A * su3MatChar p q B := by
  let e : SU3 ≃ᵐ SU3 :=
    { toFun := fun U => U⁻¹
      invFun := fun U => U⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      measurable_toFun := continuous_inv.measurable
      measurable_invFun := continuous_inv.measurable }
  have hmp := measurePreserving_su3Haar_inv.integral_comp e.measurableEmbedding
    (fun U : SU3 => su3MatChar p q (A * U * B * U⁻¹))
  simp only [inv_inv] at hmp
  rw [hmp]
  exact su3_char_self_conv p q A B

/-! ### Part 3: Spatial-Slice Chain, Ring Gluing, and Spectral Kernel Expansion -/

theorem continuous_slicePolyakov {L : ℕ} : Continuous (slicePolyakov (L := L)) := by
  induction L with
  | zero => exact continuous_const
  | succ L ih =>
    have heq : (slicePolyakov (L := L + 1)) =
        fun s : Fin (L + 1) → SU3 => s 0 * slicePolyakov (fun j : Fin L => s j.succ) := by
      funext s; unfold slicePolyakov; rw [List.ofFn_succ, List.prod_cons]
    rw [heq]
    exact (continuous_apply 0).mul (ih.comp (continuous_pi fun j => continuous_apply j.succ))

/-- Chain integration over `rowHaar n` collapsing `n` inverse-linked plaquette weights into a
single Polyakov line `slicePolyakov a`. -/
theorem integral_rowHaar_prod_plaqWeight_inv_mul_slicePolyakov (p q : ℕ) (β : ℝ) :
    ∀ (n : ℕ) (a : Fin n → SU3) (A B : SU3),
      ∫ v : Fin n → SU3,
          (∏ i : Fin n, (su3HaarPlaqWeight β (a i * (v i)⁻¹) : ℂ)) *
            su3MatChar p q (A * slicePolyakov v * B) ∂rowHaar n =
        ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) ^ n *
          su3MatChar p q (A * slicePolyakov a * B) := by
  intro n
  induction n with
  | zero =>
    intro a A B
    have hsp : ∀ v : Fin 0 → SU3, slicePolyakov v = 1 := fun _ => rfl
    simp [rowHaar, hsp]
  | succ n ih =>
    intro a A B
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU3) (0 : Fin (n + 1))
    have hmp : MeasurePreserving e (rowHaar (n + 1)) (su3Haar.prod (rowHaar n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => su3Haar) (0 : Fin (n + 1))
    let g : SU3 × (Fin n → SU3) → ℂ := fun p' =>
      ((su3HaarPlaqWeight β (a 0 * (p'.1)⁻¹) : ℂ) *
        ∏ j : Fin n, (su3HaarPlaqWeight β (a j.succ * (p'.2 j)⁻¹) : ℂ)) *
        su3MatChar p q (A * (p'.1 * slicePolyakov p'.2) * B)
    have hcomp :
        (fun v : Fin (n + 1) → SU3 =>
          (∏ i : Fin (n + 1), (su3HaarPlaqWeight β (a i * (v i)⁻¹) : ℂ)) *
            su3MatChar p q (A * slicePolyakov v * B)) = fun v => g (e v) := by
      funext v
      dsimp [Function.comp_def, g, e]
      rw [Fin.prod_univ_succ]
      have hsp : slicePolyakov v = v 0 * slicePolyakov (fun j : Fin n => v j.succ) := by
        unfold slicePolyakov; rw [List.ofFn_succ, List.prod_cons]
      rw [hsp]
      rfl
    have hg_cont : Continuous g := by
      have hw0 : Continuous (fun p' : SU3 × (Fin n → SU3) =>
          (su3HaarPlaqWeight β (a 0 * (p'.1)⁻¹) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_su3HaarPlaqWeight β).comp
          (continuous_const.mul continuous_fst.inv))
      have hw1 : Continuous (fun p' : SU3 × (Fin n → SU3) =>
          ∏ j : Fin n, (su3HaarPlaqWeight β (a j.succ * (p'.2 j)⁻¹) : ℂ)) :=
        continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
          ((continuous_su3HaarPlaqWeight β).comp
            (continuous_const.mul ((continuous_apply j).comp continuous_snd).inv))
      have hc : Continuous (fun p' : SU3 × (Fin n → SU3) =>
          su3MatChar p q (A * (p'.1 * slicePolyakov p'.2) * B)) :=
        (continuous_su3MatChar p q).comp
          ((continuous_const.mul
            (continuous_fst.mul (continuous_slicePolyakov.comp continuous_snd))).mul
            continuous_const)
      exact (hw0.mul hw1).mul hc
    have hg_int : Integrable g (su3Haar.prod (rowHaar n)) :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hcomp, hmp.integral_comp e.measurableEmbedding g, integral_prod_symm g hg_int]
    have hinner : ∀ v' : Fin n → SU3,
        ∫ v₀ : SU3, g (v₀, v') ∂su3Haar =
          ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) *
            ((∏ j : Fin n, (su3HaarPlaqWeight β (a j.succ * (v' j)⁻¹) : ℂ)) *
              su3MatChar p q ((A * a 0) * slicePolyakov v' * B)) := by
      intro v'
      have hre : (fun v₀ : SU3 => g (v₀, v')) = fun v₀ =>
          (∏ j : Fin n, (su3HaarPlaqWeight β (a j.succ * (v' j)⁻¹) : ℂ)) *
            ((su3HaarPlaqWeight β (a 0 * v₀⁻¹) : ℂ) *
              su3MatChar p q (v₀ * (slicePolyakov v' * B * A))) := by
        funext v₀
        dsimp [g]
        have hch : su3MatChar p q (A * (v₀ * slicePolyakov v') * B) =
            su3MatChar p q (v₀ * (slicePolyakov v' * B * A)) := by
          rw [show A * (v₀ * slicePolyakov v') * B = A * (v₀ * (slicePolyakov v' * B)) by group,
            su3MatChar_mul_comm]
          congr 1; group
        rw [hch]
        ring
      rw [hre, integral_const_mul, su3Haar_integral_plaqWeight_inv_mul_matChar]
      have hch2 : su3MatChar p q (a 0 * (slicePolyakov v' * B * A)) =
          su3MatChar p q ((A * a 0) * slicePolyakov v' * B) := by
        rw [show a 0 * (slicePolyakov v' * B * A) = (a 0 * slicePolyakov v' * B) * A by group,
          su3MatChar_mul_comm]
        congr 1; group
      rw [hch2]
      ring
    simp_rw [hinner, integral_const_mul]
    rw [ih (fun j => a j.succ) (A * a 0) B]
    have hsp_a : A * slicePolyakov a * B = (A * a 0) * slicePolyakov (fun j => a j.succ) * B := by
      unfold slicePolyakov; rw [List.ofFn_succ, List.prod_cons]; group
    rw [hsp_a, pow_succ']
    ring

/-- Pointwise eigenfunction action of `su3SliceTransferKernel` on `χ_{p,q}(slicePolyakov ·)`. -/
theorem su3SliceTransferKernel_polyakov_eig {L : ℕ} (hL : 0 < L) (p q : ℕ) (β : ℝ)
    (u : Fin L → SU3) :
    ∫ v : Fin L → SU3,
        (su3SliceTransferKernel β u v : ℂ) * su3MatChar p q (slicePolyakov v) ∂rowHaar L =
      (((su3PlaqZ β * su3CharRatio p q β) ^ L : ℝ) : ℂ) *
        su3MatChar p q (slicePolyakov u) := by
  let F : (Fin L → SU3) × (Fin L → SU3) → ℂ := fun p' =>
    (∏ r : Fin L, (su3HaarPlaqWeight β (sliceGaugeAct p'.1 u r * (p'.2 r)⁻¹) : ℂ)) *
      su3MatChar p q (slicePolyakov p'.2)
  have hF_cont : Continuous F := by
    have hsg : Continuous (fun c : Fin L → SU3 => sliceGaugeAct c u) :=
      continuous_pi fun r =>
        (((continuous_apply r).mul continuous_const).mul
          (continuous_apply (finWrapSucc r)).inv)
    have hp : Continuous (fun p' : (Fin L → SU3) × (Fin L → SU3) =>
        ∏ r : Fin L, (su3HaarPlaqWeight β (sliceGaugeAct p'.1 u r * (p'.2 r)⁻¹) : ℂ)) :=
      continuous_finsetProd _ fun r _ => Complex.continuous_ofReal.comp
        ((continuous_su3HaarPlaqWeight β).comp
          (((continuous_apply r).comp (hsg.comp continuous_fst)).mul
            ((continuous_apply r).comp continuous_snd).inv))
    exact hp.mul ((continuous_su3MatChar p q).comp (continuous_slicePolyakov.comp continuous_snd))
  have hF_int : Integrable F ((rowHaar L).prod (rowHaar L)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk_eq : ∀ v : Fin L → SU3,
      (su3SliceTransferKernel β u v : ℂ) * su3MatChar p q (slicePolyakov v) =
        ∫ c : Fin L → SU3, F (c, v) ∂rowHaar L := by
    intro v
    have hre_int : Integrable (fun c : Fin L → SU3 =>
        ∏ r : Fin L, su3TransferKernel β (sliceGaugeAct c u r) (v r)) (rowHaar L) :=
      (continuous_finsetProd _ fun r _ =>
        (continuous_su3HaarPlaqWeight β).comp
          ((((continuous_apply r).mul continuous_const).mul
            (continuous_apply (finWrapSucc r)).inv).mul continuous_const))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hof : (su3SliceTransferKernel β u v : ℂ) =
        ∫ c : Fin L → SU3,
          (∏ r : Fin L, (su3HaarPlaqWeight β (sliceGaugeAct c u r * (v r)⁻¹) : ℂ))
          ∂rowHaar L := by
      unfold su3SliceTransferKernel
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hre_int]
      refine integral_congr_ae (ae_of_all _ fun c => ?_)
      simp [su3TransferKernel, su3HaarPlaqWeight]
    rw [hof, ← integral_mul_const]
  simp_rw [hk_eq]
  rw [← integral_prod_symm F hF_int, integral_prod F hF_int]
  have hinner : ∀ c : Fin L → SU3,
      ∫ v : Fin L → SU3, F (c, v) ∂rowHaar L =
        (((su3PlaqZ β * su3CharRatio p q β) ^ L : ℝ) : ℂ) *
          su3MatChar p q (slicePolyakov u) := by
    intro c
    have h1 := integral_rowHaar_prod_plaqWeight_inv_mul_slicePolyakov p q β L
      (sliceGaugeAct c u) 1 1
    simp only [one_mul, mul_one, slicePolyakov_gaugeAct hL c u, su3MatChar_conj] at h1
    simpa [F, Complex.ofReal_pow] using h1
  simp_rw [hinner, integral_const]
  simp

private theorem integral_rowHaar_chain_plaqWeight (p q : ℕ) (β : ℝ) :
    ∀ (m : ℕ) (u' v' : Fin m → SU3) (C D endC : SU3),
      ∫ c' : Fin m → SU3,
          (∏ i : Fin m,
            (su3HaarPlaqWeight β
              (c' i * u' i * (if h : i.1 + 1 < m then c' ⟨i.1 + 1, h⟩ else endC)⁻¹ *
                (v' i)⁻¹) : ℂ)) *
            su3MatChar p q
              (C * (if h0 : 0 < m then c' ⟨0, h0⟩ else endC)⁻¹ * D) ∂rowHaar m =
        ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) ^ m *
          su3MatChar p q
            (C * (List.ofFn u').prod * endC⁻¹ * ((List.ofFn v').prod)⁻¹ * D) := by
  intro m
  induction m with
  | zero =>
    intro u' v' C D endC
    simp [rowHaar]
  | succ m ih =>
    intro u' v' C D endC
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => SU3) (0 : Fin (m + 1))
    have hmp : MeasurePreserving e (rowHaar (m + 1)) (su3Haar.prod (rowHaar m)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => su3Haar) (0 : Fin (m + 1))
    let nextC : (Fin m → SU3) → Fin m → SU3 := fun c'' j =>
      if h : j.1 + 1 < m then c'' ⟨j.1 + 1, h⟩ else endC
    let headC : (Fin m → SU3) → SU3 := fun c'' =>
      if h0 : 0 < m then c'' ⟨0, h0⟩ else endC
    let g : SU3 × (Fin m → SU3) → ℂ := fun p' =>
      ((su3HaarPlaqWeight β (p'.1 * u' 0 * (headC p'.2)⁻¹ * (v' 0)⁻¹) : ℂ) *
        ∏ j : Fin m,
          (su3HaarPlaqWeight β (p'.2 j * u' j.succ * (nextC p'.2 j)⁻¹ * (v' j.succ)⁻¹) : ℂ)) *
        su3MatChar p q (C * (p'.1)⁻¹ * D)
    have hcomp :
        (fun c' : Fin (m + 1) → SU3 =>
          (∏ i : Fin (m + 1),
            (su3HaarPlaqWeight β
              (c' i * u' i *
                (if h : i.1 + 1 < m + 1 then c' ⟨i.1 + 1, h⟩ else endC)⁻¹ *
                (v' i)⁻¹) : ℂ)) *
            su3MatChar p q
              (C * (if h0 : 0 < m + 1 then c' ⟨0, h0⟩ else endC)⁻¹ * D)) = fun c' => g (e c') := by
      funext c'
      dsimp [g, e, headC, nextC]
      rw [Fin.prod_univ_succ]
      have hhead : (if h : (0 : Fin (m + 1)).1 + 1 < m + 1 then
          c' ⟨(0 : Fin (m + 1)).1 + 1, h⟩ else endC) =
          if h0 : 0 < m then c' (⟨0, h0⟩ : Fin m).succ else endC := by
        by_cases h0 : 0 < m
        · simp [h0]
        · have hm0 : m = 0 := by omega
          subst hm0; simp
      have htail : ∀ j : Fin m,
          (if h : j.succ.1 + 1 < m + 1 then c' ⟨j.succ.1 + 1, h⟩ else endC) =
            if hj : j.1 + 1 < m then c' (⟨j.1 + 1, hj⟩ : Fin m).succ else endC := by
        intro j
        by_cases hj : j.1 + 1 < m
        · simp [hj]
        · have hj1 : ¬ (j.1 + 1 + 1 < m + 1) := by omega
          have hj2 : ¬ (j.succ.1 + 1 < m + 1) := by simpa [Fin.val_succ] using hj1
          simp only [hj, hj2, ↓reduceDIte]
      have hprod_eq :
          (∏ i : Fin m,
            (su3HaarPlaqWeight β (c' i.succ * u' i.succ *
              (if h : i.succ.1 + 1 < m + 1 then c' ⟨i.succ.1 + 1, h⟩ else endC)⁻¹ *
              (v' i.succ)⁻¹) : ℂ)) =
            ∏ j : Fin m,
              (su3HaarPlaqWeight β (c' j.succ * u' j.succ *
                (if hj : j.1 + 1 < m then c' (⟨j.1 + 1, hj⟩ : Fin m).succ else endC)⁻¹ *
                (v' j.succ)⁻¹) : ℂ) :=
        Finset.prod_congr rfl fun j _ => by rw [htail j]
      simp only [hhead]
      rw [hprod_eq]
      rfl
    have hhead_cont : Continuous headC := by
      by_cases h0 : 0 < m
      · have hfn : headC = fun c'' => c'' ⟨0, h0⟩ := by funext c''; simp [headC, h0]
        rw [hfn]; exact continuous_apply _
      · have hfn : headC = fun _ => endC := by funext c''; simp [headC, h0]
        rw [hfn]; exact continuous_const
    have hnext_cont : ∀ j : Fin m, Continuous (fun c'' => nextC c'' j) := by
      intro j
      by_cases hj : j.1 + 1 < m
      · have hfn : (fun c'' : Fin m → SU3 => nextC c'' j) = fun c'' => c'' ⟨j.1 + 1, hj⟩ := by
          funext c''; simp [nextC, hj]
        rw [hfn]; exact continuous_apply _
      · have hfn : (fun c'' : Fin m → SU3 => nextC c'' j) = fun _ => endC := by
          funext c''; simp [nextC, hj]
        rw [hfn]; exact continuous_const
    have hg_cont : Continuous g := by
      have hw0 : Continuous (fun p' : SU3 × (Fin m → SU3) =>
          (su3HaarPlaqWeight β (p'.1 * u' 0 * (headC p'.2)⁻¹ * (v' 0)⁻¹) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_su3HaarPlaqWeight β).comp
          (((continuous_fst.mul continuous_const).mul
            (hhead_cont.comp continuous_snd).inv).mul continuous_const))
      have hw1 : Continuous (fun p' : SU3 × (Fin m → SU3) =>
          ∏ j : Fin m,
            (su3HaarPlaqWeight β (p'.2 j * u' j.succ * (nextC p'.2 j)⁻¹ * (v' j.succ)⁻¹) : ℂ)) :=
        continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
          ((continuous_su3HaarPlaqWeight β).comp
            ((((((continuous_apply j).comp continuous_snd).mul continuous_const).mul
              ((hnext_cont j).comp continuous_snd).inv).mul continuous_const)))
      have hc : Continuous (fun p' : SU3 × (Fin m → SU3) => su3MatChar p q (C * (p'.1)⁻¹ * D)) :=
        (continuous_su3MatChar p q).comp
          ((continuous_const.mul continuous_fst.inv).mul continuous_const)
      exact (hw0.mul hw1).mul hc
    have hg_int : Integrable g (su3Haar.prod (rowHaar m)) :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hcomp, hmp.integral_comp e.measurableEmbedding g, integral_prod_symm g hg_int]
    have hinner : ∀ c'' : Fin m → SU3,
        ∫ c₀' : SU3, g (c₀', c'') ∂su3Haar =
          ((su3PlaqZ β * su3CharRatio p q β : ℝ) : ℂ) *
            ((∏ j : Fin m,
              (su3HaarPlaqWeight β (c'' j * u' j.succ * (nextC c'' j)⁻¹ * (v' j.succ)⁻¹) : ℂ)) *
              su3MatChar p q ((C * u' 0) * (headC c'')⁻¹ * ((v' 0)⁻¹ * D))) := by
      intro c''
      have hre : (fun c₀' : SU3 => g (c₀', c'')) = fun c₀' =>
          (∏ j : Fin m,
            (su3HaarPlaqWeight β (c'' j * u' j.succ * (nextC c'' j)⁻¹ * (v' j.succ)⁻¹) : ℂ)) *
            ((su3HaarPlaqWeight β
              (1 * c₀' * (u' 0 * (headC c'')⁻¹ * (v' 0)⁻¹)) : ℂ) *
              su3MatChar p q (C * c₀'⁻¹ * D)) := by
        funext c₀'
        dsimp [g]
        simp only [one_mul, mul_assoc]
        ring
      rw [hre, integral_const_mul, su3Haar_integral_plaqWeight_mid_matChar]
      have hcyc : su3MatChar p q (1 * D * C * (u' 0 * (headC c'')⁻¹ * (v' 0)⁻¹)) =
          su3MatChar p q ((C * u' 0) * (headC c'')⁻¹ * ((v' 0)⁻¹ * D)) := by
        calc su3MatChar p q (1 * D * C * (u' 0 * (headC c'')⁻¹ * (v' 0)⁻¹))
            = su3MatChar p q (D * ((C * u' 0) * (headC c'')⁻¹ * (v' 0)⁻¹)) := by
                congr 1; group
          _ = su3MatChar p q (((C * u' 0) * (headC c'')⁻¹ * (v' 0)⁻¹) * D) :=
                su3MatChar_mul_comm p q _ _
          _ = su3MatChar p q ((C * u' 0) * (headC c'')⁻¹ * ((v' 0)⁻¹ * D)) := by
                congr 1; group
      rw [hcyc]
      ring
    simp_rw [hinner, integral_const_mul]
    rw [ih (fun j => u' j.succ) (fun j => v' j.succ) (C * u' 0) ((v' 0)⁻¹ * D) endC]
    have hpow :
        (C * u' 0) * (List.ofFn fun j => u' j.succ).prod * endC⁻¹ *
            ((List.ofFn fun j => v' j.succ).prod)⁻¹ * ((v' 0)⁻¹ * D) =
          C * (List.ofFn u').prod * endC⁻¹ * ((List.ofFn v').prod)⁻¹ * D := by
      rw [List.ofFn_succ (f := u'), List.ofFn_succ (f := v'), List.prod_cons, List.prod_cons,
        _root_.mul_inv_rev]
      simp only [mul_assoc]
    rw [hpow, pow_succ']
    ring

/-- Exact spectral expansion of the spatial-slice Wilson transfer kernel `su3SliceTransferKernel`
for all lattice lengths `L ≥ 1` and all couplings `β : ℝ`. -/
theorem su3SliceTransferKernel_spectral_expansion {L : ℕ} (hL : 0 < L) (β : ℝ)
    (u v : Fin L → SU3) :
    (su3SliceTransferKernel β u v : ℂ) =
      ∑' r : ℕ × ℕ,
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β) ^ L : ℝ) : ℂ) *
          su3MatChar r.1 r.2 (slicePolyakov u) *
          star (su3MatChar r.1 r.2 (slicePolyakov v)) := by
  rcases Nat.exists_eq_succ_of_ne_zero hL.ne' with ⟨L', rfl⟩
  have hre_int : Integrable (fun c : Fin (L' + 1) → SU3 =>
      ∏ r : Fin (L' + 1), su3TransferKernel β (sliceGaugeAct c u r) (v r))
      (rowHaar (L' + 1)) :=
    (continuous_finsetProd _ fun r _ =>
      (continuous_su3HaarPlaqWeight β).comp
        ((((continuous_apply r).mul continuous_const).mul
          (continuous_apply (finWrapSucc r)).inv).mul continuous_const))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hof : (su3SliceTransferKernel β u v : ℂ) =
      ∫ c : Fin (L' + 1) → SU3,
        (su3HaarPlaqWeight β (sliceGaugeAct c u 0 * (v 0)⁻¹) : ℂ) *
          (∏ j : Fin L',
            (su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ))
        ∂rowHaar (L' + 1) := by
    unfold su3SliceTransferKernel
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hre_int]
    refine integral_congr_ae (ae_of_all _ fun c => ?_)
    have hprod := Fin.prod_univ_succ (fun r : Fin (L' + 1) =>
      (su3TransferKernel β (sliceGaugeAct c u r) (v r) : ℂ))
    simp only [su3TransferKernel, su3HaarPlaqWeight] at hprod ⊢
    change ((∏ r : Fin (L' + 1),
        Real.exp ((β / 3) * (sliceGaugeAct c u r * (v r)⁻¹).mat.trace.re) : ℝ) : ℂ) = _
    rw [Complex.ofReal_prod]
    exact hprod
  have hser : ∀ c : Fin (L' + 1) → SU3,
      (su3HaarPlaqWeight β (sliceGaugeAct c u 0 * (v 0)⁻¹) : ℂ) *
          (∏ j : Fin L',
            (su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ)) =
        ∑' r : ℕ × ℕ,
          (su3CharCoeff r.1 r.2 β : ℂ) *
            ((∏ j : Fin L',
              (su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ)) *
              su3MatChar r.1 r.2 (sliceGaugeAct c u 0 * (v 0)⁻¹)) := fun c => by
    rw [su3_mat_boltzmann_expansion β _, ← tsum_mul_right]
    refine tsum_congr fun r => ?_
    ring
  rw [hof]
  simp_rw [hser]
  let F : ℕ × ℕ → (Fin (L' + 1) → SU3) → ℂ := fun r c =>
    (su3CharCoeff r.1 r.2 β : ℂ) *
      ((∏ j : Fin L', (su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ)) *
        su3MatChar r.1 r.2 (sliceGaugeAct c u 0 * (v 0)⁻¹))
  let b : ℕ × ℕ → ℝ := fun r =>
    Real.exp |β| ^ L' * (|su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ))
  have hb : Summable b := (summable_abs_su3CharCoeff_mul_dim β).mul_left (Real.exp |β| ^ L')
  have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (F r) (rowHaar (L' + 1)) := fun r =>
    (continuous_const.mul
      ((continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
        ((continuous_su3HaarPlaqWeight β).comp
          ((((continuous_apply j.succ).mul continuous_const).mul
            (continuous_apply (finWrapSucc j.succ)).inv).mul continuous_const))).mul
        ((continuous_su3MatChar r.1 r.2).comp
          ((((continuous_apply 0).mul continuous_const).mul
            (continuous_apply (finWrapSucc 0)).inv).mul continuous_const)))).aestronglyMeasurable
  have hbd : ∀ r : ℕ × ℕ, ∀ c : Fin (L' + 1) → SU3, ‖F r c‖ ≤ b r := fun r c => by
    dsimp [F, b]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
    have hp_le :
        ∏ j : Fin L',
            ‖(su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ)‖ ≤
          Real.exp |β| ^ L' := by
      have hterm : ∀ j : Fin L',
          ‖(su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ)‖ ≤ Real.exp |β| :=
        fun j => by
          rw [Complex.norm_real, Real.norm_of_nonneg (su3HaarPlaqWeight_pos _ _).le]
          exact su3HaarPlaqWeight_le_exp_abs β _
      calc ∏ j : Fin L', ‖(su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ)‖
          ≤ ∏ _j : Fin L', Real.exp |β| :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hterm j
        _ = Real.exp |β| ^ L' := by simp
    have hm_le := mul_le_mul_of_nonneg_left
      (norm_su3MatChar_le r.1 r.2 (sliceGaugeAct c u 0 * (v 0)⁻¹))
      (abs_nonneg (su3CharCoeff r.1 r.2 β))
    calc
      |su3CharCoeff r.1 r.2 β| *
          ((∏ j : Fin L', ‖(su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ)‖) *
            ‖su3MatChar r.1 r.2 (sliceGaugeAct c u 0 * (v 0)⁻¹)‖)
          = (∏ j : Fin L',
              ‖(su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ)‖) *
              (|su3CharCoeff r.1 r.2 β| *
                ‖su3MatChar r.1 r.2 (sliceGaugeAct c u 0 * (v 0)⁻¹)‖) := by
                ring
      _ ≤ Real.exp |β| ^ L' * (|su3CharCoeff r.1 r.2 β| * (irrepDim r.1 r.2 : ℝ)) := by
            refine mul_le_mul hp_le hm_le (by positivity) (by positivity)
  rw [integral_tsum_of_bound (rowHaar (L' + 1)) F b hb hmeas hbd]
  refine tsum_congr fun r => ?_
  dsimp [F]
  rw [integral_const_mul]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L' + 1) => SU3) (0 : Fin (L' + 1))
  have hmp : MeasurePreserving e (rowHaar (L' + 1)) (su3Haar.prod (rowHaar L')) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (L' + 1) => su3Haar) (0 : Fin (L' + 1))
  let g : SU3 × (Fin L' → SU3) → ℂ := fun p' =>
    (∏ j : Fin L',
      (su3HaarPlaqWeight β
        (p'.2 j * u j.succ *
          (if h : j.1 + 1 < L' then p'.2 ⟨j.1 + 1, h⟩ else p'.1)⁻¹ *
          (v j.succ)⁻¹) : ℂ)) *
      su3MatChar r.1 r.2
        ((p'.1 * u 0) * (if h0 : 0 < L' then p'.2 ⟨0, h0⟩ else p'.1)⁻¹ * (v 0)⁻¹)
  have hcomp :
      (fun c : Fin (L' + 1) → SU3 =>
        (∏ j : Fin L', (su3HaarPlaqWeight β (sliceGaugeAct c u j.succ * (v j.succ)⁻¹) : ℂ)) *
          su3MatChar r.1 r.2 (sliceGaugeAct c u 0 * (v 0)⁻¹)) = fun c => g (e c) := by
    funext c
    dsimp [g, e, sliceGaugeAct]
    have hc0 : c (finWrapSucc (0 : Fin (L' + 1))) =
        if h0 : 0 < L' then c (⟨0, h0⟩ : Fin L').succ else c 0 := by
      by_cases h0 : 0 < L'
      · have h0w : finWrapSucc (0 : Fin (L' + 1)) = (⟨0, h0⟩ : Fin L').succ := by
          apply Fin.ext; simp [finWrapSucc, Nat.mod_eq_of_lt (by omega : 1 < L' + 1)]
        simp [h0, h0w]
      · have hL0 : L' = 0 := by omega
        subst hL0
        have h0w : finWrapSucc (0 : Fin 1) = 0 := Fin.ext (by simp [finWrapSucc])
        simp [h0w]
    have hjw : ∀ j : Fin L',
        c (finWrapSucc j.succ) =
          if h : j.1 + 1 < L' then c (⟨j.1 + 1, h⟩ : Fin L').succ else c 0 := by
      intro j
      by_cases hj : j.1 + 1 < L'
      · have hw : finWrapSucc j.succ = (⟨j.1 + 1, hj⟩ : Fin L').succ := by
          apply Fin.ext
          simp [finWrapSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega : j.1 + 1 + 1 < L' + 1)]
        simp [hj, hw]
      · have heq : j.1 + 1 = L' := by omega
        have hw : finWrapSucc j.succ = 0 := by
          apply Fin.ext
          simp [finWrapSucc, Fin.val_succ, heq]
        simp [hj, hw]
    rw [hc0]
    congr 2
    funext j
    rw [hjw j]
    rfl
  have hinner_cont : Continuous (fun p' : SU3 × (Fin L' → SU3) =>
      su3MatChar r.1 r.2 (slicePolyakov u) * star (su3MatChar r.1 r.2 (slicePolyakov v))) :=
    continuous_const
  have hg_cont : Continuous g := by
    have hwrap0 : Continuous (fun p' : SU3 × (Fin L' → SU3) =>
        if h0 : 0 < L' then p'.2 ⟨0, h0⟩ else p'.1) := by
      by_cases h0 : 0 < L'
      · have hfn : (fun p' : SU3 × (Fin L' → SU3) =>
            if h0 : 0 < L' then p'.2 ⟨0, h0⟩ else p'.1) = fun p' => p'.2 ⟨0, h0⟩ := by
          funext p'; simp [h0]
        rw [hfn]; exact (continuous_apply (⟨0, h0⟩ : Fin L')).comp continuous_snd
      · have hfn : (fun p' : SU3 × (Fin L' → SU3) =>
            if h0 : 0 < L' then p'.2 ⟨0, h0⟩ else p'.1) = fun p' => p'.1 := by
          funext p'; simp [h0]
        rw [hfn]; exact continuous_fst
    have hwrapj : ∀ j : Fin L', Continuous (fun p' : SU3 × (Fin L' → SU3) =>
        if h : j.1 + 1 < L' then p'.2 ⟨j.1 + 1, h⟩ else p'.1) := by
      intro j
      by_cases hj : j.1 + 1 < L'
      · have hfn : (fun p' : SU3 × (Fin L' → SU3) =>
            if h : j.1 + 1 < L' then p'.2 ⟨j.1 + 1, h⟩ else p'.1) =
            fun p' => p'.2 ⟨j.1 + 1, hj⟩ := by
          funext p'; simp [hj]
        rw [hfn]; exact (continuous_apply (⟨j.1 + 1, hj⟩ : Fin L')).comp continuous_snd
      · have hfn : (fun p' : SU3 × (Fin L' → SU3) =>
            if h : j.1 + 1 < L' then p'.2 ⟨j.1 + 1, h⟩ else p'.1) = fun p' => p'.1 := by
          funext p'; simp [hj]
        rw [hfn]; exact continuous_fst
    have hw1 : Continuous (fun p' : SU3 × (Fin L' → SU3) => ∏ j : Fin L',
        (su3HaarPlaqWeight β
          (p'.2 j * u j.succ * (if h : j.1 + 1 < L' then p'.2 ⟨j.1 + 1, h⟩ else p'.1)⁻¹ *
            (v j.succ)⁻¹) : ℂ)) :=
      continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
        ((continuous_su3HaarPlaqWeight β).comp
          ((((((continuous_apply j).comp continuous_snd).mul continuous_const).mul
            (hwrapj j).inv).mul continuous_const)))
    have hc : Continuous (fun p' : SU3 × (Fin L' → SU3) =>
        su3MatChar r.1 r.2
          ((p'.1 * u 0) * (if h0 : 0 < L' then p'.2 ⟨0, h0⟩ else p'.1)⁻¹ * (v 0)⁻¹)) :=
      (continuous_su3MatChar r.1 r.2).comp
        (((continuous_fst.mul continuous_const).mul hwrap0.inv).mul continuous_const)
    exact hw1.mul hc
  have hg_int : Integrable g (su3Haar.prod (rowHaar L')) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hcomp, hmp.integral_comp e.measurableEmbedding g, integral_prod g hg_int]
  have hinner : ∀ c₀ : SU3,
      ∫ c' : Fin L' → SU3, g (c₀, c') ∂rowHaar L' =
        ((su3PlaqZ β * su3CharRatio r.1 r.2 β : ℝ) : ℂ) ^ L' *
          su3MatChar r.1 r.2 (slicePolyakov u * c₀⁻¹ * (slicePolyakov v)⁻¹ * c₀) := by
    intro c₀
    have hch := integral_rowHaar_chain_plaqWeight r.1 r.2 β L'
      (fun j => u j.succ) (fun j => v j.succ) (c₀ * u 0) (v 0)⁻¹ c₀
    simp only [g] at hch ⊢
    rw [hch]
    congr 1
    rw [show (c₀ * u 0) * (List.ofFn fun j : Fin L' => u j.succ).prod * c₀⁻¹ *
          ((List.ofFn fun j : Fin L' => v j.succ).prod)⁻¹ * (v 0)⁻¹ =
          c₀ * (slicePolyakov u * c₀⁻¹ * (slicePolyakov v)⁻¹) by
        unfold slicePolyakov
        rw [List.ofFn_succ (f := u), List.ofFn_succ (f := v), List.prod_cons, List.prod_cons,
          _root_.mul_inv_rev]
        simp only [mul_assoc]]
    exact su3MatChar_mul_comm r.1 r.2 c₀ _
  simp_rw [hinner, integral_const_mul, su3_char_self_conv_inv]
  have hstar :
      su3MatChar r.1 r.2 (slicePolyakov v)⁻¹ = star (su3MatChar r.1 r.2 (slicePolyakov v)) := by
    rw [su3MatChar_inv, su3MatChar_star]
  have hdiv := su3CharCoeff_div_dim_eq_complex r.1 r.2 β
  rw [hstar, Complex.ofReal_pow, pow_succ']
  calc
    (su3CharCoeff r.1 r.2 β : ℂ) *
        (((su3PlaqZ β * su3CharRatio r.1 r.2 β : ℝ) : ℂ) ^ L' *
          ((1 : ℂ) / (irrepDim r.1 r.2 : ℂ) *
            su3MatChar r.1 r.2 (slicePolyakov u) *
            star (su3MatChar r.1 r.2 (slicePolyakov v))))
        = (((su3CharCoeff r.1 r.2 β : ℂ) / (irrepDim r.1 r.2 : ℂ)) *
            ((su3PlaqZ β * su3CharRatio r.1 r.2 β : ℝ) : ℂ) ^ L') *
            su3MatChar r.1 r.2 (slicePolyakov u) *
            star (su3MatChar r.1 r.2 (slicePolyakov v)) := by ring
    _ = (((su3PlaqZ β * su3CharRatio r.1 r.2 β : ℝ) : ℂ) *
            ((su3PlaqZ β * su3CharRatio r.1 r.2 β : ℝ) : ℂ) ^ L') *
          su3MatChar r.1 r.2 (slicePolyakov u) *
          star (su3MatChar r.1 r.2 (slicePolyakov v)) := by rw [hdiv]

/-! ### Part 4: Orthonormal Polyakov Basis and Diagonalization of `su3TransferOp` -/

private theorem measurePreserving_su3Haar_mul_prod :
    MeasurePreserving (fun p : SU3 × SU3 => p.1 * p.2) (su3Haar.prod su3Haar) su3Haar where
  measurable := continuous_mul.measurable
  map_eq := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply continuous_mul.measurable hs, Measure.prod_apply
      (continuous_mul.measurable hs)]
    have hconst : ∀ x : SU3,
        su3Haar (Prod.mk x ⁻¹' ((fun p : SU3 × SU3 => p.1 * p.2) ⁻¹' s)) = su3Haar s := fun x =>
      (measurePreserving_su3Haar_mul_left x).measure_preimage hs.nullMeasurableSet
    simp_rw [hconst, lintegral_const]
    simp

/-- `slicePolyakov : (Fin L → SU3) → SU3` preserves Haar measure for every `L ≥ 1`. -/
theorem measurePreserving_slicePolyakov :
    ∀ {L : ℕ}, 0 < L → MeasurePreserving (slicePolyakov (L := L)) (rowHaar L) su3Haar
  | 0, hL => absurd hL (Nat.lt_irrefl 0)
  | 1, _ => by
    have hfun : (slicePolyakov (L := 1)) = MeasurableEquiv.funUnique (Fin 1) SU3 := by
      ext s; unfold slicePolyakov; simp [MeasurableEquiv.funUnique]
    rw [hfun]
    exact measurePreserving_funUnique su3Haar (Fin 1)
  | L + 2, _ => by
    have ih := measurePreserving_slicePolyakov (L := L + 1) (Nat.succ_pos L)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 2) => SU3) (0 : Fin (L + 2))
    have hsplit : MeasurePreserving e (rowHaar (L + 2)) (su3Haar.prod (rowHaar (L + 1))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (L + 2) => su3Haar) (0 : Fin (L + 2))
    have hprod := (MeasurePreserving.id su3Haar).prod ih
    have hmul := measurePreserving_su3Haar_mul_prod
    have hcomp :
        (fun p : SU3 × SU3 => p.1 * p.2) ∘
            (Prod.map id (slicePolyakov (L := L + 1))) ∘ e =
          slicePolyakov (L := L + 2) := by
      ext s; unfold slicePolyakov; rw [List.ofFn_succ, List.prod_cons]; rfl
    rw [← hcomp]
    exact hmul.comp (hprod.comp hsplit)

/-- Polyakov loop character `χ_{p,q}(slicePolyakov u)` in `L²(Fin L → SU3, rowHaar L)`. -/
noncomputable def polyakovCharLp {L : ℕ} (p q : ℕ) : Lp ℂ 2 (rowHaar L) :=
  (MemLp.of_bound
    ((continuous_su3MatChar p q).comp continuous_slicePolyakov).aestronglyMeasurable
    (irrepDim p q : ℝ) (ae_of_all _ fun u => norm_su3MatChar_le p q (slicePolyakov u))).toLp
    (fun u : Fin L → SU3 => su3MatChar p q (slicePolyakov u))

theorem polyakovCharLp_ae {L : ℕ} (p q : ℕ) :
    polyakovCharLp (L := L) p q =ᵐ[rowHaar L]
      fun u => su3MatChar p q (slicePolyakov u) :=
  MemLp.coeFn_toLp _

/-- Exact `L²` orthonormality of the Polyakov loop characters for every spatial length `L ≥ 1`. -/
theorem polyakovCharLp_orthonormal {L : ℕ} (hL : 0 < L) (p q p' q' : ℕ) :
    ⟪polyakovCharLp (L := L) p q, polyakovCharLp p' q'⟫_ℂ =
      if p = p' ∧ q = q' then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun u : Fin L → SU3 =>
      ⟪(polyakovCharLp (L := L) p q) u, (polyakovCharLp (L := L) p' q') u⟫_ℂ) =ᵐ[rowHaar L]
        fun u => star (su3MatChar p q (slicePolyakov u)) * su3MatChar p' q' (slicePolyakov u) := by
    filter_upwards [polyakovCharLp_ae (L := L) p q, polyakovCharLp_ae (L := L) p' q'] with u h1 h2
    rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [integral_congr_ae hae]
  have hmeas_g : AEStronglyMeasurable
      (fun U : SU3 => star (su3MatChar p q U) * su3MatChar p' q' U) su3Haar :=
    ((continuous_star.comp (continuous_su3MatChar p q)).mul
      (continuous_su3MatChar p' q')).aestronglyMeasurable
  have hint_eq :
      (∫ u : Fin L → SU3,
          star (su3MatChar p q (slicePolyakov u)) * su3MatChar p' q' (slicePolyakov u)
          ∂rowHaar L) =
        ∫ U : SU3, star (su3MatChar p q U) * su3MatChar p' q' U ∂su3Haar := by
    have hmap := (measurePreserving_slicePolyakov hL).map_eq
    have hmeas_map : AEStronglyMeasurable
        (fun U : SU3 => star (su3MatChar p q U) * su3MatChar p' q' U)
        ((rowHaar L).map slicePolyakov) := by
      rw [hmap]
      exact hmeas_g
    have him := integral_map continuous_slicePolyakov.aemeasurable hmeas_map
    rw [hmap] at him
    exact him.symm
  exact hint_eq.trans (su3Haar_matChar_orthonormal p q p' q')

/-- Exact spectral diagonalization of `su3TransferOp L β` on `polyakovCharLp p q`:
`T_β(χ_{p,q}(P)) = (z₁(β) u_{p,q}(β))^L · χ_{p,q}(P)`. -/
theorem su3TransferOp_polyakovCharLp {L : ℕ} (hL : 0 < L) (p q : ℕ) (β : ℝ) :
    su3TransferOp L β (polyakovCharLp p q) =
      (((su3PlaqZ β * su3CharRatio p q β) ^ L : ℝ) : ℂ) • polyakovCharLp p q := by
  ext
  have h1 := su3TransferOp_apply_ae L β (polyakovCharLp p q)
  have h2 := Lp.coeFn_smul (((su3PlaqZ β * su3CharRatio p q β) ^ L : ℝ) : ℂ)
    (polyakovCharLp (L := L) p q)
  have h3 := polyakovCharLp_ae (L := L) p q
  filter_upwards [h1, h2, h3] with v hv1 hv2 hv3
  rw [hv1, hv2, Pi.smul_apply, smul_eq_mul, hv3, su3TransferRaw_apply]
  have hae_v : (fun w : Fin L → SU3 =>
      (su3SliceTransferKernel β v w : ℂ) * (polyakovCharLp (L := L) p q) w) =ᵐ[rowHaar L]
        fun w => (su3SliceTransferKernel β v w : ℂ) * su3MatChar p q (slicePolyakov w) := by
    filter_upwards [polyakovCharLp_ae (L := L) p q] with w hw
    rw [hw]
  rw [integral_congr_ae hae_v]
  exact su3SliceTransferKernel_polyakov_eig hL p q β v

end

end BotgeAnalysisLean
