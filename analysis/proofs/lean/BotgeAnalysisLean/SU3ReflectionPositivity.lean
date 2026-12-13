/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Gauge
public import BotgeAnalysisLean.TransferOperator

/-!
# Osterwalder–Schrader Reflection Positivity for 2D `SU(3)` (`thm:su3-reflection-positivity`)

Defines the Wilson transfer kernel `su3TransferKernel β U V = exp ((β / 3) * Re Tr(U V⁻¹))` on
`SU(3)`, proves positivity, symmetry, and left/right gauge invariance, establishes the real
Frobenius-Gram expansion `Re Tr(U V⁻¹) = ∑ a, su3Vec U a * su3Vec V a`, proves positive
semidefiniteness of exponential Gram kernels `exp (c * ⟨v_i, v_j⟩)` via absolute-convergent
power-series Schur powers, and derives single-link and multi-link spatial-slice reflection
positivity (`thm_su3_reflection_positivity`).
-/

namespace BotgeAnalysisLean

@[expose] public section

open Matrix

/-! ### Wilson Transfer Kernel and Gauge Invariance -/

/-- `SU(3)` Wilson transfer kernel `K_β(U, V) = exp((β / 3) * Re Tr(U V⁻¹))`. -/
noncomputable def su3TransferKernel (β : ℝ) (U V : SU3) : ℝ :=
  Real.exp ((β / 3) * (U * V⁻¹).mat.trace.re)

theorem su3TransferKernel_pos (β : ℝ) (U V : SU3) : 0 < su3TransferKernel β U V :=
  Real.exp_pos _

theorem su3TransferKernel_symm (β : ℝ) (U V : SU3) :
    su3TransferKernel β U V = su3TransferKernel β V U := by
  unfold su3TransferKernel
  congr 2
  have hmat : (V * U⁻¹).mat = ((U * V⁻¹).mat)ᴴ := by
    simp [SU3.mat_mul, SU3.mat_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr : (V * U⁻¹).mat.trace = star (U * V⁻¹).mat.trace := by
    rw [hmat, Matrix.trace_conjTranspose]
  rw [htr, Complex.star_def, Complex.conj_re]

theorem su3TransferKernel_gauge (β : ℝ) (G H U V : SU3) :
    su3TransferKernel β (G * U * H) (G * V * H) = su3TransferKernel β U V := by
  unfold su3TransferKernel
  congr 2
  have hinv : (G * U * H) * (G * V * H)⁻¹ = G * (U * V⁻¹) * G⁻¹ := by
    group
  have htr : (G * (U * V⁻¹) * G⁻¹).mat.trace = (U * V⁻¹).mat.trace := by
    rw [SU3.mat_mul, SU3.mat_mul, Matrix.trace_mul_cycle, SU3.mat_inv, G.conjTranspose_mul_self,
      Matrix.one_mul]
  rw [hinv, htr]

/-! ### Real Frobenius-Gram Representation -/

/-- Flatten the real and imaginary parts of `U.mat ∈ ℂ^{3 × 3}` into `ℝ^{18}`. -/
noncomputable def su3Vec (U : SU3) : Fin 3 × Fin 3 × Bool → ℝ
  | ⟨i, j, false⟩ => (U.mat i j).re
  | ⟨i, j, true⟩ => (U.mat i j).im

theorem su3Vec_injective : Function.Injective su3Vec := by
  intro U V h
  apply SU3.ext
  ext i j
  apply Complex.ext
  · exact congrFun h ⟨i, j, false⟩
  · exact congrFun h ⟨i, j, true⟩

theorem trace_mul_inv_re_eq_dot (U V : SU3) :
    (U * V⁻¹).mat.trace.re = ∑ a : Fin 3 × Fin 3 × Bool, su3Vec U a * su3Vec V a := by
  have htr : (U * V⁻¹).mat.trace =
      ∑ i : Fin 3, ∑ j : Fin 3, U.mat i j * star (V.mat i j) := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SU3.mat_mul, Matrix.mul_apply, SU3.mat_inv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply]
  rw [htr, Complex.re_sum]
  simp_rw [Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  dsimp [su3Vec]
  ring

/-! ### Finite-Dimensional Gram-Exponential Positivity (Imported from `TransferOperator`) -/

/-! ### Reflection Positivity for Single Links, Schur Products, and Spatial Slices -/

theorem su3TransferKernel_psd {β : ℝ} (hβ : 0 ≤ β) {n : ℕ}
    (U : Fin n → SU3) (f : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, f i * f j * su3TransferKernel β (U i) (U j) := by
  have h := exp_gram_psd (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 3))
    (fun i => su3Vec (U i)) f
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  unfold su3TransferKernel
  rw [trace_mul_inv_re_eq_dot]

theorem su3TransferKernel_strict_pd {β : ℝ} (hβ : 0 < β) {n : ℕ}
    {U : Fin n → SU3} (hU : Function.Injective U) {f : Fin n → ℝ} (hf : f ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, f i * f j * su3TransferKernel β (U i) (U j) := by
  have h := exp_gram_strict_pd (div_pos hβ (by norm_num : (0 : ℝ) < 3))
    (fun i j hij => hU (su3Vec_injective hij)) hf
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  unfold su3TransferKernel
  rw [trace_mul_inv_re_eq_dot]

/-- Spatial-slice `L`-link transfer positivity (uses shared `exp_gram_psd`). -/
theorem su3SpatialSlice_psd {β : ℝ} (hβ : 0 ≤ β) {n L : ℕ}
    (U : Fin n → Fin L → SU3) (f : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      f i * f j * ∏ r : Fin L, su3TransferKernel β (U i r) (U j r) := by
  let w : Fin n → Fin L × (Fin 3 × Fin 3 × Bool) → ℝ := fun i ra => su3Vec (U i ra.1) ra.2
  have h := exp_gram_psd (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 3)) w f
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  unfold su3TransferKernel
  rw [← Real.exp_sum]
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [trace_mul_inv_re_eq_dot]

theorem su3SpatialSlice_strict_pd {β : ℝ} (hβ : 0 < β) {n L : ℕ}
    {U : Fin n → Fin L → SU3} (hU : Function.Injective U) {f : Fin n → ℝ} (hf : f ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n,
      f i * f j * ∏ r : Fin L, su3TransferKernel β (U i r) (U j r) := by
  let w : Fin n → Fin L × (Fin 3 × Fin 3 × Bool) → ℝ := fun i ra => su3Vec (U i ra.1) ra.2
  have hw : Function.Injective w := by
    intro i j hij
    apply hU
    funext r
    apply su3Vec_injective
    funext a
    exact congrFun hij (r, a)
  have h := exp_gram_strict_pd (div_pos hβ (by norm_num : (0 : ℝ) < 3)) hw hf
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  unfold su3TransferKernel
  rw [← Real.exp_sum]
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [trace_mul_inv_re_eq_dot]

/-! ### Bundled Paper Theorem (`thm:su3-reflection-positivity`) -/

/-- Bundled `thm:su3-reflection-positivity` theorem. -/
theorem thm_su3_reflection_positivity :
    (∀ (β : ℝ) (U V : SU3), 0 < su3TransferKernel β U V) ∧
      (∀ (β : ℝ) (U V : SU3), su3TransferKernel β U V = su3TransferKernel β V U) ∧
      (∀ (β : ℝ) (G H U V : SU3),
        su3TransferKernel β (G * U * H) (G * V * H) = su3TransferKernel β U V) ∧
      (∀ (β : ℝ), 0 ≤ β → ∀ (n : ℕ) (U : Fin n → SU3) (f : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, f i * f j * su3TransferKernel β (U i) (U j)) ∧
      (∀ (β : ℝ), 0 ≤ β → ∀ (n L : ℕ) (U : Fin n → Fin L → SU3) (f : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          f i * f j * ∏ r : Fin L, su3TransferKernel β (U i r) (U j r)) :=
  ⟨su3TransferKernel_pos, su3TransferKernel_symm, su3TransferKernel_gauge,
    fun _ hβ _ U f => su3TransferKernel_psd hβ U f,
    fun _ hβ _ _ U f => su3SpatialSlice_psd hβ U f⟩

end

end BotgeAnalysisLean
