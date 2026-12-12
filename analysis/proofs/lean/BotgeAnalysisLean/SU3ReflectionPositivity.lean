/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Gauge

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

/-! ### Finite-Dimensional Gram-Exponential Positive Semidefiniteness -/

private theorem gram_pow_psd {α : Type*} [Fintype α] {n : ℕ} (k : ℕ) (v : Fin n → α → ℝ)
    (f : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, f i * f j * (∑ a : α, v i a * v j a) ^ k := by
  have hterm : ∀ i j : Fin n,
      f i * f j * (∑ a : α, v i a * v j a) ^ k =
        ∑ s : Fin k → α, (f i * ∏ m : Fin k, v i (s m)) * (f j * ∏ m : Fin k, v j (s m)) := by
    intro i j
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  have hswap1 : ∀ i : Fin n,
      (∑ j : Fin n, ∑ s : Fin k → α,
        (f i * ∏ m : Fin k, v i (s m)) * (f j * ∏ m : Fin k, v j (s m))) =
      ∑ s : Fin k → α, ∑ j : Fin n,
        (f i * ∏ m : Fin k, v i (s m)) * (f j * ∏ m : Fin k, v j (s m)) := fun _ =>
    Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun s _ => ?_
  have hsq : (∑ i : Fin n, ∑ j : Fin n,
        (f i * ∏ m : Fin k, v i (s m)) * (f j * ∏ m : Fin k, v j (s m))) =
      (∑ i : Fin n, f i * ∏ m : Fin k, v i (s m)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hsq]
  exact sq_nonneg _

theorem exp_gram_psd {α : Type*} [Fintype α] {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v : Fin n → α → ℝ) (f : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, f i * f j * Real.exp (c * ∑ a : α, v i a * v j a) := by
  let S : Fin n → Fin n → ℕ → ℝ := fun i j k =>
    f i * f j * ((c * ∑ a : α, v i a * v j a) ^ k / (k.factorial : ℝ))
  have hs : ∀ i j : Fin n, Summable (S i j) := fun i j =>
    (Real.summable_pow_div_factorial (c * ∑ a : α, v i a * v j a)).mul_left (f i * f j)
  have hexp : ∀ i j : Fin n,
      f i * f j * Real.exp (c * ∑ a : α, v i a * v j a) = ∑' k : ℕ, S i j k := fun i j => by
    dsimp [S]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, tsum_mul_left]
  simp_rw [hexp]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ∑' k : ℕ, S i j k) = ∑' k : ℕ, ∑ j : Fin n, S i j k := fun i =>
    (Summable.tsum_finsetSum fun j _ => hs i j).symm
  simp_rw [hinner]
  have hs_row : ∀ i : Fin n, Summable (fun k : ℕ => ∑ j : Fin n, S i j k) := fun i =>
    summable_sum fun j _ => hs i j
  rw [← Summable.tsum_finsetSum fun i _ => hs_row i]
  refine tsum_nonneg fun k => ?_
  have hfac :
      (∑ i : Fin n, ∑ j : Fin n, S i j k) =
        (c ^ k / (k.factorial : ℝ)) *
          ∑ i : Fin n, ∑ j : Fin n, f i * f j * (∑ a : α, v i a * v j a) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [S]
    rw [mul_pow]
    ring
  rw [hfac]
  exact mul_nonneg (div_nonneg (pow_nonneg hc k) (Nat.cast_nonneg k.factorial))
    (gram_pow_psd k v f)

/-! ### Reflection Positivity for Single Links, Schur Products, and Spatial Slices -/

theorem su3TransferKernel_psd {β : ℝ} (hβ : 0 ≤ β) {n : ℕ}
    (U : Fin n → SU3) (f : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, f i * f j * su3TransferKernel β (U i) (U j) := by
  have h := exp_gram_psd (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 3))
    (fun i => su3Vec (U i)) f
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  unfold su3TransferKernel
  rw [trace_mul_inv_re_eq_dot]

theorem schur_exp_gram_psd {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] {n : ℕ}
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (v₁ : Fin n → α₁ → ℝ) (v₂ : Fin n → α₂ → ℝ) (f : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, f i * f j *
      (Real.exp (c₁ * ∑ a : α₁, v₁ i a * v₁ j a) *
        Real.exp (c₂ * ∑ b : α₂, v₂ i b * v₂ j b)) := by
  let w : Fin n → α₁ ⊕ α₂ → ℝ := fun i => Sum.elim
    (fun a => Real.sqrt c₁ * v₁ i a)
    (fun b => Real.sqrt c₂ * v₂ i b)
  have h := exp_gram_psd (by norm_num : (0 : ℝ) ≤ 1) w f
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  rw [one_mul, Fintype.sum_sum_type, Real.exp_add]
  congr 1
  · congr 1
    calc
      ∑ a : α₁, (Real.sqrt c₁ * v₁ i a) * (Real.sqrt c₁ * v₁ j a)
          = ∑ a : α₁, (Real.sqrt c₁ ^ 2) * (v₁ i a * v₁ j a) := by
            refine Finset.sum_congr rfl fun a _ => ?_; ring
      _ = c₁ * ∑ a : α₁, v₁ i a * v₁ j a := by
            rw [Real.sq_sqrt hc₁, ← Finset.mul_sum]
  · congr 1
    calc
      ∑ b : α₂, (Real.sqrt c₂ * v₂ i b) * (Real.sqrt c₂ * v₂ j b)
          = ∑ b : α₂, (Real.sqrt c₂ ^ 2) * (v₂ i b * v₂ j b) := by
            refine Finset.sum_congr rfl fun b _ => ?_; ring
      _ = c₂ * ∑ b : α₂, v₂ i b * v₂ j b := by
            rw [Real.sq_sqrt hc₂, ← Finset.mul_sum]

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
