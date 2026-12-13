/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shared Transfer-Operator, Exponential-Gram, and Gaussian-Moment Machinery

Provides the shared functional-analytic and positivity infrastructure reused across both Part I
(1D harmonic path integrals on `ℝ`) and Part II (2D `SU(3)` lattice gauge theory on `SU(3)^L`):

1. **Exponential-Gram finite-ensemble positivity** (`exp_gram_psd`, `exp_gram_strict_pd`,
   `schur_exp_gram_psd`).
2. **Polynomial-Gaussian `L¹` integrability** (`integrable_abs_pow_mul_exp_neg_sq`).
3. **Separable-kernel integral transfer operator** (`SeparableKernel.transferOp`) on
   `L²(X, μ)` for any `[SigmaFinite μ]`, proving boundedness, symmetry, self-adjointness,
   positive semidefiniteness from double-integral positivity, and commutation with
   measure-preserving symmetries.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### Exponential-Gram Finite-Ensemble Positivity -/

private theorem gram_pow_eq_sum_sq {α : Type*} [Fintype α] {n : ℕ} (k : ℕ)
    (v : Fin n → α → ℝ) (f : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f i * f j * (∑ a : α, v i a * v j a) ^ k) =
      ∑ s : Fin k → α, (∑ i : Fin n, f i * ∏ m : Fin k, v i (s m)) ^ 2 := by
  have hterm : ∀ i j : Fin n,
      f i * f j * (∑ a : α, v i a * v j a) ^ k =
        ∑ s : Fin k → α,
          (f i * ∏ m : Fin k, v i (s m)) * (f j * ∏ m : Fin k, v j (s m)) := by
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
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

private theorem exp_gram_sum_eq_tsum {α : Type*} [Fintype α] {n : ℕ} (c : ℝ)
    (v : Fin n → α → ℝ) (f : Fin n → ℝ) :
    Summable (fun k : ℕ =>
      (c ^ k / (k.factorial : ℝ)) *
        ∑ s : Fin k → α, (∑ i : Fin n, f i * ∏ m : Fin k, v i (s m)) ^ 2) ∧
      (∑ i : Fin n, ∑ j : Fin n, f i * f j * Real.exp (c * ∑ a : α, v i a * v j a)) =
        ∑' k : ℕ, (c ^ k / (k.factorial : ℝ)) *
          ∑ s : Fin k → α, (∑ i : Fin n, f i * ∏ m : Fin k, v i (s m)) ^ 2 := by
  let S : Fin n → Fin n → ℕ → ℝ := fun i j k =>
    f i * f j * ((c * ∑ a : α, v i a * v j a) ^ k / (k.factorial : ℝ))
  have hs : ∀ i j : Fin n, Summable (S i j) := fun i j =>
    (Real.summable_pow_div_factorial (c * ∑ a : α, v i a * v j a)).mul_left (f i * f j)
  have hexp : ∀ i j : Fin n,
      f i * f j * Real.exp (c * ∑ a : α, v i a * v j a) = ∑' k : ℕ, S i j k := fun i j => by
    dsimp [S]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, tsum_mul_left]
  have hs_row : ∀ i : Fin n, Summable (fun k : ℕ => ∑ j : Fin n, S i j k) := fun i =>
    summable_sum fun j _ => hs i j
  have hfac : ∀ k : ℕ,
      (∑ i : Fin n, ∑ j : Fin n, S i j k) =
        (c ^ k / (k.factorial : ℝ)) *
          ∑ s : Fin k → α, (∑ i : Fin n, f i * ∏ m : Fin k, v i (s m)) ^ 2 := by
    intro k
    rw [← gram_pow_eq_sum_sq k v f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [S]
    rw [mul_pow]
    ring
  refine ⟨(summable_sum fun i _ => hs_row i).congr hfac, ?_⟩
  simp_rw [hexp]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ∑' k : ℕ, S i j k) = ∑' k : ℕ, ∑ j : Fin n, S i j k := fun i =>
    (Summable.tsum_finsetSum fun j _ => hs i j).symm
  simp_rw [hinner]
  rw [← Summable.tsum_finsetSum fun i _ => hs_row i]
  exact tsum_congr hfac

/-- Any exponential Gram matrix `exp(c ⟨vᵢ, vⱼ⟩)` with `c ≥ 0` is positive semidefinite. -/
theorem exp_gram_psd {α : Type*} [Fintype α] {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v : Fin n → α → ℝ) (f : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, f i * f j * Real.exp (c * ∑ a : α, v i a * v j a) := by
  rw [(exp_gram_sum_eq_tsum c v f).2]
  exact tsum_nonneg fun k =>
    mul_nonneg (div_nonneg (pow_nonneg hc k) (Nat.cast_nonneg k.factorial))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem vanish_poly_elim {α : Type*} {n : ℕ} (v : Fin n → α → ℝ) (f : Fin n → ℝ)
    (h0 : ∀ (k : ℕ) (s : Fin k → α), ∑ i : Fin n, f i * ∏ m : Fin k, v i (s m) = 0)
    (a : Fin n → α) (S : Finset (Fin n)) :
    ∀ (k : ℕ) (s : Fin k → α),
      ∑ i : Fin n, f i * (∏ j ∈ S, (v i (a j) - v j (a j))) * ∏ m : Fin k, v i (s m) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k s
    simpa using h0 k s
  | @insert j₀ S hj₀ ih =>
    intro k s
    have hsplit :
        (∑ i : Fin n, f i * (∏ j ∈ insert j₀ S, (v i (a j) - v j (a j))) *
            ∏ m : Fin k, v i (s m)) =
          (∑ i : Fin n, f i * (∏ j ∈ S, (v i (a j) - v j (a j))) *
              ∏ m : Fin (k + 1), v i (Fin.cons (α := fun _ => α) (a j₀) s m)) -
            v j₀ (a j₀) *
              (∑ i : Fin n, f i * (∏ j ∈ S, (v i (a j) - v j (a j))) *
                ∏ m : Fin k, v i (s m)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_insert hj₀, Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      ring
    rw [hsplit, ih (k + 1) (Fin.cons (a j₀) s), ih k s, mul_zero, sub_zero]

/-- Any exponential Gram matrix `exp(c ⟨vᵢ, vⱼ⟩)` with `c > 0` and injective `v` is strict PD. -/
theorem exp_gram_strict_pd {α : Type*} [Fintype α] {n : ℕ} {c : ℝ} (hc : 0 < c)
    {v : Fin n → α → ℝ} (hv : Function.Injective v) {f : Fin n → ℝ} (hf : f ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, f i * f j * Real.exp (c * ∑ a : α, v i a * v j a) := by
  classical
  have hge := exp_gram_psd hc.le v f
  refine lt_of_le_of_ne hge (fun hzero => ?_)
  obtain ⟨hs, htsum⟩ := exp_gram_sum_eq_tsum c v f
  rw [htsum] at hzero
  have hterm_nn : ∀ k : ℕ, 0 ≤ (c ^ k / (k.factorial : ℝ)) *
      ∑ s : Fin k → α, (∑ i : Fin n, f i * ∏ m : Fin k, v i (s m)) ^ 2 := fun k =>
    mul_nonneg (div_nonneg (pow_nonneg hc.le k) (Nat.cast_nonneg k.factorial))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hk0 : ∀ k : ℕ, (c ^ k / (k.factorial : ℝ)) *
      ∑ s : Fin k → α, (∑ i : Fin n, f i * ∏ m : Fin k, v i (s m)) ^ 2 = 0 := fun k =>
    le_antisymm (hzero ▸ hs.le_tsum k fun m _ => hterm_nn m) (hterm_nn k)
  have hvan : ∀ (k : ℕ) (s : Fin k → α),
      ∑ i : Fin n, f i * ∏ m : Fin k, v i (s m) = 0 := by
    intro k s
    have hc_pos : 0 < c ^ k / (k.factorial : ℝ) :=
      div_pos (pow_pos hc k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
    have hsum0 : ∑ s' : Fin k → α, (∑ i : Fin n, f i * ∏ m : Fin k, v i (s' m)) ^ 2 = 0 :=
      (mul_eq_zero.mp (hk0 k)).resolve_left hc_pos.ne'
    have hs_sq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 s
      (Finset.mem_univ s)
    exact sq_eq_zero_iff.mp hs_sq
  have hex_i0 : ∃ i₀ : Fin n, f i₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hf (funext hnone)
  rcases hex_i0 with ⟨i₀, hi₀⟩
  by_cases hEmp : IsEmpty α
  · have huniq : ∀ i : Fin n, i = i₀ := fun i => hv (funext fun x => (hEmp.false x).elim)
    have h0' := hvan 0 Fin.elim0
    simp only [Fintype.prod_empty, mul_one] at h0'
    have hsum : (∑ i : Fin n, f i) = f i₀ :=
      Finset.sum_eq_single i₀ (fun i _ hi => absurd (huniq i) hi)
        (fun hi => absurd (Finset.mem_univ i₀) hi)
    exact hi₀ (hsum ▸ h0')
  · obtain ⟨a₀⟩ := not_isEmpty_iff.mp hEmp
    have hex_a : ∀ j : Fin n, ∃ a : α, j ≠ i₀ → v i₀ a ≠ v j a := by
      intro j
      by_cases hij : j = i₀
      · exact ⟨a₀, fun h => absurd hij h⟩
      · have hne : v i₀ ≠ v j := fun heq => hij (hv heq).symm
        by_contra hnone
        push Not at hnone
        exact hne (funext fun x => (hnone x).2)
    choose a ha using hex_a
    have hvan' := vanish_poly_elim v f hvan a (Finset.univ.erase i₀) 0 Fin.elim0
    have hsingle :
        (∑ i : Fin n, f i * (∏ j ∈ Finset.univ.erase i₀, (v i (a j) - v j (a j))) *
            ∏ m : Fin 0, v i (Fin.elim0 m)) =
          f i₀ * ∏ j ∈ Finset.univ.erase i₀, (v i₀ (a j) - v j (a j)) := by
      refine (Finset.sum_eq_single i₀ (fun i _ hi => ?_)
        (fun h => absurd (Finset.mem_univ i₀) h)).trans (by simp)
      have hi_mem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hprod0 : (∏ j ∈ Finset.univ.erase i₀, (v i (a j) - v j (a j))) = 0 :=
        Finset.prod_eq_zero hi_mem (sub_self _)
      simp [hprod0]
    rw [hsingle] at hvan'
    rcases mul_eq_zero.mp hvan' with hfi | hprod
    · exact hi₀ hfi
    · rw [Finset.prod_eq_zero_iff] at hprod
      rcases hprod with ⟨j, hj, hj0⟩
      exact ha j (Finset.mem_erase.mp hj).1 (sub_eq_zero.mp hj0)

/-- Schur product of two nonnegative exponential Gram kernels is positive semidefinite. -/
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

/-! ### Shared Polynomial-Gaussian Integrability -/

/-- `|u|^k exp(-c u^2)` is Lebesgue integrable on `ℝ` for every `c > 0` and `k : ℕ`. -/
theorem integrable_abs_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun u : ℝ => |u| ^ k * Real.exp (-c * u ^ 2)) := by
  let M : ℝ := max 2 (2 * ((k + 1).factorial : ℝ) / c ^ (k + 1))
  have hint : Integrable (fun u : ℝ => M * (1 + u ^ 2)⁻¹) :=
    MeasureTheory.Integrable.const_mul integrable_inv_one_add_sq M
  have hcont : Continuous (fun u : ℝ => |u| ^ k * Real.exp (-c * u ^ 2)) :=
    (continuous_abs.pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  have hnn : 0 ≤ |u| ^ k * Real.exp (-c * u ^ 2) :=
    mul_nonneg (pow_nonneg (abs_nonneg u) k) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  by_cases hu : |u| ≤ 1
  · have hk1 : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
    have hexp1 : Real.exp (-c * u ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg u]
    have hmul : |u| ^ k * Real.exp (-c * u ^ 2) ≤ 1 :=
      calc
        |u| ^ k * Real.exp (-c * u ^ 2) ≤ 1 * 1 :=
            mul_le_mul hk1 hexp1 (Real.exp_pos _).le (by norm_num)
        _ = 1 := one_mul 1
    have h12 : 1 + u ^ 2 ≤ 2 := by
      have hsq : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      linarith
    have hinv : (1 : ℝ) ≤ 2 * (1 + u ^ 2)⁻¹ := by
      calc
        (1 : ℝ) = (1 + u ^ 2) * (1 + u ^ 2)⁻¹ := (mul_inv_cancel₀ h1u2.ne').symm
        _ ≤ 2 * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h12 (by positivity)
    have hM2 : 2 * (1 + u ^ 2)⁻¹ ≤ M * (1 + u ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  · have hu1 : 1 ≤ |u| := le_of_not_ge hu
    have hpow_fac := Real.pow_div_factorial_le_exp (c * u ^ 2) (by positivity) (k + 1)
    have hexp_pos : 0 < Real.exp (c * u ^ 2) := Real.exp_pos _
    have hexp_neg : Real.exp (-c * u ^ 2) = (Real.exp (c * u ^ 2))⁻¹ := by
      rw [show -c * u ^ 2 = -(c * u ^ 2) by ring, Real.exp_neg]
    have hexp_le : Real.exp (-c * u ^ 2) ≤
        ((k + 1).factorial : ℝ) / (c * u ^ 2) ^ (k + 1) := by
      rw [hexp_neg]
      have h1 : ((c * u ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ))⁻¹ =
          ((k + 1).factorial : ℝ) / (c * u ^ 2) ^ (k + 1) := inv_div _ _
      rw [← h1]
      have hcu : 0 < (c * u ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        have hu0 : 0 < u ^ 2 := by rw [← sq_abs]; nlinarith
        positivity
      exact (inv_le_inv₀ hexp_pos hcu).mpr hpow_fac
    have hu_sq : |u| ^ (k + 2) ≤ (u ^ 2) ^ (k + 1) := by
      have hle : k + 2 ≤ 2 * (k + 1) := by omega
      have h1 : |u| ^ (k + 2) ≤ |u| ^ (2 * (k + 1)) := pow_le_pow_right₀ hu1 hle
      rwa [pow_mul, sq_abs] at h1
    have h1u : 1 + u ^ 2 ≤ 2 * |u| ^ 2 := by
      have hu2_ge1 : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
      rw [sq_abs]
      linarith
    have hcomb : |u| ^ k * (1 + u ^ 2) ≤ 2 * (u ^ 2) ^ (k + 1) := by
      calc
        |u| ^ k * (1 + u ^ 2) ≤ |u| ^ k * (2 * |u| ^ 2) :=
            mul_le_mul_of_nonneg_left h1u (by positivity)
        _ = 2 * |u| ^ (k + 2) := by ring
        _ ≤ 2 * (u ^ 2) ^ (k + 1) := mul_le_mul_of_nonneg_left hu_sq (by norm_num)
    have hinv_u : |u| ^ k / (u ^ 2) ^ (k + 1) ≤ 2 * (1 + u ^ 2)⁻¹ := by
      have hu2p : 0 < (u ^ 2) ^ (k + 1) := by
        have : 0 < u ^ 2 := by rw [← sq_abs]; nlinarith
        positivity
      rw [div_le_iff₀ hu2p]
      calc
        |u| ^ k = |u| ^ k * (1 + u ^ 2) * (1 + u ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ h1u2.ne', mul_one]
        _ ≤ (2 * (u ^ 2) ^ (k + 1)) * (1 + u ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hcomb (by positivity)
        _ = 2 * (1 + u ^ 2)⁻¹ * (u ^ 2) ^ (k + 1) := by ring
    calc
      |u| ^ k * Real.exp (-c * u ^ 2)
          ≤ |u| ^ k * (((k + 1).factorial : ℝ) / (c * u ^ 2) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (((k + 1).factorial : ℝ) / c ^ (k + 1)) * (|u| ^ k / (u ^ 2) ^ (k + 1)) := by
            rw [mul_pow]; ring
      _ ≤ (((k + 1).factorial : ℝ) / c ^ (k + 1)) * (2 * (1 + u ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv_u (by positivity)
      _ = (2 * ((k + 1).factorial : ℝ) / c ^ (k + 1)) * (1 + u ^ 2)⁻¹ := by ring
      _ ≤ M * (1 + u ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Separable-Kernel Transfer Operator on `L²(X, μ)` -/

/-- A symmetric real integral kernel `K(x, y)` on `(X, μ)` bounded by `b(x) b(y)` with
`b ∈ L²(μ)`. Gives a bounded self-adjoint operator on `L²(X, μ)` for both Parts I and II. -/
structure SeparableKernel (X : Type*) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] where
  /-- Integral kernel `K(x, y)`. -/
  kernel : X → X → ℝ
  /-- Separable `L²(μ)` envelope `b(x)`. -/
  bound : X → ℝ
  /-- Joint measurability of `K` on `X × X`. -/
  kernel_meas : Measurable (Function.uncurry kernel)
  /-- Symmetry `K(x, y) = K(y, x)`. -/
  kernel_symm : ∀ x y : X, kernel x y = kernel y x
  /-- Nonnegativity of `b`. -/
  bound_nonneg : ∀ x : X, 0 ≤ bound x
  /-- Square-integrability `b ∈ L²(μ)`. -/
  bound_memLp : MemLp bound 2 μ
  /-- Pointwise separable domination `|K(x, y)| ≤ b(x) b(y)`. -/
  kernel_le : ∀ x y : X, |kernel x y| ≤ bound x * bound y

namespace SeparableKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- `L²` norm of the separable envelope `‖b‖₂`. -/
noncomputable def boundNorm (S : SeparableKernel X μ) : ℝ :=
  (eLpNorm S.bound 2 μ).toReal

theorem boundNorm_nonneg (S : SeparableKernel X μ) : 0 ≤ S.boundNorm :=
  ENNReal.toReal_nonneg

/-- Pointwise integral action `(T ψ)(x) = ∫ K(x, y) ψ(y) dμ(y)`. -/
noncomputable def rawOp (S : SeparableKernel X μ) (ψ : Lp ℂ 2 μ) (x : X) : ℂ :=
  ∫ y : X, (S.kernel x y : ℂ) * ψ y ∂μ

theorem rawOp_apply (S : SeparableKernel X μ) (ψ : Lp ℂ 2 μ) (x : X) :
    S.rawOp ψ x = ∫ y : X, (S.kernel x y : ℂ) * ψ y ∂μ := rfl

theorem integrable_bound_mul_norm (S : SeparableKernel X μ) (ψ : Lp ℂ 2 μ) :
    Integrable (fun y : X => S.bound y * ‖ψ y‖) μ := by
  let gLp : Lp ℝ 2 μ := S.bound_memLp.toLp S.bound
  let ψNormLp : Lp ℝ 2 μ := (Lp.memLp ψ).norm.toLp (fun y : X => ‖ψ y‖)
  have hint := L2.integrable_inner (𝕜 := ℝ) gLp ψNormLp
  refine hint.congr ?_
  filter_upwards [MemLp.coeFn_toLp S.bound_memLp,
    MemLp.coeFn_toLp (Lp.memLp ψ).norm] with y hy1 hy2
  dsimp only [gLp, ψNormLp]
  rw [RCLike.inner_apply, conj_trivial, hy1, hy2, mul_comm]

theorem integral_bound_mul_norm_le (S : SeparableKernel X μ) (ψ : Lp ℂ 2 μ) :
    ∫ y : X, S.bound y * ‖ψ y‖ ∂μ ≤ S.boundNorm * ‖ψ‖ := by
  let gLp : Lp ℝ 2 μ := S.bound_memLp.toLp S.bound
  let ψNormLp : Lp ℝ 2 μ := (Lp.memLp ψ).norm.toLp (fun y : X => ‖ψ y‖)
  have hinner_eq : ∫ y : X, S.bound y * ‖ψ y‖ ∂μ = ⟪gLp, ψNormLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp S.bound_memLp,
      MemLp.coeFn_toLp (Lp.memLp ψ).norm] with y hy1 hy2
    dsimp only [gLp, ψNormLp]
    rw [RCLike.inner_apply, conj_trivial, hy1, hy2, mul_comm]
  have hg_norm : ‖gLp‖ = S.boundNorm := by
    dsimp [gLp, boundNorm]
    rw [Lp.norm_toLp]
  have hψ_norm : ‖ψNormLp‖ = ‖ψ‖ := by
    dsimp [ψNormLp]
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (fun y => ψ y)]
    exact Lp.aestronglyMeasurable ψ
  rw [hinner_eq, ← hg_norm, ← hψ_norm]
  exact real_inner_le_norm gLp ψNormLp

theorem aestronglyMeasurable_kernel_right (S : SeparableKernel X μ) (x : X) :
    AEStronglyMeasurable (fun y : X => (S.kernel x y : ℂ)) μ :=
  (Complex.continuous_ofReal.measurable.comp
    (S.kernel_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable

theorem integrable_kernel_mul (S : SeparableKernel X μ) (ψ : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y : X => (S.kernel x y : ℂ) * ψ y) μ := by
  refine ((S.integrable_bound_mul_norm ψ).const_mul (S.bound x)).mono'
    ((S.aestronglyMeasurable_kernel_right x).mul (Lp.aestronglyMeasurable ψ))
    (ae_of_all _ fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |S.kernel x y| * ‖ψ y‖ ≤ (S.bound x * S.bound y) * ‖ψ y‖ :=
      mul_le_mul_of_nonneg_right (S.kernel_le x y) (norm_nonneg _)
    _ = S.bound x * (S.bound y * ‖ψ y‖) := by ring

theorem norm_rawOp_le (S : SeparableKernel X μ) (ψ : Lp ℂ 2 μ) (x : X) :
    ‖S.rawOp ψ x‖ ≤ S.bound x * (S.boundNorm * ‖ψ‖) := by
  have hle : ∫ y : X, ‖(S.kernel x y : ℂ) * ψ y‖ ∂μ ≤
      S.bound x * ∫ y : X, S.bound y * ‖ψ y‖ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (S.integrable_kernel_mul ψ x).norm
      ((S.integrable_bound_mul_norm ψ).const_mul (S.bound x)) (fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |S.kernel x y| * ‖ψ y‖ ≤ (S.bound x * S.bound y) * ‖ψ y‖ :=
        mul_le_mul_of_nonneg_right (S.kernel_le x y) (norm_nonneg _)
      _ = S.bound x * (S.bound y * ‖ψ y‖) := by ring
  exact (norm_integral_le_integral_norm _).trans
    (hle.trans (mul_le_mul_of_nonneg_left (S.integral_bound_mul_norm_le ψ) (S.bound_nonneg x)))

theorem aestronglyMeasurable_rawOp (S : SeparableKernel X μ) (ψ : Lp ℂ 2 μ) :
    AEStronglyMeasurable (S.rawOp ψ) μ := by
  have hprod : AEStronglyMeasurable (fun p : X × X => (S.kernel p.1 p.2 : ℂ) * ψ p.2)
      (μ.prod μ) :=
    (Complex.continuous_ofReal.measurable.comp S.kernel_meas).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ).comp_snd
  exact hprod.integral_prod_right'

theorem memLp_rawOp (S : SeparableKernel X μ) (ψ : Lp ℂ 2 μ) :
    MemLp (S.rawOp ψ) 2 μ := by
  have hdom : MemLp (fun x : X => S.bound x * (S.boundNorm * ‖ψ‖)) 2 μ :=
    S.bound_memLp.mul_const (S.boundNorm * ‖ψ‖)
  refine hdom.mono' (S.aestronglyMeasurable_rawOp ψ) (ae_of_all _ fun x => ?_)
  exact S.norm_rawOp_le ψ x

theorem rawOp_add (S : SeparableKernel X μ) (φ ψ : Lp ℂ 2 μ) :
    S.rawOp (φ + ψ) = fun x => S.rawOp φ x + S.rawOp ψ x := by
  funext x
  unfold rawOp
  have hae : (fun y : X => (S.kernel x y : ℂ) * (φ + ψ) y) =ᵐ[μ]
      fun y => (S.kernel x y : ℂ) * φ y + (S.kernel x y : ℂ) * ψ y := by
    filter_upwards [Lp.coeFn_add φ ψ] with y hy
    rw [Pi.add_apply] at hy
    rw [hy, mul_add]
  rw [integral_congr_ae hae,
    integral_add (S.integrable_kernel_mul φ x) (S.integrable_kernel_mul ψ x)]

theorem rawOp_smul (S : SeparableKernel X μ) (c : ℂ) (ψ : Lp ℂ 2 μ) :
    S.rawOp (c • ψ) = fun x => c * S.rawOp ψ x := by
  funext x
  unfold rawOp
  have hae : (fun y : X => (S.kernel x y : ℂ) * (c • ψ) y) =ᵐ[μ]
      fun y => c * ((S.kernel x y : ℂ) * ψ y) := by
    filter_upwards [Lp.coeFn_smul c ψ] with y hy
    rw [Pi.smul_apply, smul_eq_mul] at hy
    rw [hy]
    ring
  rw [integral_congr_ae hae, integral_const_mul]

/-- Underlying `ℂ`-linear transfer map on `L²(X, μ)` before continuous extension. -/
noncomputable def transferLinear (S : SeparableKernel X μ) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun ψ := (S.memLp_rawOp ψ).toLp (S.rawOp ψ)
  map_add' φ ψ := by
    ext
    have h1 := MemLp.coeFn_toLp (S.memLp_rawOp (φ + ψ))
    have h2 := Lp.coeFn_add ((S.memLp_rawOp φ).toLp (S.rawOp φ))
      ((S.memLp_rawOp ψ).toLp (S.rawOp ψ))
    have h3 := MemLp.coeFn_toLp (S.memLp_rawOp φ)
    have h4 := MemLp.coeFn_toLp (S.memLp_rawOp ψ)
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    rw [hy1, S.rawOp_add, hy2, Pi.add_apply, hy3, hy4]
  map_smul' c ψ := by
    ext
    have h1 := MemLp.coeFn_toLp (S.memLp_rawOp (c • ψ))
    have h2 := Lp.coeFn_smul c ((S.memLp_rawOp ψ).toLp (S.rawOp ψ))
    have h3 := MemLp.coeFn_toLp (S.memLp_rawOp ψ)
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    rw [hy1, S.rawOp_smul, RingHom.id_apply, hy2, Pi.smul_apply, smul_eq_mul, hy3]

/-- Bounded linear integral transfer operator on `L²(X, μ)`. -/
noncomputable def transferOp (S : SeparableKernel X μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  S.transferLinear.mkContinuous (S.boundNorm ^ 2) fun ψ => by
    change ‖(S.memLp_rawOp ψ).toLp (S.rawOp ψ)‖ ≤ S.boundNorm ^ 2 * ‖ψ‖
    rw [Lp.norm_toLp]
    have hnorm : eLpNorm (S.rawOp ψ) 2 μ ≤
        eLpNorm ((S.boundNorm * ‖ψ‖) • S.bound) 2 μ := by
      refine eLpNorm_mono_eNorm (S.aestronglyMeasurable_rawOp ψ) fun x => ?_
      rw [Pi.smul_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg S.boundNorm_nonneg (norm_nonneg _)) (S.bound_nonneg x)),
        ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        ‖S.rawOp ψ x‖ ≤ S.bound x * (S.boundNorm * ‖ψ‖) := S.norm_rawOp_le ψ x
        _ = S.boundNorm * ‖ψ‖ * S.bound x := by ring
    have hsmul : (eLpNorm ((S.boundNorm * ‖ψ‖) • S.bound) 2 μ).toReal =
        S.boundNorm ^ 2 * ‖ψ‖ := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg S.boundNorm_nonneg (norm_nonneg _)),
        ENNReal.toReal_ofReal (mul_nonneg S.boundNorm_nonneg (norm_nonneg _))]
      change S.boundNorm * ‖ψ‖ * S.boundNorm = S.boundNorm ^ 2 * ‖ψ‖
      ring
    exact (ENNReal.toReal_mono (S.bound_memLp.const_smul (S.boundNorm * ‖ψ‖)).eLpNorm_ne_top
      hnorm).trans_eq hsmul

theorem transferOp_apply_ae (S : SeparableKernel X μ) (ψ : Lp ℂ 2 μ) :
    S.transferOp ψ =ᵐ[μ] S.rawOp ψ := by
  change (S.memLp_rawOp ψ).toLp (S.rawOp ψ) =ᵐ[μ] S.rawOp ψ
  exact MemLp.coeFn_toLp (S.memLp_rawOp ψ)

theorem transferOp_isSymmetric (S : SeparableKernel X μ) :
    S.transferOp.toLinearMap.IsSymmetric := by
  intro φ ψ
  rw [L2.inner_def, L2.inner_def]
  have h1 :
      (∫ x : X, ⟪(S.transferOp φ) x, ψ x⟫_ℂ ∂μ) =
        ∫ x : X, (∫ y : X, star (φ y) * (S.kernel x y : ℂ) * ψ x ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [S.transferOp_apply_ae φ] with x hx
    rw [hx, RCLike.inner_apply]
    unfold rawOp
    have hstar :
        starRingEnd ℂ (∫ y : X, (S.kernel x y : ℂ) * φ y ∂μ) =
          ∫ y : X, star (φ y) * (S.kernel x y : ℂ) ∂μ := by
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [mul_comm]
    rw [hstar, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  have h2 :
      (∫ x : X, ⟪φ x, (S.transferOp ψ) x⟫_ℂ ∂μ) =
        ∫ x : X, (∫ y : X, star (φ x) * (S.kernel x y : ℂ) * ψ y ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [S.transferOp_apply_ae ψ] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply]
    unfold rawOp
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  dsimp only [ContinuousLinearMap.coe_coe]
  rw [h1, h2]
  have hint_prod : Integrable (fun p : X × X =>
      star (φ p.2) * (S.kernel p.1 p.2 : ℂ) * ψ p.1) (μ.prod μ) := by
    have hφ_conj : AEStronglyMeasurable (fun p : X × X => star (φ p.2)) (μ.prod μ) :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable φ).comp_snd
    have hm : AEStronglyMeasurable (fun p : X × X =>
        star (φ p.2) * (S.kernel p.1 p.2 : ℂ) * ψ p.1) (μ.prod μ) :=
      (hφ_conj.mul
        (Complex.continuous_ofReal.measurable.comp S.kernel_meas).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable ψ).comp_fst
    refine ((S.integrable_bound_mul_norm ψ).mul_prod (S.integrable_bound_mul_norm φ)).mono' hm
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖φ p.2‖ * |S.kernel p.1 p.2| * ‖ψ p.1‖
          ≤ ‖φ p.2‖ * (S.bound p.1 * S.bound p.2) * ‖ψ p.1‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (S.kernel_le p.1 p.2) (norm_nonneg _))
              (norm_nonneg _)
      _ = (S.bound p.1 * ‖ψ p.1‖) * (S.bound p.2 * ‖φ p.2‖) := by ring
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only
  rw [S.kernel_symm]

theorem transferOp_isSelfAdjoint (S : SeparableKernel X μ) :
    IsSelfAdjoint S.transferOp :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr S.transferOp_isSymmetric

theorem transferOp_pos_semidef (S : SeparableKernel X μ)
    (hpos : ∀ (w : X → ℂ), AEStronglyMeasurable w μ →
      Integrable (fun x : X => S.bound x * ‖w x‖) μ →
      0 ≤ (∫ x : X, ∫ y : X, star (w x) * (S.kernel x y : ℂ) * w y ∂μ ∂μ).re ∧
        (∫ x : X, ∫ y : X, star (w x) * (S.kernel x y : ℂ) * w y ∂μ ∂μ).im = 0)
    (ψ : Lp ℂ 2 μ) :
    0 ≤ (⟪ψ, S.transferOp ψ⟫_ℂ).re ∧ (⟪ψ, S.transferOp ψ⟫_ℂ).im = 0 := by
  have hinner : ⟪ψ, S.transferOp ψ⟫_ℂ =
      ∫ x : X, ∫ y : X, star (ψ x) * (S.kernel x y : ℂ) * ψ y ∂μ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [S.transferOp_apply_ae ψ] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply]
    unfold rawOp
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hinner]
  exact hpos (fun x => ψ x) (Lp.aestronglyMeasurable ψ) (S.integrable_bound_mul_norm ψ)

theorem transferOp_compMeasurePreserving (S : SeparableKernel X μ) {τ : X → X}
    (hτ : MeasurePreserving τ μ μ) (hK : ∀ x y : X, S.kernel (τ x) (τ y) = S.kernel x y)
    (ψ : Lp ℂ 2 μ) :
    S.transferOp (Lp.compMeasurePreserving τ hτ ψ) =
      Lp.compMeasurePreserving τ hτ (S.transferOp ψ) := by
  ext
  have h1 := S.transferOp_apply_ae (Lp.compMeasurePreserving τ hτ ψ)
  have hcoe := Lp.coeFn_compMeasurePreserving (S.transferOp ψ) hτ
  have h2 := hτ.quasiMeasurePreserving.ae (S.transferOp_apply_ae ψ)
  filter_upwards [h1, hcoe, h2] with x hx1 hx_coe hx2
  rw [hx1, hx_coe, Function.comp_apply, hx2]
  unfold rawOp
  have hψ_coe := Lp.coeFn_compMeasurePreserving ψ hτ
  have hae : (fun y : X => (S.kernel x y : ℂ) * (Lp.compMeasurePreserving τ hτ ψ) y) =ᵐ[μ]
      fun y => (S.kernel (τ x) (τ y) : ℂ) * ψ (τ y) := by
    filter_upwards [hψ_coe] with y hy
    rw [hy, Function.comp_apply, hK x y]
  rw [integral_congr_ae hae]
  have hmeas_map : AEStronglyMeasurable (fun y : X => (S.kernel (τ x) y : ℂ) * ψ y)
      (Measure.map τ μ) := by
    have hk : AEStronglyMeasurable (fun y : X => (S.kernel (τ x) y : ℂ) * ψ y) μ :=
      (S.aestronglyMeasurable_kernel_right (τ x)).mul (Lp.aestronglyMeasurable ψ)
    rwa [hτ.map_eq]
  have hmap : (∫ y : X, (S.kernel (τ x) (τ y) : ℂ) * ψ (τ y) ∂μ) =
      ∫ y : X, (S.kernel (τ x) y : ℂ) * ψ y ∂(Measure.map τ μ) :=
    (integral_map hτ.measurable.aemeasurable hmeas_map).symm
  rw [hmap, hτ.map_eq]

end SeparableKernel

end

end BotgeAnalysisLean
