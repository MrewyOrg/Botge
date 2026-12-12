/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integer-Order Modified Bessel Functions and Fourier Identity (`thm:su3-bessel-fourier`)

Defines the modified Bessel functions of the first kind `besselI n x = I_n(x)` via their
globally convergent power series, proves symmetry `I_{-n} = I_n`, positivity, term-by-term
differentiation `I_n'(x) = (I_{n-1}(x) + I_{n+1}(x)) / 2`, the recurrence
`2 n I_n(x) = x (I_{n-1}(x) - I_{n+1}(x))`, exponential order decay and geometric truncation tail
bounds for fixed-point interval certification, the Jacobi–Anger expansion, and the exact Fourier
integral representation on `[-π, π]`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-- `k`-th series term `(x / 2)^(2k + m) / (k! * (k + m)!)` of `I_m(x)`. -/
noncomputable def besselTerm (m : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k + m) / ((k.factorial * (k + m).factorial : ℕ) : ℝ)

/-- Integer-order modified Bessel function of the first kind `I_n(x)`. -/
noncomputable def besselI (n : ℤ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, besselTerm n.natAbs x k

theorem besselTerm_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ besselTerm m x k := by
  unfold besselTerm
  positivity

theorem besselTerm_zero_left (m : ℕ) (k : ℕ) :
    besselTerm m 0 k = if m = 0 ∧ k = 0 then 1 else 0 := by
  unfold besselTerm
  rw [zero_div]
  by_cases hm : m = 0 <;> by_cases hk : k = 0
  · subst hm; subst hk; simp
  · subst hm
    have hne : 2 * k + 0 ≠ 0 := by omega
    simp [hk]
  · subst hk
    simp [hm]
  · have hne : 2 * k + m ≠ 0 := by omega
    simp [hm, hk, zero_pow hne]

private theorem factorial_mul_le_succ_factorial (m k : ℕ) :
    m.factorial * ((m : ℕ) + 1) ^ k ≤ (k + m).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← mul_assoc, show k + 1 + m = (k + m) + 1 by omega, Nat.factorial_succ]
    have hle : m + 1 ≤ k + m + 1 := by omega
    calc
      m.factorial * (m + 1) ^ k * (m + 1)
          ≤ (k + m).factorial * (m + 1) := Nat.mul_le_mul_right _ ih
      _ ≤ (k + m).factorial * (k + m + 1) := Nat.mul_le_mul_left _ hle
      _ = (k + m + 1) * (k + m).factorial := mul_comm _ _

theorem besselTerm_le_bound (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    besselTerm m x k ≤
      (|x| / 2) ^ m / (m.factorial : ℝ) * (((|x| / 2) ^ 2 / ((m : ℝ) + 1)) ^ k /
        (k.factorial : ℝ)) := by
  have habs : |x| = x := abs_of_nonneg hx
  rw [habs]
  unfold besselTerm
  have hfac_ge : ((m.factorial * (m + 1) ^ k : ℕ) : ℝ) ≤ ((k + m).factorial : ℝ) := by
    exact_mod_cast factorial_mul_le_succ_factorial m k
  have hden_ge :
      ((k.factorial : ℝ) * (m.factorial : ℝ) * ((m : ℝ) + 1) ^ k) ≤
        ((k.factorial * (k + m).factorial : ℕ) : ℝ) := by
    push_cast at hfac_ge ⊢
    have hk_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
    nlinarith
  have hnum_eq :
      (x / 2) ^ (2 * k + m) = (x / 2) ^ m * ((x / 2) ^ 2) ^ k := by
    rw [pow_add, pow_mul, mul_comm]
  have hnum_nn : 0 ≤ (x / 2) ^ (2 * k + m) := by positivity
  have hlhs_den_pos :
      (0 : ℝ) < (k.factorial : ℝ) * (m.factorial : ℝ) * ((m : ℝ) + 1) ^ k := by
    positivity
  have hstep :
      (x / 2) ^ (2 * k + m) / ((k.factorial * (k + m).factorial : ℕ) : ℝ) ≤
        (x / 2) ^ (2 * k + m) / ((k.factorial : ℝ) * (m.factorial : ℝ) * ((m : ℝ) + 1) ^ k) :=
    div_le_div_of_nonneg_left hnum_nn hlhs_den_pos hden_ge
  refine hstep.trans_eq ?_
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((m : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hpow_div : ((x / 2) ^ 2 / ((m : ℝ) + 1)) ^ k = ((x / 2) ^ 2) ^ k / ((m : ℝ) + 1) ^ k :=
    div_pow _ _ k
  rw [hnum_eq, hpow_div]
  field_simp [h1, h2, h3]

theorem besselTerm_abs_le (m : ℕ) (x : ℝ) (k : ℕ) :
    |besselTerm m x k| ≤
      (|x| / 2) ^ m / (m.factorial : ℝ) * (((|x| / 2) ^ 2 / ((m : ℝ) + 1)) ^ k /
        (k.factorial : ℝ)) := by
  have heq : |besselTerm m x k| = besselTerm m |x| k := by
    unfold besselTerm
    rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < ((k.factorial * (k + m).factorial : ℕ) : ℝ))]
  rw [heq]
  simpa using besselTerm_le_bound m (abs_nonneg x) k

theorem besselTerm_abs_eq (m : ℕ) (x : ℝ) (k : ℕ) :
    |besselTerm m x k| = besselTerm m |x| k := by
  unfold besselTerm
  rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : (0 : ℝ) < ((k.factorial * (k + m).factorial : ℕ) : ℝ))]

theorem summable_besselTerm (m : ℕ) (x : ℝ) : Summable (besselTerm m x) := by
  have hdom :
      Summable (fun k : ℕ => (|x| / 2) ^ m / (m.factorial : ℝ) *
        (((|x| / 2) ^ 2 / ((m : ℝ) + 1)) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((|x| / 2) ^ 2 / ((m : ℝ) + 1))).mul_left _
  exact Summable.of_norm_bounded hdom fun k => by
    simpa [Real.norm_eq_abs] using besselTerm_abs_le m x k

theorem besselI_neg (n : ℤ) (x : ℝ) : besselI (-n) x = besselI n x := by
  simp [besselI, Int.natAbs_neg]

theorem besselI_eq_nat (m : ℕ) (x : ℝ) :
    besselI (m : ℤ) x = ∑' k : ℕ, besselTerm m x k := by
  simp [besselI]

theorem besselI_zero_right (n : ℤ) : besselI n 0 = if n = 0 then 1 else 0 := by
  unfold besselI
  by_cases hn : n = 0
  · subst hn
    simp only [Int.natAbs_zero, ↓reduceIte]
    have hfun : besselTerm 0 0 = fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      simp [besselTerm_zero_left]
    rw [hfun, tsum_ite_eq]
  · have hm : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have hfun : besselTerm n.natAbs 0 = fun _ : ℕ => (0 : ℝ) := by
      ext k
      simp [besselTerm_zero_left, hm]
    rw [hfun, tsum_zero]
    simp [hn]

theorem besselI_nonneg (n : ℤ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI n x :=
  tsum_nonneg fun k => besselTerm_nonneg n.natAbs hx k

theorem besselI_pos (n : ℤ) {x : ℝ} (hx : 0 < x) : 0 < besselI n x := by
  have hs : Summable (besselTerm n.natAbs x) := summable_besselTerm n.natAbs x
  have hle : besselTerm n.natAbs x 0 ≤ besselI n x :=
    hs.le_tsum 0 fun k _ => besselTerm_nonneg n.natAbs hx.le k
  have h0 : 0 < besselTerm n.natAbs x 0 := by
    unfold besselTerm
    positivity
  exact lt_of_lt_of_le h0 hle

theorem besselI_le_exp_bound (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    besselI (m : ℤ) x ≤
      (x / 2) ^ m / (m.factorial : ℝ) * Real.exp ((x / 2) ^ 2 / ((m : ℝ) + 1)) := by
  rw [besselI_eq_nat]
  have hs1 : Summable (besselTerm m x) := summable_besselTerm m x
  have hs2 :
      Summable (fun k : ℕ => (x / 2) ^ m / (m.factorial : ℝ) *
        (((x / 2) ^ 2 / ((m : ℝ) + 1)) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((x / 2) ^ 2 / ((m : ℝ) + 1))).mul_left _
  have hle :
      ∑' k : ℕ, besselTerm m x k ≤
        ∑' k : ℕ, (x / 2) ^ m / (m.factorial : ℝ) *
          (((x / 2) ^ 2 / ((m : ℝ) + 1)) ^ k / (k.factorial : ℝ)) := by
    refine hs1.tsum_le_tsum (fun k => ?_) hs2
    simpa [abs_of_nonneg hx] using besselTerm_le_bound m hx k
  refine hle.trans_eq ?_
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  congr 1
  refine tsum_congr fun k => ?_
  rw [smul_eq_mul, div_eq_inv_mul]

private theorem besselTerm_succ_le_half (m K : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hK : (x / 2) ^ 2 ≤ ((K + 1) * (K + m + 1) : ℝ) / 2) (j : ℕ) :
    besselTerm m x (K + j) ≤ ((1 / 2 : ℝ) ^ j) * besselTerm m x K := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : besselTerm m x (K + (j + 1)) ≤ (1 / 2 : ℝ) * besselTerm m x (K + j) := by
      have hden_pos : (0 : ℝ) < (((K + j + 1) * (K + j + m + 1) : ℕ) : ℝ) := by positivity
      have hratio_le :
          (x / 2) ^ 2 / (((K + j + 1) * (K + j + m + 1) : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hden_pos]
        have hkm : (((K + 1) * (K + m + 1) : ℕ) : ℝ) ≤
            (((K + j + 1) * (K + j + m + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
        have hkm' : ((K + 1) * (K + m + 1) : ℝ) ≤
            (((K + j + 1) * (K + j + m + 1) : ℕ) : ℝ) := by
          simpa using hkm
        linarith
      have hrec :
          besselTerm m x (K + (j + 1)) =
            ((x / 2) ^ 2 / (((K + j + 1) * (K + j + m + 1) : ℕ) : ℝ)) *
              besselTerm m x (K + j) := by
        unfold besselTerm
        have hpow :
            (x / 2) ^ (2 * (K + (j + 1)) + m) = (x / 2) ^ 2 * (x / 2) ^ (2 * (K + j) + m) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow, show K + (j + 1) = (K + j) + 1 by omega,
          show K + j + 1 + m = (K + j + m) + 1 by omega,
          Nat.factorial_succ (K + j), Nat.factorial_succ (K + j + m)]
        push_cast
        have h2 : (((K + j).factorial : ℕ) : ℝ) ≠ 0 := by positivity
        have h3 : (((K + j + m).factorial : ℕ) : ℝ) ≠ 0 := by positivity
        have h4 : ((K + j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have h5 : ((K + j + m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [hrec]
      exact mul_le_mul_of_nonneg_right hratio_le (besselTerm_nonneg m hx (K + j))
    calc
      besselTerm m x (K + (j + 1)) ≤ (1 / 2 : ℝ) * besselTerm m x (K + j) := hstep
      _ ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ j) * besselTerm m x K) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((1 / 2 : ℝ) ^ (j + 1)) * besselTerm m x K := by rw [pow_succ']; ring

theorem besselI_trunc_bounds (m K : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hK : (x / 2) ^ 2 ≤ ((K + 1) * (K + m + 1) : ℝ) / 2) :
    0 ≤ besselI (m : ℤ) x - ∑ k ∈ Finset.range K, besselTerm m x k ∧
      besselI (m : ℤ) x - ∑ k ∈ Finset.range K, besselTerm m x k ≤ 2 * besselTerm m x K := by
  rw [besselI_eq_nat]
  have hs : Summable (besselTerm m x) := summable_besselTerm m x
  have hsplit := hs.sum_add_tsum_nat_add K
  have htail :
      ∑' k : ℕ, besselTerm m x k - ∑ k ∈ Finset.range K, besselTerm m x k =
        ∑' j : ℕ, besselTerm m x (K + j) := by
    have hcomm : (∑' j : ℕ, besselTerm m x (K + j)) = ∑' j : ℕ, besselTerm m x (j + K) := by
      refine tsum_congr fun j => ?_
      rw [add_comm]
    linarith
  rw [htail]
  refine ⟨tsum_nonneg fun j => besselTerm_nonneg m hx (K + j), ?_⟩
  have hhs_shift : Summable (fun j : ℕ => besselTerm m x (K + j)) := by
    simpa [add_comm K] using (summable_nat_add_iff K).mpr hs
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * besselTerm m x K) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  calc
    ∑' j : ℕ, besselTerm m x (K + j)
        ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j * besselTerm m x K :=
          hhs_shift.tsum_le_tsum (besselTerm_succ_le_half m K hx hK) hgeom
    _ = (∑' j : ℕ, (1 / 2 : ℝ) ^ j) * besselTerm m x K := tsum_mul_right
    _ = (1 - (1 / 2 : ℝ))⁻¹ * besselTerm m x K := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 2 * besselTerm m x K := by norm_num

private noncomputable def besselTermDerivNat (m : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  match m with
  | 0 => if k = 0 then 0 else besselTerm 1 x (k - 1)
  | m' + 1 =>
    ((if k = 0 then 0 else besselTerm (m' + 2) x (k - 1)) + besselTerm m' x k) / 2

private theorem besselTerm_hasDerivAt_nat (m k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => besselTerm m y k) (besselTermDerivNat m x k) x := by
  cases m with
  | zero =>
    cases k with
    | zero =>
      simp only [besselTerm, Nat.mul_zero, Nat.add_zero, pow_zero, Nat.factorial_zero, mul_one,
        Nat.cast_one, div_one, besselTermDerivNat, ↓reduceIte]
      exact hasDerivAt_const x (1 : ℝ)
    | succ k' =>
      have hinner : HasDerivAt (fun y : ℝ => y / 2) (1 / 2 : ℝ) x := by
        simpa using (hasDerivAt_id x).div_const (2 : ℝ)
      have hpow :=
        (hinner.pow (2 * (k' + 1))).div_const
          (((k' + 1).factorial * (k' + 1).factorial : ℕ) : ℝ)
      change HasDerivAt (fun y : ℝ => besselTerm 0 y (k' + 1)) _ x at hpow
      refine hpow.congr_deriv ?_
      simp only [besselTermDerivNat, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, besselTerm]
      rw [Nat.factorial_succ k']
      push_cast
      have h1 : (k'.factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((k' : ℝ) + 1) ≠ 0 := by positivity
      have hpow_eq : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
      rw [hpow_eq]
      field_simp
  | succ m' =>
    have hinner : HasDerivAt (fun y : ℝ => y / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have hpow :=
      (hinner.pow (2 * k + (m' + 1))).div_const
        ((k.factorial * (k + (m' + 1)).factorial : ℕ) : ℝ)
    change HasDerivAt (fun y : ℝ => besselTerm (m' + 1) y k) _ x at hpow
    refine hpow.congr_deriv ?_
    cases k with
    | zero =>
      simp only [besselTermDerivNat, ↓reduceIte, zero_add, Nat.mul_zero, besselTerm]
      rw [Nat.factorial_succ m']
      push_cast
      have h1 : (m'.factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((m' : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    | succ k' =>
      simp only [besselTermDerivNat, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, besselTerm]
      have hpow_lhs : (x / 2) ^ (2 * (k' + 1) + (m' + 1) - 1) = (x / 2) ^ (2 * k' + (m' + 2)) := by
        congr 1; omega
      have hpow_rhs : (x / 2) ^ (2 * (k' + 1) + m') = (x / 2) ^ (2 * k' + (m' + 2)) := by
        congr 1; omega
      rw [hpow_lhs, hpow_rhs, Nat.factorial_succ k',
        show k' + 1 + (m' + 1) = (k' + m' + 1) + 1 by omega,
        Nat.factorial_succ (k' + m' + 1)]
      push_cast
      have h1 : (k'.factorial : ℝ) ≠ 0 := by positivity
      have h2 : (((k' + m' + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have h3 : ((k' : ℝ) + 1) ≠ 0 := by positivity
      have h4 : ((k' + m' + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have h_eq1 : (k' + 1 + m').factorial = (k' + m' + 1).factorial := by
        congr 1; omega
      have h_eq2 : (k' + (m' + 2)).factorial = (k' + m' + 1 + 1) * (k' + m' + 1).factorial := by
        rw [show k' + (m' + 2) = (k' + m' + 1) + 1 by omega, Nat.factorial_succ]
      rw [h_eq1, h_eq2]
      push_cast
      field_simp
      ring

private theorem tsum_besselTermDerivNat (m : ℕ) (x : ℝ) :
    ∑' k : ℕ, besselTermDerivNat m x k =
      (besselI ((m : ℤ) - 1) x + besselI ((m : ℤ) + 1) x) / 2 := by
  have hshift_sum : ∀ m₁ : ℕ,
      Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else besselTerm m₁ x (k - 1)) := by
    intro m₁
    have hs := (summable_nat_add_iff 1).mpr (summable_besselTerm m₁ x)
    rw [← summable_nat_add_iff 1]
    simpa [Nat.add_sub_cancel] using summable_besselTerm m₁ x
  have hshift_eq : ∀ m₁ : ℕ,
      (∑' k : ℕ, if k = 0 then (0 : ℝ) else besselTerm m₁ x (k - 1)) = besselI (m₁ : ℤ) x := by
    intro m₁
    rw [besselI_eq_nat]
    have h1 : (∑' k : ℕ, if k = 0 then (0 : ℝ) else besselTerm m₁ x (k - 1)) =
        (if (0 : ℕ) = 0 then (0 : ℝ) else besselTerm m₁ x 0) +
          ∑' k : ℕ, if k + 1 = 0 then (0 : ℝ) else besselTerm m₁ x (k + 1 - 1) :=
      (hshift_sum m₁).tsum_eq_zero_add
    rw [h1]
    simp
  cases m with
  | zero =>
    have hfun : (fun k : ℕ => besselTermDerivNat 0 x k) =
        fun k : ℕ => if k = 0 then (0 : ℝ) else besselTerm 1 x (k - 1) := rfl
    rw [hfun, hshift_eq 1]
    have hm1 : besselI (-1 : ℤ) x = besselI (1 : ℤ) x := besselI_neg 1 x
    norm_num at hm1 ⊢
    linarith
  | succ m' =>
    have hs1 := hshift_sum (m' + 2)
    have hs2 := summable_besselTerm m' x
    have hadd : (∑' k : ℕ, besselTermDerivNat (m' + 1) x k) =
        ((∑' k : ℕ, if k = 0 then (0 : ℝ) else besselTerm (m' + 2) x (k - 1)) +
          ∑' k : ℕ, besselTerm m' x k) / 2 := by
      simp only [besselTermDerivNat]
      rw [tsum_div_const, hs1.tsum_add hs2]
    rw [hadd, hshift_eq (m' + 2), ← besselI_eq_nat m' x]
    have hm1 : ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) := by omega
    have hp1 : ((m' + 1 : ℕ) : ℤ) + 1 = ((m' + 2 : ℕ) : ℤ) := by omega
    rw [hm1, hp1]
    ring

theorem hasDerivAt_besselI (n : ℤ) (x : ℝ) :
    HasDerivAt (besselI n) ((besselI (n - 1) x + besselI (n + 1) x) / 2) x := by
  have hmain : ∀ m : ℕ,
      HasDerivAt (fun y : ℝ => besselI (m : ℤ) y)
        ((besselI ((m : ℤ) - 1) x + besselI ((m : ℤ) + 1) x) / 2) x := by
    intro m
    let R : ℝ := |x| + 1
    have hR : 0 < R := by positivity
    let u : ℕ → ℝ := fun k =>
      match m with
      | 0 => if k = 0 then 0 else besselTerm 1 R (k - 1)
      | m' + 1 =>
        ((if k = 0 then 0 else besselTerm (m' + 2) R (k - 1)) + besselTerm m' R k) / 2
    have hu : Summable u := by
      have hs_shift : ∀ m₁ : ℕ,
          Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else besselTerm m₁ R (k - 1)) := by
        intro m₁
        rw [← summable_nat_add_iff 1]
        simpa [Nat.add_sub_cancel] using summable_besselTerm m₁ R
      cases m with
      | zero => exact hs_shift 1
      | succ m' => exact ((hs_shift (m' + 2)).add (summable_besselTerm m' R)).div_const 2
    have hball : HasDerivAt (fun y : ℝ => ∑' k : ℕ, besselTerm m y k)
        (∑' k : ℕ, besselTermDerivNat m x k) x := by
      refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) R) hu
        Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
        (fun k y _ => besselTerm_hasDerivAt_nat m k y) ?_ (Metric.mem_ball_self hR)
        (summable_besselTerm m 0) ?_
      · intro k y hy
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
        have hyR : |y| ≤ R := hy.le
        have hle_term : ∀ m₁ : ℕ, |besselTerm m₁ y k| ≤ besselTerm m₁ R k := by
          intro m₁
          rw [besselTerm_abs_eq]
          unfold besselTerm
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hyR (by norm_num)) _)
            (by positivity)
        have hle_shift : ∀ m₁ : ℕ,
            |if k = 0 then (0 : ℝ) else besselTerm m₁ y (k - 1)| ≤
              if k = 0 then (0 : ℝ) else besselTerm m₁ R (k - 1) := by
          intro m₁
          cases k with
          | zero => simp
          | succ k' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            rw [besselTerm_abs_eq]
            unfold besselTerm
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hyR (by norm_num)) _)
              (by positivity)
        cases m with
        | zero => simpa [besselTermDerivNat, u, Real.norm_eq_abs] using hle_shift 1
        | succ m' =>
          simp only [besselTermDerivNat, u, Real.norm_eq_abs]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right
            ((abs_add_le _ _).trans (add_le_add (hle_shift (m' + 2)) (hle_term m'))) (by norm_num)
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        linarith
    have hball' : HasDerivAt (fun y : ℝ => besselI (m : ℤ) y)
        (∑' k : ℕ, besselTermDerivNat m x k) x := by
      simpa [besselI_eq_nat] using hball
    rw [tsum_besselTermDerivNat m x] at hball'
    exact hball'
  have hna := hmain n.natAbs
  by_cases hn : 0 ≤ n
  · have hnat : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
    have heq : (fun y : ℝ => besselI (n.natAbs : ℤ) y) = besselI n := by
      ext y; simp [besselI, hnat]
    rw [heq, hnat] at hna
    exact hna
  · have hneg : n < 0 := lt_of_not_ge hn
    have hnat : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hneg.le
    have heq : (fun y : ℝ => besselI (n.natAbs : ℤ) y) = besselI n := by
      ext y; simp [besselI, Int.natAbs_abs]
    rw [heq, hnat] at hna
    have hm1 : besselI (-n - 1) x = besselI (n + 1) x := by
      rw [show (-n - 1 : ℤ) = -(n + 1) by omega, besselI_neg]
    have hp1 : besselI (-n + 1) x = besselI (n - 1) x := by
      rw [show (-n + 1 : ℤ) = -(n - 1) by omega, besselI_neg]
    rw [hm1, hp1, add_comm] at hna
    exact hna

theorem besselI_recurrence (n : ℤ) (x : ℝ) :
    2 * (n : ℝ) * besselI n x = x * (besselI (n - 1) x - besselI (n + 1) x) := by
  have hpos : ∀ m : ℕ, 1 ≤ m →
      2 * (m : ℝ) * besselI (m : ℤ) x =
        x * (besselI ((m : ℤ) - 1) x - besselI ((m : ℤ) + 1) x) := by
    intro m hm
    rcases m with _ | m'
    · omega
    have hs_pred := (summable_besselTerm m' x).mul_left x
    have hs_succ : Summable (fun k : ℕ =>
        x * (if k = 0 then (0 : ℝ) else besselTerm (m' + 2) x (k - 1))) := by
      have hs :
          Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else besselTerm (m' + 2) x (k - 1)) := by
        rw [← summable_nat_add_iff 1]
        simpa [Nat.add_sub_cancel] using summable_besselTerm (m' + 2) x
      exact hs.mul_left x
    have hshift :
        (∑' k : ℕ, if k = 0 then (0 : ℝ) else besselTerm (m' + 2) x (k - 1)) =
          besselI ((m' + 2 : ℕ) : ℤ) x := by
      rw [besselI_eq_nat]
      have hs :
          Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else besselTerm (m' + 2) x (k - 1)) := by
        rw [← summable_nat_add_iff 1]
        simpa [Nat.add_sub_cancel] using summable_besselTerm (m' + 2) x
      rw [hs.tsum_eq_zero_add]
      simp
    have hlhs : 2 * ((m' + 1 : ℕ) : ℝ) * besselI ((m' + 1 : ℕ) : ℤ) x =
        ∑' k : ℕ, 2 * ((m' + 1 : ℕ) : ℝ) * besselTerm (m' + 1) x k := by
      rw [besselI_eq_nat, tsum_mul_left]
    have hterm : ∀ k : ℕ, 2 * ((m' + 1 : ℕ) : ℝ) * besselTerm (m' + 1) x k =
        x * besselTerm m' x k -
          x * (if k = 0 then (0 : ℝ) else besselTerm (m' + 2) x (k - 1)) := by
      intro k
      cases k with
      | zero =>
        simp only [↓reduceIte, mul_zero, sub_zero, besselTerm, zero_add,
          Nat.factorial_zero, one_mul, Nat.factorial_succ m']
        push_cast
        have h1 : (m'.factorial : ℝ) ≠ 0 := by positivity
        have h2 : ((m' : ℝ) + 1) ≠ 0 := by positivity
        rw [pow_succ']
        field_simp
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          besselTerm]
        have hp1 : (x / 2) ^ (2 * (k' + 1) + (m' + 1)) =
            (x / 2) * (x / 2) ^ (2 * (k' + 1) + m') := by
          rw [← pow_succ']; congr 1
        have hp2 : (x / 2) ^ (2 * k' + (m' + 2)) = (x / 2) ^ (2 * (k' + 1) + m') := by
          congr 1; omega
        have hfac1 : (k' + 1 + m').factorial = (k' + m' + 1).factorial := by congr 1; omega
        have hfac2 : (k' + 1 + (m' + 1)).factorial =
            (k' + m' + 1 + 1) * (k' + m' + 1).factorial := by
          rw [show k' + 1 + (m' + 1) = (k' + m' + 1) + 1 by omega, Nat.factorial_succ]
        have hfac3 : (k' + (m' + 2)).factorial =
            (k' + m' + 1 + 1) * (k' + m' + 1).factorial := by
          rw [show k' + (m' + 2) = (k' + m' + 1) + 1 by omega, Nat.factorial_succ]
        rw [hp1, hp2, Nat.factorial_succ k', hfac1, hfac2, hfac3]
        push_cast
        have h1 : (k'.factorial : ℝ) ≠ 0 := by positivity
        have h2 : (((k' + m' + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
        have h3 : ((k' : ℝ) + 1) ≠ 0 := by positivity
        have h4 : ((k' + m' + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
    have hrhs' : x * (besselI (((m' + 1 : ℕ) : ℤ) - 1) x - besselI (((m' + 1 : ℕ) : ℤ) + 1) x) =
        ∑' k : ℕ, (x * besselTerm m' x k -
          x * (if k = 0 then (0 : ℝ) else besselTerm (m' + 2) x (k - 1))) := by
      have hm1 : (((m' + 1 : ℕ) : ℤ) - 1) = (m' : ℤ) := by omega
      have hp1 : (((m' + 1 : ℕ) : ℤ) + 1) = ((m' + 2 : ℕ) : ℤ) := by omega
      rw [hm1, hp1, besselI_eq_nat m' x, ← hshift]
      rw [mul_sub, ← tsum_mul_left, ← tsum_mul_left, ← hs_pred.tsum_sub hs_succ]
    rw [hlhs, hrhs']
    exact tsum_congr hterm
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hm : 1 ≤ n.natAbs := by omega
    have hnat : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
    have h := hpos n.natAbs hm
    rw [hnat] at h
    have h0 : besselI (-n) x = besselI n x := besselI_neg n x
    have hm1 : besselI (-n - 1) x = besselI (n + 1) x := by
      rw [show (-n - 1 : ℤ) = -(n + 1) by omega, besselI_neg]
    have hp1 : besselI (-n + 1) x = besselI (n - 1) x := by
      rw [show (-n + 1 : ℤ) = -(n - 1) by omega, besselI_neg]
    rw [h0, hm1, hp1] at h
    have hn_cast : (n.natAbs : ℝ) = -(n : ℝ) := by
      have : ((n.natAbs : ℤ) : ℝ) = ((-n : ℤ) : ℝ) := congrArg Int.cast hnat
      simpa using this
    rw [hn_cast] at h
    linarith
  · simp [besselI_neg]
  · have hm : 1 ≤ n.natAbs := by omega
    have hnat : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn.le
    have h := hpos n.natAbs hm
    have hn_cast : (n.natAbs : ℝ) = (n : ℝ) := by
      have : ((n.natAbs : ℤ) : ℝ) = (n : ℝ) := congrArg Int.cast hnat
      simpa using this
    rwa [hnat, hn_cast] at h

private def natProdEquivIntNat : ℕ × ℕ ≃ ℤ × ℕ where
  toFun p := ((p.1 : ℤ) - (p.2 : ℤ), min p.1 p.2)
  invFun q := if 0 ≤ q.1 then (q.2 + q.1.toNat, q.2) else (q.2, q.2 + (-q.1).toNat)
  left_inv p := by
    rcases p with ⟨a, b⟩
    dsimp only
    split_ifs with h
    · have hab : b ≤ a := by omega
      rw [min_eq_right hab]
      ext
      · simp; omega
      · simp
    · have hab : a ≤ b := by omega
      rw [min_eq_left hab]
      ext
      · simp
      · simp; omega
  right_inv q := by
    rcases q with ⟨n, k⟩
    dsimp only
    split_ifs with h
    · ext
      · simp; omega
      · simp
    · ext
      · simp; omega
      · simp

private theorem natProdEquivIntNat_symm_props (n : ℤ) (k : ℕ) :
    let p := natProdEquivIntNat.symm (n, k)
    (p.1 : ℤ) - (p.2 : ℤ) = n ∧
      p.1 + p.2 = 2 * k + n.natAbs ∧
      p.1.factorial * p.2.factorial = k.factorial * (k + n.natAbs).factorial := by
  change
    let p := if 0 ≤ n then (k + n.toNat, k) else (k, k + (-n).toNat)
    (p.1 : ℤ) - (p.2 : ℤ) = n ∧
      p.1 + p.2 = 2 * k + n.natAbs ∧
      p.1.factorial * p.2.factorial = k.factorial * (k + n.natAbs).factorial
  split_ifs with h
  · have hnat : n.toNat = n.natAbs := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hnat, mul_comm]
  · have hnat : (-n).toNat = n.natAbs := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hnat]

private theorem complex_exp_eq_tsum (z : ℂ) :
    Complex.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  refine tsum_congr fun k => ?_
  rw [smul_eq_mul, div_eq_inv_mul]

theorem jacobi_anger (x θ : ℝ) :
    Complex.exp ((x * Real.cos θ : ℝ) : ℂ) =
      ∑' n : ℤ, (besselI n x : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  set z₁ : ℂ := ((x / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  set z₂ : ℂ := ((x / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  have hcos : ((x * Real.cos θ : ℝ) : ℂ) = z₁ + z₂ := by
    have h : ((Real.cos θ : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) / 2 := by
      have hp : Complex.exp (Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I]
      have hm : Complex.exp (-Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        have hneg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hneg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hp, hm]
      ring
    rw [Complex.ofReal_mul, h]
    simp only [z₁, z₂]
    push_cast
    ring
  rw [hcos, Complex.exp_add, complex_exp_eq_tsum z₁, complex_exp_eq_tsum z₂]
  have hs₁ : Summable (fun a : ℕ => ‖z₁ ^ a / (a.factorial : ℂ)‖) := by
    have hs := Real.summable_pow_div_factorial ‖z₁‖
    refine hs.congr fun a => ?_
    simp [norm_pow]
  have hs₂ : Summable (fun b : ℕ => ‖z₂ ^ b / (b.factorial : ℂ)‖) := by
    have hs := Real.summable_pow_div_factorial ‖z₂‖
    refine hs.congr fun b => ?_
    simp [norm_pow]
  rw [tsum_mul_tsum_of_summable_norm hs₁ hs₂]
  rw [← natProdEquivIntNat.symm.tsum_eq]
  have hs_pair : Summable (fun q : ℤ × ℕ =>
      (z₁ ^ (natProdEquivIntNat.symm q).1 / ((natProdEquivIntNat.symm q).1.factorial : ℂ)) *
        (z₂ ^ (natProdEquivIntNat.symm q).2 / ((natProdEquivIntNat.symm q).2.factorial : ℂ))) := by
    have hs_prod : Summable (fun p : ℕ × ℕ =>
        (z₁ ^ p.1 / (p.1.factorial : ℂ)) * (z₂ ^ p.2 / (p.2.factorial : ℂ))) :=
      summable_mul_of_summable_norm hs₁ hs₂
    exact (natProdEquivIntNat.symm.summable_iff).mpr hs_prod
  rw [hs_pair.tsum_prod]
  refine tsum_congr fun n => ?_
  have hterm : ∀ k : ℕ,
      (z₁ ^ (natProdEquivIntNat.symm (n, k)).1 /
          ((natProdEquivIntNat.symm (n, k)).1.factorial : ℂ)) *
        (z₂ ^ (natProdEquivIntNat.symm (n, k)).2 /
          ((natProdEquivIntNat.symm (n, k)).2.factorial : ℂ)) =
        (besselTerm n.natAbs x k : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
    intro k
    rcases natProdEquivIntNat_symm_props n k with ⟨hdiff, hsum, hfac⟩
    set a := (natProdEquivIntNat.symm (n, k)).1
    set b := (natProdEquivIntNat.symm (n, k)).2
    have hz1 : z₁ ^ a = ((x / 2 : ℝ) : ℂ) ^ a * Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) := by
      simp only [z₁, mul_pow, ← Complex.exp_nat_mul]
      congr 1
      ring_nf
    have hz2 : z₂ ^ b = ((x / 2 : ℝ) : ℂ) ^ b * Complex.exp (-Complex.I * (b : ℂ) * (θ : ℂ)) := by
      simp only [z₂, mul_pow, ← Complex.exp_nat_mul]
      congr 1
      ring_nf
    rw [hz1, hz2]
    have hexp_mul :
        Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * (b : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hcast : ((a : ℤ) - (b : ℤ) : ℂ) = (n : ℂ) := by exact_mod_cast hdiff
      calc
        Complex.I * (a : ℂ) * (θ : ℂ) + -Complex.I * (b : ℂ) * (θ : ℂ)
            = Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ) := by push_cast; ring
        _ = Complex.I * (n : ℂ) * (θ : ℂ) := by
            have hcast' : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = (n : ℂ) := by exact_mod_cast hdiff
            rw [hcast']
    have hpow_mul :
        ((x / 2 : ℝ) : ℂ) ^ a * ((x / 2 : ℝ) : ℂ) ^ b =
          ((x / 2 : ℝ) : ℂ) ^ (2 * k + n.natAbs) := by
      rw [← pow_add, hsum]
    have hfac_c :
        (a.factorial : ℂ) * (b.factorial : ℂ) =
          ((k.factorial * (k + n.natAbs).factorial : ℕ) : ℂ) := by
      exact_mod_cast hfac
    calc
      (((x / 2 : ℝ) : ℂ) ^ a * Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) / (a.factorial : ℂ)) *
          (((x / 2 : ℝ) : ℂ) ^ b * Complex.exp (-Complex.I * (b : ℂ) * (θ : ℂ)) / (b.factorial : ℂ))
          = ((((x / 2 : ℝ) : ℂ) ^ a * ((x / 2 : ℝ) : ℂ) ^ b) /
              ((a.factorial : ℂ) * (b.factorial : ℂ))) *
            (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (b : ℂ) * (θ : ℂ))) := by ring
      _ = (besselTerm n.natAbs x k : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
          rw [hpow_mul, hfac_c, hexp_mul]
          unfold besselTerm
          push_cast
          rfl
  simp_rw [hterm]
  rw [tsum_mul_right, besselI]
  norm_cast

/-- Exact 1D Fourier orthogonality integral `∫_{-π}^{π} exp(i m θ) dθ = 2π δ_{m, 0}`. -/
theorem integral_exp_I_int_mul (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, two_mul, ↓reduceIte, real_smul, mul_one]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr fun h => (hm h).elim]
    have hc : Complex.I * (m : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast hm
    have heq : (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
        fun θ : ℝ => Complex.exp ((Complex.I * (m : ℂ)) * (θ : ℂ)) := rfl
    rw [heq, integral_exp_mul_complex hc]
    have h2pi :
        Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) -
          Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) = 0 := by
      have hsplit :
          Complex.I * (m : ℂ) * (Real.pi : ℂ) =
            Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) +
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    rw [h2pi, zero_div]

theorem summable_besselI_int (x : ℝ) : Summable (fun n : ℤ => |besselI n x|) := by
  have hhalf : ∀ n : ℕ, |besselI (n : ℤ) x| ≤
      (|x| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((|x| / 2) ^ 2 / ((n : ℝ) + 1)) := by
    intro n
    have hle : |besselI (n : ℤ) x| ≤ besselI (n : ℤ) |x| := by
      rw [besselI_eq_nat, besselI_eq_nat]
      calc
        |∑' k : ℕ, besselTerm n x k|
            = ‖∑' k : ℕ, besselTerm n x k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖besselTerm n x k‖ :=
            norm_tsum_le_tsum_norm (summable_besselTerm n x).norm
        _ = ∑' k : ℕ, besselTerm n |x| k := tsum_congr fun k => by
            rw [Real.norm_eq_abs, besselTerm_abs_eq]
    exact hle.trans (besselI_le_exp_bound n (abs_nonneg x))
  have hbound : Summable (fun n : ℕ => |besselI (n : ℤ) x|) := by
    have hC : Summable (fun n : ℕ =>
        Real.exp ((|x| / 2) ^ 2) * ((|x| / 2) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (|x| / 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hC
    refine (hhalf n).trans ?_
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hexp : Real.exp ((|x| / 2) ^ 2 / ((n : ℝ) + 1)) ≤ Real.exp ((|x| / 2) ^ 2) :=
      Real.exp_le_exp.mpr (div_le_self (sq_nonneg _) hden)
    have hfac : 0 ≤ (|x| / 2) ^ n / (n.factorial : ℝ) := by positivity
    calc
      (|x| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((|x| / 2) ^ 2 / ((n : ℝ) + 1))
          ≤ (|x| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((|x| / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hexp hfac
      _ = Real.exp ((|x| / 2) ^ 2) * ((|x| / 2) ^ n / (n.factorial : ℝ)) := mul_comm _ _
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hbound, ?_⟩
  simpa [besselI_neg] using hbound

theorem besselI_eq_fourier_complex (n : ℤ) (x : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp ((x * Real.cos θ : ℝ) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      (besselI n x : ℂ) := by
  have hpi : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℤ → ℝ → ℂ := fun m θ =>
    (besselI m x : ℂ) * Complex.exp (Complex.I * ((m : ℂ) + (n : ℂ)) * (θ : ℂ))
  have hrewrite :
      (fun θ : ℝ =>
          Complex.exp ((x * Real.cos θ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) =
        fun θ : ℝ => ∑' m : ℤ, F m θ := by
    ext θ
    rw [jacobi_anger, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    simp only [F]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hrewrite, intervalIntegral.integral_of_le hpi]
  have hF_int : ∀ m : ℤ, Integrable (F m) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    intro m
    refine Continuous.integrableOn_Ioc ?_
    fun_prop
  have hF_norm : ∀ m : ℤ,
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F m θ‖ = (2 * Real.pi) * |besselI m x| := by
    intro m
    have hnorm : ∀ θ : ℝ, ‖F m θ‖ = |besselI m x| := by
      intro θ
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have harg : Complex.I * ((m : ℂ) + (n : ℂ)) * (θ : ℂ) =
          ((((m + n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hnorm, setIntegral_const, smul_eq_mul]
    rw [Real.volume_real_Ioc_of_le hpi]
    ring
  have hF_sum : Summable fun m : ℤ => ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F m θ‖ := by
    simp_rw [hF_norm]
    exact (summable_besselI_int x).mul_left (2 * Real.pi)
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm_int : ∀ m : ℤ,
      (∫ θ in Set.Ioc (-Real.pi) Real.pi, F m θ) =
        if m = -n then (2 * Real.pi : ℂ) * (besselI n x : ℂ) else 0 := by
    intro m
    rw [← intervalIntegral.integral_of_le hpi]
    have hmul : (fun θ : ℝ => F m θ) = fun θ : ℝ =>
        (besselI m x : ℂ) * Complex.exp (Complex.I * ((m + n : ℤ) : ℂ) * (θ : ℂ)) := by
      ext θ
      simp only [F]
      push_cast
      rfl
    rw [hmul, intervalIntegral.integral_const_mul, integral_exp_I_int_mul (m + n)]
    by_cases hmn : m = -n
    · subst hmn
      simp [besselI_neg, mul_comm]
    · have hnz : m + n ≠ 0 := by omega
      simp [hmn, hnz]
  simp_rw [hterm_int, tsum_ite_eq]
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  field_simp [hpi_ne]

theorem besselI_eq_fourier_cos (n : ℤ) (x : ℝ) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) * Real.cos ((n : ℝ) * θ) =
      besselI n x := by
  have hc := congrArg Complex.re (besselI_eq_fourier_complex n x)
  have hpi_re : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hpi_re] at hc
  rw [← Complex.ofReal_re (besselI n x), ← hc]
  have hint : IntervalIntegrable
      (fun θ : ℝ => Complex.exp ((x * Real.cos θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hre : ∀ θ : ℝ,
      (Complex.exp ((x * Real.cos θ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))).re =
        Real.exp (x * Real.cos θ) * Real.cos ((n : ℝ) * θ) := by
    intro θ
    have h1 : Complex.exp ((x * Real.cos θ : ℝ) : ℂ) = ((Real.exp (x * Real.cos θ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]
    have h2 : Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint]
  simp_rw [Complex.reCLM_apply, hre]

theorem deriv_besselI (n : ℤ) (x : ℝ) :
    deriv (besselI n) x = (besselI (n - 1) x + besselI (n + 1) x) / 2 :=
  (hasDerivAt_besselI n x).deriv

theorem hasDerivAt_deriv_besselI (n : ℤ) (x : ℝ) :
    HasDerivAt (deriv (besselI n))
      ((besselI (n - 2) x + 2 * besselI n x + besselI (n + 2) x) / 4) x := by
  have hfun : deriv (besselI n) = fun y : ℝ => (besselI (n - 1) y + besselI (n + 1) y) / 2 := by
    ext y
    exact deriv_besselI n y
  rw [hfun]
  have hd1 := hasDerivAt_besselI (n - 1) x
  have hd2 := hasDerivAt_besselI (n + 1) x
  have hsum := (hd1.add hd2).div_const (2 : ℝ)
  refine hsum.congr_deriv ?_
  rw [show (n - 1 : ℤ) - 1 = n - 2 by omega, show (n - 1 : ℤ) + 1 = n by omega,
    show (n + 1 : ℤ) - 1 = n by omega, show (n + 1 : ℤ) + 1 = n + 2 by omega]
  ring

/-- Modified Bessel differential equation `x² I_n''(x) + x I_n'(x) - (x² + n²) I_n(x) = 0`. -/
theorem besselI_ode (n : ℤ) (x : ℝ) :
    x ^ 2 * deriv (deriv (besselI n)) x + x * deriv (besselI n) x -
      (x ^ 2 + (n : ℝ) ^ 2) * besselI n x = 0 := by
  have hd1 : deriv (besselI n) x = (besselI (n - 1) x + besselI (n + 1) x) / 2 :=
    deriv_besselI n x
  have hd2 : deriv (deriv (besselI n)) x =
      (besselI (n - 2) x + 2 * besselI n x + besselI (n + 2) x) / 4 :=
    (hasDerivAt_deriv_besselI n x).deriv
  have hr0 := besselI_recurrence n x
  have hrm := besselI_recurrence (n - 1) x
  have hrp := besselI_recurrence (n + 1) x
  rw [show (n - 1 : ℤ) - 1 = n - 2 by omega, show (n - 1 : ℤ) + 1 = n by omega] at hrm
  rw [show (n + 1 : ℤ) - 1 = n by omega, show (n + 1 : ℤ) + 1 = n + 2 by omega] at hrp
  push_cast at hrm hrp
  rw [hd1, hd2]
  linear_combination
    (x / 4) * hrp - (x / 4) * hrm - ((n : ℝ) / 2) * hr0

private theorem besselI_one_lt_zero (x : ℝ) : besselI 1 x < besselI 0 x := by
  have h0 := besselI_eq_fourier_cos 0 x
  have h1 := besselI_eq_fourier_cos 1 x
  have hcont0 :
      Continuous fun θ : ℝ => Real.exp (x * Real.cos θ) * Real.cos ((0 : ℤ) * θ) := by
    fun_prop
  have hcont1 :
      Continuous fun θ : ℝ => Real.exp (x * Real.cos θ) * Real.cos ((1 : ℤ) * θ) := by
    fun_prop
  have hdiff : besselI 0 x - besselI 1 x =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) * (1 - Real.cos θ) := by
    rw [← h0, ← h1, ← mul_sub,
      ← intervalIntegral.integral_sub (hcont0.intervalIntegrable _ _)
        (hcont1.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one, Int.cast_one, one_mul]
    ring
  have hint_pos :
      0 < ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) * (1 - Real.cos θ) := by
    have hcont : Continuous fun θ : ℝ => Real.exp (x * Real.cos θ) * (1 - Real.cos θ) := by
      fun_prop
    refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hcont.continuousOn
      (fun θ _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one θ)))
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.cos_pi_div_two]
    exact mul_pos (Real.exp_pos _) (by norm_num)
  have hpos : 0 < besselI 0 x - besselI 1 x := by
    rw [hdiff]
    exact mul_pos (inv_pos.mpr (by positivity)) hint_pos
  linarith

private theorem besselTerm_antidiag_diag (m N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (N + 1), besselTerm m x j * besselTerm m x (N - j) =
      (((2 * N + 2 * m).choose (N + m) : ℕ) : ℝ) /
        ((N.factorial * (N + 2 * m).factorial : ℕ) : ℝ) * (x / 2) ^ (2 * N + 2 * m) := by
  have hden_ne : ((N.factorial * (N + 2 * m).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hterm : ∀ j ∈ Finset.range (N + 1),
      besselTerm m x j * besselTerm m x (N - j) =
        (((N.choose (N - j) * (N + 2 * m).choose (j + m) : ℕ) : ℝ) /
          ((N.factorial * (N + 2 * m).factorial : ℕ) : ℝ)) * (x / 2) ^ (2 * N + 2 * m) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : N.choose j * j.factorial * (N - j).factorial = N.factorial :=
      Nat.choose_mul_factorial_mul_factorial hjN
    have hjm : j + m ≤ N + 2 * m := by omega
    have h2 : (N + 2 * m).choose (j + m) * (j + m).factorial *
        (N + 2 * m - (j + m)).factorial = (N + 2 * m).factorial :=
      Nat.choose_mul_factorial_mul_factorial hjm
    have hsub_eq : N + 2 * m - (j + m) = N - j + m := by omega
    rw [hsub_eq] at h2
    rw [← Nat.choose_symm hjN] at h1
    unfold besselTerm
    have hpow : (x / 2) ^ (2 * j + m) * (x / 2) ^ (2 * (N - j) + m) =
        (x / 2) ^ (2 * N + 2 * m) := by
      rw [← pow_add]
      congr 1
      omega
    have h1R : (N.choose (N - j) : ℝ) * (j.factorial : ℝ) * ((N - j).factorial : ℝ) =
        (N.factorial : ℝ) := by exact_mod_cast h1
    have h2R : ((N + 2 * m).choose (j + m) : ℝ) * ((j + m).factorial : ℝ) *
        ((N - j + m).factorial : ℝ) = ((N + 2 * m).factorial : ℝ) := by exact_mod_cast h2
    have hfa : (j.factorial : ℝ) ≠ 0 := by positivity
    have hfb : ((j + m).factorial : ℝ) ≠ 0 := by positivity
    have hfc : ((N - j).factorial : ℝ) ≠ 0 := by positivity
    have hfd : ((N - j + m).factorial : ℝ) ≠ 0 := by positivity
    have hc1 : (N.choose (N - j) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : N - j ≤ N)).ne'
    have hc2 : ((N + 2 * m).choose (j + m) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hjm).ne'
    calc
      (x / 2) ^ (2 * j + m) / ((j.factorial * (j + m).factorial : ℕ) : ℝ) *
          ((x / 2) ^ (2 * (N - j) + m) / (((N - j).factorial * (N - j + m).factorial : ℕ) : ℝ))
          = (x / 2) ^ (2 * N + 2 * m) /
              ((j.factorial : ℝ) * ((N - j).factorial : ℝ) *
                ((j + m).factorial : ℝ) * ((N - j + m).factorial : ℝ)) := by
            push_cast
            rw [← hpow]
            ring
      _ = (((N.choose (N - j) * (N + 2 * m).choose (j + m) : ℕ) : ℝ) /
            ((N.factorial * (N + 2 * m).factorial : ℕ) : ℝ)) * (x / 2) ^ (2 * N + 2 * m) := by
            push_cast
            rw [← h1R, ← h2R]
            field_simp [hfa, hfb, hfc, hfd, hc1, hc2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
  have hvand :
      (∑ j ∈ Finset.range (N + 1), N.choose (N - j) * (N + 2 * m).choose (j + m)) =
        (2 * N + 2 * m).choose (N + m) := by
    have hadd := Nat.add_choose_eq N (N + 2 * m) (N + m)
    rw [show N + (N + 2 * m) = 2 * N + 2 * m by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => N.choose a * (N + 2 * m).choose b) (N + m), Nat.succ_eq_add_one] at hadd
    have hsub : Finset.range (N + 1) ⊆ Finset.range (N + m + 1) :=
      Finset.range_mono (by omega)
    have hzero : ∀ i ∈ Finset.range (N + m + 1), i ∉ Finset.range (N + 1) →
        N.choose i * (N + 2 * m).choose (N + m - i) = 0 := by
      intro i _ hi
      have hlt : N < i := by simpa [Finset.mem_range] using hi
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    rw [← Finset.sum_subset hsub hzero] at hadd
    rw [hadd, ← Finset.sum_range_reflect (fun i => N.choose i * (N + 2 * m).choose (N + m - i))
      (N + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have heq1 : N - j = N + 1 - 1 - j := by omega
    have heq2 : j + m = N + m - (N + 1 - 1 - j) := by omega
    rw [heq1, heq2]
  have hvandR :
      (∑ j ∈ Finset.range (N + 1),
          ((N.choose (N - j) * (N + 2 * m).choose (j + m) : ℕ) : ℝ)) =
        (((2 * N + 2 * m).choose (N + m) : ℕ) : ℝ) := by
    exact_mod_cast hvand
  rw [hvandR]

private theorem besselTerm_antidiag_off (m N : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    ∑ j ∈ Finset.range (N + 1), besselTerm (m - 1) x j * besselTerm (m + 1) x (N - j) =
      (((2 * N + 2 * m).choose (N + m - 1) : ℕ) : ℝ) /
        ((N.factorial * (N + 2 * m).factorial : ℕ) : ℝ) * (x / 2) ^ (2 * N + 2 * m) := by
  have hden_ne : ((N.factorial * (N + 2 * m).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hterm : ∀ j ∈ Finset.range (N + 1),
      besselTerm (m - 1) x j * besselTerm (m + 1) x (N - j) =
        (((N.choose (N - j) * (N + 2 * m).choose (j + m - 1) : ℕ) : ℝ) /
          ((N.factorial * (N + 2 * m).factorial : ℕ) : ℝ)) * (x / 2) ^ (2 * N + 2 * m) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : N.choose j * j.factorial * (N - j).factorial = N.factorial :=
      Nat.choose_mul_factorial_mul_factorial hjN
    have hjm : j + m - 1 ≤ N + 2 * m := by omega
    have h2 : (N + 2 * m).choose (j + m - 1) * (j + m - 1).factorial *
        (N + 2 * m - (j + m - 1)).factorial = (N + 2 * m).factorial :=
      Nat.choose_mul_factorial_mul_factorial hjm
    have hsub_eq : N + 2 * m - (j + m - 1) = N - j + (m + 1) := by omega
    rw [hsub_eq] at h2
    rw [← Nat.choose_symm hjN] at h1
    unfold besselTerm
    have hpow : (x / 2) ^ (2 * j + (m - 1)) * (x / 2) ^ (2 * (N - j) + (m + 1)) =
        (x / 2) ^ (2 * N + 2 * m) := by
      rw [← pow_add]
      congr 1
      omega
    have h1R : (N.choose (N - j) : ℝ) * (j.factorial : ℝ) * ((N - j).factorial : ℝ) =
        (N.factorial : ℝ) := by exact_mod_cast h1
    have h2R : ((N + 2 * m).choose (j + m - 1) : ℝ) * ((j + m - 1).factorial : ℝ) *
        ((N - j + (m + 1)).factorial : ℝ) = ((N + 2 * m).factorial : ℝ) := by exact_mod_cast h2
    have hfa : (j.factorial : ℝ) ≠ 0 := by positivity
    have hfb : (((j + (m - 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hfc : ((N - j).factorial : ℝ) ≠ 0 := by positivity
    have hfd : (((N - j + (m + 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hjm_eq : j + (m - 1) = j + m - 1 := by omega
    have hc1 : (N.choose (N - j) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : N - j ≤ N)).ne'
    have hc2 : ((N + 2 * m).choose (j + m - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hjm).ne'
    calc
      (x / 2) ^ (2 * j + (m - 1)) / ((j.factorial * (j + (m - 1)).factorial : ℕ) : ℝ) *
          ((x / 2) ^ (2 * (N - j) + (m + 1)) /
            (((N - j).factorial * (N - j + (m + 1)).factorial : ℕ) : ℝ))
          = (x / 2) ^ (2 * N + 2 * m) /
              ((j.factorial : ℝ) * ((N - j).factorial : ℝ) *
                ((j + m - 1).factorial : ℝ) * ((N - j + (m + 1)).factorial : ℝ)) := by
            push_cast
            rw [← hpow, hjm_eq]
            ring
      _ = (((N.choose (N - j) * (N + 2 * m).choose (j + m - 1) : ℕ) : ℝ) /
            ((N.factorial * (N + 2 * m).factorial : ℕ) : ℝ)) * (x / 2) ^ (2 * N + 2 * m) := by
            push_cast
            rw [← h1R, ← h2R]
            rw [hjm_eq] at hfb
            field_simp [hfa, hfb, hfc, hfd, hc1, hc2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
  have hvand :
      (∑ j ∈ Finset.range (N + 1), N.choose (N - j) * (N + 2 * m).choose (j + m - 1)) =
        (2 * N + 2 * m).choose (N + m - 1) := by
    have hadd := Nat.add_choose_eq N (N + 2 * m) (N + m - 1)
    have hsucc : (N + m - 1).succ = N + m := by omega
    rw [show N + (N + 2 * m) = 2 * N + 2 * m by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => N.choose a * (N + 2 * m).choose b) (N + m - 1), hsucc] at hadd
    have hsub : Finset.range (N + 1) ⊆ Finset.range (N + m) :=
      Finset.range_mono (by omega)
    have hzero : ∀ i ∈ Finset.range (N + m), i ∉ Finset.range (N + 1) →
        N.choose i * (N + 2 * m).choose (N + m - 1 - i) = 0 := by
      intro i _ hi
      have hlt : N < i := by simpa [Finset.mem_range] using hi
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    rw [← Finset.sum_subset hsub hzero] at hadd
    rw [hadd, ← Finset.sum_range_reflect
      (fun i => N.choose i * (N + 2 * m).choose (N + m - 1 - i)) (N + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have heq1 : N - j = N + 1 - 1 - j := by omega
    have heq2 : j + m - 1 = N + m - 1 - (N + 1 - 1 - j) := by omega
    rw [heq1, heq2]
  have hvandR :
      (∑ j ∈ Finset.range (N + 1),
          ((N.choose (N - j) * (N + 2 * m).choose (j + m - 1) : ℕ) : ℝ)) =
        (((2 * N + 2 * m).choose (N + m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hvand
  rw [hvandR]

private theorem choose_two_mul_pred_lt {K : ℕ} (hK : 1 ≤ K) :
    (2 * K).choose (K - 1) < (2 * K).choose K := by
  have hrec := Nat.choose_succ_right_eq (2 * K) (K - 1)
  have h1 : K - 1 + 1 = K := by omega
  have h2 : 2 * K - (K - 1) = K + 1 := by omega
  rw [h1, h2] at hrec
  have hpos : 0 < (2 * K).choose (K - 1) := Nat.choose_pos (by omega)
  nlinarith

private theorem besselI_turan_nat {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    besselI ((m : ℤ) - 1) x * besselI ((m : ℤ) + 1) x < besselI (m : ℤ) x ^ 2 := by
  have hm1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
  have hp1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by omega
  rw [hm1, hp1, besselI_eq_nat m x, besselI_eq_nat (m - 1) x, besselI_eq_nat (m + 1) x, sq]
  have hs_m := (summable_besselTerm m x).norm
  have hs_m1 := (summable_besselTerm (m - 1) x).norm
  have hs_p1 := (summable_besselTerm (m + 1) x).norm
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_m hs_m,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_m1 hs_p1]
  have hs_lhs : Summable fun N : ℕ =>
      ∑ ij ∈ Finset.antidiagonal N, besselTerm (m - 1) x ij.1 * besselTerm (m + 1) x ij.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hs_m1 hs_p1)
  have hs_rhs : Summable fun N : ℕ =>
      ∑ ij ∈ Finset.antidiagonal N, besselTerm m x ij.1 * besselTerm m x ij.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hs_m hs_m)
  have hle : ∀ N : ℕ,
      (∑ ij ∈ Finset.antidiagonal N, besselTerm (m - 1) x ij.1 * besselTerm (m + 1) x ij.2) ≤
        ∑ ij ∈ Finset.antidiagonal N, besselTerm m x ij.1 * besselTerm m x ij.2 := by
    intro N
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => besselTerm (m - 1) x a *
        besselTerm (m + 1) x b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => besselTerm m x a *
        besselTerm m x b),
      besselTerm_antidiag_off m N hm x, besselTerm_antidiag_diag m N x,
      show 2 * N + 2 * m = 2 * (N + m) by omega]
    have hlt : ((2 * (N + m)).choose (N + m - 1) : ℝ) < ((2 * (N + m)).choose (N + m) : ℝ) :=
      by exact_mod_cast choose_two_mul_pred_lt (by omega : 1 ≤ N + m)
    have hden_pos : (0 : ℝ) < ((N.factorial * (N + 2 * m).factorial : ℕ) : ℝ) := by positivity
    have hpow_pos : 0 < (x / 2) ^ (2 * (N + m)) := by positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlt.le hden_pos.le) hpow_pos.le
  have hlt0 :
      (∑ ij ∈ Finset.antidiagonal 0, besselTerm (m - 1) x ij.1 * besselTerm (m + 1) x ij.2) <
        ∑ ij ∈ Finset.antidiagonal 0, besselTerm m x ij.1 * besselTerm m x ij.2 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => besselTerm (m - 1) x a *
        besselTerm (m + 1) x b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => besselTerm m x a *
        besselTerm m x b),
      besselTerm_antidiag_off m 0 hm x, besselTerm_antidiag_diag m 0 x,
      show 2 * 0 + 2 * m = 2 * (0 + m) by omega]
    have hlt : ((2 * (0 + m)).choose (0 + m - 1) : ℝ) <
        ((2 * (0 + m)).choose (0 + m) : ℝ) :=
      by exact_mod_cast choose_two_mul_pred_lt (by omega : 1 ≤ 0 + m)
    have hden_pos : (0 : ℝ) < (((0 : ℕ).factorial * (2 * (0 + m)).factorial : ℕ) : ℝ) := by
      positivity
    have hpow_pos : 0 < (x / 2) ^ (2 * (0 + m)) := by positivity
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt hden_pos) hpow_pos
  exact hs_lhs.tsum_lt_tsum hle hlt0 hs_rhs

/-- Turán inequality `I_{n-1}(x) I_{n+1}(x) < I_n(x)²` for all `n : ℤ` and `x > 0`. -/
theorem besselI_turan (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselI (n - 1) x * besselI (n + 1) x < besselI n x ^ 2 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hm : 1 ≤ n.natAbs := by omega
    have hnat : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
    have ht := besselI_turan_nat hm hx
    rw [hnat] at ht
    have h0 : besselI (-n) x = besselI n x := besselI_neg n x
    have hm1 : besselI (-n - 1) x = besselI (n + 1) x := by
      rw [show (-n - 1 : ℤ) = -(n + 1) by omega, besselI_neg]
    have hp1 : besselI (-n + 1) x = besselI (n - 1) x := by
      rw [show (-n + 1 : ℤ) = -(n - 1) by omega, besselI_neg]
    rw [h0, hm1, hp1, mul_comm] at ht
    exact ht
  · simp only [zero_sub, zero_add, besselI_neg 1 x, ← sq]
    have hlt := besselI_one_lt_zero x
    have hpos := besselI_pos 1 hx
    nlinarith
  · have hm : 1 ≤ n.natAbs := by omega
    have hnat : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn.le
    have ht := besselI_turan_nat hm hx
    rwa [hnat] at ht

/-- Bundled theorem for `thm:su3-bessel-fourier`. -/
theorem thm_su3_bessel_fourier (n : ℤ) (m K : ℕ) (x θ : ℝ) (hx : 0 ≤ x)
    (hK : (x / 2) ^ 2 ≤ ((K + 1) * (K + m + 1) : ℝ) / 2) :
    besselI (-n) x = besselI n x ∧
      besselI n 0 = (if n = 0 then 1 else 0) ∧
      0 ≤ besselI n x ∧
      HasDerivAt (besselI n) ((besselI (n - 1) x + besselI (n + 1) x) / 2) x ∧
      2 * (n : ℝ) * besselI n x = x * (besselI (n - 1) x - besselI (n + 1) x) ∧
      besselI (m : ℤ) x ≤
        (x / 2) ^ m / (m.factorial : ℝ) * Real.exp ((x / 2) ^ 2 / ((m : ℝ) + 1)) ∧
      (0 ≤ besselI (m : ℤ) x - ∑ k ∈ Finset.range K, besselTerm m x k ∧
        besselI (m : ℤ) x - ∑ k ∈ Finset.range K, besselTerm m x k ≤ 2 * besselTerm m x K) ∧
      Complex.exp ((x * Real.cos θ : ℝ) : ℂ) =
        ∑' r : ℤ, (besselI r x : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) ∧
      (2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi, Real.exp (x * Real.cos t) * Real.cos ((n : ℝ) * t) =
        besselI n x :=
  ⟨besselI_neg n x, besselI_zero_right n, besselI_nonneg n hx, hasDerivAt_besselI n x,
    besselI_recurrence n x, besselI_le_exp_bound m hx, besselI_trunc_bounds m K hx hK,
    jacobi_anger x θ, besselI_eq_fourier_cos n x⟩

end

end BotgeAnalysisLean
