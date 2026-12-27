/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Banach-Valued Elementary-Symbol 8-Periodic Fourier Decomposition

This module formalizes Lemma `lem:elementary-symbol` (and the pure-translation trigonometric
polynomial identity used in Theorem 4.3 `thm:book-paradifferential-calculus`) of Analysis Book
Three (`analysis3/docs/botge-analysis3-book.tex`) on `EuclideanSpace ℝ (Fin n)` for an arbitrary
complex Banach space `E`:

* `symFreqToEuc`, `symBracket`, and `summable_symBracket_rpow_neg`: Japanese bracket
  `⟨ℓ⟩ = √(1 + ‖ℓ‖²)` on `ℤⁿ` and summability of `⟨ℓ⟩^{-s}` for every `s > n`.
* `cube4`, `symExp`, and `symCoeff`: the 8-periodic Fourier coefficient
  `symCoeff n F ℓ = 8^{-n} • ∫_{ζ ∈ [-4, 4]^n} exp(-2πi ⟨ℓ, ζ⟩ / 8) • F ζ` for `E`-valued
  `F : EuclideanSpace ℝ (Fin n) → E` supported in `Metric.closedBall 0 4`.
* `symCoeff_decay`, `summable_norm_symCoeff`, `tsum_norm_symCoeff_le`, and
  `symCoeff_reconstruction`: `N`-fold integration-by-parts decay
  `⟨ℓ⟩^N ‖symCoeff n F ℓ‖ ≤ C_{n,N} M`, absolute summability for `N ≥ n + 2`, and uniform
  pointwise reconstruction `F ζ = ∑' ℓ, exp(2πi ⟨ℓ, ζ⟩ / 8) • symCoeff n F ℓ` on `[-4, 4]^n`
  for any complete complex normed space `E` (via Hahn–Banach and `UnitAddTorus` Fourier series).
* `lem_elementary_symbol_abstract`: abstract Banach-valued symbol-class decay and reconstruction
  for `F_j ζ = 2^{-jm} • (φ̃ ζ • a j (2^j • ζ))` uniformly over `j ≥ 2`.
* `shiftTorus`, `opTrigPoly`, and `opTrigPoly_eq_tsum_translate`: exact pure-translation
  expansion of finite trigonometric polynomial operators on `UnitAddTorus (Fin n)` into absolutely
  summable series of scalar products times torus translates `v (x + 2^{-j} ℓ / 8)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal FourierTransform RealInnerProductSpace Topology
open MeasureTheory Set Filter

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### Frequency lattice bracket and summability on `ℤⁿ` -/

section LatticeBracket

/-- Embed an integer lattice vector `ℓ : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
def symFreqToEuc {n : ℕ} (ℓ : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => (ℓ i : ℝ))

/-- Japanese bracket `⟨ℓ⟩ = √(1 + ‖ℓ‖²)` on `ℤⁿ`. -/
def symBracket {n : ℕ} (ℓ : Fin n → ℤ) : ℝ :=
  Real.sqrt (1 + ‖symFreqToEuc ℓ‖ ^ 2)

theorem symFreqToEuc_norm_sq {n : ℕ} (ℓ : Fin n → ℤ) :
    ‖symFreqToEuc ℓ‖ ^ 2 = ∑ i : Fin n, (ℓ i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [symFreqToEuc, Real.norm_eq_abs, sq_abs]

theorem symBracket_ge_one {n : ℕ} (ℓ : Fin n → ℤ) : 1 ≤ symBracket ℓ := by
  rw [symBracket]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖symFreqToEuc ℓ‖ ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖symFreqToEuc ℓ‖])

theorem symBracket_pos {n : ℕ} (ℓ : Fin n → ℤ) : 0 < symBracket ℓ :=
  lt_of_lt_of_le zero_lt_one (symBracket_ge_one ℓ)

theorem symBracket_sq {n : ℕ} (ℓ : Fin n → ℤ) :
    (symBracket ℓ) ^ 2 = 1 + ‖symFreqToEuc ℓ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem symBracket_le_one_add_norm {n : ℕ} (ℓ : Fin n → ℤ) :
    symBracket ℓ ≤ 1 + ‖symFreqToEuc ℓ‖ := by
  rw [symBracket]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg (symFreqToEuc ℓ)]

private theorem summable_int_one_add_sq_rpow_neg {α : ℝ} (hα : (1 / 2 : ℝ) < α) :
    Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-α)) := by
  have hp : 1 < 2 * α := by linarith
  have hnat : Summable (fun m : ℕ => (1 + (m : ℝ) ^ 2) ^ (-α)) := by
    have hbase : Summable (fun m : ℕ => ((m : ℝ) ^ (2 * α))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hp
    refine Summable.of_nonneg_of_le (fun m => Real.rpow_nonneg (by positivity) _) ?_
      (hbase.add (summable_of_ne_finset_zero (s := {0})
        (f := fun m : ℕ => if m = 0 then (1 : ℝ) else 0)
        fun m hm => ite_eq_right_iff.mpr fun h0 => False.elim (hm (by simpa using h0))))
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have h0 : (0 : ℝ) ^ (2 * α) = 0 := Real.zero_rpow (by linarith)
      simp [h0]
    · have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have h1 : (1 + (m : ℝ) ^ 2) ^ (-α) ≤ ((m : ℝ) ^ 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hm_real) (by linarith) (by linarith)
      have h2 : ((m : ℝ) ^ 2) ^ (-α) = ((m : ℝ) ^ (2 * α))⁻¹ := by
        rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_real.le,
          show (2 : ℕ) * (-α) = -(2 * α) by push_cast; ring, Real.rpow_neg hm_real.le]
      have hzero : (if m = 0 then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h0 => False.elim (hm_pos.ne' h0)
      rw [hzero, add_zero]
      exact h1.trans_eq h2
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

private theorem summable_pi_prod_of_summable {n : ℕ} {f : ℤ → ℝ}
    (hf_nn : ∀ k, 0 ≤ f k) (hf : Summable f) :
    Summable (fun ℓ : Fin n → ℤ => ∏ i : Fin n, f (ℓ i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ k ih =>
    have hprod := hf.mul_of_nonneg ih hf_nn
      (fun ℓ => Finset.prod_nonneg fun i _ => hf_nn (ℓ i))
    let e : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)).symm
    have hcomp : Summable ((fun p : ℤ × (Fin k → ℤ) => f p.1 * ∏ i : Fin k, f (p.2 i)) ∘ e) :=
      hprod.comp_injective e.injective
    refine hcomp.congr fun ℓ => ?_
    simp [Function.comp_apply, e, Fin.prod_univ_succ, Fin.tail]

/-- For every `s > n`, the inverse Japanese bracket `⟨ℓ⟩^{-s}` is summable over `ℓ ∈ ℤⁿ`. -/
theorem summable_symBracket_rpow_neg {n : ℕ} {s : ℝ} (hs : (n : ℝ) < s) :
    Summable (fun ℓ : Fin n → ℤ => (symBracket ℓ) ^ (-s)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Summable.of_finite
  · let α : ℝ := s / (2 * (n : ℝ))
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hα : (1 / 2 : ℝ) < α := by
      simp only [α]
      rw [div_lt_div_iff₀ two_pos (by positivity)]
      linarith
    have h1d := summable_int_one_add_sq_rpow_neg hα
    have hpi := summable_pi_prod_of_summable (n := n)
      (fun k => Real.rpow_nonneg (by positivity) _) h1d
    refine Summable.of_nonneg_of_le (fun ℓ => Real.rpow_nonneg (symBracket_pos ℓ).le _)
      (fun ℓ => ?_) hpi
    have hfactor : ∀ i : Fin n, (symBracket ℓ) ^ (-(s / (n : ℝ))) ≤
        (1 + (ℓ i : ℝ) ^ 2) ^ (-α) := by
      intro i
      have hle : 1 + (ℓ i : ℝ) ^ 2 ≤ (symBracket ℓ) ^ 2 := by
        rw [symBracket_sq, symFreqToEuc_norm_sq]
        have hsing := Finset.single_le_sum (f := fun j : Fin n => (ℓ j : ℝ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        linarith
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + (ℓ i : ℝ) ^ 2)
        hle (by linarith : -α ≤ 0)
      have h2 : ((symBracket ℓ) ^ 2) ^ (-α) = (symBracket ℓ) ^ (-(s / (n : ℝ))) := by
        rw [← Real.rpow_natCast (symBracket ℓ) 2, ← Real.rpow_mul (symBracket_pos ℓ).le]
        congr 1
        simp only [α]
        field_simp [hn_real.ne']
        ring
      rwa [h2] at h1
    have hprod_le : ∏ _i : Fin n, (symBracket ℓ) ^ (-(s / (n : ℝ))) ≤
        ∏ i : Fin n, (1 + (ℓ i : ℝ) ^ 2) ^ (-α) :=
      Finset.prod_le_prod₀
        (fun _ _ => Real.rpow_nonneg (symBracket_pos ℓ).le _)
        (fun i _ => hfactor i)
    have hprod_eq : ∏ _i : Fin n, (symBracket ℓ) ^ (-(s / (n : ℝ))) = (symBracket ℓ) ^ (-s) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast _ n, ← Real.rpow_mul (symBracket_pos ℓ).le]
      congr 1
      field_simp [hn_real.ne']
    rwa [hprod_eq] at hprod_le

theorem summable_symBracket_pow_inv {n N : ℕ} (hN : n < N) :
    Summable (fun ℓ : Fin n → ℤ => ((symBracket ℓ) ^ N)⁻¹) := by
  have h := summable_symBracket_rpow_neg (n := n) (s := (N : ℝ)) (by exact_mod_cast hN)
  refine h.congr fun ℓ => ?_
  rw [Real.rpow_neg (symBracket_pos ℓ).le, Real.rpow_natCast]

end LatticeBracket

/-! ### 8-periodic Fourier coefficients, decay, and Banach-valued reconstruction -/

section EightPeriodic

/-- The closed cube `[-4, 4]^n` inside `EuclideanSpace ℝ (Fin n)`. -/
def cube4 (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ζ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ζ i ∈ Set.Icc (-4 : ℝ) 4}

/-- The 8-periodic plane wave `exp (2πi ⟨ℓ, ζ⟩ / 8)` on `EuclideanSpace ℝ (Fin n)`. -/
def symExp {n : ℕ} (ℓ : Fin n → ℤ) (ζ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ (symFreqToEuc ℓ) ζ : ℝ) : ℂ) / 8)

/-- The 8-periodic Fourier coefficient of `F : EuclideanSpace ℝ (Fin n) → E`:
`symCoeff n F ℓ = 8^{-n} • ∫_{ζ ∈ [-4, 4]^n} exp (-2πi ⟨ℓ, ζ⟩ / 8) • F ζ`. -/
def symCoeff (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : EuclideanSpace ℝ (Fin n) → E) (ℓ : Fin n → ℤ) : E :=
  ((8 : ℝ) ^ (-(n : ℤ))) •
    ∫ ζ in cube4 n, symExp (-ℓ) ζ • F ζ

theorem closedBall_four_subset_cube4 (n : ℕ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4 ⊆ cube4 n := by
  intro ζ hζ i
  rw [Metric.mem_closedBall, dist_zero_right] at hζ
  have hi : |ζ i| ≤ 4 := (PiLp.norm_apply_le ζ i).trans hζ
  exact abs_le.mp hi

theorem measurableSet_cube4 (n : ℕ) : MeasurableSet (cube4 n) := by
  have h : cube4 n = ⋂ i : Fin n, {ζ : EuclideanSpace ℝ (Fin n) | ζ i ∈ Set.Icc (-4 : ℝ) 4} := by
    ext ζ; simp [cube4]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

theorem symExp_neg {n : ℕ} (ℓ : Fin n → ℤ) (ζ : EuclideanSpace ℝ (Fin n)) :
    symExp (-ℓ) ζ =
      Complex.exp (-(2 * Real.pi * Complex.I * ((inner ℝ (symFreqToEuc ℓ) ζ : ℝ) : ℂ) / 8)) := by
  have hneg : symFreqToEuc (-ℓ) = -symFreqToEuc ℓ := by
    ext i; simp [symFreqToEuc]
  simp only [symExp, hneg, inner_neg_left, Complex.ofReal_neg]
  congr 1
  ring

theorem norm_symExp {n : ℕ} (ℓ : Fin n → ℤ) (ζ : EuclideanSpace ℝ (Fin n)) :
    ‖symExp ℓ ζ‖ = 1 := by
  unfold symExp
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (symFreqToEuc ℓ) ζ : ℝ) : ℂ) / 8 =
        (((2 * Real.pi * inner ℝ (symFreqToEuc ℓ) ζ / 8 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem symExp_eq_fourierChar {n : ℕ} (ℓ : Fin n → ℤ) (ζ : EuclideanSpace ℝ (Fin n)) :
    symExp (-ℓ) ζ = (Real.fourierChar (-inner ℝ ζ ((1 / 8 : ℝ) • symFreqToEuc ℓ)) : ℂ) := by
  rw [symExp_neg, Real.fourierChar_apply]
  congr 1
  rw [inner_smul_right, real_inner_comm]
  push_cast
  ring

/-- For `F` supported in `closedBall 0 4`, `symCoeff n F ℓ` equals `8^{-n} • 𝓕 F ((1/8) • ℓ)`. -/
theorem symCoeff_eq_fourier {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : EuclideanSpace ℝ (Fin n) → E}
    (hsupp : Function.support F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4)
    (ℓ : Fin n → ℤ) :
    symCoeff n F ℓ = ((8 : ℝ) ^ (-(n : ℤ))) • 𝓕 F ((1 / 8 : ℝ) • symFreqToEuc ℓ) := by
  unfold symCoeff
  congr 1
  rw [Real.fourier_eq, ← integral_indicator (measurableSet_cube4 n)]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ cube4 n
  · dsimp only
    rw [Set.indicator_of_mem hζ, Circle.smul_def, symExp_eq_fourierChar]
  · have hF0 : F ζ = 0 := by
      by_contra hne
      exact hζ (closedBall_four_subset_cube4 n (hsupp hne))
    simp [Set.indicator_of_notMem hζ, hF0]

private theorem add_pow_le_two_pow_mul' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hpow : (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (add_nonneg ha hb) hmax k
  rw [mul_pow] at hpow
  have hmax_pow : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha k]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb k]
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax_pow (by positivity))

/-- Explicit decay constant `C_{n,N}` in `⟨ℓ⟩^N * ‖symCoeff n F ℓ‖ ≤ C_{n,N} * M`. -/
def symDecayConst (n N : ℕ) : ℝ :=
  (8 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ N * (1 + (16 : ℝ) ^ N * ((N + 1 : ℕ) : ℝ)) *
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4)

theorem symDecayConst_nonneg (n N : ℕ) : 0 ≤ symDecayConst n N := by
  unfold symDecayConst
  positivity

/-- Rapid decay of 8-periodic Fourier coefficients via `N`-fold integration by parts:
for any `C^N` function `F : ℝⁿ → E` supported in `closedBall 0 4` with `‖D^k F ζ‖ ≤ M` for `k ≤ N`,
`⟨ℓ⟩^N * ‖symCoeff n F ℓ‖ ≤ symDecayConst n N * M` for every `ℓ ∈ ℤⁿ`. -/
theorem symCoeff_decay {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : EuclideanSpace ℝ (Fin n) → E} {M : ℝ}
    (hF_smooth : ContDiff ℝ N F)
    (hF_supp : Function.support F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4)
    (hF_bd : ∀ k ≤ N, ∀ ζ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k F ζ‖ ≤ M)
    (ℓ : Fin n → ℤ) :
    (symBracket ℓ) ^ N * ‖symCoeff n F ℓ‖ ≤ symDecayConst n N * M := by
  have hF_cpt : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 4) hF_supp
  have hvol_lt :
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.closedBall 0 4) < (⊤ : ℝ≥0∞) :=
    (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 4).measure_lt_top
  have hvol_eq : ∀ k ≤ N, ∫ ζ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k F ζ‖ ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M := by
    intro k hk
    have hcont : Continuous (fun ζ => ‖iteratedFDeriv ℝ k F ζ‖) :=
      (hF_smooth.continuous_iteratedFDeriv (mod_cast hk)).norm
    have hsupp_k : Function.support (fun ζ => ‖iteratedFDeriv ℝ k F ζ‖) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4 := by
      intro ζ hζ
      have hD : iteratedFDeriv ℝ k F ζ ≠ 0 := fun h0 => hζ (by simp [h0])
      have hsub : tsupport (iteratedFDeriv ℝ k F) ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4 :=
        (tsupport_iteratedFDeriv_subset k).trans
          (closure_minimal hF_supp Metric.isClosed_closedBall)
      exact hsub (subset_tsupport _ hD)
    have hint_k : Integrable (fun ζ => ‖iteratedFDeriv ℝ k F ζ‖) volume :=
      hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 4) hsupp_k)
    have hconst_int : Integrable
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4).indicator fun _ => M) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const hvol_lt.ne)
    have hmono : ∫ ζ, ‖iteratedFDeriv ℝ k F ζ‖ ≤
        ∫ ζ, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4).indicator (fun _ => M) ζ := by
      refine integral_mono hint_k hconst_int fun ζ => ?_
      by_cases hζ : ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4
      · simp only [Set.indicator_of_mem hζ]
        exact hF_bd k hk ζ
      · have h0 : ‖iteratedFDeriv ℝ k F ζ‖ = 0 := by
          by_contra hne
          exact hζ (hsupp_k hne)
        simp [Set.indicator_of_notMem hζ, h0]
    refine hmono.trans_eq ?_
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  let w : EuclideanSpace ℝ (Fin n) := (1 / 8 : ℝ) • symFreqToEuc ℓ
  have hF_int : Integrable F volume :=
    hF_smooth.continuous.integrable_of_hasCompactSupport hF_cpt
  -- Order 0 bound on `‖𝓕 F w‖`:
  have hbd0 : ‖𝓕 F w‖ ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M := by
    rw [Real.fourier_eq]
    calc
      ‖∫ v : EuclideanSpace ℝ (Fin n), Real.fourierChar (-inner ℝ v w) • F v‖
        ≤ ∫ v : EuclideanSpace ℝ (Fin n), ‖Real.fourierChar (-inner ℝ v w) • F v‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 0 F v‖ :=
          integral_congr_ae (Eventually.of_forall fun v => by simp [norm_iteratedFDeriv_zero])
      _ ≤ (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M :=
          hvol_eq 0 (Nat.zero_le N)
  -- Order N bound via `Real.pow_mul_norm_iteratedFDeriv_fourier_le` at `k = 0`:
  have hbdN : ‖symFreqToEuc ℓ‖ ^ N * ‖𝓕 F w‖ ≤
      (16 : ℝ) ^ N * ((N + 1 : ℕ) : ℝ) *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M) := by
    have hint_kn : ∀ (k m : ℕ), k ≤ (0 : ℕ∞) → m ≤ (N : ℕ∞) →
        Integrable (fun v : EuclideanSpace ℝ (Fin n) =>
          ‖v‖ ^ k * ‖iteratedFDeriv ℝ m F v‖) volume := by
      intro k m hk hm
      have hk0 : k = 0 := by exact_mod_cast le_antisymm hk bot_le
      subst hk0
      have hmN : m ≤ N := by exact_mod_cast hm
      have hcont : Continuous (fun v => ‖iteratedFDeriv ℝ m F v‖) :=
        (hF_smooth.continuous_iteratedFDeriv (mod_cast hmN)).norm
      have hcpt : HasCompactSupport (fun v => ‖iteratedFDeriv ℝ m F v‖) :=
        (hF_cpt.iteratedFDeriv m).norm
      simpa using hcont.integrable_of_hasCompactSupport hcpt
    have hpow := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (0 : ℕ∞)) (N := (N : ℕ∞))
      hF_smooth hint_kn (le_rfl : (0 : ℕ∞) ≤ 0) (le_rfl : (N : ℕ∞) ≤ N) w
    have hpow' : ‖w‖ ^ N * ‖𝓕 F w‖ ≤ (2 : ℝ) ^ N *
        ∑ p ∈ Finset.range 1 ×ˢ Finset.range (N + 1),
          ∫ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖ := by
      simpa [norm_iteratedFDeriv_zero] using hpow
    have hsum_le :
        ∑ p ∈ Finset.range 1 ×ˢ Finset.range (N + 1),
            ∫ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖ ≤
          ((N + 1 : ℕ) : ℝ) *
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M) := by
      have hrewrite :
          ∑ p ∈ Finset.range 1 ×ˢ Finset.range (N + 1),
              ∫ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖ =
            ∑ m ∈ Finset.range (N + 1),
              ∫ v : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ m F v‖ := by
        rw [Finset.sum_product]
        simp
      rw [hrewrite]
      calc
        ∑ m ∈ Finset.range (N + 1),
            ∫ v : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ m F v‖
          ≤ ∑ _m ∈ Finset.range (N + 1),
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M) :=
            Finset.sum_le_sum fun m hm => hvol_eq m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        _ = ((N + 1 : ℕ) : ℝ) *
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hw_norm : ‖symFreqToEuc ℓ‖ = 8 * ‖w‖ := by
      simp only [w, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 8)]
      ring
    calc
      ‖symFreqToEuc ℓ‖ ^ N * ‖𝓕 F w‖
        = (8 : ℝ) ^ N * (‖w‖ ^ N * ‖𝓕 F w‖) := by rw [hw_norm, mul_pow, mul_assoc]
      _ ≤ (8 : ℝ) ^ N *
            ((2 : ℝ) ^ N *
              ∑ p ∈ Finset.range 1 ×ˢ Finset.range (N + 1),
                ∫ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖) :=
          mul_le_mul_of_nonneg_left hpow' (by positivity)
      _ ≤ (8 : ℝ) ^ N *
            ((2 : ℝ) ^ N *
              (((N + 1 : ℕ) : ℝ) *
                ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
                  (Metric.closedBall 0 4) * M))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            (by positivity)
      _ = (16 : ℝ) ^ N * ((N + 1 : ℕ) : ℝ) *
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M) := by
          rw [show (16 : ℝ) = 8 * 2 by norm_num, mul_pow]
          ring
  -- Combine order 0 and order N via `⟨ℓ⟩^N ≤ 2^N (1 + ‖ℓ‖^N)`:
  have hbr : (symBracket ℓ) ^ N ≤ (2 : ℝ) ^ N * (1 + ‖symFreqToEuc ℓ‖ ^ N) := by
    have h1 := pow_le_pow_left₀ (symBracket_pos ℓ).le (symBracket_le_one_add_norm ℓ) N
    have h2 := add_pow_le_two_pow_mul' zero_le_one (norm_nonneg (symFreqToEuc ℓ)) N
    rw [one_pow] at h2
    exact h1.trans h2
  have hcoeff_norm : ‖symCoeff n F ℓ‖ = (8 : ℝ) ^ (-(n : ℤ)) * ‖𝓕 F w‖ := by
    rw [symCoeff_eq_fourier hF_supp ℓ, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hcoeff_norm]
  calc
    (symBracket ℓ) ^ N * ((8 : ℝ) ^ (-(n : ℤ)) * ‖𝓕 F w‖)
      ≤ ((2 : ℝ) ^ N * (1 + ‖symFreqToEuc ℓ‖ ^ N)) * ((8 : ℝ) ^ (-(n : ℤ)) * ‖𝓕 F w‖) :=
        mul_le_mul_of_nonneg_right hbr (by positivity)
    _ = (8 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ N * (‖𝓕 F w‖ + ‖symFreqToEuc ℓ‖ ^ N * ‖𝓕 F w‖) := by
        ring
    _ ≤ (8 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ N *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M +
            (16 : ℝ) ^ N * ((N + 1 : ℕ) : ℝ) *
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M)) :=
        mul_le_mul_of_nonneg_left (add_le_add hbd0 hbdN) (by positivity)
    _ = symDecayConst n N * M := by
        unfold symDecayConst
        ring

/-- Absolute summability constant `C_n = symDecayConst n (n + 2) * ∑' ℓ, ⟨ℓ⟩^{-(n+2)}`. -/
def symSummableConst (n : ℕ) : ℝ :=
  symDecayConst n (n + 2) * ∑' ℓ : Fin n → ℤ, ((symBracket ℓ) ^ (n + 2))⁻¹

theorem summable_norm_symCoeff {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : EuclideanSpace ℝ (Fin n) → E} {M : ℝ} (hN : n < N)
    (hF_smooth : ContDiff ℝ N F)
    (hF_supp : Function.support F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4)
    (hF_bd : ∀ k ≤ N, ∀ ζ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k F ζ‖ ≤ M) :
    Summable (fun ℓ : Fin n → ℤ => ‖symCoeff n F ℓ‖) := by
  have hbase := (summable_symBracket_pow_inv hN).mul_left (symDecayConst n N * M)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => ?_) hbase
  have hdec := symCoeff_decay hF_smooth hF_supp hF_bd ℓ
  have hpos : 0 < (symBracket ℓ) ^ N := pow_pos (symBracket_pos ℓ) N
  rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
  exact hdec

theorem tsum_norm_symCoeff_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : EuclideanSpace ℝ (Fin n) → E} {M : ℝ}
    (hF_smooth : ContDiff ℝ (n + 2 : ℕ) F)
    (hF_supp : Function.support F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4)
    (hF_bd : ∀ k ≤ n + 2, ∀ ζ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k F ζ‖ ≤ M) :
    ∑' ℓ : Fin n → ℤ, ‖symCoeff n F ℓ‖ ≤ symSummableConst n * M := by
  have hN : n < n + 2 := by omega
  have hsum := summable_norm_symCoeff hN hF_smooth hF_supp hF_bd
  have hbase := (summable_symBracket_pow_inv hN).mul_left (symDecayConst n (n + 2) * M)
  have hle : ∑' ℓ : Fin n → ℤ, ‖symCoeff n F ℓ‖ ≤
      ∑' ℓ : Fin n → ℤ, (symDecayConst n (n + 2) * M) * ((symBracket ℓ) ^ (n + 2))⁻¹ := by
    refine Summable.tsum_le_tsum (fun ℓ => ?_) hsum hbase
    have hdec := symCoeff_decay hF_smooth hF_supp hF_bd ℓ
    have hpos : 0 < (symBracket ℓ) ^ (n + 2) := pow_pos (symBracket_pos ℓ) (n + 2)
    rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
    exact hdec
  refine hle.trans_eq ?_
  rw [tsum_mul_left]
  unfold symSummableConst
  ring

/-- A continuous function supported in `closedBall 0 4` vanishes at every point with `‖ζ‖ ≥ 4`. -/
private theorem eq_zero_of_four_le_norm {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin n) → E} (hg : Continuous g)
    (hsupp : Function.support g ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4)
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : 4 ≤ ‖ζ‖) :
    g ζ = 0 := by
  have htend : Tendsto (fun k : ℕ => (1 + ((k : ℝ) + 1)⁻¹) • ζ) atTop (𝓝 ζ) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using h1.smul (tendsto_const_nhds (x := ζ))
  have hval : Tendsto (fun k : ℕ => g ((1 + ((k : ℝ) + 1)⁻¹) • ζ)) atTop (𝓝 (g ζ)) :=
    hg.continuousAt.tendsto.comp htend
  have hzero : ∀ k : ℕ, g ((1 + ((k : ℝ) + 1)⁻¹) • ζ) = 0 := by
    intro k
    by_contra hne
    have hmem := hsupp hne
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity)] at hmem
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    nlinarith
  have hconst : Tendsto (fun k : ℕ => g ((1 + ((k : ℝ) + 1)⁻¹) • ζ)) atTop (𝓝 (0 : E)) := by
    simp_rw [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hval hconst

/-- Scalar (`ℂ`-valued) 8-periodic Fourier reconstruction on `[-4, 4]^n` via `UnitAddTorus`. -/
private theorem symCoeff_reconstruction_complex {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_cont : Continuous g)
    (hg_supp : Function.support g ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4)
    (hg_sum : Summable (fun ℓ : Fin n → ℤ => ‖symCoeff n g ℓ‖))
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ cube4 n) :
    HasSum (fun ℓ : Fin n → ℤ => symExp ℓ ζ * symCoeff n g ℓ) (g ζ) := by
  -- Define the wrapped function on `UnitAddTorus (Fin n)` using the `(-1/2, 1/2]` lift.
  let lift : UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin n) := fun u =>
    WithLp.toLp 2 (fun i : Fin n => (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (u i)).1)
  let gTorusFun : UnitAddTorus (Fin n) → ℂ := fun u => g ((8 : ℝ) • lift u)
  -- Key agreement on the compact closed cube `[-1/2, 1/2]^n`:
  let K : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let Q : K → UnitAddTorus (Fin n) := fun y i => (y.1 i : UnitAddCircle)
  have hQ_cont : Continuous Q :=
    continuous_pi fun i => AddCircle.continuous_mk' _ |>.comp
      ((continuous_apply i).comp continuous_subtype_val)
  have hQ_surj : Function.Surjective Q := by
    intro u
    refine ⟨⟨fun i => (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (u i)).1, fun i _ => ?_⟩, ?_⟩
    · have hmem := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (u i)).2
      exact ⟨hmem.1.le, by linarith [hmem.2]⟩
    · ext i
      exact (AddCircle.equivIoc (1 : ℝ) (-1 / 2)).symm_apply_apply (u i)
  have hagree : ∀ y : Fin n → ℝ, y ∈ K →
      gTorusFun (fun i => (y i : UnitAddCircle)) = g ((8 : ℝ) • WithLp.toLp 2 y) := by
    intro y hy
    by_cases hstrict : ∀ i : Fin n, (-1 / 2 : ℝ) < y i
    · have hlift : lift (fun i => (y i : UnitAddCircle)) = WithLp.toLp 2 y := by
        ext i
        have hmem : y i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
          ⟨hstrict i, by linarith [(hy i trivial).2]⟩
        simp only [lift]
        exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := -1 / 2) hmem)
      simp [gTorusFun, hlift]
    · push Not at hstrict
      rcases hstrict with ⟨i₀, hi₀⟩
      have hy_eq : y i₀ = -1 / 2 := le_antisymm hi₀ (hy i₀ trivial).1
      have hnorm_y : 4 ≤ ‖(8 : ℝ) • WithLp.toLp 2 y‖ := by
        have h1 := PiLp.norm_apply_le ((8 : ℝ) • WithLp.toLp 2 y) i₀
        simp only [PiLp.smul_apply, smul_eq_mul, hy_eq, Real.norm_eq_abs] at h1
        norm_num at h1
        exact h1
      have hlift_i0 : (lift (fun i => (y i : UnitAddCircle))) i₀ = 1 / 2 := by
        have hcoe : ((y i₀ : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
          rw [hy_eq, QuotientAddGroup.eq]
          change -(-1 / 2 : ℝ) + (1 / 2) ∈ AddSubgroup.zmultiples (1 : ℝ)
          exact ⟨1, by norm_num⟩
        have hmem : (1 / 2 : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by norm_num
        simp only [lift, hcoe]
        exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := -1 / 2) hmem)
      have hnorm_lift : 4 ≤ ‖(8 : ℝ) • lift (fun i => (y i : UnitAddCircle))‖ := by
        have h1 := PiLp.norm_apply_le ((8 : ℝ) • lift (fun i => (y i : UnitAddCircle))) i₀
        simp only [PiLp.smul_apply, smul_eq_mul, hlift_i0, Real.norm_eq_abs] at h1
        norm_num at h1
        exact h1
      rw [eq_zero_of_four_le_norm hg_cont hg_supp hnorm_y,
        show gTorusFun (fun i => (y i : UnitAddCircle)) = 0 from
          eq_zero_of_four_le_norm hg_cont hg_supp hnorm_lift]
  have hQ_quot : Topology.IsQuotientMap Q := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    exact (hQ_cont.isClosedMap.isQuotientMap hQ_cont hQ_surj)
  have hgTorus_cont : Continuous gTorusFun := by
    rw [hQ_quot.continuous_iff]
    have hcomp : gTorusFun ∘ Q = fun y : K => g ((8 : ℝ) • WithLp.toLp 2 y.1) :=
      funext fun y => hagree y.1 y.2
    rw [hcomp]
    exact hg_cont.comp
      (((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val).const_smul
        (8 : ℝ))
  let gTorus : C(UnitAddTorus (Fin n), ℂ) := ⟨gTorusFun, hgTorus_cont⟩
  -- Identify `UnitAddTorus.mFourierCoeff gTorus ℓ` with `symCoeff n g ℓ`:
  have hcoeff_eq : ∀ ℓ : Fin n → ℤ, UnitAddTorus.mFourierCoeff gTorus ℓ = symCoeff n g ℓ := by
    intro ℓ
    rw [UnitAddTorus.mFourierCoeff_eq_integral gTorus ℓ (fun _ => -1 / 2)]
    have hset_sub : ∀ y : Fin n → ℝ,
        y ∈ {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} →
        y ∈ K := fun y hy i _ => ⟨(hy i).1.le, by linarith [(hy i).2]⟩
    have hchar : ∀ y : Fin n → ℝ,
        UnitAddTorus.mFourier (-ℓ) (fun i => (y i : UnitAddCircle)) =
          symExp (-ℓ) ((8 : ℝ) • WithLp.toLp 2 y) := by
      intro y
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, symExp_neg]
      have hterm : ∀ i : Fin n,
          fourier (-ℓ i) (y i : UnitAddCircle) =
            Complex.exp (-(2 * Real.pi * Complex.I * ((ℓ i : ℝ) * y i : ℝ))) := fun i => by
        rw [fourier_coe_apply]
        congr 1
        push_cast
        ring
      simp_rw [hterm, ← Complex.exp_sum]
      congr 1
      have hinner : inner ℝ (symFreqToEuc ℓ) ((8 : ℝ) • WithLp.toLp 2 y) =
          8 * ∑ i : Fin n, (ℓ i : ℝ) * y i := by
        rw [inner_smul_right, PiLp.inner_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [symFreqToEuc, mul_comm]
      rw [hinner, Finset.sum_neg_distrib, ← Finset.mul_sum]
      push_cast
      ring
    have hmeas_box : MeasurableSet {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} := by
      have h : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
          ⋂ i : Fin n, {x : Fin n → ℝ | x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} := by
        ext x; simp
      rw [h]
      exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
    have hfull :
        ∫ (y : Fin n → ℝ) in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
            UnitAddTorus.mFourier (-ℓ) (fun i => (y i : UnitAddCircle)) •
              gTorus (fun i => (y i : UnitAddCircle)) =
          ∫ (y : Fin n → ℝ), symExp (-ℓ) ((8 : ℝ) • WithLp.toLp 2 y) •
              g ((8 : ℝ) • WithLp.toLp 2 y) := by
      rw [← integral_indicator hmeas_box]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
      · dsimp only
        rw [Set.indicator_of_mem hy, hchar y]
        change _ • gTorusFun _ = _
        rw [hagree y (hset_sub y hy)]
      · dsimp only
        rw [Set.indicator_of_notMem hy]
        have hnorm : 4 ≤ ‖(8 : ℝ) • WithLp.toLp 2 y‖ := by
          simp only [mem_ofPred_eq, not_forall] at hy
          rcases hy with ⟨i₀, hi₀⟩
          have habs : (1 / 2 : ℝ) ≤ |y i₀| := by
            rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hi₀
            rcases hi₀ with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          have h1 := PiLp.norm_apply_le ((8 : ℝ) • WithLp.toLp 2 y) i₀
          simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
          linarith
        rw [eq_zero_of_four_le_norm hg_cont hg_supp hnorm, smul_zero]
    rw [hfull]
    have htoEuc :
        ∫ (y : Fin n → ℝ), symExp (-ℓ) ((8 : ℝ) • WithLp.toLp 2 y) •
            g ((8 : ℝ) • WithLp.toLp 2 y) =
          ∫ (x : EuclideanSpace ℝ (Fin n)), symExp (-ℓ) ((8 : ℝ) • x) • g ((8 : ℝ) • x) :=
      (PiLp.volume_preserving_toLp (Fin n)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
        (fun x => symExp (-ℓ) ((8 : ℝ) • x) • g ((8 : ℝ) • x))
    rw [htoEuc,
      Measure.integral_comp_smul_of_nonneg volume (fun ζ => symExp (-ℓ) ζ • g ζ) (8 : ℝ)
        (hR := by norm_num),
      finrank_euclideanSpace_fin]
    have hscale : ((8 : ℝ) ^ n)⁻¹ = (8 : ℝ) ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    rw [hscale, symCoeff, ← integral_indicator (measurableSet_cube4 n)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    by_cases hζ_cube : ζ ∈ cube4 n
    · rw [Set.indicator_of_mem hζ_cube]
    · have hg0 : g ζ = 0 := by
        by_contra hne
        exact hζ_cube (closedBall_four_subset_cube4 n (hg_supp hne))
      simp [Set.indicator_of_notMem hζ_cube, hg0]
  -- Apply `UnitAddTorus.hasSum_mFourier_series_apply_of_summable` at `u = Q ((1/8) • ζ)`:
  have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff gTorus) :=
    Summable.of_norm (by simpa only [hcoeff_eq] using hg_sum)
  let y : Fin n → ℝ := fun i => ζ i / 8
  have hyK : y ∈ K := fun i _ => by
    have h := hζ i
    simp only [y, Set.mem_Icc]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h8y : (8 : ℝ) • WithLp.toLp 2 y = ζ := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, y]
    ring
  have hhas := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff
    (fun i => (y i : UnitAddCircle))
  have hval_u : gTorus (fun i => (y i : UnitAddCircle)) = g ζ := by
    change gTorusFun (fun i => (y i : UnitAddCircle)) = g ζ
    rw [hagree y hyK, h8y]
  rw [hval_u] at hhas
  refine hhas.congr_fun fun ℓ => ?_
  rw [hcoeff_eq ℓ, smul_eq_mul, mul_comm]
  congr 1
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, symExp]
  have hterm : ∀ i : Fin n,
      fourier (ℓ i) (y i : UnitAddCircle) =
        Complex.exp (2 * Real.pi * Complex.I * ((ℓ i : ℝ) * (ζ i) / 8 : ℝ)) := fun i => by
    rw [fourier_coe_apply]
    congr 1
    simp only [y]
    push_cast
    ring
  simp_rw [hterm, ← Complex.exp_sum]
  congr 1
  have hinner : inner ℝ (symFreqToEuc ℓ) ζ = ∑ i : Fin n, (ℓ i : ℝ) * ζ i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [symFreqToEuc, mul_comm]
  rw [hinner]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Banach-space-valued 8-periodic Fourier reconstruction on `[-4, 4]^n`:**
for any complete complex normed space `E`, any continuous `F : ℝⁿ → E` supported in
`closedBall 0 4` with `∑' ℓ, ‖symCoeff n F ℓ‖ < ∞`, and every `ζ ∈ [-4, 4]^n`,
`F ζ = ∑' ℓ, exp (2πi ⟨ℓ, ζ⟩ / 8) • symCoeff n F ℓ` (absolutely convergent). -/
theorem symCoeff_reconstruction {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : EuclideanSpace ℝ (Fin n) → E} (hF_cont : Continuous F)
    (hF_supp : Function.support F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4)
    (hF_sum : Summable (fun ℓ : Fin n → ℤ => ‖symCoeff n F ℓ‖))
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ cube4 n) :
    HasSum (fun ℓ : Fin n → ℤ => symExp ℓ ζ • symCoeff n F ℓ) (F ζ) ∧
      F ζ = ∑' ℓ : Fin n → ℤ, symExp ℓ ζ • symCoeff n F ℓ := by
  have hterm_sum : Summable (fun ℓ : Fin n → ℤ => symExp ℓ ζ • symCoeff n F ℓ) := by
    refine Summable.of_norm ?_
    simpa only [norm_smul, norm_symExp, one_mul] using hF_sum
  have hF_cpt : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 4) hF_supp
  have heq : F ζ = ∑' ℓ : Fin n → ℤ, symExp ℓ ζ • symCoeff n F ℓ := by
    by_contra hne
    obtain ⟨Λ, _, hΛ⟩ := exists_dual_vector ℂ
      (F ζ - ∑' ℓ : Fin n → ℤ, symExp ℓ ζ • symCoeff n F ℓ)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have hΛ_coeff : ∀ ℓ : Fin n → ℤ, Λ (symCoeff n F ℓ) = symCoeff n (Λ ∘ F) ℓ := by
      intro ℓ
      unfold symCoeff
      rw [← algebraMap_smul ℂ ((8 : ℝ) ^ (-(n : ℤ))), map_smul, algebraMap_smul]
      congr 1
      have hint : IntegrableOn (fun x => symExp (-ℓ) x • F x) (cube4 n) volume := by
        have hcont : Continuous (fun x => symExp (-ℓ) x • F x) :=
          (Continuous.cexp (by fun_prop)).smul hF_cont
        exact (hcont.integrable_of_hasCompactSupport hF_cpt.smul_left).integrableOn
      rw [← Λ.integral_comp_comm hint]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [Function.comp_apply, map_smul]
    have hΛ_sum : Summable (fun ℓ : Fin n → ℤ => ‖symCoeff n (Λ ∘ F) ℓ‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => ?_)
        (hF_sum.mul_left ‖Λ‖)
      rw [← hΛ_coeff ℓ]
      exact Λ.le_opNorm _
    have hΛ_supp : Function.support (Λ ∘ F) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4 := fun x hx =>
      hF_supp fun h0 => hx (by simp [Function.comp_apply, h0])
    have hscalar := symCoeff_reconstruction_complex (Λ.continuous.comp hF_cont) hΛ_supp hΛ_sum hζ
    have htsum_eq : Λ (∑' ℓ : Fin n → ℤ, symExp ℓ ζ • symCoeff n F ℓ) =
        ∑' ℓ : Fin n → ℤ, symExp ℓ ζ * symCoeff n (Λ ∘ F) ℓ := by
      rw [(Λ.hasSum hterm_sum.hasSum).tsum_eq.symm]
      congr 1
      funext ℓ
      rw [map_smul, hΛ_coeff ℓ, smul_eq_mul]
    have hEq : Λ (F ζ) = Λ (∑' ℓ : Fin n → ℤ, symExp ℓ ζ • symCoeff n F ℓ) := by
      rw [htsum_eq]
      exact hscalar.tsum_eq.symm
    rw [map_sub, hEq, sub_self] at hΛ
    have hpos : (0 : ℝ) < ‖F ζ - ∑' ℓ : Fin n → ℤ, symExp ℓ ζ • symCoeff n F ℓ‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hΛ.symm)
  exact ⟨heq ▸ hterm_sum.hasSum, heq⟩

end EightPeriodic

/-! ### Abstract symbol-class decay (`lem_elementary_symbol_abstract`) -/

section SymbolClass

private theorem norm_iteratedFDeriv_comp_smul_euc {n : ℕ} {r : ℝ} (hr : 0 < r) :
    ∀ (i : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)},
      ContDiffAt ℝ i f (r • x) →
      ‖iteratedFDeriv ℝ i (fun y => f (r • y)) x‖ = r ^ i * ‖iteratedFDeriv ℝ i f (r • x)‖
  | 0, _, _, _, f, x, _ => by simp [norm_iteratedFDeriv_zero]
  | i + 1, F, _, _, f, x, hf => by
    have hcont_smul : Continuous (fun y : EuclideanSpace ℝ (Fin n) => r • y) :=
      continuous_id.const_smul r
    have hev_cd : ∀ᶠ z in 𝓝 (r • x), ContDiffAt ℝ (i + 1) f z := hf.eventually (by simp)
    have hev_fderiv : fderiv ℝ (fun y => f (r • y)) =ᶠ[𝓝 x]
        fun y => r • fderiv ℝ f (r • y) := by
      filter_upwards [hcont_smul.continuousAt.preimage_mem_nhds hev_cd] with y hy
      have hy' : ContDiffAt ℝ (i + 1) f (r • y) := hy
      have hdiff : DifferentiableAt ℝ f (r • y) := hy'.differentiableAt (by simp)
      have hsmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => r • z)
          (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
        (hasFDerivAt_id y).const_smul r
      have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => f (r • z))
          ((fderiv ℝ f (r • y)).comp
            (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
        hdiff.hasFDerivAt.comp y hsmul
      rw [hcomp.fderiv]
      ext v
      simp
    have hfd_cd : ContDiffAt ℝ i (fderiv ℝ f) (r • x) :=
      hf.fderiv_right (by exact_mod_cast le_rfl)
    have hsmul_apply :
        iteratedFDeriv ℝ i (fun y => r • fderiv ℝ f (r • y)) x =
          r • iteratedFDeriv ℝ i (fun y => fderiv ℝ f (r • y)) x := by
      simpa only [Pi.smul_def] using iteratedFDeriv_const_smul_apply (a := r)
        (f := fun y => fderiv ℝ f (r • y))
        ((hfd_cd.comp x
          ((r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff.contDiffAt)).of_le
          le_rfl)
    have hih := norm_iteratedFDeriv_comp_smul_euc hr i hfd_cd
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      (hev_fderiv.iteratedFDeriv ℝ i).eq_of_nhds, hsmul_apply,
      norm_smul, Real.norm_of_nonneg hr.le, hih]
    ring

/-- Japanese bracket `⟨ξ⟩ = √(1 + ‖ξ‖²)` on `EuclideanSpace ℝ (Fin n)`. -/
def eucBracket {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (1 + ‖ξ‖ ^ 2)

theorem eucBracket_pos {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 < eucBracket ξ :=
  Real.sqrt_pos.mpr (by positivity)

/-- Abstract Banach-valued symbol-class hypothesis of order `m : ℝ` and regularity `N : ℕ`
on `j ≥ 2` and `‖ξ‖ ≥ 1/2`. -/
structure AbstractSymbolClass (n N : ℕ) (m : ℝ) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℤ → EuclideanSpace ℝ (Fin n) → E) (M : ℝ) : Prop where
  /-- The seminorm bound `M` is nonnegative. -/
  nonneg : 0 ≤ M
  /-- For every `j ≥ 2`, `a j` is `C^N` on the exterior open set `{‖ξ‖ > 1/4}`. -/
  smooth : ∀ j : ℤ, 2 ≤ j → ContDiffOn ℝ N (a j) {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  /-- Symbol derivative decay `⟨ξ⟩^{k - m} ‖D^k (a j) ξ‖ ≤ M` for `j ≥ 2`, `k ≤ N`, `‖ξ‖ ≥ 1/2`. -/
  deriv_bound : ∀ j : ℤ, 2 ≤ j → ∀ k ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin n),
    (1 / 2 : ℝ) ≤ ‖ξ‖ → (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k (a j) ξ‖ ≤ M

/-- A fixed `C^N` shell cutoff `ψ : ℝⁿ → ℂ` supported in `{1/2 ≤ ‖ζ‖ ≤ 4}` with derivative bound
`B`. -/
structure IsShellCutoff (n N : ℕ) (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (B : ℝ) : Prop where
  /-- The derivative bound `B` is nonnegative. -/
  nonneg : 0 ≤ B
  /-- `ψ` is `C^N` on `ℝⁿ`. -/
  smooth : ContDiff ℝ N ψ
  /-- `ψ` is supported in `{1/2 ≤ ‖ζ‖ ≤ 4}`. -/
  support_subset : Function.support ψ ⊆
    {ζ : EuclideanSpace ℝ (Fin n) | (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 4}
  /-- Every derivative of `ψ` up to order `N` is bounded by `B`. -/
  deriv_bound : ∀ k ≤ N, ∀ ζ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k ψ ζ‖ ≤ B

/-- Rescaled shell symbol `F_j(ζ) = 2^{-jm} • (ψ(ζ) • a j (2^j • ζ))`. -/
def rescaledShell {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℝ) (a : ℤ → EuclideanSpace ℝ (Fin n) → E) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (j : ℤ) (ζ : EuclideanSpace ℝ (Fin n)) : E :=
  ((2 : ℝ) ^ (-(j : ℝ) * m)) • (ψ ζ • a j (((2 : ℝ) ^ j) • ζ))

/-- Explicit uniform constant for `lem_elementary_symbol_abstract`. -/
def elemSymbolConst (n N : ℕ) (m B : ℝ) : ℝ :=
  symDecayConst n N * ((10 : ℝ) ^ N * (5 : ℝ) ^ |m| * B)

/-- **Abstract Elementary-Symbol Decomposition (`lem_elementary_symbol_abstract`, Lemma 4.2):**
for any Banach-valued symbol family `a` of order `m` and regularity `N` and any `C^N` shell cutoff
`ψ` supported in `{1/2 ≤ ‖ζ‖ ≤ 4}`, the 8-periodic coefficients
`c_{j,ℓ} := symCoeff n (rescaledShell m a ψ j) ℓ` satisfy:
1. Uniform rapid decay `⟨ℓ⟩^N ‖c_{j,ℓ}‖ ≤ C_{n,N,m,B} M` for all `j ≥ 2` and `ℓ ∈ ℤⁿ`;
2. Whenever `N ≥ n + 2` and `E` is complete, absolute summability and exact reconstruction
   `ψ ζ • a j (2^j • ζ) = 2^{jm} • ∑' ℓ, exp(2πi ⟨ℓ, ζ⟩ / 8) • c_{j,ℓ}` for all `j ≥ 2` and
   `ζ ∈ [-4, 4]^n`. -/
theorem lem_elementary_symbol_abstract {n N : ℕ} {m M B : ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a : ℤ → EuclideanSpace ℝ (Fin n) → E} {ψ : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : AbstractSymbolClass n N m a M) (hφ : IsShellCutoff n N ψ B) :
    (∀ j : ℤ, 2 ≤ j → ∀ ℓ : Fin n → ℤ,
      (symBracket ℓ) ^ N * ‖symCoeff n (rescaledShell m a ψ j) ℓ‖ ≤
        elemSymbolConst n N m B * M) ∧
    (n + 2 ≤ N → ∀ j : ℤ, 2 ≤ j →
      Summable (fun ℓ : Fin n → ℤ => ‖symCoeff n (rescaledShell m a ψ j) ℓ‖) ∧
      ∀ ζ ∈ cube4 n,
        ψ ζ • a j (((2 : ℝ) ^ j) • ζ) =
          ((2 : ℝ) ^ ((j : ℝ) * m)) •
            ∑' ℓ : Fin n → ℤ, symExp ℓ ζ • symCoeff n (rescaledShell m a ψ j) ℓ) := by
  have hshell : ∀ j : ℤ, 2 ≤ j →
      ContDiff ℝ N (rescaledShell m a ψ j) ∧
      (Function.support (rescaledShell m a ψ j) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4) ∧
      (∀ k ≤ N, ∀ ζ : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ k (rescaledShell m a ψ j) ζ‖ ≤
          ((10 : ℝ) ^ N * (5 : ℝ) ^ |m| * B) * M) := by
    intro j hj
    let r : ℝ := (2 : ℝ) ^ j
    have hr_pos : 0 < r := by positivity
    have hr_ge4 : (4 : ℝ) ≤ r := by
      have h2 : (2 : ℤ) ≤ j := hj
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) h2
    let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
    have hcomp_smooth : ContDiffOn ℝ N (fun ζ => a j (r • ζ)) U := by
      have hmaps : MapsTo S U U := by
        intro ζ hζ
        have hζ' : (1 / 4 : ℝ) < ‖ζ‖ := hζ
        change (1 / 4 : ℝ) < ‖r • ζ‖
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        nlinarith
      exact (ha.smooth j hj).comp S.contDiff.contDiffOn hmaps
    have hprod_smooth : ContDiff ℝ N (fun ζ => ψ ζ • a j (r • ζ)) := by
      rw [contDiff_iff_contDiffAt]
      intro ζ
      by_cases hζ : (1 / 4 : ℝ) < ‖ζ‖
      · have h1 : ContDiffAt ℝ N (fun y => a j (r • y)) ζ :=
          hcomp_smooth.contDiffAt (hU_open.mem_nhds hζ)
        exact hφ.smooth.contDiffAt.smul h1
      · have hopen : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 1 / 2} ∈ 𝓝 ζ :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds
            (show ‖ζ‖ < 1 / 2 by linarith [not_lt.mp hζ])
        have hev : (fun y => ψ y • a j (r • y)) =ᶠ[𝓝 ζ] 0 := by
          filter_upwards [hopen] with y hy
          have hφ0 : ψ y = 0 := by
            by_contra hne
            linarith [(hφ.support_subset hne).1, mem_ofPred_eq.mp hy]
          simp [hφ0]
        exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq hev
    have hF_smooth : ContDiff ℝ N (rescaledShell m a ψ j) := by
      have hfun : rescaledShell m a ψ j =
          fun ζ => ((2 : ℝ) ^ (-(j : ℝ) * m)) • (ψ ζ • a j (r • ζ)) := rfl
      rw [hfun]
      exact contDiff_const.smul hprod_smooth
    have hF_supp : Function.support (rescaledShell m a ψ j) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4 := by
      intro ζ hζ
      have hφ_ne : ψ ζ ≠ 0 := fun h0 => hζ (by simp [rescaledShell, h0])
      simpa [Metric.mem_closedBall, dist_zero_right] using (hφ.support_subset hφ_ne).2
    refine ⟨hF_smooth, hF_supp, fun k hk ζ => ?_⟩
    by_cases hζ : (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 4
    · have hζU : ζ ∈ U := by change (1 / 4 : ℝ) < ‖ζ‖; linarith [hζ.1]
      have hr_rpow : (2 : ℝ) ^ (-(j : ℝ) * m) = r ^ (-m) := by
        simp only [r]
        rw [← Real.rpow_intCast 2 j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have hsmul_f :
          iteratedFDeriv ℝ k (rescaledShell m a ψ j) ζ =
            ((2 : ℝ) ^ (-(j : ℝ) * m)) •
              iteratedFDeriv ℝ k (fun y => ψ y • a j (r • y)) ζ := by
        change iteratedFDeriv ℝ k
          (fun y => ((2 : ℝ) ^ (-(j : ℝ) * m)) • (ψ y • a j (r • y))) ζ = _
        exact iteratedFDeriv_const_smul_apply
          (a := (2 : ℝ) ^ (-(j : ℝ) * m)) (f := fun y => ψ y • a j (r • y))
          (hprod_smooth.contDiffAt.of_le (by exact_mod_cast hk))
      rw [hsmul_f, norm_smul, Real.norm_of_nonneg (by positivity), hr_rpow]
      have hbil :
          ‖iteratedFDerivWithin ℝ k (fun y => ψ y • a j (r • y)) U ζ‖ ≤
            ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i ψ U ζ‖ *
                ‖iteratedFDerivWithin ℝ (k - i) (fun y => a j (r • y)) U ζ‖ :=
        (ContinuousLinearMap.lsmul ℝ ℂ (E := E)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
          hφ.smooth.contDiffOn hcomp_smooth hU_open.uniqueDiffOn hζU (by exact_mod_cast hk)
          ContinuousLinearMap.opNorm_lsmul_le
      rw [iteratedFDerivWithin_of_isOpen k hU_open hζU] at hbil
      have ha_bd : ∀ t ≤ k,
          r ^ (-m) * ‖iteratedFDerivWithin ℝ t (fun y => a j (r • y)) U ζ‖ ≤
            (5 : ℝ) ^ (N + |m|) * M := by
        intro t ht
        have htN : t ≤ N := ht.trans hk
        rw [iteratedFDerivWithin_of_isOpen t hU_open hζU]
        have hrζ_norm : ‖r • ζ‖ = r * ‖ζ‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        have hrζ_ge : (1 / 2 : ℝ) ≤ ‖r • ζ‖ := by rw [hrζ_norm]; nlinarith [hζ.1]
        have hrζ_U : r • ζ ∈ U := by change (1 / 4 : ℝ) < ‖r • ζ‖; linarith
        have ha_at : ContDiffAt ℝ t (a j) (r • ζ) :=
          ((ha.smooth j hj).of_le (by exact_mod_cast htN)).contDiffAt (hU_open.mem_nhds hrζ_U)
        rw [norm_iteratedFDeriv_comp_smul_euc hr_pos t ha_at]
        have hbr_low : (1 / 2 : ℝ) * r ≤ eucBracket (r • ζ) := by
          have h1 : ‖r • ζ‖ ≤ eucBracket (r • ζ) := by
            refine le_trans ?_ (Real.sqrt_le_sqrt (by linarith : ‖r • ζ‖ ^ 2 ≤ 1 + ‖r • ζ‖ ^ 2))
            rw [Real.sqrt_sq (norm_nonneg _)]
          nlinarith [hrζ_norm, hζ.1, hr_pos]
        have hbr_hi : eucBracket (r • ζ) ≤ 5 * r := by
          rw [eucBracket]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [hrζ_norm, mul_pow]
          have hζsq : ‖ζ‖ ^ 2 ≤ 16 := by nlinarith [hζ.2, norm_nonneg ζ]
          nlinarith [sq_nonneg r]
        let α : ℝ := m - (t : ℝ)
        have hα_abs : |α| ≤ (N : ℝ) + |m| := by
          have ht_le : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htN
          have htri : |m - (t : ℝ)| ≤ |m| + (t : ℝ) := by simpa using abs_sub_le m 0 (t : ℝ)
          exact htri.trans (by linarith)
        have hratio_bd : (eucBracket (r • ζ) / r) ^ α ≤ (5 : ℝ) ^ ((N : ℝ) + |m|) := by
          have hq_pos : 0 < eucBracket (r • ζ) / r := div_pos (eucBracket_pos _) hr_pos
          have hq_lo : (1 / 2 : ℝ) ≤ eucBracket (r • ζ) / r :=
            (le_div_iff₀ hr_pos).mpr hbr_low
          have hq_hi : eucBracket (r • ζ) / r ≤ 5 :=
            (div_le_iff₀ hr_pos).mpr hbr_hi
          have h1 : (eucBracket (r • ζ) / r) ^ α ≤ (5 : ℝ) ^ |α| := by
            by_cases hα0 : 0 ≤ α
            · rw [abs_of_nonneg hα0]
              exact Real.rpow_le_rpow hq_pos.le hq_hi hα0
            · have hαneg : 0 ≤ -α := by linarith
              have hα_lhs :
                  (eucBracket (r • ζ) / r) ^ α = ((eucBracket (r • ζ) / r)⁻¹) ^ (-α) := by
                rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le, neg_neg]
              rw [abs_of_neg (not_le.mp hα0), hα_lhs]
              have hinv : (eucBracket (r • ζ) / r)⁻¹ ≤ 5 := by
                have h2 : (eucBracket (r • ζ) / r)⁻¹ ≤ 2 := by
                  rw [inv_le_comm₀ hq_pos two_pos]
                  linarith
                linarith
              exact Real.rpow_le_rpow (inv_nonneg.mpr hq_pos.le) hinv hαneg
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_abs)
        have hpow_comb : r ^ (-m) * r ^ t * (eucBracket (r • ζ)) ^ α =
            (eucBracket (r • ζ) / r) ^ α := by
          rw [Real.div_rpow (eucBracket_pos _).le hr_pos.le, ← Real.rpow_natCast r t,
            ← Real.rpow_add hr_pos, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le,
            mul_comm ((eucBracket (r • ζ)) ^ α)]
          congr 2
          simp only [α]
          ring
        have hsym := ha.deriv_bound j hj t htN (r • ζ) hrζ_ge
        have hbr_cancel : (eucBracket (r • ζ)) ^ α * (eucBracket (r • ζ)) ^ ((t : ℝ) - m) = 1 := by
          rw [← Real.rpow_add (eucBracket_pos _)]
          simp only [α, show m - (t : ℝ) + ((t : ℝ) - m) = 0 by ring, Real.rpow_zero]
        have hD_le : ‖iteratedFDeriv ℝ t (a j) (r • ζ)‖ ≤ (eucBracket (r • ζ)) ^ α * M := by
          calc
            ‖iteratedFDeriv ℝ t (a j) (r • ζ)‖
              = (eucBracket (r • ζ)) ^ α *
                  ((eucBracket (r • ζ)) ^ ((t : ℝ) - m) * ‖iteratedFDeriv ℝ t (a j) (r • ζ)‖) := by
                rw [← mul_assoc, hbr_cancel, one_mul]
            _ ≤ (eucBracket (r • ζ)) ^ α * M :=
                mul_le_mul_of_nonneg_left hsym (Real.rpow_nonneg (eucBracket_pos _).le _)
        calc
          r ^ (-m) * (r ^ t * ‖iteratedFDeriv ℝ t (a j) (r • ζ)‖)
            ≤ r ^ (-m) * (r ^ t * ((eucBracket (r • ζ)) ^ α * M)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_le (by positivity))
                (Real.rpow_nonneg hr_pos.le _)
          _ = (r ^ (-m) * r ^ t * (eucBracket (r • ζ)) ^ α) * M := by ring
          _ = (eucBracket (r • ζ) / r) ^ α * M := by rw [hpow_comb]
          _ ≤ (5 : ℝ) ^ ((N : ℝ) + |m|) * M :=
              mul_le_mul_of_nonneg_right hratio_bd ha.nonneg
      calc
        r ^ (-m) * ‖iteratedFDeriv ℝ k (fun y => ψ y • a j (r • y)) ζ‖
          ≤ r ^ (-m) * ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i ψ U ζ‖ *
                ‖iteratedFDerivWithin ℝ (k - i) (fun y => a j (r • y)) U ζ‖ :=
            mul_le_mul_of_nonneg_left hbil (Real.rpow_nonneg hr_pos.le _)
        _ = ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i ψ U ζ‖ *
                (r ^ (-m) * ‖iteratedFDerivWithin ℝ (k - i) (fun y => a j (r • y)) U ζ‖) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * B * ((5 : ℝ) ^ ((N : ℝ) + |m|) * M) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [iteratedFDerivWithin_of_isOpen i hU_open hζU]
            have hφ_bd := hφ.deriv_bound i (hik.trans hk) ζ
            have ha_i := ha_bd (k - i) (Nat.sub_le k i)
            refine mul_le_mul (mul_le_mul_of_nonneg_left hφ_bd (Nat.cast_nonneg _))
              ha_i (by positivity) (by positivity [hφ.nonneg])
        _ = (2 : ℝ) ^ k * (B * ((5 : ℝ) ^ ((N : ℝ) + |m|) * M)) := by
            have hbin : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [← hbin, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (2 : ℝ) ^ N * (B * ((5 : ℝ) ^ ((N : ℝ) + |m|) * M)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
              (by positivity [ha.nonneg, hφ.nonneg])
        _ = ((10 : ℝ) ^ N * (5 : ℝ) ^ |m| * B) * M := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 5), Real.rpow_natCast,
              show (10 : ℝ) = 2 * 5 by norm_num, mul_pow]
            ring
    · have hnotin : ‖ζ‖ < 1 / 2 ∨ 4 < ‖ζ‖ := by
        by_contra h
        push Not at h
        exact hζ h
      have hopen : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 1 / 2 ∨ 4 < ‖y‖} ∈ 𝓝 ζ :=
        ((isOpen_lt continuous_norm continuous_const).union
          (isOpen_lt continuous_const continuous_norm)).mem_nhds hnotin
      have hev : rescaledShell m a ψ j =ᶠ[𝓝 ζ] 0 := by
        filter_upwards [hopen] with y hy
        have hφ0 : ψ y = 0 := by
          by_contra hne
          have h := hφ.support_subset hne
          rcases hy with h1 | h2 <;> linarith [h.1, h.2]
        simp [rescaledShell, hφ0]
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      have h0 : ‖iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → E) ζ‖ = 0 := by
        rcases k with _ | k'
        · simp
        · change ‖iteratedFDeriv ℝ (k' + 1) (fun _ => (0 : E)) ζ‖ = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
      rw [h0]
      positivity [ha.nonneg, hφ.nonneg]
  refine ⟨fun j hj ℓ => ?_, fun hN j hj => ?_⟩
  · rcases hshell j hj with ⟨hsm, hsupp, hbd⟩
    have hdec := symCoeff_decay (M := ((10 : ℝ) ^ N * (5 : ℝ) ^ |m| * B) * M)
      hsm hsupp hbd ℓ
    simpa [elemSymbolConst, mul_assoc] using hdec
  · rcases hshell j hj with ⟨hsm, hsupp, hbd⟩
    have hsum := summable_norm_symCoeff (by omega : n < N) hsm hsupp hbd
    refine ⟨hsum, fun ζ hζ => ?_⟩
    have hrec := (symCoeff_reconstruction hsm.continuous hsupp hsum hζ).2
    have hcancel :
        ((2 : ℝ) ^ ((j : ℝ) * m)) • rescaledShell m a ψ j ζ =
          ψ ζ • a j (((2 : ℝ) ^ j) • ζ) := by
      unfold rescaledShell
      rw [smul_smul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have h0 : (j : ℝ) * m + -(j : ℝ) * m = 0 := by ring
      rw [h0, Real.rpow_zero, one_smul]
    rw [← hcancel, hrec]

end SymbolClass

/-! ### Pure-translation expansion for trigonometric polynomials on `UnitAddTorus (Fin n)` -/

section TorusTranslation

/-- Torus translation vector `2^{-j} ℓ / 8` in `UnitAddTorus (Fin n)`. -/
def shiftTorus {n : ℕ} (j : ℤ) (ℓ : Fin n → ℤ) : UnitAddTorus (Fin n) :=
  fun i => (((2 : ℝ) ^ (-j) * (ℓ i : ℝ) / 8 : ℝ) : UnitAddCircle)

/-- Finite trigonometric polynomial `v(x) = ∑_{k ∈ S} vHat k * mFourier k x` on `𝕋ⁿ`. -/
def trigPoly {n : ℕ} (S : Finset (Fin n → ℤ)) (vHat : (Fin n → ℤ) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑ k ∈ S, vHat k * UnitAddTorus.mFourier k x

/-- Finite-frequency symbol operator `Op(b)(v)(x) = ∑_{k ∈ S} b(x, k) * vHat k * mFourier k x`. -/
def opTrigPoly {n : ℕ} (S : Finset (Fin n → ℤ))
    (b : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (vHat : (Fin n → ℤ) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑ k ∈ S, b x k * vHat k * UnitAddTorus.mFourier k x

theorem symExp_mul_mFourier {n : ℕ} (j : ℤ) (ℓ k : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) * UnitAddTorus.mFourier k x =
      UnitAddTorus.mFourier k (x + shiftTorus j ℓ) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  have hadd : ∀ i : Fin n,
      fourier (k i) ((x + shiftTorus j ℓ) i) =
        fourier (k i) (x i) * fourier (k i) (shiftTorus j ℓ i) := fun i => by
    change fourier (k i) (x i + shiftTorus j ℓ i) = _
    simp_rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  simp_rw [hadd, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  have hshift : ∀ i : Fin n,
      fourier (k i) (shiftTorus j ℓ i) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((k i : ℝ) * ((2 : ℝ) ^ (-j) * (ℓ i : ℝ)) / 8 : ℝ) : ℂ)) := fun i => by
    simp only [shiftTorus, fourier_coe_apply]
    congr 1
    push_cast
    ring
  simp_rw [hshift, ← Complex.exp_sum, symExp]
  congr 1
  have hinner : inner ℝ (symFreqToEuc ℓ) (((2 : ℝ) ^ (-j)) • symFreqToEuc k) =
      ∑ i : Fin n, (k i : ℝ) * ((2 : ℝ) ^ (-j) * (ℓ i : ℝ)) := by
    rw [inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [symFreqToEuc]
    ring
  rw [hinner]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Exact pure-translation expansion for `Op(b)(v)` on `UnitAddTorus (Fin n)`:**
if `b x k = 2^{jm} * ∑' ℓ, symExp ℓ (2^{-j} • k) * c ℓ x` for every `k ∈ S` with
`∑' ℓ, ‖c ℓ x‖ < ∞`, then
`opTrigPoly S b vHat x = 2^{jm} * ∑' ℓ, c ℓ x * trigPoly S vHat (x + shiftTorus j ℓ)`
with an absolutely summable series over `ℓ ∈ ℤⁿ`. -/
theorem opTrigPoly_eq_tsum_translate {n : ℕ} (S : Finset (Fin n → ℤ))
    {b : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ}
    {c : (Fin n → ℤ) → UnitAddTorus (Fin n) → ℂ}
    (vHat : (Fin n → ℤ) → ℂ) {j : ℤ} {m : ℝ} {x : UnitAddTorus (Fin n)}
    (hc_sum : Summable (fun ℓ : Fin n → ℤ => ‖c ℓ x‖))
    (hb : ∀ k ∈ S,
      b x k = ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
        ∑' ℓ : Fin n → ℤ, symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) * c ℓ x) :
    Summable (fun ℓ : Fin n → ℤ => ‖c ℓ x * trigPoly S vHat (x + shiftTorus j ℓ)‖) ∧
      opTrigPoly S b vHat x =
        ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
          ∑' ℓ : Fin n → ℤ, c ℓ x * trigPoly S vHat (x + shiftTorus j ℓ) := by
  let Mv : ℝ := ∑ k ∈ S, ‖vHat k‖
  have htrig_bd : ∀ y : UnitAddTorus (Fin n), ‖trigPoly S vHat y‖ ≤ Mv := by
    intro y
    calc
      ‖∑ k ∈ S, vHat k * UnitAddTorus.mFourier k y‖
        ≤ ∑ k ∈ S, ‖vHat k * UnitAddTorus.mFourier k y‖ := norm_sum_le _ _
      _ = ∑ k ∈ S, ‖vHat k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul]
          have h1 : ‖UnitAddTorus.mFourier k y‖ = 1 := by
            simp [UnitAddTorus.mFourier, fourier_apply]
          rw [h1, mul_one]
  have hsum_trans :
      Summable (fun ℓ : Fin n → ℤ => ‖c ℓ x * trigPoly S vHat (x + shiftTorus j ℓ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => ?_)
      (hc_sum.mul_right Mv)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (htrig_bd _) (norm_nonneg _)
  have hterm_sum : ∀ k ∈ S,
      Summable (fun ℓ : Fin n → ℤ =>
        symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) * c ℓ x *
          vHat k * UnitAddTorus.mFourier k x) := by
    intro k _
    refine Summable.of_norm ?_
    have hnorm : ∀ ℓ : Fin n → ℤ,
        ‖symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) * c ℓ x *
            vHat k * UnitAddTorus.mFourier k x‖ =
          ‖c ℓ x‖ * ‖vHat k‖ := fun ℓ => by
      have h1 : ‖UnitAddTorus.mFourier k x‖ = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [norm_mul, norm_mul, norm_mul, norm_symExp, one_mul, h1, mul_one]
    simp_rw [hnorm]
    exact hc_sum.mul_right _
  refine ⟨hsum_trans, ?_⟩
  unfold opTrigPoly
  have hstep1 :
      ∑ k ∈ S, b x k * vHat k * UnitAddTorus.mFourier k x =
        ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
          ∑ k ∈ S, ∑' ℓ : Fin n → ℤ,
            symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) * c ℓ x *
              vHat k * UnitAddTorus.mFourier k x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hb k hk, mul_assoc, mul_assoc, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun ℓ => by ring
  rw [hstep1]
  congr 1
  rw [← Summable.tsum_finsetSum hterm_sum]
  refine tsum_congr fun ℓ => ?_
  unfold trigPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← symExp_mul_mFourier j ℓ k x]
  ring

/-- Translation on `UnitAddTorus (Fin n)` is an exact `eLpNorm` isometry for every `p : ℝ≥0∞`. -/
theorem eLpNorm_translate_unitAddTorus {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume : Measure (UnitAddTorus (Fin n))))
    (h : UnitAddTorus (Fin n)) (p : ℝ≥0∞) :
    eLpNorm (fun x => f (x + h)) p (volume : Measure (UnitAddTorus (Fin n))) =
      eLpNorm f p (volume : Measure (UnitAddTorus (Fin n))) := by
  have hmp : MeasurePreserving (fun x : UnitAddTorus (Fin n) => x + h)
      (volume : Measure (UnitAddTorus (Fin n))) (volume : Measure (UnitAddTorus (Fin n))) :=
    measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin n))) h
  exact eLpNorm_comp_measurePreserving hf hmp

end TorusTranslation

end BotgeAnalysis3Lean.Paradifferential
