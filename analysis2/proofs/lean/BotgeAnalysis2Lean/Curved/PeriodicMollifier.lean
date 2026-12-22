/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.PeriodicBump
public import BotgeAnalysis2Lean.Curved.MetricAlgebra

/-!
# Periodic Friedrichs mollifier and uniform commutator bound

Builds the multivariate periodic Friedrichs mollifier on top of `Curved/PeriodicBump.lean`:

* `mollifierKer n ε hε : SmoothPeriodic n` (`0 < ε ≤ 1/2`), nonnegative, even, and supported
  within `ε / 2` of `ℤⁿ`.
* `mollifierCoeff n ε m : ℂ`, product of 1D Fourier coefficients, with `‖c_m(ε)‖ ≤ 1`,
  Hermitian symmetry `c_{-m} = conj c_m`, `|2π m_j| ‖c_m‖ ≤ bumpDerivL1 / ε`, and
  `c_m(1 / (2(k+1))) → 1`.
* `mollifyCLM n ε hε : SobolevScalar n 0 →L[ℝ] SobolevScalar n 1`, with uniform `L²` contraction
  and strong `L²` convergence to the identity as `ε → 0⁺`.
* `schur_l2_bound`, `mollifierKer_partialDeriv_L1`, `conv_coeff_eq`,
  `partialDeriv_mollifierKer_coeff`, and the uniform scalar Friedrichs commutator lemma
  `friedrichs_commutator_bound`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators ENNReal
open Filter Topology MeasureTheory

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Flat

private theorem torusProj_surjective (n : ℕ) :
    Function.Surjective (torusProj n) := fun t => by
  have hcoord : ∀ i : Fin n, ∃ r : ℝ, (r : UnitAddCircle) = t i :=
    fun i => QuotientAddGroup.mk_surjective (t i)
  choose x hx using hcoord
  exact ⟨x, funext hx⟩

private theorem norm_mFourier_eq_one {n : ℕ} (m : Freq n) (t : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier m t‖ = 1 := by
  obtain ⟨x, rfl⟩ := torusProj_surjective n t
  rw [mFourier_torusProj, torusChar, torusCharLin_apply]
  have harg : (∑ j : Fin n, ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (x j : ℂ)) =
      ((∑ j : Fin n, 2 * Real.pi * (m j : ℝ) * x j : ℝ) : ℂ) * Complex.I := by
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem torus_l2_norm_sq_eq_integral {n : ℕ} (w : Lp ℝ 2 (torusMeasure n)) :
    ‖w‖ ^ 2 = ∫ s, (w s) ^ 2 ∂(torusMeasure n) := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℝ) w w
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp [pow_two]

/-! ### Part 1: Multivariate periodic Friedrichs mollifier -/

/-- Tensor-product smooth periodic Friedrichs mollifier kernel `ρ_ε(x) = ∏_i ρ_ε^{(1)}(x_i)`. -/
def mollifierKer (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) : SmoothPeriodic n where
  toFun x := ∏ i : Fin n, mollifier1D ε (x i)
  smooth := contDiff_finset_prod Finset.univ fun i _ =>
    (mollifier1D_contDiff hε).comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
  periodic x k := Finset.prod_congr rfl fun i _ => mollifier1D_periodic ε (x i) (k i)

theorem mollifierKer_nonneg (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Fin n → ℝ) :
    0 ≤ mollifierKer n ε hε x := by
  change 0 ≤ ∏ i : Fin n, mollifier1D ε (x i)
  exact Finset.prod_nonneg fun i _ => mollifier1D_nonneg hε.1 (x i)

theorem mollifierKer_even (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Fin n → ℝ) :
    mollifierKer n ε hε (-x) = mollifierKer n ε hε x := by
  change (∏ i : Fin n, mollifier1D ε ((-x) i)) = ∏ i : Fin n, mollifier1D ε (x i)
  exact Finset.prod_congr rfl fun i _ => mollifier1D_even hε (x i)

theorem mollifierKer_support (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) {x : Fin n → ℝ}
    (hx : mollifierKer n ε hε x ≠ 0) :
    ∃ k : Freq n, ∀ i : Fin n, |x i - (k i : ℝ)| < ε / 2 := by
  have hi : ∀ i : Fin n, ∃ k : ℤ, |x i - (k : ℝ)| < ε / 2 := fun i =>
    mollifier1D_support hε fun h0 =>
      hx (Finset.prod_eq_zero (f := fun j : Fin n => mollifier1D ε (x j)) (Finset.mem_univ i) h0)
  choose k hk using hi
  exact ⟨k, hk⟩

/-- Multivariate Fourier multiplier `c_m(ε) = ∏_i mollifier1DCoeff ε (m i)`. -/
def mollifierCoeff (n : ℕ) (ε : ℝ) (m : Freq n) : ℂ :=
  ∏ i : Fin n, mollifier1DCoeff ε (m i)

theorem mollifierCoeff_norm_le_one (n : ℕ) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) (m : Freq n) :
    ‖mollifierCoeff n ε m‖ ≤ 1 := by
  dsimp only [mollifierCoeff]
  rw [norm_prod]
  calc ∏ i : Fin n, ‖mollifier1DCoeff ε (m i)‖
      ≤ ∏ _i : Fin n, (1 : ℝ) :=
        prod_le_prod_nonneg (fun i _ => norm_nonneg _)
          (fun i _ => mollifier1DCoeff_norm_le_one hε _)
    _ = 1 := Finset.prod_const_one

theorem mollifierCoeff_neg (n : ℕ) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) (m : Freq n) :
    mollifierCoeff n ε (-m) = starRingEnd ℂ (mollifierCoeff n ε m) := by
  dsimp only [mollifierCoeff]
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hcont : Continuous (mollifier1D ε) := (mollifier1D_contDiff hε).continuous
  have hint : IntervalIntegrable (fun t : ℝ =>
      (mollifier1D ε t : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ))))
      volume (-1 / 2) (1 / 2) := by
    have hce : Continuous (fun t : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    exact ((Complex.continuous_ofReal.comp hcont).mul hce).intervalIntegrable _ _
  dsimp only [Pi.neg_apply, mollifier1DCoeff]
  rw [show starRingEnd ℂ (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (mollifier1D ε t : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ)))) =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        starRingEnd ℂ ((mollifier1D ε t : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ)))) from
    (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  rw [map_neg, map_mul, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]
  have hcm : starRingEnd ℂ (m i : ℂ) = (m i : ℂ) := by
    rw [show (m i : ℂ) = ((m i : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [hcm]; ring

theorem mollifierCoeff_freq_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (m : Freq n) (j : Fin n) :
    |2 * Real.pi * (m j : ℝ)| * ‖mollifierCoeff n ε m‖ ≤ bumpDerivL1 / ε := by
  dsimp only [mollifierCoeff]
  rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
  calc |2 * Real.pi * (m j : ℝ)| * ‖mollifier1DCoeff ε (m j)‖ *
          ∏ i ∈ Finset.univ.erase j, ‖mollifier1DCoeff ε (m i)‖
      ≤ (bumpDerivL1 / ε) * ∏ _i ∈ Finset.univ.erase j, (1 : ℝ) :=
        mul_le_mul (mollifier1DCoeff_freq_bound hε (m j))
          (prod_le_prod_nonneg (fun i _ => norm_nonneg _)
            (fun i _ => mollifier1DCoeff_norm_le_one hε _))
          (Finset.prod_nonneg fun i _ => norm_nonneg _)
          (div_nonneg bumpDerivL1_nonneg hε.1.le)
    _ = bumpDerivL1 / ε := by simp

theorem mollifierCoeff_tendsto_one (n : ℕ) (m : Freq n) :
    Tendsto (fun k : ℕ => mollifierCoeff n (1 / (2 * (k + 1 : ℝ))) m) atTop (𝓝 1) := by
  dsimp only [mollifierCoeff]
  have h1 : ∀ i : Fin n,
      Tendsto (fun k : ℕ => mollifier1DCoeff (1 / (2 * (k + 1 : ℝ))) (m i)) atTop (𝓝 1) :=
    fun i => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun k : ℕ => 2 * Real.pi * |(m i : ℝ)| * (1 / (2 * (k + 1 : ℝ))))
      (fun _ => norm_nonneg _) (fun k => ?_) ?_
    · have hε : 0 < 1 / (2 * (k + 1 : ℝ)) ∧ 1 / (2 * (k + 1 : ℝ)) ≤ 1 / 2 :=
        ⟨by positivity, by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) k]⟩
      exact mollifier1DCoeff_sub_one_le hε (m i)
    · have h0 : Tendsto (fun k : ℕ => 1 / (2 * (k + 1 : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hmul : Tendsto (fun k : ℕ =>
          2 * Real.pi * |(m i : ℝ)| * (1 / (2 * (k + 1 : ℝ)))) atTop
          (𝓝 (2 * Real.pi * |(m i : ℝ)| * 0)) := h0.const_mul _
      simpa [mul_zero] using hmul
  have hprod_tend : ∀ s : Finset (Fin n),
      Tendsto (fun k : ℕ => ∏ i ∈ s, mollifier1DCoeff (1 / (2 * (k + 1 : ℝ))) (m i))
        atTop (𝓝 1) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      simpa using (h1 a).mul ih
  exact hprod_tend Finset.univ

/-- Bounded periodic Friedrichs mollifier `J_ε : H⁰(𝕋ⁿ) →L[ℝ] H¹(𝕋ⁿ)`. -/
def mollifyCLM (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) :
    SobolevScalar n 0 →L[ℝ] SobolevScalar n 1 :=
  let C : ℝ := Real.sqrt (1 + (n : ℝ) * (bumpDerivL1 / ε) ^ 2)
  have hpt : ∀ (u : SobolevScalar n 0) (m : Freq n),
      (sobolevWeight 1 m) ^ 2 * ‖mollifierCoeff n ε m * u.coeff m‖ ^ 2 ≤
        C ^ 2 * ((sobolevWeight 0 m) ^ 2 * ‖u.coeff m‖ ^ 2) := fun u m => by
    have hC2 : C ^ 2 = 1 + (n : ℝ) * (bumpDerivL1 / ε) ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [hC2, norm_mul, mul_pow, sobolevWeight_one_sq, sobolevWeight_zero, one_pow, one_mul,
      freqBracketSq, freqNormSq]
    have h1 : ‖mollifierCoeff n ε m‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (mollifierCoeff_norm_le_one n hε m) 2
    have hj : ∀ j : Fin n,
        (2 * Real.pi * (m j : ℝ)) ^ 2 * ‖mollifierCoeff n ε m‖ ^ 2 ≤ (bumpDerivL1 / ε) ^ 2 :=
      fun j => by
      have hsq := pow_le_pow_left₀ (by positivity) (mollifierCoeff_freq_bound n hε m j) 2
      simpa [mul_pow, sq_abs] using hsq
    have hsum : (2 * Real.pi) ^ 2 * (∑ j : Fin n, (m j : ℝ) ^ 2) *
        ‖mollifierCoeff n ε m‖ ^ 2 ≤ (n : ℝ) * (bumpDerivL1 / ε) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      calc ∑ j : Fin n, (2 * Real.pi) ^ 2 * (m j : ℝ) ^ 2 * ‖mollifierCoeff n ε m‖ ^ 2
          = ∑ j : Fin n, (2 * Real.pi * (m j : ℝ)) ^ 2 * ‖mollifierCoeff n ε m‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ _j : Fin n, (bumpDerivL1 / ε) ^ 2 := Finset.sum_le_sum fun j _ => hj j
        _ = (n : ℝ) * (bumpDerivL1 / ε) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hwt : (1 + (2 * Real.pi) ^ 2 * ∑ j : Fin n, (m j : ℝ) ^ 2) *
        ‖mollifierCoeff n ε m‖ ^ 2 ≤ 1 + (n : ℝ) * (bumpDerivL1 / ε) ^ 2 := by
      rw [add_mul, one_mul]; exact add_le_add h1 hsum
    nlinarith [sq_nonneg ‖u.coeff m‖]
  have hmem : ∀ u : SobolevScalar n 0,
      Memℓp (fun m => (sobolevWeight 1 m : ℂ) * (mollifierCoeff n ε m * u.coeff m)) 2 := fun u => by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      ((SobolevScalar.summable_weighted_norm_sq u).mul_left (C ^ 2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeight_pos 1 m).le, mul_pow]
    simpa [norm_mul, mul_pow] using hpt u m
  LinearMap.mkContinuous
    { toFun := fun u =>
        { coeff := fun m => mollifierCoeff n ε m * u.coeff m
          herm := fun m => by rw [mollifierCoeff_neg n hε m, u.herm m, map_mul]
          memℓp := hmem u }
      map_add' := fun _ _ => by ext m; simp [mul_add]
      map_smul' := fun _ _ => by ext m; simp; ring }
    C fun u => by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
      rw [SobolevScalar.norm_sq_eq_tsum, mul_pow, SobolevScalar.norm_sq_eq_tsum, ← tsum_mul_left]
      exact (SobolevScalar.summable_weighted_norm_sq _).tsum_le_tsum (fun m => hpt u m)
        ((SobolevScalar.summable_weighted_norm_sq u).mul_left (C ^ 2))

theorem mollifyCLM_coeff (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (u : SobolevScalar n 0) (m : Freq n) :
    (mollifyCLM n ε hε u).coeff m = mollifierCoeff n ε m * u.coeff m := rfl

theorem mollifyCLM_L2_norm_le (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (u : SobolevScalar n 0) :
    ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mollifyCLM n ε hε u)‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
  refine (SobolevScalar.summable_weighted_norm_sq _).tsum_le_tsum (fun m => ?_)
    (SobolevScalar.summable_weighted_norm_sq u)
  rw [sobolevEmbed_coeff, mollifyCLM_coeff, sobolevWeight_zero, one_pow, one_mul, one_mul,
    norm_mul, mul_pow]
  have h1 : ‖mollifierCoeff n ε m‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (mollifierCoeff_norm_le_one n hε m) 2
  nlinarith [sq_nonneg ‖u.coeff m‖]

theorem mollifyCLM_L2_tendsto_self (n : ℕ) (u : SobolevScalar n 0) :
    Tendsto (fun k : ℕ =>
      sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
        (mollifyCLM n (1 / (2 * (k + 1 : ℝ)))
          ⟨by positivity, by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [Nat.cast_nonneg (α := ℝ) k]⟩ u))
      atTop (𝓝 u) := by
  let ε : ℕ → ℝ := fun k => 1 / (2 * (k + 1 : ℝ))
  let hε : ∀ k, 0 < ε k ∧ ε k ≤ 1 / 2 := fun k =>
    ⟨by positivity, by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hsum := SobolevScalar.summable_weighted_norm_sq u
  have hfin : ∃ s : Finset (Freq n),
      ∑' m : Freq n, (sobolevWeight 0 m) ^ 2 * ‖u.coeff m‖ ^ 2 -
        ∑ m ∈ s, (sobolevWeight 0 m) ^ 2 * ‖u.coeff m‖ ^ 2 < δ ^ 2 / 8 := by
    obtain ⟨s, hs⟩ := ((tendsto_order.mp hsum.hasSum).1
      ((∑' m : Freq n, (sobolevWeight 0 m) ^ 2 * ‖u.coeff m‖ ^ 2) - δ ^ 2 / 8)
      (by linarith [sq_pos_of_pos hδ])).exists
    exact ⟨s, by linarith⟩
  obtain ⟨s, hs⟩ := hfin
  let N : ℕ := s.sup fun m => (Finset.univ.sup fun i : Fin n => (m i).natAbs)
  have hsub : s ⊆ freqBox n N := fun m hm => by
    rw [freqBox, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : (m i).natAbs ≤ N :=
      (Finset.le_sup (f := fun j : Fin n => (m j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun r : Freq n => Finset.univ.sup fun j => (r j).natAbs) hm)
    omega
  have htail_N : ∑' m : {m : Freq n // m ∉ freqBox n N},
      (sobolevWeight 0 m.1) ^ 2 * ‖u.coeff m.1‖ ^ 2 < δ ^ 2 / 8 := by
    have hle_sum : ∑ m ∈ s, (sobolevWeight 0 m) ^ 2 * ‖u.coeff m‖ ^ 2 ≤
        ∑ m ∈ freqBox n N, (sobolevWeight 0 m) ^ 2 * ‖u.coeff m‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hsplit : ∑' m : Freq n, (sobolevWeight 0 m) ^ 2 * ‖u.coeff m‖ ^ 2 =
        (∑ m ∈ freqBox n N, (sobolevWeight 0 m) ^ 2 * ‖u.coeff m‖ ^ 2) +
        (∑' m : {m : Freq n // m ∉ freqBox n N},
          (sobolevWeight 0 m.1) ^ 2 * ‖u.coeff m.1‖ ^ 2) := by
      have h1' := hsum.tsum_subtype_add_tsum_subtype_compl (s := (freqBox n N : Set (Freq n)))
      rw [tsum_fintype] at h1'
      have hcoe : (∑ b : (freqBox n N : Set (Freq n)),
          (sobolevWeight 0 b.1) ^ 2 * ‖u.coeff b.1‖ ^ 2) =
          ∑ m ∈ freqBox n N, (sobolevWeight 0 m) ^ 2 * ‖u.coeff m‖ ^ 2 := by
        rw [← Finset.sum_coe_sort (freqBox n N)]
        exact rfl
      rw [hcoe] at h1'
      exact h1'.symm
    linarith
  have hfin_tend : Tendsto (fun k : ℕ =>
      ∑ m ∈ freqBox n N, ‖(mollifierCoeff n (ε k) m - 1) * u.coeff m‖ ^ 2) atTop (𝓝 0) := by
    have h0 : ∀ m : Freq n,
        Tendsto (fun k : ℕ => ‖(mollifierCoeff n (ε k) m - 1) * u.coeff m‖ ^ 2) atTop (𝓝 0) :=
      fun m => by
      have hm := (mollifierCoeff_tendsto_one n m).sub_const 1
      simpa [ε] using ((hm.mul_const (u.coeff m)).norm).pow 2
    have hsum_t : ∀ t : Finset (Freq n),
        Tendsto (fun k : ℕ =>
          ∑ m ∈ t, ‖(mollifierCoeff n (ε k) m - 1) * u.coeff m‖ ^ 2) atTop (𝓝 0) := fun t => by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (h0 a).add ih
    exact hsum_t (freqBox n N)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hfin_tend) (δ ^ 2 / 2) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mollifyCLM n (ε k) (hε k) u) - u‖ ^ 2 <
      δ ^ 2 := by
    rw [SobolevScalar.norm_sq_eq_tsum]
    have hdiff_s := SobolevScalar.summable_weighted_norm_sq
      (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mollifyCLM n (ε k) (hε k) u) - u)
    have hsplit := hdiff_s.tsum_subtype_add_tsum_subtype_compl (s := (freqBox n N : Set (Freq n)))
    have hsum_eq : ∑' m : Freq n,
        (sobolevWeight 0 m) ^ 2 *
          ‖(sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
              (mollifyCLM n (ε k) (hε k) u) - u).coeff m‖ ^ 2 =
        (∑ m ∈ freqBox n N, ‖(mollifierCoeff n (ε k) m - 1) * u.coeff m‖ ^ 2) +
        (∑' m : {m : Freq n // m ∉ freqBox n N},
          ‖(mollifierCoeff n (ε k) m.1 - 1) * u.coeff m.1‖ ^ 2) := by
      rw [← hsplit]; congr 1
      · rw [tsum_fintype]
        have hcoe : (∑ b : (freqBox n N : Set (Freq n)),
            (sobolevWeight 0 b.1) ^ 2 *
              ‖(sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
                  (mollifyCLM n (ε k) (hε k) u) - u).coeff b.1‖ ^ 2) =
            ∑ m ∈ freqBox n N, (sobolevWeight 0 m) ^ 2 *
              ‖(sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
                  (mollifyCLM n (ε k) (hε k) u) - u).coeff m‖ ^ 2 := by
          rw [← Finset.sum_coe_sort (freqBox n N)]
          exact rfl
        rw [hcoe]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [SobolevScalar.sub_coeff, sobolevEmbed_coeff, mollifyCLM_coeff, sobolevWeight_zero,
          sub_mul]
      · congr 1; ext m
        simp [SobolevScalar.sub_coeff, sobolevEmbed_coeff, mollifyCLM_coeff, sobolevWeight_zero,
          sub_mul]
    rw [hsum_eq]
    have hpart1 : ∑ m ∈ freqBox n N, ‖(mollifierCoeff n (ε k) m - 1) * u.coeff m‖ ^ 2 <
        δ ^ 2 / 2 := by
      have h := hK k hk
      have hnn : 0 ≤ ∑ m ∈ freqBox n N, ‖(mollifierCoeff n (ε k) m - 1) * u.coeff m‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    have hpart2 : ∑' m : {m : Freq n // m ∉ freqBox n N},
        ‖(mollifierCoeff n (ε k) m.1 - 1) * u.coeff m.1‖ ^ 2 ≤
        4 * ∑' m : {m : Freq n // m ∉ freqBox n N},
          (sobolevWeight 0 m.1) ^ 2 * ‖u.coeff m.1‖ ^ 2 := by
      rw [← tsum_mul_left]
      have hs_r : Summable (fun m : {m : Freq n // m ∉ freqBox n N} =>
          4 * ((sobolevWeight 0 m.1) ^ 2 * ‖u.coeff m.1‖ ^ 2)) :=
        (hsum.comp_injective (i := Subtype.val)
          (Subtype.val_injective (p := fun m : Freq n => m ∉ freqBox n N))).mul_left 4
      have hle_pt : ∀ m : {m : Freq n // m ∉ freqBox n N},
          ‖(mollifierCoeff n (ε k) m.1 - 1) * u.coeff m.1‖ ^ 2 ≤
            4 * ((sobolevWeight 0 m.1) ^ 2 * ‖u.coeff m.1‖ ^ 2) := fun m => by
        rw [norm_mul, mul_pow, sobolevWeight_zero, one_pow, one_mul]
        have htri : ‖mollifierCoeff n (ε k) m.1 - 1‖ ≤ 2 := by
          calc ‖mollifierCoeff n (ε k) m.1 - 1‖
              ≤ ‖mollifierCoeff n (ε k) m.1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (mollifierCoeff_norm_le_one n (hε k) m.1) (by simp)
            _ = 2 := by norm_num
        have hsq' : ‖mollifierCoeff n (ε k) m.1 - 1‖ ^ 2 ≤ 4 := by
          have := pow_le_pow_left₀ (norm_nonneg _) htri 2; linarith
        nlinarith [sq_nonneg ‖u.coeff m.1‖]
      exact (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle_pt hs_r).tsum_le_tsum
        hle_pt hs_r
    linarith
  nlinarith [norm_nonneg (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
    (mollifyCLM n (ε k) (hε k) u) - u), hδ]

/-! ### Part 2: Schur's test, convolution identity, and Friedrichs commutator bound -/

/-- Schur's test on the finite-measure probability space `𝕋ⁿ`. -/
theorem schur_l2_bound {n : ℕ} (R : UnitAddTorus (Fin n) → UnitAddTorus (Fin n) → ℝ)
    (hR_meas : Measurable (Function.uncurry R))
    (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ t, ∫ s, |R t s| ∂(torusMeasure n) ≤ B)
    (hcol : ∀ s, ∫ t, |R t s| ∂(torusMeasure n) ≤ B)
    (hR_bd : ∃ M : ℝ, ∀ t s, |R t s| ≤ M)
    (f : Lp ℝ 2 (torusMeasure n)) :
    (∫ t, (∫ s, R t s * f s ∂(torusMeasure n)) ^ 2 ∂(torusMeasure n)) ≤
      B ^ 2 * ∫ s, (f s) ^ 2 ∂(torusMeasure n) := by
  obtain ⟨M, hM⟩ := hR_bd
  have hf_int : Integrable (fun s => (f s) ^ 2) (torusMeasure n) :=
    (Lp.memLp f).integrable_sq
  have hf_int1 : Integrable (fun s => |f s|) (torusMeasure n) :=
    ((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hpt : ∀ t, (∫ s, R t s * f s ∂(torusMeasure n)) ^ 2 ≤
      B * ∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n) := fun t => by
    have h1 : |∫ s, R t s * f s ∂(torusMeasure n)| ≤
        ∫ s, |R t s| * |f s| ∂(torusMeasure n) := by
      calc |∫ s, R t s * f s ∂(torusMeasure n)|
          ≤ ∫ s, |R t s * f s| ∂(torusMeasure n) := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun s => R t s * f s)
        _ = ∫ s, |R t s| * |f s| ∂(torusMeasure n) := by simp_rw [abs_mul]
    have hint_a : Integrable (fun s => |R t s|) (torusMeasure n) :=
      (integrable_const M).mono'
        ((hR_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hM t s)
    have hint_b : Integrable (fun s => |R t s| * (f s) ^ 2) (torusMeasure n) :=
      (hf_int.const_mul M).mono'
        (((hR_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable f).pow 2))
        (Filter.Eventually.of_forall fun s => by
          change |(|R t s| * (f s) ^ 2)| ≤ M * (f s) ^ 2
          rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (f s))]
          exact mul_le_mul_of_nonneg_right (hM t s) (sq_nonneg _))
    have hint_ab : Integrable (fun s => |R t s| * |f s|) (torusMeasure n) :=
      (hf_int1.const_mul M).mono'
        (((hR_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable f).norm)
        (Filter.Eventually.of_forall fun s => by
          change |(|R t s| * |f s|)| ≤ M * |f s|
          rw [abs_mul, abs_abs, abs_abs]
          exact mul_le_mul_of_nonneg_right (hM t s) (abs_nonneg _))
    have hquad : ∀ r : ℝ,
        0 ≤ r ^ 2 * (∫ s, |R t s| ∂(torusMeasure n)) -
          2 * r * (∫ s, |R t s| * |f s| ∂(torusMeasure n)) +
          (∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n)) := fun r => by
      have hi1 := hint_a.const_mul (r ^ 2)
      have hi2 := hint_ab.const_mul (2 * r)
      have heq : r ^ 2 * (∫ s, |R t s| ∂(torusMeasure n)) -
          2 * r * (∫ s, |R t s| * |f s| ∂(torusMeasure n)) +
          (∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n)) =
          ∫ s, |R t s| * (r - |f s|) ^ 2 ∂(torusMeasure n) := by
        calc _ = (∫ s, (r ^ 2 * |R t s| - 2 * r * (|R t s| * |f s|)) ∂(torusMeasure n)) +
              (∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n)) := by
                rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
          _ = ∫ s, ((r ^ 2 * |R t s| - 2 * r * (|R t s| * |f s|)) +
                |R t s| * (f s) ^ 2) ∂(torusMeasure n) :=
                (integral_add (hi1.sub hi2) hint_b).symm
          _ = ∫ s, |R t s| * (r - |f s|) ^ 2 ∂(torusMeasure n) := by
                congr 1; funext s
                rw [show (r - |f s|) ^ 2 = r ^ 2 - 2 * r * |f s| + (f s) ^ 2 by
                  rw [sub_sq, sq_abs]]; ring
      rw [heq]
      exact integral_nonneg fun s => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have hcs : (∫ s, |R t s| * |f s| ∂(torusMeasure n)) ^ 2 ≤
        (∫ s, |R t s| ∂(torusMeasure n)) * (∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n)) := by
      have hA_nn : 0 ≤ ∫ s, |R t s| ∂(torusMeasure n) := integral_nonneg fun _ => abs_nonneg _
      have hB_nn : 0 ≤ ∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n) :=
        integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      by_cases hA0 : ∫ s, |R t s| ∂(torusMeasure n) = 0
      · have hAB : ∫ s, |R t s| * |f s| ∂(torusMeasure n) = 0 := by
          by_contra hne
          have hpos : 0 < ∫ s, |R t s| * |f s| ∂(torusMeasure n) :=
            lt_of_le_of_ne (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (Ne.symm hne)
          have h := hquad (((∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n)) + 1) /
            (2 * ∫ s, |R t s| * |f s| ∂(torusMeasure n)))
          rw [hA0, mul_zero, zero_sub] at h
          have hc : 2 * (((∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n)) + 1) /
              (2 * ∫ s, |R t s| * |f s| ∂(torusMeasure n))) *
              (∫ s, |R t s| * |f s| ∂(torusMeasure n)) =
              (∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n)) + 1 := by field_simp [hpos.ne']
          linarith
        simp [hAB, hA0]
      · have hA_pos : 0 < ∫ s, |R t s| ∂(torusMeasure n) := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have h := hquad ((∫ s, |R t s| * |f s| ∂(torusMeasure n)) /
          (∫ s, |R t s| ∂(torusMeasure n)))
        have hsimp : ((∫ s, |R t s| * |f s| ∂(torusMeasure n)) /
            (∫ s, |R t s| ∂(torusMeasure n))) ^ 2 * (∫ s, |R t s| ∂(torusMeasure n)) -
          2 * ((∫ s, |R t s| * |f s| ∂(torusMeasure n)) /
            (∫ s, |R t s| ∂(torusMeasure n))) * (∫ s, |R t s| * |f s| ∂(torusMeasure n)) =
          -((∫ s, |R t s| * |f s| ∂(torusMeasure n)) ^ 2 / (∫ s, |R t s| ∂(torusMeasure n))) := by
          field_simp [hA_pos.ne']; ring
        rw [hsimp] at h
        have hle : (∫ s, |R t s| * |f s| ∂(torusMeasure n)) ^ 2 /
            (∫ s, |R t s| ∂(torusMeasure n)) ≤
            ∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n) := by linarith
        rwa [div_le_iff₀ hA_pos, mul_comm] at hle
    calc (∫ s, R t s * f s ∂(torusMeasure n)) ^ 2
        = |∫ s, R t s * f s ∂(torusMeasure n)| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s, |R t s| * |f s| ∂(torusMeasure n)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∫ s, |R t s| ∂(torusMeasure n)) * (∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n)) := hcs
      _ ≤ B * ∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n) :=
          mul_le_mul_of_nonneg_right (hrow t)
            (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hint_prod : Integrable (Function.uncurry fun t s => |R t s| * (f s) ^ 2)
      ((torusMeasure n).prod (torusMeasure n)) := by
    have hdom : Integrable (fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) =>
        M * (f p.2) ^ 2) ((torusMeasure n).prod (torusMeasure n)) :=
      (hf_int.comp_snd (μ := torusMeasure n)).const_mul M
    refine hdom.mono'
      ((hR_meas.norm.aestronglyMeasurable).mul ((Lp.aestronglyMeasurable f).comp_snd.pow 2))
      (Filter.Eventually.of_forall fun p => by
        change |(|R p.1 p.2| * (f p.2) ^ 2)| ≤ M * (f p.2) ^ 2
        rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (f p.2))]
        exact mul_le_mul_of_nonneg_right (hM p.1 p.2) (sq_nonneg _))
  have hint_lhs : Integrable (fun t => (∫ s, R t s * f s ∂(torusMeasure n)) ^ 2)
      (torusMeasure n) := by
    have hmeas_int : AEStronglyMeasurable
        (fun t => ∫ s, R t s * f s ∂(torusMeasure n)) (torusMeasure n) :=
      ((hR_meas.aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
    have hbd_fn : ∀ t, (∫ s, R t s * f s ∂(torusMeasure n)) ^ 2 ≤
        M ^ 2 * (∫ s, |f s| ∂(torusMeasure n)) ^ 2 := fun t => by
      have h1 : |∫ s, R t s * f s ∂(torusMeasure n)| ≤ M * ∫ s, |f s| ∂(torusMeasure n) := by
        calc |∫ s, R t s * f s ∂(torusMeasure n)|
            ≤ ∫ s, |R t s * f s| ∂(torusMeasure n) := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun s => R t s * f s)
          _ ≤ ∫ s, M * |f s| ∂(torusMeasure n) :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (hf_int1.const_mul M) (Filter.Eventually.of_forall fun s => by
                  change |R t s * f s| ≤ M * |f s|
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM t s) (abs_nonneg _))
          _ = M * ∫ s, |f s| ∂(torusMeasure n) := integral_const_mul _ _
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact (integrable_const _).mono' (hmeas_int.pow 2) (Filter.Eventually.of_forall fun t => by
      change |(∫ s, R t s * f s ∂(torusMeasure n)) ^ 2| ≤ _
      rw [abs_of_nonneg (sq_nonneg _)]; exact hbd_fn t)
  calc ∫ t, (∫ s, R t s * f s ∂(torusMeasure n)) ^ 2 ∂(torusMeasure n)
      ≤ ∫ t, B * ∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n) ∂(torusMeasure n) :=
        integral_mono hint_lhs ((hint_prod.integral_prod_left).const_mul B) hpt
    _ = B * ∫ t, ∫ s, |R t s| * (f s) ^ 2 ∂(torusMeasure n) ∂(torusMeasure n) :=
        integral_const_mul _ _
    _ = B * ∫ s, ∫ t, |R t s| * (f s) ^ 2 ∂(torusMeasure n) ∂(torusMeasure n) := by
        congr 1; exact MeasureTheory.integral_integral_swap hint_prod
    _ = B * ∫ s, (∫ t, |R t s| ∂(torusMeasure n)) * (f s) ^ 2 ∂(torusMeasure n) := by
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        exact integral_mul_const _ _
    _ ≤ B * ∫ s, B * (f s) ^ 2 ∂(torusMeasure n) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        have hcol_meas : AEStronglyMeasurable (fun s => ∫ t, |R t s| ∂(torusMeasure n))
            (torusMeasure n) :=
          ((hR_meas.comp measurable_swap).norm.aestronglyMeasurable).integral_prod_right'
        refine integral_mono ?_ (hf_int.const_mul B) fun s =>
          mul_le_mul_of_nonneg_right (hcol s) (sq_nonneg _)
        exact (hf_int.const_mul B).mono' (hcol_meas.mul ((Lp.aestronglyMeasurable f).pow 2))
          (Filter.Eventually.of_forall fun s => by
            change |(∫ t, |R t s| ∂(torusMeasure n)) * (f s) ^ 2| ≤ B * (f s) ^ 2
            rw [abs_mul, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),
              abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right (hcol s) (sq_nonneg _))
    _ = B ^ 2 * ∫ s, (f s) ^ 2 ∂(torusMeasure n) := by
        rw [integral_const_mul]; ring

theorem torus_measure_eq_map_unitCube (n : ℕ) :
    Measure.map (torusProj n) ((volume : Measure (Fin n → ℝ)).restrict (unitCube n)) =
      torusMeasure n := by
  have h1d : Measure.map (fun x : ℝ => (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) = (volume : Measure UnitAddCircle) := by
    have h := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
    rw [zero_add] at h; exact h.map_eq
  have h := Measure.pi_map_pi (μ := fun _ : Fin n =>
      (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
    (f := fun _ (x : ℝ) => (x : UnitAddCircle))
    (fun _ => QuotientAddGroup.continuous_mk.aemeasurable)
  rw [unitCube, volume_pi]
  change Measure.map (fun x i => (x i : UnitAddCircle))
      ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1)) =
    Measure.pi fun _ => volume
  rw [Measure.restrict_pi_pi (μ := fun _ : Fin n => (volume : Measure ℝ))
      (s := fun _ : Fin n => Set.Ioc (0 : ℝ) 1), h]
  congr 1; funext _; exact h1d

private theorem partialDeriv_eq_deriv_line {n : ℕ} (f : SmoothPeriodic n) (j : Fin n)
    (x : Fin n → ℝ) :
    SmoothPeriodic.partialDeriv n j f x =
      deriv (fun s : ℝ => f.toFun (x + s • Pi.single j (1 : ℝ))) 0 := by
  have hlin : HasDerivAt (fun s : ℝ => x + s • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
  have hc := (f.smooth.differentiable (by simp)
    (x + (0 : ℝ) • Pi.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hlin
  have hd : deriv (fun s : ℝ => f.toFun (x + s • Pi.single j (1 : ℝ))) 0 =
      fderiv ℝ f.toFun (x + (0 : ℝ) • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) := hc.deriv
  rw [zero_smul, add_zero] at hd
  rw [SmoothPeriodic.partialDeriv_apply, ← hd]

private theorem partialDeriv_mollifierKer_apply {n : ℕ} (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (j : Fin n) (x : Fin n → ℝ) :
    SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε) x =
      deriv (mollifier1D ε) (x j) * ∏ i ∈ Finset.univ.erase j, mollifier1D ε (x i) := by
  rw [partialDeriv_eq_deriv_line]
  have hfun : (fun s : ℝ => (mollifierKer n ε hε).toFun (x + s • Pi.single j (1 : ℝ))) =
      fun s : ℝ => mollifier1D ε (x j + s) * ∏ i ∈ Finset.univ.erase j, mollifier1D ε (x i) := by
    ext s
    dsimp only [mollifierKer]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ => mollifier1D ε (x j + s))
      (deriv (mollifier1D ε) (x j)) 0 := by
    have h1 := ((mollifier1D_contDiff hε).differentiable (by simp) (x j + 0)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => x j + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x j)
    have h3 := h1.comp (0 : ℝ) h2
    rw [add_zero, mul_one] at h3
    exact h3
  simpa using (hd.mul_const _).deriv

private theorem partialDeriv_mollifierKer_zero_of_zero {n : ℕ} (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (j : Fin n) {z : Fin n → ℝ} (hz : mollifierKer n ε hε z = 0) :
    SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε) z = 0 := by
  rw [partialDeriv_eq_deriv_line]
  have h1 : IsLocalMin
      (fun s : ℝ => (mollifierKer n ε hε).toFun (z + s • Pi.single j (1 : ℝ))) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    dsimp only; rw [zero_smul, add_zero, hz]; exact mollifierKer_nonneg n ε hε _
  exact h1.deriv_eq_zero

private theorem abs_partialDeriv_mollifierKer_neg {n : ℕ} (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (j : Fin n) (x : Fin n → ℝ) :
    |SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε) (-x)| =
      |SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε) x| := by
  have hd_neg : ∀ r : ℝ, deriv (mollifier1D ε) (-r) = -deriv (mollifier1D ε) r := fun r => by
    have h1 := ((mollifier1D_contDiff hε).differentiable (by simp) (-r)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => -t) (-1) r := hasDerivAt_neg r
    have h3 : HasDerivAt (fun t : ℝ => mollifier1D ε (-t)) (-deriv (mollifier1D ε) (-r)) r := by
      have hc := h1.comp r h2
      rw [mul_neg_one] at hc
      exact hc
    have hfun : (fun t : ℝ => mollifier1D ε (-t)) = mollifier1D ε :=
      funext fun t => mollifier1D_even hε t
    rw [hfun] at h3
    linarith [h3.deriv]
  rw [partialDeriv_mollifierKer_apply, partialDeriv_mollifierKer_apply]
  have hrest : ∏ i ∈ Finset.univ.erase j, mollifier1D ε ((-x) i) =
      ∏ i ∈ Finset.univ.erase j, mollifier1D ε (x i) :=
    Finset.prod_congr rfl fun i _ => mollifier1D_even hε (x i)
  rw [Pi.neg_apply, hd_neg, hrest, neg_mul, abs_neg]

/-- Integral of `|∂_j mollifierKer n ε hε|` over `𝕋ⁿ` equals `bumpDerivL1 / ε`. -/
theorem mollifierKer_partialDeriv_L1 (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (j : Fin n) :
    ∫ t, |periodicToTorusFun (SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε)).toFun t|
      ∂(torusMeasure n) = bumpDerivL1 / ε := by
  have hsm : AEStronglyMeasurable
      (fun t => |periodicToTorusFun
        (SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε)).toFun t|) (torusMeasure n) :=
    (measurable_periodicToTorusFun
      (SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε)).continuous.measurable).norm
      |>.aestronglyMeasurable
  rw [← torus_measure_eq_map_unitCube n] at hsm ⊢
  rw [MeasureTheory.integral_map (torusProj_continuous n).aemeasurable hsm]
  have hcongr : ∀ x ∈ unitCube n,
      |periodicToTorusFun (SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε)).toFun
          (torusProj n x)| =
      ∏ i : Fin n, if i = j then |deriv (mollifier1D ε) (x i)| else mollifier1D ε (x i) :=
    fun x _ => by
    rw [periodicToTorusFun_apply (SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε)).periodic,
      partialDeriv_mollifierKer_apply ε hε j x, abs_mul, Finset.abs_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [ite_true]; congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi), abs_of_nonneg (mollifier1D_nonneg hε.1 (x i))]
  have hcongr_eq : ∫ x in unitCube n,
      |periodicToTorusFun (SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε)).toFun
          (torusProj n x)| =
      ∫ x in unitCube n,
        ∏ i : Fin n, if i = j then |deriv (mollifier1D ε) (x i)| else mollifier1D ε (x i) :=
    setIntegral_congr_fun (by rw [unitCube]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
      hcongr
  rw [hcongr_eq]
  have hfub : ∫ x in unitCube n,
      (∏ i : Fin n, if i = j then |deriv (mollifier1D ε) (x i)| else mollifier1D ε (x i)) =
      ∏ i : Fin n, ∫ t in Set.Ioc (0 : ℝ) 1,
        (if i = j then |deriv (mollifier1D ε) t| else mollifier1D ε t) := by
    rw [unitCube, volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod
      (f := fun i t => if i = j then |deriv (mollifier1D ε) t| else mollifier1D ε t)
  rw [hfub]
  have h1d_m : ∫ t in Set.Ioc (0 : ℝ) 1, mollifier1D ε t = 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hper : Function.Periodic (mollifier1D ε) 1 := fun t => by
      simpa using mollifier1D_periodic ε t 1
    have h := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) (0 : ℝ)
    rw [show (-1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, zero_add] at h
    rw [← h, mollifier1D_integral_eq_one hε]
  have h1d_d : ∫ t in Set.Ioc (0 : ℝ) 1, |deriv (mollifier1D ε) t| = bumpDerivL1 / ε := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hper : Function.Periodic (fun t => |deriv (mollifier1D ε) t|) 1 := fun t => by
      change |deriv (mollifier1D ε) (t + 1)| = |deriv (mollifier1D ε) t|
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, deriv_mollifier1D_periodic]
    have h := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) (0 : ℝ)
    rw [show (-1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, zero_add] at h
    rw [← h, mollifier1D_deriv_L1_eq hε]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [ite_true, h1d_d]
  have hrest : ∏ i ∈ Finset.univ.erase j,
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (if i = j then |deriv (mollifier1D ε) t| else mollifier1D ε t) = 1 :=
    Finset.prod_eq_one fun i hi => by simp [Finset.ne_of_mem_erase hi, h1d_m]
  rw [hrest, mul_one]

theorem conv_coeff_eq {n : ℕ} (κ : SmoothPeriodic n) (f : Lp ℝ 2 (torusMeasure n))
    (m : Freq n) :
    torusFourierCoeff n (fun t =>
      ((∫ s, periodicToTorusFun κ.toFun (t - s) * f s ∂(torusMeasure n) : ℝ) : ℂ)) m =
    (∫ x in unitCube n, (κ x : ℂ) * torusChar n (-m) x) * (torusL2Equiv n f).coeff m := by
  let κT : UnitAddTorus (Fin n) → ℝ := periodicToTorusFun κ.toFun
  have hκ_eq : periodicToTorusCMap κ.toFun κ.continuous κ.periodic = κT := by
    ext t; obtain ⟨x, rfl⟩ := torusProj_surjective n t
    dsimp only [κT]; rw [periodicToTorusCMap_apply, periodicToTorusFun_apply κ.periodic x]
  have hκ_cont : Continuous κT := by
    rw [← hκ_eq]; exact (periodicToTorusCMap κ.toFun κ.continuous κ.periodic).continuous
  obtain ⟨M, _, hM⟩ := κ.exists_bound
  have hf_int1 : Integrable (fun s => |f s|) (torusMeasure n) :=
    ((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hprod_int : Integrable (fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) =>
      UnitAddTorus.mFourier (-m) p.1 * ((κT (p.1 - p.2) * f p.2 : ℝ) : ℂ))
      ((torusMeasure n).prod (torusMeasure n)) := by
    have hdom : Integrable (fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) =>
        M * |f p.2|) ((torusMeasure n).prod (torusMeasure n)) :=
      (hf_int1.comp_snd (μ := torusMeasure n)).const_mul M
    have hmf_m : AEStronglyMeasurable
        (fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) => UnitAddTorus.mFourier (-m) p.1)
        ((torusMeasure n).prod (torusMeasure n)) :=
      ((UnitAddTorus.mFourier (-m)).continuous.comp continuous_fst).aestronglyMeasurable
    have hκ_m : AEStronglyMeasurable
        (fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) => (κT (p.1 - p.2) : ℂ))
        ((torusMeasure n).prod (torusMeasure n)) :=
      (Complex.continuous_ofReal.comp
        (hκ_cont.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
    have hf_m : AEStronglyMeasurable
        (fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) => (f p.2 : ℂ))
        ((torusMeasure n).prod (torusMeasure n)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).comp_snd
    refine hdom.mono' (hmf_m.mul ((hκ_m.mul hf_m).congr
      (Filter.Eventually.of_forall fun p => (Complex.ofReal_mul _ _).symm)))
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_mFourier_eq_one, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
  rw [torusFourierCoeff]
  have hpull : ∀ t : UnitAddTorus (Fin n),
      UnitAddTorus.mFourier (-m) t •
        ((∫ s, κT (t - s) * f s ∂(torusMeasure n) : ℝ) : ℂ) =
      ∫ s, UnitAddTorus.mFourier (-m) t * ((κT (t - s) * f s : ℝ) : ℂ) ∂(torusMeasure n) := by
    intro t
    have hi : Integrable (fun s => κT (t - s) * f s) (torusMeasure n) :=
      (hf_int1.const_mul M).mono'
        ((hκ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f))
        (Filter.Eventually.of_forall fun s => by
          change |κT (t - s) * f s| ≤ M * |f s|
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
    rw [smul_eq_mul, ← Complex.ofRealCLM_apply,
      show Complex.ofRealCLM (∫ s, κT (t - s) * f s ∂(torusMeasure n)) =
        ∫ s, ((κT (t - s) * f s : ℝ) : ℂ) ∂(torusMeasure n) from
        (Complex.ofRealCLM.integral_comp_comm hi).symm,
      ← integral_const_mul]
  change ∫ t, UnitAddTorus.mFourier (-m) t •
      ((∫ s, κT (t - s) * f s ∂(torusMeasure n) : ℝ) : ℂ) ∂(torusMeasure n) = _
  simp_rw [hpull]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hinner : ∀ s : UnitAddTorus (Fin n),
      (∫ t, UnitAddTorus.mFourier (-m) t * ((κT (t - s) * f s : ℝ) : ℂ) ∂(torusMeasure n)) =
      (∫ u, UnitAddTorus.mFourier (-m) u * (κT u : ℂ) ∂(torusMeasure n)) *
        (UnitAddTorus.mFourier (-m) s * (f s : ℂ)) := fun s => by
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := torusMeasure n)
      (f := fun t => UnitAddTorus.mFourier (-m) t * ((κT (t - s) * f s : ℝ) : ℂ)) s
    rw [← hshift]
    have hrew : (fun u => UnitAddTorus.mFourier (-m) (u + s) *
          ((κT (u + s - s) * f s : ℝ) : ℂ)) =
        fun u => (UnitAddTorus.mFourier (-m) u * (κT u : ℂ)) *
          (UnitAddTorus.mFourier (-m) s * (f s : ℂ)) := by
      ext u
      have hm_add : UnitAddTorus.mFourier (-m) (u + s) =
          UnitAddTorus.mFourier (-m) u * UnitAddTorus.mFourier (-m) s := by
        obtain ⟨x, rfl⟩ := torusProj_surjective n u
        obtain ⟨y, rfl⟩ := torusProj_surjective n s
        rw [show torusProj n x + torusProj n y = torusProj n (x + y) from rfl,
          mFourier_torusProj, mFourier_torusProj, mFourier_torusProj,
          torusChar, torusChar, torusChar, map_add, Complex.exp_add]
      rw [add_sub_cancel_right, hm_add, Complex.ofReal_mul]; ring
    rw [hrew, integral_mul_const]
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  · have hsm : AEStronglyMeasurable (fun u => UnitAddTorus.mFourier (-m) u * (κT u : ℂ))
        (torusMeasure n) :=
      (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp hκ_cont).aestronglyMeasurable
    rw [← torus_measure_eq_map_unitCube n] at hsm ⊢
    rw [MeasureTheory.integral_map (torusProj_continuous n).aemeasurable hsm]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x _ => ?_
    rw [mFourier_torusProj]
    dsimp only [κT]
    rw [periodicToTorusFun_apply κ.periodic x, mul_comm]
  · rw [torusL2Equiv_coeff, torusFourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with s hs
    rw [hs, smul_eq_mul]; rfl

theorem partialDeriv_mollifierKer_coeff (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (j : Fin n) (m : Freq n) :
    ∫ x in unitCube n,
      (SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε) x : ℂ) * torusChar n (-m) x =
    ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * mollifierCoeff n ε m := by
  let κ := mollifierKer n ε hε
  have hchar_prod : ∀ x : Fin n → ℝ,
      torusChar n (-m) x =
        ∏ i : Fin n, Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (x i : ℂ))) := by
    intro x
    rw [torusChar, torusCharLin_apply, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]; ring
  have h1 : (∫ x in unitCube n, (κ x : ℂ) * torusChar n (-m) x) = mollifierCoeff n ε m := by
    have hfun : (fun x : Fin n → ℝ => (κ x : ℂ) * torusChar n (-m) x) =
        fun x => ∏ i : Fin n,
          (mollifier1D ε (x i) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (x i : ℂ))) := by
      ext x
      have hk : (κ x : ℂ) = ∏ i : Fin n, (mollifier1D ε (x i) : ℂ) := by
        dsimp only [κ, mollifierKer]; exact Complex.ofReal_prod _ _
      rw [hk, hchar_prod x, Finset.prod_mul_distrib]
    rw [hfun, unitCube, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (f := fun i t =>
        (mollifier1D ε t : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ))))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (mollifier1DCoeff_eq_unit ε (m i)).symm
  rw [← h1]
  have hprod_d : (∫ x in unitCube n, (SmoothPeriodic.partialDeriv n j κ x : ℂ) *
      torusChar n (-m) x) =
      ∏ i : Fin n, ∫ t in Set.Ioc (0 : ℝ) 1,
        (if i = j then ((deriv (mollifier1D ε) t : ℝ) : ℂ) else (mollifier1D ε t : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ))) := by
    have hfun : (fun x : Fin n → ℝ => (SmoothPeriodic.partialDeriv n j κ x : ℂ) *
        torusChar n (-m) x) = fun x =>
        ∏ i : Fin n,
          (if i = j then ((deriv (mollifier1D ε) (x i) : ℝ) : ℂ) else (mollifier1D ε (x i) : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (x i : ℂ))) := by
      ext x
      have hpd : (SmoothPeriodic.partialDeriv n j κ x : ℂ) =
          ((deriv (mollifier1D ε) (x j) : ℝ) : ℂ) *
            ∏ i ∈ Finset.univ.erase j, (mollifier1D ε (x i) : ℂ) := by
        rw [partialDeriv_mollifierKer_apply ε hε j x, Complex.ofReal_mul, Complex.ofReal_prod]
      rw [hpd, hchar_prod x, Finset.prod_mul_distrib]; congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [ite_true]; congr 1
      exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [hfun, unitCube, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (f := fun i t =>
        (if i = j then ((deriv (mollifier1D ε) t : ℝ) : ℂ) else (mollifier1D ε t : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ))))]
  have hprod_m : (∫ x in unitCube n, (κ x : ℂ) * torusChar n (-m) x) =
      ∏ i : Fin n, ∫ t in Set.Ioc (0 : ℝ) 1,
        (mollifier1D ε t : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ))) := by
    have hfun : (fun x : Fin n → ℝ => (κ x : ℂ) * torusChar n (-m) x) = fun x =>
        ∏ i : Fin n, (mollifier1D ε (x i) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (x i : ℂ))) := by
      ext x
      have hk : (κ x : ℂ) = ∏ i : Fin n, (mollifier1D ε (x i) : ℂ) := by
        dsimp only [κ, mollifierKer]; exact Complex.ofReal_prod _ _
      rw [hk, hchar_prod x, Finset.prod_mul_distrib]
    rw [hfun, unitCube, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (f := fun i t =>
        (mollifier1D ε t : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ))))]
  rw [hprod_d, hprod_m, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
  have hrest : ∏ i ∈ Finset.univ.erase j,
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (if i = j then ((deriv (mollifier1D ε) t : ℝ) : ℂ) else (mollifier1D ε t : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ)))) =
      ∏ i ∈ Finset.univ.erase j,
        (∫ t in Set.Ioc (0 : ℝ) 1,
          (mollifier1D ε t : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * (t : ℂ)))) :=
    Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  rw [hrest]; congr 1
  simp only [ite_true]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← mollifier1DCoeff_eq_unit ε (m j)]
  have hper_d : Function.Periodic (fun t => ((deriv (mollifier1D ε) t : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ)))) 1 := fun t => by
    dsimp only
    have h1' : deriv (mollifier1D ε) (t + 1) = deriv (mollifier1D ε) t := by
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, deriv_mollifier1D_periodic]
    rw [h1']; congr 1
    have heq : -(2 * Real.pi * Complex.I * (m j : ℂ) * ((t + 1 : ℝ) : ℂ)) =
        -(2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ)) +
          ((-m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift := hper_d.intervalIntegral_add_eq (-1 / 2 : ℝ) (0 : ℝ)
  rw [show (-1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, zero_add] at hshift
  rw [← hshift, mollifier1D_deriv_fourier_coeff hε (m j)]

private theorem conv_lp_mem_and_eq {n : ℕ} (κ : SmoothPeriodic n) (f : Lp ℝ 2 (torusMeasure n))
    (g : SobolevScalar n 0)
    (hcoeff : ∀ m : Freq n,
      (∫ x in unitCube n, (κ x : ℂ) * torusChar n (-m) x) * (torusL2Equiv n f).coeff m =
        g.coeff m) :
    ((torusL2Equiv n).symm g : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
      fun t => ∫ s, periodicToTorusFun κ.toFun (t - s) * f s ∂(torusMeasure n) := by
  let κT : UnitAddTorus (Fin n) → ℝ := periodicToTorusFun κ.toFun
  have hκ_eq : periodicToTorusCMap κ.toFun κ.continuous κ.periodic = κT := by
    ext t; obtain ⟨x, rfl⟩ := torusProj_surjective n t
    dsimp only [κT]; rw [periodicToTorusCMap_apply, periodicToTorusFun_apply κ.periodic x]
  have hκ_cont : Continuous κT := by
    rw [← hκ_eq]; exact (periodicToTorusCMap κ.toFun κ.continuous κ.periodic).continuous
  obtain ⟨Mκ, _, hMκ⟩ := κ.exists_bound
  have hf_int1 : Integrable (fun s => |f s|) (torusMeasure n) :=
    ((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hmeas : AEStronglyMeasurable
      (fun t => ∫ s, κT (t - s) * f s ∂(torusMeasure n)) (torusMeasure n) :=
    (((hκ_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  have k_mem : MemLp (fun t => ∫ s, κT (t - s) * f s ∂(torusMeasure n)) 2 (torusMeasure n) :=
    MemLp.of_bound hmeas (Mκ * ∫ s, |f s| ∂(torusMeasure n))
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        calc |∫ s, κT (t - s) * f s ∂(torusMeasure n)|
            ≤ ∫ s, |κT (t - s) * f s| ∂(torusMeasure n) := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun s => κT (t - s) * f s)
          _ ≤ ∫ s, Mκ * |f s| ∂(torusMeasure n) :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (hf_int1.const_mul Mκ) (Filter.Eventually.of_forall fun s => by
                  change |κT (t - s) * f s| ≤ Mκ * |f s|
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMκ _) (abs_nonneg _))
          _ = Mκ * ∫ s, |f s| ∂(torusMeasure n) := integral_const_mul _ _)
  have hklp : k_mem.toLp _ = (torusL2Equiv n).symm g := (torusL2Equiv n).injective <| by
    ext m
    rw [(torusL2Equiv n).apply_symm_apply, torusL2Equiv_coeff, torusFourierCoeff]
    have hcongr : ∫ t, UnitAddTorus.mFourier (-m) t •
        (Complex.ofRealCLM.compLp (k_mem.toLp _) : UnitAddTorus (Fin n) → ℂ) t ∂(torusMeasure n) =
        ∫ t, UnitAddTorus.mFourier (-m) t •
          ((∫ s, κT (t - s) * f s ∂(torusMeasure n) : ℝ) : ℂ) ∂(torusMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp _, k_mem.coeFn_toLp] with t h1 h2
      rw [h1, h2]; rfl
    rw [hcongr]
    exact (conv_coeff_eq κ f m).trans (hcoeff m)
  rw [← hklp]; exact k_mem.coeFn_toLp

/-- **Uniform scalar Friedrichs commutator lemma**: for any `K`-Lipschitz `ℤⁿ`-periodic `a`,
`j : Fin n`, `ε ∈ (0, 1/2]`, and `u ∈ H⁰(𝕋ⁿ)`,
`‖∂_j(a · J_ε u) - ∂_j(J_ε(a · u))‖_{L²} ≤ K * (1 + bumpDerivL1 / 2) * ‖u‖_{L²}`. -/
theorem friedrichs_commutator_bound {n : ℕ} (a : (Fin n → ℝ) → ℝ) {K : NNReal}
    (ha_lip : LipschitzWith K a) (ha_per : IsPeriodicZ a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M)
    (j : Fin n) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) (u : SobolevScalar n 0) :
    ‖partialDeriv n j 0 1 (by norm_num)
        (mulLipH1CLM a ha_lip ha_per M hM ha_bd (mollifyCLM n ε hε u)) -
      partialDeriv n j 0 1 (by norm_num)
        (mollifyCLM n ε hε (mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd u))‖ ≤
      (K : ℝ) * (1 + bumpDerivL1 / 2) * ‖u‖ := by
  let Ma := mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
  let Mda := mulL2PeriodicCLM (lipWeakDeriv a j)
    (measurable_lipWeakDeriv ha_lip.continuous.measurable j)
    (K : ℝ) K.coe_nonneg (abs_lipWeakDeriv_le ha_lip j)
  let κ := SmoothPeriodic.partialDeriv n j (mollifierKer n ε hε)
  let κT : UnitAddTorus (Fin n) → ℝ := periodicToTorusFun κ.toFun
  let aT : UnitAddTorus (Fin n) → ℝ := periodicToTorusFun a
  have hleib := mulLipH1CLM_leibniz a ha_lip ha_per M hM ha_bd j (mollifyCLM n ε hε u)
  rw [hleib, add_sub_assoc]
  have hterm1 : ‖Mda (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mollifyCLM n ε hε u))‖ ≤
      (K : ℝ) * ‖u‖ := by
    calc ‖Mda (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mollifyCLM n ε hε u))‖
        ≤ ‖Mda‖ * ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mollifyCLM n ε hε u)‖ :=
          Mda.le_opNorm _
      _ ≤ (K : ℝ) * ‖u‖ :=
          mul_le_mul (opNorm_mulL2PeriodicCLM_le _ _ _ _ _)
            (mollifyCLM_L2_norm_le n ε hε u) (norm_nonneg _) K.coe_nonneg
  have hterm2 : ‖Ma (partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε u)) -
      partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε (Ma u))‖ ≤
      (K : ℝ) * (bumpDerivL1 / 2) * ‖u‖ := by
    let f : Lp ℝ 2 (torusMeasure n) := (torusL2Equiv n).symm u
    let R : UnitAddTorus (Fin n) → UnitAddTorus (Fin n) → ℝ :=
      fun t s => κT (t - s) * (aT t - aT s)
    let g_fn : UnitAddTorus (Fin n) → ℝ := fun t => ∫ s, R t s * f s ∂(torusMeasure n)
    have hκ_eq : periodicToTorusCMap κ.toFun κ.continuous κ.periodic = κT := by
      ext t; obtain ⟨x, rfl⟩ := torusProj_surjective n t
      dsimp only [κT]; rw [periodicToTorusCMap_apply, periodicToTorusFun_apply κ.periodic x]
    have hκ_cont : Continuous κT := by
      rw [← hκ_eq]; exact (periodicToTorusCMap κ.toFun κ.continuous κ.periodic).continuous
    obtain ⟨Mκ, hMκ_nn, hMκ⟩ := κ.exists_bound
    have hε_pos : 0 < ε := hε.1
    have hK_nn : 0 ≤ (K : ℝ) := K.coe_nonneg
    have hκ_lip : ∀ t s : UnitAddTorus (Fin n),
        |R t s| ≤ (K : ℝ) * (ε / 2) * |κT (t - s)| := fun t s => by
      dsimp only [R]; rw [abs_mul]
      by_cases h0 : κT (t - s) = 0
      · simp [h0]
      · obtain ⟨x, rfl⟩ := torusProj_surjective n t
        obtain ⟨y, rfl⟩ := torusProj_surjective n s
        have hκ_ne : κ (x - y) ≠ 0 := by
          have : κT (torusProj n x - torusProj n y) = κ (x - y) := by
            rw [show torusProj n x - torusProj n y = torusProj n (x - y) from rfl]
            exact periodicToTorusFun_apply κ.periodic (x - y)
          rwa [← this]
        have hm_ne : mollifierKer n ε hε (x - y) ≠ 0 := fun hm0 =>
          hκ_ne (partialDeriv_mollifierKer_zero_of_zero ε hε j hm0)
        obtain ⟨k, hk⟩ := mollifierKer_support n ε hε hm_ne
        have ha_x : aT (torusProj n x) = a (x - fun i => (k i : ℝ)) := by
          dsimp only [aT]; rw [periodicToTorusFun_apply ha_per x]
          have := ha_per (x - fun i => (k i : ℝ)) k
          simpa using this
        have ha_y : aT (torusProj n y) = a y := periodicToTorusFun_apply ha_per y
        have hdist : dist (x - fun i => (k i : ℝ)) y ≤ ε / 2 := by
          rw [dist_eq_norm]
          exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
            have : (x - fun i => (k i : ℝ)) i - y i = (x - y) i - (k i : ℝ) := by simp; ring
            rw [Pi.sub_apply, Real.norm_eq_abs, this]; exact (hk i).le
        have hdiff : |aT (torusProj n x) - aT (torusProj n y)| ≤ (K : ℝ) * (ε / 2) := by
          rw [ha_x, ha_y, ← Real.dist_eq]
          exact (ha_lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    have hR_meas : Measurable (Function.uncurry R) :=
      (hκ_cont.measurable.comp (continuous_fst.sub continuous_snd).measurable).mul
        (((measurable_periodicToTorusFun ha_lip.continuous.measurable).comp measurable_fst).sub
          ((measurable_periodicToTorusFun ha_lip.continuous.measurable).comp measurable_snd))
    have hrow : ∀ t, ∫ s, |R t s| ∂(torusMeasure n) ≤ (K : ℝ) * (bumpDerivL1 / 2) := fun t => by
      have hi : Integrable (fun s => (K : ℝ) * (ε / 2) * |κT (t - s)|) (torusMeasure n) :=
        (integrable_const ((K : ℝ) * (ε / 2) * Mκ)).mono'
          (((hκ_cont.comp (continuous_const.sub continuous_id)).norm.const_mul _)
            |>.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun s => by
            change |((K : ℝ) * (ε / 2) * |κT (t - s)|)| ≤ (K : ℝ) * (ε / 2) * Mκ
            rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hMκ _) (by positivity))
      have hsym_abs : ∀ s : UnitAddTorus (Fin n), |κT (t - s)| = |κT (s - t)| := fun s => by
        obtain ⟨x, rfl⟩ := torusProj_surjective n t
        obtain ⟨y, rfl⟩ := torusProj_surjective n s
        dsimp only [κT]
        rw [show torusProj n x - torusProj n y = torusProj n (x - y) from rfl,
          show torusProj n y - torusProj n x = torusProj n (-(x - y)) from by
            funext i
            change (y i : UnitAddCircle) - (x i : UnitAddCircle) =
              ((-(x i - y i) : ℝ) : UnitAddCircle)
            rw [← QuotientAddGroup.mk_sub]; congr 1; ring,
          periodicToTorusFun_apply κ.periodic (x - y),
          periodicToTorusFun_apply κ.periodic (-(x - y))]
        exact (abs_partialDeriv_mollifierKer_neg ε hε j (x - y)).symm
      calc ∫ s, |R t s| ∂(torusMeasure n)
          ≤ ∫ s, (K : ℝ) * (ε / 2) * |κT (t - s)| ∂(torusMeasure n) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi
              (Filter.Eventually.of_forall fun s => hκ_lip t s)
        _ = (K : ℝ) * (ε / 2) * ∫ s, |κT (t - s)| ∂(torusMeasure n) := integral_const_mul _ _
        _ = (K : ℝ) * (ε / 2) * ∫ s, |κT (s - t)| ∂(torusMeasure n) := by
            congr 1; exact integral_congr_ae (Filter.Eventually.of_forall hsym_abs)
        _ = (K : ℝ) * (ε / 2) * ∫ v, |κT v| ∂(torusMeasure n) := by
            congr 1; exact MeasureTheory.integral_sub_right_eq_self (μ := torusMeasure n)
              (fun v => |κT v|) t
        _ = (K : ℝ) * (ε / 2) * (bumpDerivL1 / ε) := by
            rw [mollifierKer_partialDeriv_L1 n ε hε j]
        _ = (K : ℝ) * (bumpDerivL1 / 2) := by field_simp [hε.1.ne']
    have hcol : ∀ s, ∫ t, |R t s| ∂(torusMeasure n) ≤ (K : ℝ) * (bumpDerivL1 / 2) := fun s => by
      have hi : Integrable (fun t => (K : ℝ) * (ε / 2) * |κT (t - s)|) (torusMeasure n) :=
        (integrable_const ((K : ℝ) * (ε / 2) * Mκ)).mono'
          (((hκ_cont.comp (continuous_id.sub continuous_const)).norm.const_mul _)
            |>.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun t => by
            change |((K : ℝ) * (ε / 2) * |κT (t - s)|)| ≤ (K : ℝ) * (ε / 2) * Mκ
            rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hMκ _) (by positivity))
      calc ∫ t, |R t s| ∂(torusMeasure n)
          ≤ ∫ t, (K : ℝ) * (ε / 2) * |κT (t - s)| ∂(torusMeasure n) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi
              (Filter.Eventually.of_forall fun t => hκ_lip t s)
        _ = (K : ℝ) * (ε / 2) * ∫ t, |κT (t - s)| ∂(torusMeasure n) := integral_const_mul _ _
        _ = (K : ℝ) * (ε / 2) * ∫ v, |κT v| ∂(torusMeasure n) := by
            congr 1; exact MeasureTheory.integral_sub_right_eq_self (μ := torusMeasure n)
              (fun v => |κT v|) s
        _ = (K : ℝ) * (ε / 2) * (bumpDerivL1 / ε) := by
            rw [mollifierKer_partialDeriv_L1 n ε hε j]
        _ = (K : ℝ) * (bumpDerivL1 / 2) := by field_simp [hε.1.ne']
    have hschur := schur_l2_bound R hR_meas ((K : ℝ) * (bumpDerivL1 / 2))
      (mul_nonneg K.coe_nonneg (div_nonneg bumpDerivL1_nonneg (by norm_num)))
      hrow hcol
      ⟨(K : ℝ) * (ε / 2) * Mκ, fun t s => (hκ_lip t s).trans
        (mul_le_mul_of_nonneg_left (hMκ _) (by positivity))⟩ f
    have hf_int1 : Integrable (fun s => |f s|) (torusMeasure n) :=
      ((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
    have hg_mem : MemLp g_fn 2 (torusMeasure n) := by
      have hmeas : AEStronglyMeasurable g_fn (torusMeasure n) :=
        ((hR_meas.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
      refine MemLp.of_bound hmeas ((K : ℝ) * (ε / 2) * Mκ * ∫ s, |f s| ∂(torusMeasure n))
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs]
          calc |∫ s, R t s * f s ∂(torusMeasure n)|
              ≤ ∫ s, |R t s * f s| ∂(torusMeasure n) := by
                simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s => R t s * f s)
            _ ≤ ∫ s, ((K : ℝ) * (ε / 2) * Mκ) * |f s| ∂(torusMeasure n) :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                  (hf_int1.const_mul _) (Filter.Eventually.of_forall fun s => by
                    change |R t s * f s| ≤ _
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_right
                      ((hκ_lip t s).trans (mul_le_mul_of_nonneg_left (hMκ _) (by positivity)))
                      (abs_nonneg _))
            _ = (K : ℝ) * (ε / 2) * Mκ * ∫ s, |f s| ∂(torusMeasure n) := integral_const_mul _ _)
    have hg_eq : torusL2Equiv n (hg_mem.toLp g_fn) =
        Ma (partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε u)) -
          partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε (Ma u)) := by
      let c1_lp : Lp ℝ 2 (torusMeasure n) :=
        (torusL2Equiv n).symm (partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε u))
      let c2_lp : Lp ℝ 2 (torusMeasure n) :=
        (torusL2Equiv n).symm (partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε (Ma u)))
      let m_lp := mulLp2CLM aT (measurable_periodicToTorusFun ha_lip.continuous.measurable
          |>.aestronglyMeasurable) M hM (Filter.Eventually.of_forall fun _ => ha_bd _)
      have hc1_eq : torusL2Equiv n (m_lp c1_lp) =
          Ma (partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε u)) := rfl
      have hc2_eq : torusL2Equiv n c2_lp =
          partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε (Ma u)) :=
        (torusL2Equiv n).apply_symm_apply _
      rw [← hc1_eq, ← hc2_eq, ← map_sub]
      congr 1; apply Lp.ext
      have hc1_ae : (c1_lp : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
          fun t => ∫ s, κT (t - s) * f s ∂(torusMeasure n) :=
        conv_lp_mem_and_eq κ f _ fun m => by
          rw [partialDeriv_mollifierKer_coeff n ε hε j m, partialDeriv_coeff, mollifyCLM_coeff,
            show torusL2Equiv n f = u from (torusL2Equiv n).apply_symm_apply u]
          ring
      have hc2_ae : (c2_lp : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
          fun t => ∫ s, κT (t - s) * (aT s * f s) ∂(torusMeasure n) := by
        have h1 := conv_lp_mem_and_eq κ (m_lp f)
          (partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε (Ma u))) fun m => by
          rw [partialDeriv_mollifierKer_coeff n ε hε j m, partialDeriv_coeff, mollifyCLM_coeff]
          have : torusL2Equiv n (m_lp f) = Ma u := rfl
          rw [this]; ring
        filter_upwards [h1] with t ht
        rw [ht]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_mulLp2CLM aT _ M hM _ f] with s hs
        rw [hs]
      filter_upwards [hg_mem.coeFn_toLp, Lp.coeFn_sub (m_lp c1_lp) c2_lp,
        coeFn_mulLp2CLM aT _ M hM _ c1_lp, hc1_ae, hc2_ae] with t h1 h2 h3 h4 h5
      rw [h1, h2, Pi.sub_apply, h3, h4, h5]
      have hi1 : Integrable (fun s => aT t * (κT (t - s) * f s)) (torusMeasure n) :=
        (hf_int1.const_mul (M * Mκ)).mono'
          (((hκ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable f)).const_mul (aT t))
          (Filter.Eventually.of_forall fun s => by
            change |aT t * (κT (t - s) * f s)| ≤ M * Mκ * |f s|
            rw [abs_mul, abs_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (ha_bd _) (hMκ _) (abs_nonneg _) hM) (abs_nonneg _))
      have hi2 : Integrable (fun s => κT (t - s) * (aT s * f s)) (torusMeasure n) :=
        (hf_int1.const_mul (Mκ * M)).mono'
          (((hκ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
            (((measurable_periodicToTorusFun ha_lip.continuous.measurable).aestronglyMeasurable).mul
              (Lp.aestronglyMeasurable f)))
          (Filter.Eventually.of_forall fun s => by
            change |κT (t - s) * (aT s * f s)| ≤ Mκ * M * |f s|
            rw [abs_mul, abs_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hMκ _) (ha_bd _) (abs_nonneg _) hMκ_nn) (abs_nonneg _))
      rw [← integral_const_mul, ← integral_sub hi1 hi2]
      dsimp only [g_fn]
      congr 1; funext s; dsimp only [R]; ring
    rw [← hg_eq, LinearIsometryEquiv.norm_map]
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg K.coe_nonneg
      (div_nonneg bumpDerivL1_nonneg (by norm_num))) (norm_nonneg u))
    rw [torus_l2_norm_sq_eq_integral, mul_pow,
      show ‖u‖ ^ 2 = ‖f‖ ^ 2 from by
        rw [show u = torusL2Equiv n f from ((torusL2Equiv n).apply_symm_apply u).symm,
          LinearIsometryEquiv.norm_map],
      torus_l2_norm_sq_eq_integral]
    have hcongr : ∫ s, (hg_mem.toLp g_fn s) ^ 2 ∂(torusMeasure n) =
        ∫ s, (g_fn s) ^ 2 ∂(torusMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with s hs; rw [hs]
    rw [hcongr]
    exact hschur
  calc ‖Mda (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mollifyCLM n ε hε u)) +
          (Ma (partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε u)) -
            partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε (Ma u)))‖
      ≤ ‖Mda (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mollifyCLM n ε hε u))‖ +
        ‖Ma (partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε u)) -
          partialDeriv n j 0 1 (by norm_num) (mollifyCLM n ε hε (Ma u))‖ := norm_add_le _ _
    _ ≤ (K : ℝ) * ‖u‖ + (K : ℝ) * (bumpDerivL1 / 2) * ‖u‖ := add_le_add hterm1 hterm2
    _ = (K : ℝ) * (1 + bumpDerivL1 / 2) * ‖u‖ := by ring

end BotgeAnalysis2Lean.Curved
