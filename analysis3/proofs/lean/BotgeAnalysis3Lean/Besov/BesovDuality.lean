/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.BesovDualityCore

/-!
# Besov Space Duality and Density of Trigonometric Polynomials

Formalization of **Theorem 2.4** (`thm:book-besov-duality` in the monograph): for `s ∈ ℝ` and
`1 ≤ p, q < ∞` with Hölder conjugates `p'⁻¹ + p⁻¹ = 1` and `q'⁻¹ + q⁻¹ = 1`,

1. Trigonometric polynomials (`trigPolySubmodule n s p q = span_ℂ {e_m}`) are dense in
   `B^s_{p,q}(𝕋ⁿ)`, witnessed by the dyadic partial sums `besovPartialSum N u → u`.
2. The distributional pairing extends to a topological linear isomorphism
   `besovDualEquiv : StrongDual ℂ (BesovSpace n s p q) ≃L[ℂ] BesovSpace n (-s) p' q'`,
   with inverse `besovPairCLE : BesovSpace n (-s) p' q' ≃L[ℂ] StrongDual ℂ (BesovSpace n s p q)`.

Surjectivity and the dual norm bound `‖v_Λ‖_{B^{-s}_{p',q'}} ≤ C'_s ‖Λ‖` are proved directly by
testing `Λ` on finite dyadic linear combinations constructed from the `L^p`–`L^{p'}` and
`ℓ^q`–`ℓ^{q'}` norming lemmas in `BesovDualityCore`, avoiding any auxiliary `(L^p)^*`
Radon–Nikodym theory.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley

namespace BotgeAnalysis3Lean.Besov

/-! ### Symmetry of dyadic pairings and the distribution associated to a dual functional -/

theorem apply_lpBlockSmooth_symm {n : ℕ} (k : ℤ) (v w : PeriodicDist n) :
    v (lpBlockSmooth k w) = w (lpBlockSmooth k v) := by
  rw [PeriodicDist.apply_eq_tsum, PeriodicDist.apply_eq_tsum,
    ← Equiv.tsum_eq (Equiv.neg (Freq n))]
  refine tsum_congr fun m => ?_
  simp only [Equiv.neg_apply, neg_neg, fourierCoeff_lpBlockSmooth, dyadicBump_freqToEuc_neg]
  ring

theorem integral_lpBlockFun_mul_eq {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℤ)
    (v : PeriodicDist n) {g : Torus n → ℂ} (hg : MemLp g p (torusMeasure n)) :
    ∫ t, lpBlockFun k v t * g t ∂(torusMeasure n) =
      v (lpBlockSmooth k (lpToDist n p (hg.toLp g))) := by
  rw [apply_lpBlockSmooth_symm]
  change _ = ∫ t, ((hg.toLp g : Lp ℂ p (torusMeasure n)) : Torus n → ℂ) t *
    (lpBlockSmooth k v).onTorus t ∂(torusMeasure n)
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with t ht
  rw [ht, mul_comm]
  rfl

/-- The Fourier coefficient sequence `m ↦ Λ(e_{-m})` of a continuous linear functional
`Λ ∈ (B^s_{p,q}(𝕋ⁿ))^*`. -/
def dualTempSeq {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (Λ : StrongDual ℂ (BesovSpace n s p q)) : TempSeq n where
  toFun m := Λ (besovChar (-m))
  growth' := by
    refine ⟨Nat.ceil (max 0 s), ‖Λ‖ * (2 * (4 : ℝ) ^ |s|), by positivity, fun m => ?_⟩
    have hsN : s ≤ (Nat.ceil (max 0 s) : ℝ) := (le_max_right 0 s).trans (Nat.le_ceil _)
    have hfb : freqBracket (-m) = freqBracket m := by simp [freqBracket, freqNormSq_neg]
    calc ‖Λ (besovChar (-m))‖
        ≤ ‖Λ‖ * ‖(besovChar (-m) : BesovSpace n s p q)‖ := Λ.le_opNorm _
      _ ≤ ‖Λ‖ * (2 * (4 : ℝ) ^ |s| * freqBracket (-m) ^ s) :=
          mul_le_mul_of_nonneg_left (norm_besovChar_le (-m)) (norm_nonneg Λ)
      _ = ‖Λ‖ * (2 * (4 : ℝ) ^ |s|) * freqBracket m ^ s := by rw [hfb]; ring
      _ ≤ ‖Λ‖ * (2 * (4 : ℝ) ^ |s|) * freqBracket m ^ (Nat.ceil (max 0 s) : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (freqBracket_ge_one m) hsN) (by positivity)
      _ = _ := by rw [Real.rpow_natCast]

/-- The periodic distribution `v_Λ ∈ 𝒟'(𝕋ⁿ)` representing `Λ ∈ (B^s_{p,q}(𝕋ⁿ))^*`, uniquely
determined by `v_Λ^(m) = Λ(e_{-m})`. -/
def dualDist {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (Λ : StrongDual ℂ (BesovSpace n s p q)) : PeriodicDist n :=
  PeriodicDist.ofTempSeq n (dualTempSeq Λ)

theorem fourierCoeff_dualDist {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (Λ : StrongDual ℂ (BesovSpace n s p q)) (m : Freq n) :
    PeriodicDist.fourierCoeff n (dualDist Λ) m = Λ (besovChar (-m)) := by
  rw [dualDist, PeriodicDist.fourierCoeff_ofTempSeq]
  rfl

theorem dualDist_apply_fourierChar {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (Λ : StrongDual ℂ (BesovSpace n s p q)) (m : Freq n) :
    dualDist Λ (SmoothPeriodic.fourierChar m) = Λ (besovChar m) := by
  rw [apply_fourierChar, fourierCoeff_dualDist, neg_neg]

theorem dualDist_apply_lpBlockSmooth {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (Λ : StrongDual ℂ (BesovSpace n s p q)) (k : ℤ) (w : PeriodicDist n) :
    dualDist Λ (lpBlockSmooth k w) = Λ (besovBlock k w) := by
  rw [besovBlock_eq_sum, map_sum]
  change (dualDist Λ).toLinearMap (∑ m ∈ freqBox n (lpFreqBound k),
    ((dyadicBump k (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n w m) •
      SmoothPeriodic.fourierChar m) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul]
  congr 1
  exact dualDist_apply_fourierChar Λ m

/-! ### Direct duality norm bound `‖v_Λ‖_{B^{-s}_{p',q'}} ≤ C'_s ‖Λ‖` -/

/-- Explicit dual norm equivalence constant `C'_{n,s} = 2 C_n^2 · 3 · 2^{|s|}`. -/
def besovDualNormConst (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal (lpUniformConst n) ^ 2 * besovBandedConst 1 s

theorem besovDualNormConst_ne_top (n : ℕ) (s : ℝ) : besovDualNormConst n s ≠ ∞ :=
  ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    ENNReal.ofReal_ne_top

theorem dyadicWeight_mul_neg {s : ℝ} {k : ℤ} (hk : -1 ≤ k) :
    dyadicWeight s k * dyadicWeight (-s) k = 1 := by
  rw [dyadicWeight_of_ge hk, dyadicWeight_of_ge hk,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← Real.rpow_add zero_lt_two]
  have h0 : (k : ℝ) * s + (k : ℝ) * -s = 0 := by ring
  rw [h0, Real.rpow_zero, ENNReal.ofReal_one]

/-- Finite-window dual norm estimate: for every finite `F ⊆ {k : ℤ | -1 ≤ k}`, the restricted
`ℓ^{q'}` norm of `(2^{-ks} ‖Δ_k v_Λ‖_{L^{p'}})` is bounded by `besovDualNormConst n s * ‖Λ‖ₑ`. -/
theorem ennrealLpNorm_dualDist_finset_le {n : ℕ} {s : ℝ} {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1)
    (Λ : StrongDual ℂ (BesovSpace n s p q)) (F : Finset ℤ) (hF : ∀ k ∈ F, -1 ≤ k) :
    ennrealLpNorm (fun k => if k ∈ F then
        dyadicWeight (-s) k * eLpNorm (lpBlockFun k (dualDist Λ)) p' (torusMeasure n) else 0)
      q' Measure.count ≤ besovDualNormConst n s * ‖Λ‖ₑ := by
  have hp : 1 ≤ p := Fact.out
  have hq : 1 ≤ q := Fact.out
  have hp' : 1 ≤ p' := Fact.out
  have hq' : 1 ≤ q' := Fact.out
  set A : ℤ → ℝ≥0∞ := fun k => if k ∈ F then
    dyadicWeight (-s) k * eLpNorm (lpBlockFun k (dualDist Λ)) p' (torusMeasure n) else 0
  have hA_top : ∀ k, A k ≠ ∞ := fun k => by
    dsimp only [A]
    split_ifs
    · exact ENNReal.mul_ne_top (dyadicWeight_ne_top (-s) k)
        ((lpBlockFun_continuous k _).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
    · exact ENNReal.zero_ne_top
  obtain ⟨b, hb_norm, hA_le⟩ := exists_seq_norming hq hq_top hq' hqq' A F
    (fun k hk => by simp [A, hk]) hA_top
  have hb_top : ∀ k, b k ≠ ∞ := fun k =>
    ((le_ennrealLpNorm_count hq b k).trans hb_norm).trans_lt ENNReal.one_lt_top |>.ne
  have hex : ∀ k : ℤ, ∃ g : Torus n → ℂ, MemLp g p (torusMeasure n) ∧
      eLpNorm g p (torusMeasure n) ≤ 1 ∧
      eLpNorm (lpBlockFun k (dualDist Λ)) p' (torusMeasure n) ≤
        2 * ‖∫ t, lpBlockFun k (dualDist Λ) t * g t ∂(torusMeasure n)‖ₑ :=
    fun k => exists_lp_norming hp hp_top hp' hpp' (lpBlockFun_continuous k (dualDist Λ))
  choose g hg_mem hg_norm hg_pair using hex
  set I : ℤ → ℂ := fun k => ∫ t, lpBlockFun k (dualDist Λ) t * g k t ∂(torusMeasure n)
  set G : ℤ → Lp ℂ p (torusMeasure n) := fun k => (hg_mem k).toLp (g k)
  set c : ℤ → ℂ := fun k =>
    (((dyadicWeight (-s) k).toReal * (b k).toReal : ℝ) : ℂ) * phase (I k)
  have hI_eq : ∀ k, I k = Λ (besovBlock k (lpToDist n p (G k))) := fun k => by
    rw [← dualDist_apply_lpBlockSmooth]
    exact integral_lpBlockFun_mul_eq k (dualDist Λ) (hg_mem k)
  have hc_enorm : ∀ k, ‖c k‖ₑ ≤ dyadicWeight (-s) k * b k := fun k => by
    rw [← ofReal_norm]
    have h1 : ‖c k‖ ≤ (dyadicWeight (-s) k).toReal * (b k).toReal := by
      dsimp only [c]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      exact mul_le_of_le_one_right
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (norm_phase_le _)
    calc ENNReal.ofReal ‖c k‖ ≤ ENNReal.ofReal ((dyadicWeight (-s) k).toReal * (b k).toReal) :=
          ENNReal.ofReal_le_ofReal h1
      _ = dyadicWeight (-s) k * b k := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (dyadicWeight_ne_top (-s) k), ENNReal.ofReal_toReal (hb_top k)]
  set uF : BesovSpace n s p q := ∑ k ∈ F, c k • besovBlock k (lpToDist n p (G k))
  have hΛuF : Λ uF =
      ((∑ k ∈ F, (dyadicWeight (-s) k).toReal * (b k).toReal * ‖I k‖ : ℝ) : ℂ) := by
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, ← hI_eq k]
    dsimp only [c]
    rw [mul_assoc, phase_mul_self]
    push_cast; ring
  have hΛuF_enorm : ‖Λ uF‖ₑ = ∑ k ∈ F, dyadicWeight (-s) k * b k * ‖I k‖ₑ := by
    have hnn : ∀ k ∈ F, 0 ≤ (dyadicWeight (-s) k).toReal * (b k).toReal * ‖I k‖ := fun _ _ =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (norm_nonneg _)
    rw [hΛuF, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg hnn), ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (dyadicWeight_ne_top (-s) k),
      ENNReal.ofReal_toReal (hb_top k), ofReal_norm]
  have hlower : ennrealLpNorm A q' Measure.count ≤ 2 * ‖Λ uF‖ₑ := by
    calc ennrealLpNorm A q' Measure.count
        ≤ ∑' k : ℤ, A k * b k := hA_le
      _ = ∑ k ∈ F, A k * b k := tsum_eq_sum fun k hk => by simp [A, hk]
      _ ≤ ∑ k ∈ F, dyadicWeight (-s) k * (2 * ‖I k‖ₑ) * b k := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [A, hk, ↓reduceIte]
          gcongr
          exact hg_pair k
      _ = 2 * ∑ k ∈ F, dyadicWeight (-s) k * b k * ‖I k‖ₑ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = 2 * ‖Λ uF‖ₑ := by rw [hΛuF_enorm]
  have huF_bound : besovNorm s p q uF.toDist ≤
      ENNReal.ofReal (lpUniformConst n) ^ 2 * besovBandedConst 1 s := by
    set Cu := ENNReal.ofReal (lpUniformConst n)
    set d : ℤ → ℝ≥0∞ := fun k => if k ∈ F then dyadicWeight (-s) k * b k else 0
    have hdist : uF.toDist = ∑ k ∈ F, c k • lpBlock k (lpToDist n p (G k)) := by
      change BesovSpace.toDistLM uF = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
    have hbanded : besovNorm s p q uF.toDist ≤ Cu ^ 2 * besovBandedConst 1 s * besovSeqNorm s q d :=
      by
        refine besovSeqNorm_banded_le (N₀ := 1) hq (fun k hk => ?_) fun i _ => ?_
        · simp only [d, show k ∉ F from fun h => not_lt.mpr (hF k h) hk, ↓reduceIte]
        · simp only [Nat.cast_one]
          rw [hdist, lpBlockFun_finset_sum]
          have hterm : ∀ k ∈ F, eLpNorm (lpBlockFun i (c k • lpBlock k (lpToDist n p (G k)))) p
              (torusMeasure n) ≤ Cu ^ 2 * (dyadicWeight (-s) k * b k) := fun k _ => by
            rw [lpBlockFun_smul, eLpNorm_const_smul]
            have hstep1 : eLpNorm (lpBlockFun i (lpBlock k (lpToDist n p (G k)))) p
                (torusMeasure n) ≤ Cu * eLpNorm (lpBlockFun k (lpToDist n p (G k))) p
                  (torusMeasure n) :=
              eLpNorm_lpBlockFun_smoothToDist_le i (lpBlockSmooth k (lpToDist n p (G k)))
            have hstep2 : eLpNorm (lpBlockFun k (lpToDist n p (G k))) p (torusMeasure n) ≤
                Cu * 1 := by
              refine (eLpNorm_lpBlock_le (p := p) k (G k)).trans ?_
              gcongr
              rw [eLpNorm_congr_ae (hg_mem k).coeFn_toLp]
              exact hg_norm k
            calc ‖c k‖ₑ * eLpNorm (lpBlockFun i (lpBlock k (lpToDist n p (G k)))) p (torusMeasure n)
                ≤ (dyadicWeight (-s) k * b k) * (Cu * (Cu * 1)) :=
                  mul_le_mul' (hc_enorm k) (hstep1.trans (mul_le_mul_right hstep2 Cu))
              _ = Cu ^ 2 * (dyadicWeight (-s) k * b k) := by rw [mul_one, sq, mul_comm]
          calc eLpNorm (∑ k ∈ F, lpBlockFun i (c k • lpBlock k (lpToDist n p (G k)))) p
                (torusMeasure n)
              ≤ ∑ k ∈ F, eLpNorm (lpBlockFun i (c k • lpBlock k (lpToDist n p (G k)))) p
                  (torusMeasure n) := eLpNorm_sum_le hp
            _ = ∑ k ∈ F.filter (· ∈ Finset.Icc (i - 1) (i + 1)),
                  eLpNorm (lpBlockFun i (c k • lpBlock k (lpToDist n p (G k)))) p
                    (torusMeasure n) :=
                (Finset.sum_filter_of_ne fun k _ hne => by
                  by_contra hk
                  exact hne (by
                    rw [lpBlockFun_smul, lpBlockFun_lpBlock_eq_zero hk, smul_zero,
                      eLpNorm_zero])).symm
            _ ≤ ∑ k ∈ F.filter (· ∈ Finset.Icc (i - 1) (i + 1)),
                  Cu ^ 2 * d k := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hkF : k ∈ F := (Finset.mem_filter.mp hk).1
                simpa [d, hkF] using hterm k hkF
            _ ≤ ∑ k ∈ Finset.Icc (i - 1) (i + 1), Cu ^ 2 * d k :=
                Finset.sum_le_sum_of_subset fun k hk => (Finset.mem_filter.mp hk).2
            _ = Cu ^ 2 * ∑ k ∈ Finset.Icc (i - 1) (i + 1), d k := (Finset.mul_sum _ _ _).symm
    have hd_norm : besovSeqNorm s q d ≤ 1 := by
      refine (ennrealLpNorm_mono_ae (Eventually.of_forall fun k => ?_) q).trans hb_norm
      dsimp only [besovWeightedSeq, d]
      split_ifs with hk
      · rw [← mul_assoc, dyadicWeight_mul_neg (hF k hk), one_mul]
      · rw [mul_zero]; exact zero_le
    calc besovNorm s p q uF.toDist ≤ Cu ^ 2 * besovBandedConst 1 s * 1 :=
          hbanded.trans (mul_le_mul_right hd_norm _)
      _ = _ := mul_one _
  have hΛop : ‖Λ uF‖ₑ ≤ ‖Λ‖ₑ * besovNorm s p q uF.toDist := by
    rw [← ofReal_norm, ← ofReal_norm]
    calc ENNReal.ofReal ‖Λ uF‖ ≤ ENNReal.ofReal (‖Λ‖ * ‖uF‖) :=
          ENNReal.ofReal_le_ofReal (Λ.le_opNorm uF)
      _ = ENNReal.ofReal ‖Λ‖ * besovNorm s p q uF.toDist := by
          rw [ENNReal.ofReal_mul (norm_nonneg Λ), BesovSpace.norm_def,
            ENNReal.ofReal_toReal uF.mem.ne]
  calc ennrealLpNorm A q' Measure.count
      ≤ 2 * ‖Λ uF‖ₑ := hlower
    _ ≤ 2 * (‖Λ‖ₑ * (ENNReal.ofReal (lpUniformConst n) ^ 2 * besovBandedConst 1 s)) :=
        mul_le_mul_right (hΛop.trans (mul_le_mul_right huF_bound _)) 2
    _ = besovDualNormConst n s * ‖Λ‖ₑ := by rw [besovDualNormConst]; ring

/-- Dual norm estimate: `‖v_Λ‖_{B^{-s}_{p',q'}} ≤ C'_{n,s} ‖Λ‖` for every
`Λ ∈ (B^s_{p,q}(𝕋ⁿ))^*` (`1 ≤ p, q < ∞`). -/
theorem besovNorm_dualDist_le {n : ℕ} {s : ℝ} {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1)
    (Λ : StrongDual ℂ (BesovSpace n s p q)) :
    besovNorm (-s) p' q' (dualDist Λ) ≤ besovDualNormConst n s * ‖Λ‖ₑ := by
  have hq' : 1 ≤ q' := Fact.out
  set W : ℤ → ℝ≥0∞ := fun k =>
    dyadicWeight (-s) k * eLpNorm (lpBlockFun k (dualDist Λ)) p' (torusMeasure n)
  set M : ℝ≥0∞ := besovDualNormConst n s * ‖Λ‖ₑ
  have hW_lt : ∀ k : ℤ, k < -1 → W k = 0 := fun k hk => by
    simp [W, dyadicWeight_of_lt hk]
  by_cases hq'top : q' = ∞
  · subst hq'top
    change ennrealLpNorm W ∞ Measure.count ≤ M
    rw [ennrealLpNorm_count_top]
    refine iSup_le fun k => ?_
    by_cases hk : -1 ≤ k
    · have hfin := ennrealLpNorm_dualDist_finset_le hp_top hq_top hpp' hqq' Λ {k}
        (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hk)
      rw [ennrealLpNorm_count_top] at hfin
      exact (le_iSup (fun j => if j ∈ ({k} : Finset ℤ) then W j else 0) k).trans_eq'
        (by simp) |>.trans hfin
    · rw [hW_lt k (not_le.mp hk)]; exact zero_le
  · have hq'0 : q' ≠ 0 := (zero_lt_one.trans_le hq').ne'
    have hr : 0 < q'.toReal := ENNReal.toReal_pos hq'0 hq'top
    change ennrealLpNorm W q' Measure.count ≤ M
    simp only [ennrealLpNorm, hq'0, hq'top, ↓reduceIte, lintegral_count]
    have hsum : ∑' k : ℤ, W k ^ q'.toReal ≤ M ^ q'.toReal := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun S => ?_
      set F := S.filter (-1 ≤ ·)
      have hsub : ∑ k ∈ S, W k ^ q'.toReal = ∑ k ∈ F, W k ^ q'.toReal :=
        (Finset.sum_filter_of_ne fun k _ hne => by
          by_contra hk
          exact hne (by rw [hW_lt k (not_le.mp hk), ENNReal.zero_rpow_of_pos hr])).symm
      have hfin := ennrealLpNorm_dualDist_finset_le hp_top hq_top hpp' hqq' Λ F
        (fun k hk => (Finset.mem_filter.mp hk).2)
      simp only [ennrealLpNorm, hq'0, hq'top, ↓reduceIte, lintegral_count] at hfin
      have hts : ∑' k : ℤ, (if k ∈ F then W k else 0) ^ q'.toReal = ∑ k ∈ F, W k ^ q'.toReal := by
        rw [tsum_eq_sum (s := F) fun k hk => by simp [hk, ENNReal.zero_rpow_of_pos hr]]
        exact Finset.sum_congr rfl fun k hk => by simp [hk]
      rw [hts] at hfin
      rw [hsub]
      calc ∑ k ∈ F, W k ^ q'.toReal
          = ((∑ k ∈ F, W k ^ q'.toReal) ^ (1 / q'.toReal)) ^ q'.toReal := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
        _ ≤ M ^ q'.toReal := ENNReal.rpow_le_rpow hfin hr.le
    calc (∑' k : ℤ, W k ^ q'.toReal) ^ (1 / q'.toReal)
        ≤ (M ^ q'.toReal) ^ (1 / q'.toReal) := ENNReal.rpow_le_rpow hsum (by positivity)
      _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-! ### The inverse map `(B^s_{p,q})^* →L[ℂ] B^{-s}_{p',q'}` and topological isomorphism -/

/-- Bounded linear inverse `Λ ↦ v_Λ`, mapping `(B^s_{p,q}(𝕋ⁿ))^*` continuously into
`B^{-s}_{p',q'}(𝕋ⁿ)` for `1 ≤ p, q < ∞`. -/
def dualBesovCLM (n : ℕ) (s : ℝ) (p q p' q' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) :
    StrongDual ℂ (BesovSpace n s p q) →L[ℂ] BesovSpace n (-s) p' q' :=
  have hmem := fun Λ : StrongDual ℂ (BesovSpace n s p q) =>
    (besovNorm_dualDist_le hp_top hq_top hpp' hqq' Λ).trans_lt
      (ENNReal.mul_lt_top (besovDualNormConst_ne_top n s).lt_top eNorm_lt_top)
  LinearMap.mkContinuous
    { toFun := fun Λ => ⟨dualDist Λ, hmem Λ⟩
      map_add' := fun Λ₁ Λ₂ => by
        apply BesovSpace.toDistLM_injective
        apply (PeriodicDist.distFourierEquiv n).injective
        ext m
        change PeriodicDist.fourierCoeff n (dualDist (Λ₁ + Λ₂)) m =
          PeriodicDist.fourierCoeff n (dualDist Λ₁ + dualDist Λ₂) m
        rw [map_add, TempSeq.add_apply, fourierCoeff_dualDist, fourierCoeff_dualDist,
          fourierCoeff_dualDist]
        rfl
      map_smul' := fun c Λ => by
        apply BesovSpace.toDistLM_injective
        apply (PeriodicDist.distFourierEquiv n).injective
        ext m
        change PeriodicDist.fourierCoeff n (dualDist (c • Λ)) m =
          PeriodicDist.fourierCoeff n (c • dualDist Λ) m
        rw [map_smul, TempSeq.smul_apply, fourierCoeff_dualDist, fourierCoeff_dualDist]
        rfl }
    (besovDualNormConst n s).toReal fun Λ => by
      change ‖(⟨dualDist Λ, hmem Λ⟩ : BesovSpace n (-s) p' q')‖ ≤ _
      rw [BesovSpace.norm_def]
      calc (besovNorm (-s) p' q' (dualDist Λ)).toReal
          ≤ (besovDualNormConst n s * ‖Λ‖ₑ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top (besovDualNormConst_ne_top n s) eNorm_ne_top)
              (besovNorm_dualDist_le hp_top hq_top hpp' hqq' Λ)
        _ = (besovDualNormConst n s).toReal * ‖Λ‖ := by
            rw [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg Λ)]

theorem dualBesovCLM_toDist {n : ℕ} {s : ℝ} {p q p' q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) (Λ : StrongDual ℂ (BesovSpace n s p q)) :
    (dualBesovCLM n s p q p' q' hp_top hq_top hpp' hqq' Λ).toDist = dualDist Λ := rfl

theorem besovPairCLM_comp_dualBesovCLM {n : ℕ} {s : ℝ} {p q p' q' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) (Λ : StrongDual ℂ (BesovSpace n s p q)) :
    besovPairCLM n s p q p' q' hpp' hqq' (dualBesovCLM n s p q p' q' hp_top hq_top hpp' hqq' Λ) =
      Λ := by
  set Ψ := besovPairCLM n s p q p' q' hpp' hqq'
    (dualBesovCLM n s p q p' q' hp_top hq_top hpp' hqq' Λ)
  have hchar : ∀ m : Freq n, Ψ (besovChar m) = Λ (besovChar m) := fun m => by
    change besovPair (dualDist Λ) (smoothToDist n (SmoothPeriodic.fourierChar m)) = _
    rw [besovPair_char, dualDist_apply_fourierChar]
  have hblock : ∀ (j : ℤ) (w : PeriodicDist n), Ψ (besovBlock j w) = Λ (besovBlock j w) :=
    fun j w => by
      rw [besovBlock_eq_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul, hchar]
  ext u
  have hpartial : ∀ N : ℕ, Ψ (besovPartialSum N u) = Λ (besovPartialSum N u) := fun N => by
    rw [besovPartialSum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => hblock j u.toDist
  have h1 : Tendsto (fun N : ℕ => Ψ (besovPartialSum N u)) atTop (𝓝 (Ψ u)) :=
    (Ψ.continuous.tendsto u).comp (tendsto_besovPartialSum hq_top u)
  have h2 : Tendsto (fun N : ℕ => Λ (besovPartialSum N u)) atTop (𝓝 (Λ u)) :=
    (Λ.continuous.tendsto u).comp (tendsto_besovPartialSum hq_top u)
  exact tendsto_nhds_unique (h1.congr hpartial) h2

theorem dualBesovCLM_comp_besovPairCLM {n : ℕ} {s : ℝ} {p q p' q' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) (v : BesovSpace n (-s) p' q') :
    dualBesovCLM n s p q p' q' hp_top hq_top hpp' hqq'
      (besovPairCLM n s p q p' q' hpp' hqq' v) = v := by
  apply BesovSpace.toDistLM_injective
  apply (PeriodicDist.distFourierEquiv n).injective
  ext m
  change PeriodicDist.fourierCoeff n
    (dualDist (besovPairCLM n s p q p' q' hpp' hqq' v)) m = _
  rw [fourierCoeff_dualDist, besovPairCLM_apply]
  change besovPair v.toDist (smoothToDist n (SmoothPeriodic.fourierChar (-m))) = _
  rw [besovPair_char, apply_fourierChar, neg_neg]
  rfl

/-- Topological linear isomorphism `B^{-s}_{p',q'}(𝕋ⁿ) ≃L[ℂ] (B^s_{p,q}(𝕋ⁿ))^*` extending the
distributional pairing (`1 ≤ p, q < ∞`). -/
def besovPairCLE (n : ℕ) (s : ℝ) (p q p' q' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) :
    BesovSpace n (-s) p' q' ≃L[ℂ] StrongDual ℂ (BesovSpace n s p q) :=
  ContinuousLinearEquiv.equivOfInverse
    (besovPairCLM n s p q p' q' hpp' hqq')
    (dualBesovCLM n s p q p' q' hp_top hq_top hpp' hqq')
    (dualBesovCLM_comp_besovPairCLM hp_top hq_top hpp' hqq')
    (besovPairCLM_comp_dualBesovCLM hp_top hq_top hpp' hqq')

/-- Topological linear isomorphism `(B^s_{p,q}(𝕋ⁿ))^* ≃L[ℂ] B^{-s}_{p',q'}(𝕋ⁿ)` for `s ∈ ℝ` and
`1 ≤ p, q < ∞` with Hölder conjugates `p'⁻¹ + p⁻¹ = 1` and `q'⁻¹ + q⁻¹ = 1`. -/
def besovDualEquiv (n : ℕ) (s : ℝ) (p q p' q' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) :
    StrongDual ℂ (BesovSpace n s p q) ≃L[ℂ] BesovSpace n (-s) p' q' :=
  (besovPairCLE n s p q p' q' hp_top hq_top hpp' hqq').symm

/-! ### Density of trigonometric polynomials and Theorem 2.4 capstone -/

/-- The `ℂ`-linear subspace of trigonometric polynomials `span_ℂ {e_m : m ∈ ℤⁿ}` inside
`B^s_{p,q}(𝕋ⁿ)`. -/
def trigPolySubmodule (n : ℕ) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Submodule ℂ (BesovSpace n s p q) :=
  Submodule.span ℂ (Set.range (besovChar (n := n) (s := s) (p := p) (q := q)))

theorem besovBlock_mem_trigPolySubmodule {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (k : ℤ) (w : PeriodicDist n) :
    (besovBlock k w : BesovSpace n s p q) ∈ trigPolySubmodule n s p q := by
  rw [besovBlock_eq_sum]
  exact Submodule.sum_mem _ fun m _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

theorem besovPartialSum_mem_trigPolySubmodule {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (N : ℕ) (u : BesovSpace n s p q) :
    besovPartialSum N u ∈ trigPolySubmodule n s p q :=
  Submodule.sum_mem _ fun j _ => besovBlock_mem_trigPolySubmodule j u.toDist

/-- Trigonometric polynomials are dense in `B^s_{p,q}(𝕋ⁿ)` for `q < ∞`. -/
theorem dense_trigPolySubmodule {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq_top : q ≠ ∞) : Dense (trigPolySubmodule n s p q : Set (BesovSpace n s p q)) :=
  fun u => mem_closure_of_tendsto (tendsto_besovPartialSum hq_top u)
    (Eventually.of_forall fun N => besovPartialSum_mem_trigPolySubmodule N u)

theorem trigPolySubmodule_topologicalClosure {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hq_top : q ≠ ∞) : (trigPolySubmodule n s p q).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_trigPolySubmodule hq_top)

/-- **Theorem 2.4 (`thm:book-besov-duality`)**: Density of trigonometric polynomials and Besov
duality. For every dimension `n`, regularity `s ∈ ℝ`, and integrability/summability exponents
`1 ≤ p, q < ∞` with Hölder conjugates `p'⁻¹ + p⁻¹ = 1` and `q'⁻¹ + q⁻¹ = 1`:

1. Trigonometric polynomials (`trigPolySubmodule n s p q = span_ℂ {e_m}`) are dense in
   `B^s_{p,q}(𝕋ⁿ)`, with explicit dyadic partial sums `besovPartialSum N u → u`.
2. The distributional pairing extends to a topological linear isomorphism
   `Φ : (B^s_{p,q}(𝕋ⁿ))^* ≃L[ℂ] B^{-s}_{p',q'}(𝕋ⁿ)` satisfying
   `Φ.symm v u = besovPair v.toDist u.toDist` for all `v, u`, `Φ.symm v (e_m) = v(e_m)` on
   characters (hence agreeing with the distributional pairing on all trigonometric polynomials),
   and `(Φ Λ)^(m) = Λ(e_{-m})`. -/
theorem thm_besov_duality (n : ℕ) (s : ℝ) (p q p' q' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) :
    Dense (trigPolySubmodule n s p q : Set (BesovSpace n s p q)) ∧
    (∀ u : BesovSpace n s p q, Tendsto (fun N : ℕ => besovPartialSum N u) atTop (𝓝 u)) ∧
    ∃ Φ : StrongDual ℂ (BesovSpace n s p q) ≃L[ℂ] BesovSpace n (-s) p' q',
      (∀ v u, Φ.symm v u = besovPair v.toDist u.toDist) ∧
      (∀ v m, Φ.symm v (besovChar m) = v.toDist (SmoothPeriodic.fourierChar m)) ∧
      (∀ Λ m, PeriodicDist.fourierCoeff n (Φ Λ).toDist m = Λ (besovChar (-m))) :=
  ⟨dense_trigPolySubmodule hq_top,
    tendsto_besovPartialSum hq_top,
    besovDualEquiv n s p q p' q' hp_top hq_top hpp' hqq',
    fun _ _ => rfl,
    fun v m => besovPair_char v.toDist m,
    fun Λ m => fourierCoeff_dualDist Λ m⟩

end BotgeAnalysis3Lean.Besov
