/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.BonyParaproductCore

/-!
# Bony Decomposition, Paraproducts, and Besov Algebras (`Theorem 4.1`)

This module completes Theorem 4.1 (`thm:book-bony-paraproduct`) of Analysis Book Three on the
unit `n`-torus `𝕋ⁿ = UnitAddTorus (Fin n)`, building on `BonyParaproductCore`:

* **Sharp Besov bilinear estimates** (`1 ≤ p, p₁, p₂, q, q₁, q₂ ≤ ∞`, `p⁻¹ = p₁⁻¹ + p₂⁻¹`,
  `q⁻¹ ≤ q₁⁻¹ + q₂⁻¹`, in particular `q⁻¹ = min 1 (q₁⁻¹ + q₂⁻¹)`):
  * `besovNorm_paraproduct_lp_le`: `L^{p₁} × B^s_{p₂, q} → B^s_{p, q}` for all `s ∈ ℝ`.
  * `besovNorm_paraproduct_neg_le`: `B^t_{p₁, q₁} × B^s_{p₂, q₂} → B^{s+t}_{p, q}` for `t < 0`.
  * `besovNorm_resonantRem_le`: `B^t_{p₁, q₁} × B^s_{p₂, q₂} → B^{s+t}_{p, q}` for `s + t > 0`.
  * `besovNorm_resonantRem_endpoint_le`: `B^t_{p₁, q₁} × B^{-t}_{p₂, q₂} → B^0_{p, ∞}` at
    `s + t = 0` with `1 ≤ q₁⁻¹ + q₂⁻¹`.
* **Moser tame product and Banach algebra structure**:
  * `bony_decomp_lpMulTop` and `bony_decomp_smooth`: exact Bony decomposition
    `u * v = T_u v + T_v u + R(u, v)` in `𝒟'(𝕋ⁿ)`.
  * `besovNorm_moser_tame_product` (`s > 0`, `1 ≤ p, q ≤ ∞`):
    `‖u v‖_{B^s_{p,q}} ≤ C (‖u‖_{L^∞} ‖v‖_{B^s_{p,q}} + ‖v‖_{L^∞} ‖u‖_{B^s_{p,q}})`.
  * `besovAlgToContinuous`, `besovAlgMul`, `besovAlgOne`, commutative `ℂ`-algebra laws,
    `besovAlgMul_norm_le` (`‖u * v‖ ≤ C ‖u‖ ‖v‖` for `s > 0` with
    `s > n/p ∨ (s = n/p ∧ q = 1)`), and `holderZygmund_banach_algebra` (`C_*^s = B^s_{∞,∞}`).
* **Combined Theorem 4.1**:
  `BotgeAnalysis3Lean.Paradifferential.thm_bony_decomposition_paraproduct`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### Part 3: Sharp Besov bilinear estimates (`Theorem 4.1 (1)–(2)`) -/

/-- **Paraproduct `L^{p₁} × B^s_{p₂, q} → B^s_{p, q}` estimate (`Theorem 4.1 (1a)`)**:
for all `s : ℝ` and `1 ≤ p, p₁, p₂, q ≤ ∞` with `p⁻¹ = p₁⁻¹ + p₂⁻¹`,
`‖T_a u‖_{B^s_{p, q}} ≤ C_n^2 * besovBandedConst 2 s * ‖a‖_{L^{p₁}} * ‖u‖_{B^s_{p₂, q}}`. -/
theorem besovNorm_paraproduct_lp_le {n : ℕ} (s : ℝ) {p p₁ p₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)]
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hp_rel : p⁻¹ = p₁⁻¹ + p₂⁻¹)
    (a : Lp ℂ p₁ (torusMeasure n)) (u : PeriodicDist n) :
    besovNorm s p q (paraproduct (lpToDist n p₁ a) u) ≤
      ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s *
        eLpNorm (a : Torus n → ℂ) p₁ (torusMeasure n) * besovNorm s p₂ q u := by
  have hblock : ∀ ℓ : ℤ, -1 ≤ ℓ →
      eLpNorm (lpBlockFun ℓ (paraproduct (lpToDist n p₁ a) u)) p (torusMeasure n) ≤
        (ENNReal.ofReal (lpUniformConst n ^ 2) * eLpNorm (a : Torus n → ℂ) p₁ (torusMeasure n)) *
          ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            eLpNorm (lpBlockFun j u) p₂ (torusMeasure n) := fun ℓ _ => by
    have hfun : lpBlockFun ℓ (paraproduct (lpToDist n p₁ a) u) =
        fun x => ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
          lpBlockFun ℓ (smoothToDist n (paraproductTerm j (lpToDist n p₁ a) u)) x := by
      have hsp : lpBlockSmooth ℓ (paraproduct (lpToDist n p₁ a) u) =
          ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            lpBlockSmooth ℓ (smoothToDist n (paraproductTerm j (lpToDist n p₁ a) u)) := by
        apply smoothToDist_injective n
        rw [map_sum]
        exact lpBlock_paraproduct_eq_sum ℓ (lpToDist n p₁ a) u
      ext x
      change (lpBlockSmooth ℓ (paraproduct (lpToDist n p₁ a) u)).onTorus x = _
      rw [hsp, finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]; rfl
    rw [hfun]
    calc eLpNorm (fun x => ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            lpBlockFun ℓ (smoothToDist n (paraproductTerm j (lpToDist n p₁ a) u)) x)
            p (torusMeasure n)
        ≤ ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            eLpNorm (lpBlockFun ℓ (smoothToDist n (paraproductTerm j (lpToDist n p₁ a) u)))
              p (torusMeasure n) :=
          eLpNorm_finset_sum_le hp _ _
      _ ≤ ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            ENNReal.ofReal (lpUniformConst n) *
              eLpNorm (paraproductTerm j (lpToDist n p₁ a) u).onTorus p (torusMeasure n) :=
          Finset.sum_le_sum fun j _ => eLpNorm_lpBlock_smooth_le hp ℓ _
      _ ≤ ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            ENNReal.ofReal (lpUniformConst n) *
              (eLpNorm (lpLowSmooth (j - 2) (lpToDist n p₁ a)).onTorus p₁ (torusMeasure n) *
                eLpNorm (lpBlockFun j u) p₂ (torusMeasure n)) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_right ?_ _
          exact eLpNorm_mul_le_holder hp_rel
            (lpLowSmooth (j - 2) (lpToDist n p₁ a)).onTorus.continuous.aestronglyMeasurable
            (lpBlockFun_aestronglyMeasurable j u)
      _ ≤ ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            ENNReal.ofReal (lpUniformConst n) *
              ((ENNReal.ofReal (lpUniformConst n) *
                eLpNorm (a : Torus n → ℂ) p₁ (torusMeasure n)) *
                eLpNorm (lpBlockFun j u) p₂ (torusMeasure n)) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_right
            (mul_le_mul_left (eLpNorm_lpLow_le (j - 2) a) _) _
      _ = (ENNReal.ofReal (lpUniformConst n ^ 2) *
            eLpNorm (a : Torus n → ℂ) p₁ (torusMeasure n)) *
            ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2), eLpNorm (lpBlockFun j u) p₂ (torusMeasure n) := by
          rw [sq, ENNReal.ofReal_mul (lpUniformConst_nonneg n), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hsupp : ∀ j : ℤ, j < -1 →
      eLpNorm (lpBlockFun j u) p₂ (torusMeasure n) = 0 := fun j hj => by
    have h0 : lpBlockFun j u = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hj, smoothPeriodic_onTorus_zero]
    rw [h0, eLpNorm_zero]
  have hband := besovSeqNorm_banded_le (N₀ := 2) (s := s) hq hsupp hblock
  unfold besovNorm
  refine hband.trans_eq ?_; ring

/-- **Paraproduct `B^t_{p₁, q₁} × B^s_{p₂, q₂} → B^{s+t}_{p, q}` estimate (`Theorem 4.1 (1b)`)**:
for `t < 0`, `s : ℝ`, `1 ≤ p, p₁, p₂, q, q₁, q₂ ≤ ∞` with `p⁻¹ = p₁⁻¹ + p₂⁻¹` and
`q⁻¹ ≤ q₁⁻¹ + q₂⁻¹` (in particular `q⁻¹ = min 1 (q₁⁻¹ + q₂⁻¹)`),
`‖T_a u‖_{B^{s+t}_{p, q}} ≤ C_n * besovBandedConst 2 (s+t) * paraproductSeqConst t *
‖a‖_{B^t_{p₁, q₁}} * ‖u‖_{B^s_{p₂, q₂}}`. -/
theorem besovNorm_paraproduct_neg_le {n : ℕ} {s t : ℝ} (ht : t < 0)
    {p p₁ p₂ q q₁ q₂ : ℝ≥0∞} (hp : 1 ≤ p) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hq : 1 ≤ q) (hp_rel : p⁻¹ = p₁⁻¹ + p₂⁻¹) (hq_rel : q⁻¹ ≤ q₁⁻¹ + q₂⁻¹)
    (a u : PeriodicDist n) :
    besovNorm (s + t) p q (paraproduct a u) ≤
      ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (s + t) * paraproductSeqConst t *
        besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u := by
  let aseq : ℤ → ℝ≥0∞ := fun k => eLpNorm (lpBlockFun k a) p₁ (torusMeasure n)
  let useq : ℤ → ℝ≥0∞ := fun j => eLpNorm (lpBlockFun j u) p₂ (torusMeasure n)
  let prodSeq : ℤ → ℝ≥0∞ := fun j => (∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), aseq k) * useq j
  have hlow_le : ∀ j : ℤ, eLpNorm (lpLowSmooth (j - 2) a).onTorus p₁ (torusMeasure n) ≤
      ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), aseq k := fun j => by
    by_cases hj2 : 2 ≤ j
    · have hj2_nat : ((j - 2).toNat : ℤ) = j - 2 := Int.toNat_of_nonneg (by omega)
      have hsum_eq : lpLowSmooth (j - 2) a =
          ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), lpBlockSmooth k a := by
        rw [← hj2_nat, lpLowSmooth_eq_sum, hj2_nat]
        refine Finset.sum_congr (by ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
          fun _ _ => rfl
      rw [hsum_eq, finset_sum_onTorus]
      have hfun : ((∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), (lpBlockSmooth k a).onTorus :
          C(Torus n, ℂ)) : Torus n → ℂ) =
          fun x => ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), lpBlockFun k a x := by
        ext x; rw [ContinuousMap.coe_sum, Finset.sum_apply]; rfl
      rw [hfun]; exact eLpNorm_finset_sum_le hp₁ _ _
    · rw [lpLowSmooth_eq_zero_of_le_neg_one (by omega), smoothPeriodic_onTorus_zero, eLpNorm_zero]
      exact zero_le
  have hblock : ∀ ℓ : ℤ, -1 ≤ ℓ →
      eLpNorm (lpBlockFun ℓ (paraproduct a u)) p (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n) *
          ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2), prodSeq j := fun ℓ _ => by
    have hfun : lpBlockFun ℓ (paraproduct a u) =
        fun x => ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
          lpBlockFun ℓ (smoothToDist n (paraproductTerm j a u)) x := by
      have hsp : lpBlockSmooth ℓ (paraproduct a u) =
          ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            lpBlockSmooth ℓ (smoothToDist n (paraproductTerm j a u)) := by
        apply smoothToDist_injective n; rw [map_sum]; exact lpBlock_paraproduct_eq_sum ℓ a u
      ext x
      change (lpBlockSmooth ℓ (paraproduct a u)).onTorus x = _
      rw [hsp, finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]; rfl
    rw [hfun]
    calc eLpNorm (fun x => ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            lpBlockFun ℓ (smoothToDist n (paraproductTerm j a u)) x) p (torusMeasure n)
        ≤ ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            eLpNorm (lpBlockFun ℓ (smoothToDist n (paraproductTerm j a u))) p (torusMeasure n) :=
          eLpNorm_finset_sum_le hp _ _
      _ ≤ ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
            ENNReal.ofReal (lpUniformConst n) *
              eLpNorm (paraproductTerm j a u).onTorus p (torusMeasure n) :=
          Finset.sum_le_sum fun j _ => eLpNorm_lpBlock_smooth_le hp ℓ _
      _ ≤ ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2), ENNReal.ofReal (lpUniformConst n) * prodSeq j := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_right ?_ _
          exact (eLpNorm_mul_le_holder hp_rel
            (lpLowSmooth (j - 2) a).onTorus.continuous.aestronglyMeasurable
            (lpBlockFun_aestronglyMeasurable j u)).trans (mul_le_mul_left (hlow_le j) _)
      _ = ENNReal.ofReal (lpUniformConst n) * ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2), prodSeq j :=
          (Finset.mul_sum _ _ _).symm
  have hsupp : ∀ j : ℤ, j < -1 → prodSeq j = 0 := fun j hj => by
    have h0 : lpBlockFun j u = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hj, smoothPeriodic_onTorus_zero]
    simp [prodSeq, useq, h0]
  have hband := besovSeqNorm_banded_le (N₀ := 2) (s := s + t) hq hsupp hblock
  have hdisc := discrete_paraproduct_seq_le (s := s) ht hq₁ hq₂ hq hq_rel aseq useq
  calc besovNorm (s + t) p q (paraproduct a u)
      ≤ ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (s + t) *
          besovSeqNorm (s + t) q prodSeq := hband
    _ ≤ ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (s + t) *
          (paraproductSeqConst t * besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u) :=
        mul_le_mul_right hdisc _
    _ = ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (s + t) * paraproductSeqConst t *
          besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u := by ring

private theorem eLpNorm_lpBlock_resonantRem_le {n : ℕ} {p p₁ p₂ : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_rel : p⁻¹ = p₁⁻¹ + p₂⁻¹) (ℓ : ℤ) {a u : PeriodicDist n} (hres : ResonantSummable a u) :
    eLpNorm (lpBlockFun ℓ (resonantRem a u)) p (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n) *
        ∑' k : ℤ, if ℓ - 4 ≤ k then
          ∑ j ∈ Finset.Icc (k - 2) (k + 2),
            eLpNorm (lpBlockFun j a) p₁ (torusMeasure n) *
              eLpNorm (lpBlockFun k u) p₂ (torusMeasure n)
        else 0 := by
  have hpt : lpBlockFun ℓ (resonantRem a u) = fun x =>
      ∑' k : ℤ, lpBlockFun ℓ (smoothToDist n (resonantTerm k a u)) x := by
    ext x
    change (lpBlockSmooth ℓ (resonantRem a u)).onTorus x = _
    have heval : ∀ v : PeriodicDist n, (lpBlockSmooth ℓ v).onTorus x =
        ∑ m ∈ freqBox n (lpFreqBound ℓ),
          ((dyadicBump ℓ (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n v m) *
            (SmoothPeriodic.fourierChar m).onTorus x := fun v => by
      change (∑ m ∈ freqBox n (lpFreqBound ℓ),
        ((dyadicBump ℓ (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n v m) •
          SmoothPeriodic.fourierChar m).onTorus x = _
      rw [finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun m _ => by
        rw [SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul]
    rw [heval (resonantRem a u)]
    simp_rw [fourierCoeff_resonantRem hres, lpBlockFun, heval (smoothToDist n _),
      fourierCoeff_smoothToDist]
    rw [Summable.tsum_finsetSum (fun m _ => by
      have hs := (resonantTerm_summable_norm hres m).1.of_norm
      exact (hs.mul_left (dyadicBump ℓ (freqToEuc m) : ℂ)).mul_right
        ((SmoothPeriodic.fourierChar m).onTorus x))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← tsum_mul_left, ← tsum_mul_right]
  rw [hpt]
  refine (eLpNorm_tsum_le hp fun k => lpBlockFun_continuous ℓ _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  by_cases hℓk : ℓ - 4 ≤ k
  · simp only [hℓk, ↓reduceIte]
    refine (eLpNorm_lpBlock_smooth_le hp ℓ (resonantTerm k a u)).trans ?_
    refine mul_le_mul_right ?_ _
    unfold resonantTerm
    rw [finset_sum_onTorus]
    have hfun : ((∑ j ∈ Finset.Icc (k - 2) (k + 2),
        (lpBlockSmooth j a * lpBlockSmooth k u).onTorus : C(Torus n, ℂ)) : Torus n → ℂ) =
        fun x => ∑ j ∈ Finset.Icc (k - 2) (k + 2), lpBlockFun j a x * lpBlockFun k u x := by
      ext x; rw [ContinuousMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [SmoothPeriodic.onTorus_mul, ContinuousMap.mul_apply]; rfl
    rw [hfun]
    refine (eLpNorm_finset_sum_le hp _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact eLpNorm_mul_le_holder hp_rel (lpBlockFun_aestronglyMeasurable j a)
      (lpBlockFun_aestronglyMeasurable k u)
  · simp only [hℓk, ↓reduceIte, mul_zero]
    have hsp : lpBlockSmooth ℓ (smoothToDist n (resonantTerm k a u)) = 0 :=
      smoothToDist_injective n
        ((lpBlock_resonantTerm_eq_zero (ℓ := ℓ) (k := k) (by omega) a u).trans
          (map_zero (smoothToDist n)).symm)
    have h0 : lpBlockFun ℓ (smoothToDist n (resonantTerm k a u)) = 0 := by
      unfold lpBlockFun; rw [hsp, smoothPeriodic_onTorus_zero]
    rw [h0, eLpNorm_zero]

/-- Automatic convergence of the resonant remainder whenever `s + t > 0` and
`a ∈ B^t_{p₁, q₁}`, `u ∈ B^s_{p₂, q₂}`. -/
theorem resonantSummable_of_pos {n : ℕ} {s t : ℝ} (hst : 0 < s + t)
    {p p₁ p₂ q₁ q₂ : ℝ≥0∞} (hp : 1 ≤ p) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hp_rel : p⁻¹ = p₁⁻¹ + p₂⁻¹) {a u : PeriodicDist n}
    (ha : MemBesov t p₁ q₁ a) (hu : MemBesov s p₂ q₂ u) :
    ResonantSummable a u := by
  let aseq : ℤ → ℝ≥0∞ := fun j => eLpNorm (lpBlockFun j a) p₁ (torusMeasure n)
  let useq : ℤ → ℝ≥0∞ := fun k => eLpNorm (lpBlockFun k u) p₂ (torusMeasure n)
  have ha_supp : ∀ j : ℤ, j < -1 → aseq j = 0 := fun j hj => by
    have h0 : lpBlockFun j a = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hj, smoothPeriodic_onTorus_zero]
    simp [aseq, h0]
  have hu_supp : ∀ k : ℤ, k < -1 → useq k = 0 := fun k hk => by
    have h0 : lpBlockFun k u = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hk, smoothPeriodic_onTorus_zero]
    simp [useq, h0]
  have h1 : (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
        eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n)) ≤
      ∑' k : ℤ, if (-1 : ℤ) ≤ k then ∑ j ∈ Finset.Icc (k - 2) (k + 2), aseq j * useq k else 0 := by
    refine tsum_le_tsum fun k => ?_
    by_cases hk : (-1 : ℤ) ≤ k
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1p : eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n) ≤
          eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus p (torusMeasure n) := by
        simpa [measure_univ] using eLpNorm_le_eLpNorm_of_exponent_le (μ := torusMeasure n) hp
      exact h1p.trans (eLpNorm_mul_le_holder hp_rel
        (lpBlockFun_aestronglyMeasurable j a) (lpBlockFun_aestronglyMeasurable k u))
    · simp only [hk, ↓reduceIte]
      rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega)]
      simp only [smoothPeriodic_mul_zero, smoothPeriodic_onTorus_zero, eLpNorm_zero,
        Finset.sum_const_zero, le_rfl]
  have hdisc := discrete_remainder_seq_le hst 0 hq₁ hq₂ le_top (by simp) ha_supp hu_supp
  have hval := (dyadicWeight_mul_le_besovSeqNorm (s := s + t) (q := ⊤) le_top _ (-1)).trans hdisc
  simp only [sub_zero] at hval
  have hmul_fin : remainderSeqConst s t 0 * besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u < ⊤ := by
    unfold remainderSeqConst besovBandedConst
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ha) hu
  have hlt : dyadicWeight (s + t) (-1) *
      (∑' k : ℤ, if (-1 : ℤ) ≤ k then ∑ j ∈ Finset.Icc (k - 2) (k + 2), aseq j * useq k else 0) <
      ⊤ := lt_of_le_of_lt hval hmul_fin
  have hsum_fin : (∑' k : ℤ, if (-1 : ℤ) ≤ k then
      ∑ j ∈ Finset.Icc (k - 2) (k + 2), aseq j * useq k else 0) < ⊤ := by
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.mul_top (dyadicWeight_pos (by omega)).ne'] at hlt
    exact lt_irrefl ⊤ hlt
  exact lt_of_le_of_lt h1 hsum_fin

/-- Automatic convergence of the resonant remainder at the endpoint `s + t = 0`, `1 ≤ q₁⁻¹ + q₂⁻¹`.
-/
theorem resonantSummable_of_endpoint {n : ℕ} {s t : ℝ} (hst : s + t = 0)
    {p p₁ p₂ q₁ q₂ : ℝ≥0∞} (hp : 1 ≤ p) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hp_rel : p⁻¹ = p₁⁻¹ + p₂⁻¹) (hq_rel : (1 : ℝ≥0∞) ≤ q₁⁻¹ + q₂⁻¹)
    {a u : PeriodicDist n} (ha : MemBesov t p₁ q₁ a) (hu : MemBesov s p₂ q₂ u) :
    ResonantSummable a u := by
  let aseq : ℤ → ℝ≥0∞ := fun j => eLpNorm (lpBlockFun j a) p₁ (torusMeasure n)
  let useq : ℤ → ℝ≥0∞ := fun k => eLpNorm (lpBlockFun k u) p₂ (torusMeasure n)
  have ha_supp : ∀ j : ℤ, j < -1 → aseq j = 0 := fun j hj => by
    have h0 : lpBlockFun j a = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hj, smoothPeriodic_onTorus_zero]
    simp [aseq, h0]
  have hu_supp : ∀ k : ℤ, k < -1 → useq k = 0 := fun k hk => by
    have h0 : lpBlockFun k u = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hk, smoothPeriodic_onTorus_zero]
    simp [useq, h0]
  have h1 : (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
        eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n)) ≤
      ∑' k : ℤ, if (-1 : ℤ) ≤ k then ∑ j ∈ Finset.Icc (k - 2) (k + 2), aseq j * useq k else 0 := by
    refine tsum_le_tsum fun k => ?_
    by_cases hk : (-1 : ℤ) ≤ k
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1p : eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n) ≤
          eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus p (torusMeasure n) := by
        simpa [measure_univ] using eLpNorm_le_eLpNorm_of_exponent_le (μ := torusMeasure n) hp
      exact h1p.trans (eLpNorm_mul_le_holder hp_rel
        (lpBlockFun_aestronglyMeasurable j a) (lpBlockFun_aestronglyMeasurable k u))
    · simp only [hk, ↓reduceIte]
      rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega)]
      simp only [smoothPeriodic_mul_zero, smoothPeriodic_onTorus_zero, eLpNorm_zero,
        Finset.sum_const_zero, le_rfl]
  have hdisc := discrete_remainder_endpoint_le hst 0 hq₁ hq₂ hq_rel ha_supp hu_supp
  have hval := (dyadicWeight_mul_le_besovSeqNorm (s := 0) (q := ⊤) le_top _ (-1)).trans hdisc
  rw [dyadicWeight_zero_of_ge (by omega), one_mul] at hval
  simp only [sub_zero] at hval
  refine lt_of_le_of_lt (h1.trans hval) ?_
  unfold besovBandedConst
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha) hu

/-- **Resonant remainder estimate (`Theorem 4.1 (2a)`, `s + t > 0`)**:
for `0 < s + t`, `1 ≤ p, p₁, p₂, q, q₁, q₂ ≤ ∞` with `p⁻¹ = p₁⁻¹ + p₂⁻¹` and `q⁻¹ ≤ q₁⁻¹ + q₂⁻¹`,
`‖R(a, u)‖_{B^{s+t}_{p, q}} ≤ C_n * remainderSeqConst s t 4 * ‖a‖_{B^t_{p₁, q₁}} *
‖u‖_{B^s_{p₂, q₂}}`. -/
theorem besovNorm_resonantRem_le {n : ℕ} {s t : ℝ} (hst : 0 < s + t)
    {p p₁ p₂ q q₁ q₂ : ℝ≥0∞} (hp : 1 ≤ p) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq : 1 ≤ q)
    (hp_rel : p⁻¹ = p₁⁻¹ + p₂⁻¹) (hq_rel : q⁻¹ ≤ q₁⁻¹ + q₂⁻¹)
    (a u : PeriodicDist n) :
    besovNorm (s + t) p q (resonantRem a u) ≤
      ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s t 4 *
        besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u := by
  by_cases ha0 : besovNorm t p₁ q₁ a = 0
  · have ha : a = 0 := (besovNorm_eq_zero_iff t hp₁ hq₁ a).mp ha0
    subst ha; rw [resonantRem_zero_left, besovNorm_zero]; exact zero_le
  by_cases hu0 : besovNorm s p₂ q₂ u = 0
  · have hu : u = 0 := (besovNorm_eq_zero_iff s hp₂ hq₂ u).mp hu0
    subst hu; rw [resonantRem_comm, resonantRem_zero_left, besovNorm_zero]; exact zero_le
  have hCpos : ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s t 4 ≠ 0 := by
    have hrem : 0 < remainderSeqConst s t 4 := by
      unfold remainderSeqConst besovBandedConst
      have h1 : 0 < (2 : ℝ) ^ ((4 : ℝ) * (s + t)) / (1 - (2 : ℝ) ^ (-(s + t))) := by
        refine div_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr ?_)
        exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hst)
      have h2 : 0 < ((2 * 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((2 : ℝ) * |t|) := by positivity
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1).ne' (ENNReal.ofReal_pos.mpr h2).ne'
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (lpUniformConst_pos n)).ne' hrem.ne').ne'
  by_cases ha_top : besovNorm t p₁ q₁ a = ⊤
  · rw [ha_top, ENNReal.mul_top hCpos, ENNReal.top_mul hu0]; exact le_top
  by_cases hu_top : besovNorm s p₂ q₂ u = ⊤
  · rw [hu_top, ENNReal.mul_top (mul_ne_zero hCpos ha0)]; exact le_top
  have hres : ResonantSummable a u :=
    resonantSummable_of_pos hst hp hq₁ hq₂ hp_rel (lt_top_iff_ne_top.mpr ha_top)
      (lt_top_iff_ne_top.mpr hu_top)
  let aseq : ℤ → ℝ≥0∞ := fun j => eLpNorm (lpBlockFun j a) p₁ (torusMeasure n)
  let useq : ℤ → ℝ≥0∞ := fun k => eLpNorm (lpBlockFun k u) p₂ (torusMeasure n)
  have ha_supp : ∀ j : ℤ, j < -1 → aseq j = 0 := fun j hj => by
    have h0 : lpBlockFun j a = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hj, smoothPeriodic_onTorus_zero]
    simp [aseq, h0]
  have hu_supp : ∀ k : ℤ, k < -1 → useq k = 0 := fun k hk => by
    have h0 : lpBlockFun k u = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hk, smoothPeriodic_onTorus_zero]
    simp [useq, h0]
  calc besovNorm (s + t) p q (resonantRem a u)
      ≤ besovSeqNorm (s + t) q (fun ℓ => ENNReal.ofReal (lpUniformConst n) *
          ∑' k : ℤ, if ℓ - 4 ≤ k then
            ∑ j ∈ Finset.Icc (k - 2) (k + 2), aseq j * useq k else 0) :=
        besovSeqNorm_mono fun ℓ _ => eLpNorm_lpBlock_resonantRem_le hp hp_rel ℓ hres
    _ = ENNReal.ofReal (lpUniformConst n) *
          besovSeqNorm (s + t) q (fun ℓ =>
            ∑' k : ℤ, if ℓ - 4 ≤ k then
              ∑ j ∈ Finset.Icc (k - 2) (k + 2), aseq j * useq k else 0) :=
        besovSeqNorm_smul (s + t) hq _ _
    _ ≤ ENNReal.ofReal (lpUniformConst n) *
          (remainderSeqConst s t 4 * besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u) :=
        mul_le_mul_right (discrete_remainder_seq_le hst 4 hq₁ hq₂ hq hq_rel ha_supp hu_supp) _
    _ = ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s t 4 *
          besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u := by ring

/-- **Endpoint resonant remainder estimate (`Theorem 4.1 (2b)`, `s + t = 0`, `1 ≤ q₁⁻¹ + q₂⁻¹`)**:
`‖R(a, u)‖_{B^0_{p, ∞}} ≤ C_n * besovBandedConst 2 t * ‖a‖_{B^t_{p₁, q₁}} *
‖u‖_{B^{-t}_{p₂, q₂}}`. -/
theorem besovNorm_resonantRem_endpoint_le {n : ℕ} {s t : ℝ} (hst : s + t = 0)
    {p p₁ p₂ q₁ q₂ : ℝ≥0∞} (hp : 1 ≤ p) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hp_rel : p⁻¹ = p₁⁻¹ + p₂⁻¹) (hq_rel : (1 : ℝ≥0∞) ≤ q₁⁻¹ + q₂⁻¹)
    (a u : PeriodicDist n) :
    besovNorm 0 p ⊤ (resonantRem a u) ≤
      ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 t *
        besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u := by
  by_cases ha0 : besovNorm t p₁ q₁ a = 0
  · have ha : a = 0 := (besovNorm_eq_zero_iff t hp₁ hq₁ a).mp ha0
    subst ha; rw [resonantRem_zero_left, besovNorm_zero]; exact zero_le
  by_cases hu0 : besovNorm s p₂ q₂ u = 0
  · have hu : u = 0 := (besovNorm_eq_zero_iff s hp₂ hq₂ u).mp hu0
    subst hu; rw [resonantRem_comm, resonantRem_zero_left, besovNorm_zero]; exact zero_le
  have hCpos : ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 t ≠ 0 := by
    have h2 : 0 < besovBandedConst 2 t := by
      unfold besovBandedConst; exact ENNReal.ofReal_pos.mpr (by positivity)
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (lpUniformConst_pos n)).ne' h2.ne').ne'
  by_cases ha_top : besovNorm t p₁ q₁ a = ⊤
  · rw [ha_top, ENNReal.mul_top hCpos, ENNReal.top_mul hu0]; exact le_top
  by_cases hu_top : besovNorm s p₂ q₂ u = ⊤
  · rw [hu_top, ENNReal.mul_top (mul_ne_zero hCpos ha0)]; exact le_top
  have hres : ResonantSummable a u :=
    resonantSummable_of_endpoint hst hp hq₁ hq₂ hp_rel hq_rel
      (lt_top_iff_ne_top.mpr ha_top) (lt_top_iff_ne_top.mpr hu_top)
  let aseq : ℤ → ℝ≥0∞ := fun j => eLpNorm (lpBlockFun j a) p₁ (torusMeasure n)
  let useq : ℤ → ℝ≥0∞ := fun k => eLpNorm (lpBlockFun k u) p₂ (torusMeasure n)
  have ha_supp : ∀ j : ℤ, j < -1 → aseq j = 0 := fun j hj => by
    have h0 : lpBlockFun j a = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hj, smoothPeriodic_onTorus_zero]
    simp [aseq, h0]
  have hu_supp : ∀ k : ℤ, k < -1 → useq k = 0 := fun k hk => by
    have h0 : lpBlockFun k u = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hk, smoothPeriodic_onTorus_zero]
    simp [useq, h0]
  calc besovNorm 0 p ⊤ (resonantRem a u)
      ≤ besovSeqNorm 0 ⊤ (fun ℓ => ENNReal.ofReal (lpUniformConst n) *
          ∑' k : ℤ, if ℓ - 4 ≤ k then
            ∑ j ∈ Finset.Icc (k - 2) (k + 2), aseq j * useq k else 0) :=
        besovSeqNorm_mono fun ℓ _ => eLpNorm_lpBlock_resonantRem_le hp hp_rel ℓ hres
    _ = ENNReal.ofReal (lpUniformConst n) *
          besovSeqNorm 0 ⊤ (fun ℓ =>
            ∑' k : ℤ, if ℓ - 4 ≤ k then
              ∑ j ∈ Finset.Icc (k - 2) (k + 2), aseq j * useq k else 0) :=
        besovSeqNorm_smul 0 le_top _ _
    _ ≤ ENNReal.ofReal (lpUniformConst n) *
          (besovBandedConst 2 t * besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u) :=
        mul_le_mul_right (discrete_remainder_endpoint_le hst 4 hq₁ hq₂ hq_rel ha_supp hu_supp) _
    _ = ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 t *
          besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u := by ring

/-! ### Part 4: Moser tame product and Banach algebra structure (`Theorem 4.1 (3)`) -/

/-- Pointwise multiplication in `L^∞(𝕋ⁿ)`. -/
def lpMulTop {n : ℕ} (f g : Lp ℂ ⊤ (torusMeasure n)) : Lp ℂ ⊤ (torusMeasure n) :=
  (haveI : ENNReal.HolderTriple (⊤ : ℝ≥0∞) (⊤ : ℝ≥0∞) (⊤ : ℝ≥0∞) := ⟨by simp⟩
   (Lp.memLp f).mul (Lp.memLp g)).toLp (fun x => (f : Torus n → ℂ) x * (g : Torus n → ℂ) x)

theorem lpMulTop_coeFn {n : ℕ} (f g : Lp ℂ ⊤ (torusMeasure n)) :
    (lpMulTop f g : Torus n → ℂ) =ᵐ[torusMeasure n]
      fun x => (f : Torus n → ℂ) x * (g : Torus n → ℂ) x :=
  MemLp.coeFn_toLp _

theorem lpMulTop_continuousToLp {n : ℕ} (f g : C(Torus n, ℂ)) :
    lpMulTop (continuousToLp n ⊤ f) (continuousToLp n ⊤ g) = continuousToLp n ⊤ (f * g) := by
  apply Lp.ext
  filter_upwards [lpMulTop_coeFn (continuousToLp n ⊤ f) (continuousToLp n ⊤ g),
    continuousToLp_coeFn (p := ⊤) f, continuousToLp_coeFn (p := ⊤) g,
    continuousToLp_coeFn (p := ⊤) (f * g)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]; rfl

theorem lpLow_tendsto_L1_of_memBesov_zero_one {n : ℕ} (f : Lp ℂ ⊤ (torusMeasure n))
    (hf : MemBesov 0 1 1 (lpToDist n ⊤ f)) :
    Tendsto (fun J : ℕ =>
      eLpNorm (fun x => (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus x - (f : Torus n → ℂ) x)
        1 (torusMeasure n)) atTop (𝓝 0) := by
  let u : BesovSpace n 0 1 1 := ⟨lpToDist n ⊤ f, hf⟩
  have hrep : lpToDist n 1 (besovZeroOneToLp n 1 u) = lpToDist n ⊤ f :=
    lpToDist_besovZeroOneToLp u
  have hf1_mem : MemLp (f : Torus n → ℂ) 1 (torusMeasure n) := (Lp.memLp f).mono_exponent le_top
  let f1 : Lp ℂ 1 (torusMeasure n) := hf1_mem.toLp (f : Torus n → ℂ)
  have hf1_dist : lpToDist n 1 f1 = lpToDist n ⊤ f := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (lpToDist n 1 f1) m =
      PeriodicDist.fourierCoeff n (lpToDist n ⊤ f) m
    rw [fourierCoeff_lpToDist, fourierCoeff_lpToDist]
    unfold torusFourierCoeff
    exact integral_congr_ae ((MemLp.coeFn_toLp hf1_mem).mono fun t ht => by dsimp only; rw [ht])
  have heq_f1 : besovZeroOneToLp n 1 u = f1 := lpToDist_injective n 1 (hrep.trans hf1_dist.symm)
  have hhas : HasSum (fun k : ℕ =>
      continuousToLp n 1 (lpBlockSmooth ((k : ℤ) - 1) (lpToDist n ⊤ f)).onTorus) f1 := by
    rw [← heq_f1]
    exact ((summable_lpBlock_Lp u).1.of_norm).hasSum
  have htend_norm : Tendsto (fun J : ℕ =>
      ‖(∑ k ∈ Finset.range (J + 1),
        continuousToLp n 1 (lpBlockSmooth ((k : ℤ) - 1) (lpToDist n ⊤ f)).onTorus) - f1‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hsum_eq : ∀ J : ℕ,
      (∑ k ∈ Finset.range (J + 1),
        continuousToLp n 1 (lpBlockSmooth ((k : ℤ) - 1) (lpToDist n ⊤ f)).onTorus) =
      continuousToLp n 1 (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus := fun J => by
    rw [lpLowSmooth_eq_sum J, finset_sum_onTorus, map_sum]
    refine Finset.sum_nbij (fun k : ℕ => (k : ℤ) - 1)
      (fun k hk => Finset.mem_Ico.mpr (by simp only [Finset.mem_range] at hk; omega))
      (fun a _ b _ h => by dsimp only at h; omega)
      (fun j hj => ⟨(j + 1).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj; omega)), by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj; dsimp; omega⟩)
      (fun _ _ => rfl)
  simp_rw [hsum_eq] at htend_norm
  have hreal_to_enn : Tendsto (fun J : ℕ => ENNReal.ofReal
      ‖continuousToLp n 1 (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus - f1‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend_norm
  refine hreal_to_enn.congr fun J => ?_
  rw [Lp.norm_def]
  have hfin : eLpNorm (↑(continuousToLp n 1
      (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus - f1) :
      Torus n → ℂ) 1 (torusMeasure n) ≠ ⊤ := (Lp.eLpNorm_lt_top _).ne
  rw [ENNReal.ofReal_toReal hfin]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub
      (continuousToLp n 1 (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus) f1,
    continuousToLp_coeFn (p := 1) (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus,
    MemLp.coeFn_toLp hf1_mem] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

/-- **Exact Bony decomposition for `L^∞` functions in `B^0_{1,1}` (in particular `B^s_{p,q}`,
`s > 0`)**:
`f * g = T_f g + T_g f + R(f, g)` in `𝒟'(𝕋ⁿ)`. -/
theorem bony_decomp_lpMulTop {n : ℕ} {f g : Lp ℂ ⊤ (torusMeasure n)}
    (hf : MemBesov 0 1 1 (lpToDist n ⊤ f)) (hg : MemBesov 0 1 1 (lpToDist n ⊤ g)) :
    lpToDist n ⊤ (lpMulTop f g) =
      paraproduct (lpToDist n ⊤ f) (lpToDist n ⊤ g) +
      paraproduct (lpToDist n ⊤ g) (lpToDist n ⊤ f) +
      resonantRem (lpToDist n ⊤ f) (lpToDist n ⊤ g) := by
  have hres : ResonantSummable (lpToDist n ⊤ f) (lpToDist n ⊤ g) :=
    resonantSummable_of_endpoint (s := 0) (t := 0) (add_zero 0) (p := 1) (p₁ := 1) (p₂ := ⊤)
      le_rfl le_rfl le_top (by simp) (by simp) hf
      ((besovNorm_lpToDist_le g).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top g)))
  refine bony_decomp_of_tendsto_fourierCoeff hres fun m => ?_
  rw [fourierCoeff_lpToDist]
  have hf_L1 := lpLow_tendsto_L1_of_memBesov_zero_one f hf
  have hg_L1 := lpLow_tendsto_L1_of_memBesov_zero_one g hg
  have hfg_bd : ∀ J : ℕ, ‖(lpLowSmooth (J : ℤ) (lpToDist n ⊤ f) *
        lpLowSmooth (J : ℤ) (lpToDist n ⊤ g)).fourierCoeff m -
      torusFourierCoeff n (lpMulTop f g : Torus n → ℂ) m‖ ≤
      lpUniformConst n * ‖f‖ *
        (eLpNorm (fun x => (lpLowSmooth (J : ℤ) (lpToDist n ⊤ g)).onTorus x -
            (g : Torus n → ℂ) x) 1 (torusMeasure n)).toReal +
      ‖g‖ *
        (eLpNorm (fun x => (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus x -
            (f : Torus n → ℂ) x) 1 (torusMeasure n)).toReal := by
    intro J
    set fJ := (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus
    set gJ := (lpLowSmooth (J : ℤ) (lpToDist n ⊤ g)).onTorus
    have hdiff : (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f) *
          lpLowSmooth (J : ℤ) (lpToDist n ⊤ g)).fourierCoeff m -
        torusFourierCoeff n (lpMulTop f g : Torus n → ℂ) m =
        ∫ t : Torus n, UnitAddTorus.mFourier (-m) t •
          (fJ t * (gJ t - (g : Torus n → ℂ) t) + (fJ t - (f : Torus n → ℂ) t) *
            (g : Torus n → ℂ) t) ∂(torusMeasure n) := by
      have hi1 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t • (fJ t * gJ t))
          (torusMeasure n) :=
        ((UnitAddTorus.mFourier (-m)).continuous.smul
          (fJ.continuous.mul gJ.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t •
          (lpMulTop f g : Torus n → ℂ) t) (torusMeasure n) :=
        ((Lp.memLp (lpMulTop f g)).integrable le_top).bdd_mul (c := 1)
          (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
          (Eventually.of_forall fun t => le_of_eq (by
            simp [UnitAddTorus.mFourier, fourier_apply]))
      change (∫ t, UnitAddTorus.mFourier (-m) t • (fJ t * gJ t) ∂(torusMeasure n)) -
          (∫ t, UnitAddTorus.mFourier (-m) t • (lpMulTop f g : Torus n → ℂ) t
            ∂(torusMeasure n)) = _
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae ((lpMulTop_coeFn f g).mono fun t ht => ?_)
      simp only [ht, smul_eq_mul]; ring
    rw [hdiff]
    have hterm1_ae : ∀ᵐ t ∂(torusMeasure n), ‖fJ t‖ ≤ lpUniformConst n * ‖f‖ := by
      have hbd := eLpNorm_lpLow_le (p := ⊤) (J : ℤ) f
      have hfin : eLpNorm (fJ : Torus n → ℂ) ⊤ (torusMeasure n) ≠ ⊤ :=
        (fJ.continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top f).ne) hbd
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpUniformConst_nonneg n),
        ← Lp.norm_def] at htr
      have htop_fJ : eLpNorm (fJ : Torus n → ℂ) ⊤ (torusMeasure n) =
          eLpNormEssSup (fJ : Torus n → ℂ) (torusMeasure n) := by
        rw [eLpNorm_exponent_top]; exact fJ.continuous.aestronglyMeasurable
      filter_upwards [ae_le_eLpNormEssSup (f := (fJ : Torus n → ℂ)) (μ := torusMeasure n)]
        with t ht
      rw [← htop_fJ] at ht
      have ht' := ENNReal.toReal_mono hfin ht
      rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at ht'
      exact ht'.trans htr
    have hterm2_ae : ∀ᵐ t ∂(torusMeasure n), ‖(g : Torus n → ℂ) t‖ ≤ ‖g‖ := by
      have htop_g : eLpNorm (g : Torus n → ℂ) ⊤ (torusMeasure n) =
          eLpNormEssSup (g : Torus n → ℂ) (torusMeasure n) := by
        rw [eLpNorm_exponent_top]; exact Lp.aestronglyMeasurable g
      filter_upwards [ae_le_eLpNormEssSup (f := (g : Torus n → ℂ)) (μ := torusMeasure n)]
        with t ht
      rw [← htop_g] at ht
      have ht' := ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne ht
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ← Lp.norm_def] at ht'
    have hnorm_int := norm_integral_le_integral_norm
      (f := fun t : Torus n => UnitAddTorus.mFourier (-m) t •
        (fJ t * (gJ t - (g : Torus n → ℂ) t) + (fJ t - (f : Torus n → ℂ) t) *
          (g : Torus n → ℂ) t)) (μ := torusMeasure n)
    have hint_g : Integrable (fun t : Torus n => ‖gJ t - (g : Torus n → ℂ) t‖)
        (torusMeasure n) :=
      ((gJ.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).sub ((Lp.memLp g).integrable le_top)).norm
    have hint_f : Integrable (fun t : Torus n => ‖fJ t - (f : Torus n → ℂ) t‖)
        (torusMeasure n) :=
      ((fJ.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).sub ((Lp.memLp f).integrable le_top)).norm
    have hdom : Integrable (fun t : Torus n =>
        lpUniformConst n * ‖f‖ * ‖gJ t - (g : Torus n → ℂ) t‖ +
        ‖g‖ * ‖fJ t - (f : Torus n → ℂ) t‖) (torusMeasure n) :=
      (hint_g.const_mul _).add (hint_f.const_mul _)
    have h_ae_le : ∀ᵐ t ∂(torusMeasure n),
        ‖UnitAddTorus.mFourier (-m) t •
          (fJ t * (gJ t - (g : Torus n → ℂ) t) + (fJ t - (f : Torus n → ℂ) t) *
            (g : Torus n → ℂ) t)‖ ≤
        lpUniformConst n * ‖f‖ * ‖gJ t - (g : Torus n → ℂ) t‖ +
        ‖g‖ * ‖fJ t - (f : Torus n → ℂ) t‖ := by
      filter_upwards [hterm1_ae, hterm2_ae] with t h1 h2
      rw [norm_smul, show ‖UnitAddTorus.mFourier (-m) t‖ = 1 by
        simp [UnitAddTorus.mFourier, fourier_apply], one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) ?_
      rw [mul_comm ‖g‖]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have hnorm_int_le : (∫ t : Torus n, ‖UnitAddTorus.mFourier (-m) t •
          (fJ t * (gJ t - (g : Torus n → ℂ) t) + (fJ t - (f : Torus n → ℂ) t) *
            (g : Torus n → ℂ) t)‖ ∂(torusMeasure n)) ≤
        ∫ t : Torus n, (lpUniformConst n * ‖f‖ * ‖gJ t - (g : Torus n → ℂ) t‖ +
          ‖g‖ * ‖fJ t - (f : Torus n → ℂ) t‖) ∂(torusMeasure n) := by
      refine integral_mono_ae ?_ hdom h_ae_le
      refine Integrable.norm ?_
      have hi_a : Integrable (fun t => fJ t * (gJ t - (g : Torus n → ℂ) t)) (torusMeasure n) :=
        ((gJ.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).sub ((Lp.memLp g).integrable le_top)).bdd_mul
          fJ.continuous.aestronglyMeasurable
          (Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm fJ t)
      have hi_b : Integrable (fun t => (fJ t - (f : Torus n → ℂ) t) * (g : Torus n → ℂ) t)
          (torusMeasure n) := by
        have h1 := ((fJ.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).sub ((Lp.memLp f).integrable le_top)).bdd_mul
          (Lp.aestronglyMeasurable g) hterm2_ae
        exact h1.congr (Eventually.of_forall fun t => mul_comm _ _)
      exact (hi_a.add hi_b).bdd_mul (c := 1)
        (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => le_of_eq (by
          simp [UnitAddTorus.mFourier, fourier_apply]))
    refine (hnorm_int.trans hnorm_int_le).trans_eq ?_
    rw [integral_add (hint_g.const_mul _) (hint_f.const_mul _),
      integral_const_mul, integral_const_mul]
    have hL1_eq : ∀ h : Torus n → ℂ, Integrable h (torusMeasure n) →
        (∫ t, ‖h t‖ ∂(torusMeasure n)) = (eLpNorm h 1 (torusMeasure n)).toReal := fun h hh => by
      rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
        integral_norm_eq_lintegral_eNorm hh.aestronglyMeasurable]
    rw [hL1_eq (fun t => gJ t - (g : Torus n → ℂ) t)
        ((gJ.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).sub ((Lp.memLp g).integrable le_top)),
      hL1_eq (fun t => fJ t - (f : Torus n → ℂ) t)
        ((fJ.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).sub ((Lp.memLp f).integrable le_top))]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero_f : Tendsto (fun J : ℕ =>
      (eLpNorm (fun x => (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus x - (f : Torus n → ℂ) x)
        1 (torusMeasure n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hf_L1
  have hzero_g : Tendsto (fun J : ℕ =>
      (eLpNorm (fun x => (lpLowSmooth (J : ℤ) (lpToDist n ⊤ g)).onTorus x - (g : Torus n → ℂ) x)
        1 (torusMeasure n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hg_L1
  have hupper : Tendsto (fun J : ℕ =>
      lpUniformConst n * ‖f‖ *
        (eLpNorm (fun x => (lpLowSmooth (J : ℤ) (lpToDist n ⊤ g)).onTorus x -
            (g : Torus n → ℂ) x) 1 (torusMeasure n)).toReal +
      ‖g‖ *
        (eLpNorm (fun x => (lpLowSmooth (J : ℤ) (lpToDist n ⊤ f)).onTorus x -
            (f : Torus n → ℂ) x) 1 (torusMeasure n)).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hzero_g.const_mul _).add (hzero_f.const_mul _)
  exact squeeze_zero (fun _ => norm_nonneg _) hfg_bd hupper

/-- Exact Bony decomposition for smooth periodic functions `φ, ψ ∈ C^∞(𝕋ⁿ)`:
`φ * ψ = T_φ ψ + T_ψ φ + R(φ, ψ)` in `𝒟'(𝕋ⁿ)`. -/
theorem bony_decomp_smooth {n : ℕ} (φ ψ : SmoothPeriodic n) :
    smoothToDist n (φ * ψ) =
      paraproduct (smoothToDist n φ) (smoothToDist n ψ) +
      paraproduct (smoothToDist n ψ) (smoothToDist n φ) +
      resonantRem (smoothToDist n φ) (smoothToDist n ψ) := by
  have hcoe : ∀ χ : SmoothPeriodic n,
      lpToDist n ⊤ (continuousToLp n ⊤ χ.onTorus) = smoothToDist n χ := fun χ => by
    rw [← lpToDist_comp_smoothToLp n ⊤ χ]
    congr 1
  have hmem : ∀ χ : SmoothPeriodic n,
      MemBesov 0 1 1 (lpToDist n ⊤ (continuousToLp n ⊤ χ.onTorus)) := fun χ => by
    rw [hcoe χ]
    have hlt := besovNorm_lt_s (n := n) (s₁ := 1) (s₂ := 0) zero_lt_one 1 (q₁ := 2) (q₂ := 1)
      (by norm_num) le_rfl (smoothToDist n χ)
    have h12 : besovNorm 1 1 2 (smoothToDist n χ) ≤ besovNorm 1 2 2 (smoothToDist n χ) :=
      besovNorm_mono_p 1 (by norm_num : (1 : ℝ≥0∞) ≤ 2) 2 (smoothToDist n χ)
    have hsobo : besovNorm 1 2 2 (smoothToDist n χ) < ⊤ := by
      have h2 := (besovNorm_two_two_equiv_sobolevH 1 (smoothToDist n χ)).2
      refine lt_of_le_of_lt h2 (ENNReal.mul_lt_top (besovL2UpperConst_ne_top 1).lt_top ?_)
      unfold sobolevHNorm
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
      unfold sobolevHNormSq
      have hsum : Summable (fun m : Freq n =>
          (freqBracket m * ‖(smoothToSchw n χ) m‖) ^ 2) := by
        obtain ⟨C, _, hC⟩ := (smoothToSchw n χ).decay (n + 2)
        have hsum_br := summable_freqBracket_inv_pow_succ n
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_)
          (hsum_br.mul_left (C ^ 2))
        have hbm : 1 ≤ freqBracket m := freqBracket_ge_one m
        have hbpos : 0 < freqBracket m := freqBracket_pos m
        have h1 : freqBracket m * ‖(smoothToSchw n χ) m‖ ≤
            C * (freqBracket m ^ (n + 1))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hbpos _)]
          calc freqBracket m * ‖(smoothToSchw n χ) m‖ * freqBracket m ^ (n + 1)
              = freqBracket m ^ (n + 2) * ‖(smoothToSchw n χ) m‖ := by rw [pow_succ]; ring
            _ ≤ C := hC m
        calc (freqBracket m * ‖(smoothToSchw n χ) m‖) ^ 2
            ≤ (C * (freqBracket m ^ (n + 1))⁻¹) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hbpos.le (norm_nonneg _)) h1 2
          _ = C ^ 2 * ((freqBracket m ^ (n + 1))⁻¹) ^ 2 := mul_pow _ _ _
          _ ≤ C ^ 2 * (freqBracket m ^ (n + 1))⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
              rw [inv_pow, ← pow_mul,
                inv_le_inv₀ (pow_pos hbpos _) (pow_pos hbpos _)]
              exact pow_le_pow_right₀ hbm (by omega)
      have hconv : (∑' m : Freq n,
          ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2) *
            (freqBracket m * ‖(smoothToSchw n χ) m‖) ^ 2)) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun _ => mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _))
          (hsum.mul_left _)]
        exact ENNReal.ofReal_lt_top
      refine lt_of_le_of_lt (tsum_le_tsum fun m => ?_) hconv
      rw [fourierCoeff_smoothToDist, Real.rpow_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : freqBracket m ^ 2 = 1 + freqNormSq m := by
        unfold freqBracket
        exact Real.sq_sqrt (add_nonneg zero_le_one
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hbr_le : 1 + (2 * Real.pi) ^ 2 * freqNormSq m ≤
          (1 + (2 * Real.pi) ^ 2) * freqBracket m ^ 2 := by
        rw [hsq]
        have hfn : 0 ≤ freqNormSq m := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [sq_nonneg (2 * Real.pi)]
      calc (1 + (2 * Real.pi) ^ 2 * freqNormSq m) * ‖χ.fourierCoeff m‖ ^ 2
          ≤ (1 + (2 * Real.pi) ^ 2) * freqBracket m ^ 2 * ‖χ.fourierCoeff m‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hbr_le (sq_nonneg _)
        _ = (1 + (2 * Real.pi) ^ 2) * (freqBracket m * ‖(smoothToSchw n χ) m‖) ^ 2 := by
            have hfc : (smoothToSchw n χ) m = χ.fourierCoeff m := rfl
            rw [hfc]; ring
    exact lt_of_le_of_lt hlt
      (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top)
        (lt_of_le_of_lt h12 hsobo))
  have h1 := bony_decomp_lpMulTop (hmem φ) (hmem ψ)
  rw [lpMulTop_continuousToLp, ← SmoothPeriodic.onTorus_mul, hcoe, hcoe, hcoe] at h1
  exact h1

/-- Explicit Moser tame product constant for `s > 0`:
`lpUniformConst n ^ 2 * (besovBandedConst 2 s + remainderSeqConst s 0 4)`. -/
def moserTameConst (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lpUniformConst n ^ 2) * (besovBandedConst 2 s + remainderSeqConst s 0 4)

theorem moserTameConst_ne_top (n : ℕ) (s : ℝ) : moserTameConst n s ≠ ⊤ := by
  unfold moserTameConst besovBandedConst remainderSeqConst
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)

/-- **Moser tame product estimate (`Theorem 4.1 (3a)`)**:
for `s > 0`, `1 ≤ p, q ≤ ∞`, and `u, v ∈ L^∞(𝕋ⁿ)`,
`‖u v‖_{B^s_{p,q}} ≤ C_{n,s} (‖u‖_{L^∞} ‖v‖_{B^s_{p,q}} + ‖v‖_{L^∞} ‖u‖_{B^s_{p,q}})`. -/
theorem besovNorm_moser_tame_product {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (u v : Lp ℂ ⊤ (torusMeasure n)) :
    besovNorm s p q (lpToDist n ⊤ (lpMulTop u v)) ≤
      moserTameConst n s *
        (eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ v) +
         eLpNorm (v : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ u)) := by
  by_cases hu0 : eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) = 0
  · have hae : (u : Torus n → ℂ) =ᵐ[torusMeasure n] 0 :=
      (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp hu0
    have hmul0 : lpMulTop u v = 0 := by
      apply Lp.ext
      filter_upwards [lpMulTop_coeFn u v, hae, Lp.coeFn_zero ℂ (⊤ : ℝ≥0∞) (torusMeasure n)]
        with x h1 h2 h3
      rw [h1, h2, h3]; simp
    rw [hmul0, map_zero, besovNorm_zero]; exact zero_le
  by_cases hv0 : eLpNorm (v : Torus n → ℂ) ⊤ (torusMeasure n) = 0
  · have hae : (v : Torus n → ℂ) =ᵐ[torusMeasure n] 0 :=
      (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp hv0
    have hmul0 : lpMulTop u v = 0 := by
      apply Lp.ext
      filter_upwards [lpMulTop_coeFn u v, hae, Lp.coeFn_zero ℂ (⊤ : ℝ≥0∞) (torusMeasure n)]
        with x h1 h2 h3
      rw [h1, h2, h3]; simp
    rw [hmul0, map_zero, besovNorm_zero]; exact zero_le
  have hCpos : moserTameConst n s ≠ 0 := by
    unfold moserTameConst besovBandedConst
    have hbpos : 0 < ENNReal.ofReal (((2 * 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((2 : ℝ) * |s|)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (lpUniformConst_pos n))).ne'
      (ne_of_gt (lt_of_lt_of_le hbpos le_self_add))
  by_cases hv_top : besovNorm s p q (lpToDist n ⊤ v) = ⊤
  · rw [hv_top, ENNReal.mul_top hu0, top_add, ENNReal.mul_top hCpos]; exact le_top
  by_cases hu_top : besovNorm s p q (lpToDist n ⊤ u) = ⊤
  · rw [hu_top, ENNReal.mul_top hv0, add_top, ENNReal.mul_top hCpos]; exact le_top
  have hmem01 : ∀ w : Lp ℂ ⊤ (torusMeasure n), besovNorm s p q (lpToDist n ⊤ w) ≠ ⊤ →
      MemBesov 0 1 1 (lpToDist n ⊤ w) := fun w hw => by
    have h1 := besovNorm_lt_s (n := n) hs 1 (q₁ := q) (q₂ := 1) hq le_rfl (lpToDist n ⊤ w)
    have h2 := besovNorm_mono_p s hp q (lpToDist n ⊤ w)
    exact lt_of_le_of_lt h1
      (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top)
        (lt_of_le_of_lt h2 (lt_top_iff_ne_top.mpr hw)))
  rw [bony_decomp_lpMulTop (hmem01 u hu_top) (hmem01 v hv_top)]
  have hadd1 := besovNorm_add_le s hp hq
    (paraproduct (lpToDist n ⊤ u) (lpToDist n ⊤ v) + paraproduct (lpToDist n ⊤ v) (lpToDist n ⊤ u))
    (resonantRem (lpToDist n ⊤ u) (lpToDist n ⊤ v))
  have hadd2 := besovNorm_add_le s hp hq
    (paraproduct (lpToDist n ⊤ u) (lpToDist n ⊤ v))
    (paraproduct (lpToDist n ⊤ v) (lpToDist n ⊤ u))
  have hT1 := besovNorm_paraproduct_lp_le s hp hq (p₁ := ⊤) (p₂ := p) (by simp)
    u (lpToDist n ⊤ v)
  have hT2 := besovNorm_paraproduct_lp_le s hp hq (p₁ := ⊤) (p₂ := p) (by simp)
    v (lpToDist n ⊤ u)
  have hR : besovNorm s p q (resonantRem (lpToDist n ⊤ u) (lpToDist n ⊤ v)) ≤
      ENNReal.ofReal (lpUniformConst n ^ 2) * remainderSeqConst s 0 4 *
        eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ v) := by
    have hR0 := besovNorm_resonantRem_le (s := s) (t := 0) (by linarith) hp le_top hp le_top hq hq
      (p₁ := ⊤) (p₂ := p) (q₁ := ⊤) (q₂ := q) (by simp) (by simp)
      (lpToDist n ⊤ u) (lpToDist n ⊤ v)
    rw [add_zero] at hR0
    calc besovNorm s p q (resonantRem (lpToDist n ⊤ u) (lpToDist n ⊤ v))
        ≤ ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s 0 4 *
            (ENNReal.ofReal (lpUniformConst n) * eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n)) *
            besovNorm s p q (lpToDist n ⊤ v) := by
          refine hR0.trans ?_
          gcongr
          exact besovNorm_lpToDist_le u
      _ = ENNReal.ofReal (lpUniformConst n ^ 2) * remainderSeqConst s 0 4 *
            eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ v) := by
          rw [sq, ENNReal.ofReal_mul (lpUniformConst_nonneg n)]; ring
  calc besovNorm s p q (paraproduct (lpToDist n ⊤ u) (lpToDist n ⊤ v) +
          paraproduct (lpToDist n ⊤ v) (lpToDist n ⊤ u) +
          resonantRem (lpToDist n ⊤ u) (lpToDist n ⊤ v))
      ≤ besovNorm s p q (paraproduct (lpToDist n ⊤ u) (lpToDist n ⊤ v)) +
          besovNorm s p q (paraproduct (lpToDist n ⊤ v) (lpToDist n ⊤ u)) +
          besovNorm s p q (resonantRem (lpToDist n ⊤ u) (lpToDist n ⊤ v)) :=
        hadd1.trans (add_le_add hadd2 le_rfl)
    _ ≤ ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s *
          eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ v) +
        ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s *
          eLpNorm (v : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ u) +
        ENNReal.ofReal (lpUniformConst n ^ 2) * remainderSeqConst s 0 4 *
          eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ v) :=
        add_le_add (add_le_add hT1 hT2) hR
    _ ≤ moserTameConst n s *
          (eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ v) +
           eLpNorm (v : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ u)) := by
        unfold moserTameConst
        have hle_v : ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s *
            eLpNorm (v : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ u) ≤
            ENNReal.ofReal (lpUniformConst n ^ 2) *
              (besovBandedConst 2 s + remainderSeqConst s 0 4) *
              (eLpNorm (v : Torus n → ℂ) ⊤ (torusMeasure n) *
                besovNorm s p q (lpToDist n ⊤ u)) := by
          rw [mul_assoc (ENNReal.ofReal _ * _)]
          gcongr; exact le_self_add
        have heq_u : ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s *
              eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ v) +
            ENNReal.ofReal (lpUniformConst n ^ 2) * remainderSeqConst s 0 4 *
              eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ v) =
            ENNReal.ofReal (lpUniformConst n ^ 2) *
              (besovBandedConst 2 s + remainderSeqConst s 0 4) *
              (eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) *
                besovNorm s p q (lpToDist n ⊤ v)) := by
          ring
        rw [mul_add]
        calc _ = (ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s *
                    eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) *
                    besovNorm s p q (lpToDist n ⊤ v) +
                  ENNReal.ofReal (lpUniformConst n ^ 2) * remainderSeqConst s 0 4 *
                    eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) *
                    besovNorm s p q (lpToDist n ⊤ v)) +
                  ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s *
                    eLpNorm (v : Torus n → ℂ) ⊤ (torusMeasure n) *
                    besovNorm s p q (lpToDist n ⊤ u) := by ring
          _ ≤ _ := by rw [heq_u]; exact add_le_add le_rfl hle_v

/-! ### Banach algebra structure on `BesovSpace n s p q` -/

/-- Continuous embedding `B^s_{p,q}(𝕋ⁿ) →L[ℂ] C(𝕋ⁿ)` in the algebra regime
`s > n/p ∨ (s = n/p ∧ q = 1)`. -/
def besovAlgToContinuous {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1)) :
    BesovSpace n s p q →L[ℂ] C(Torus n, ℂ) :=
  if hgt : (n : ℝ) * p⁻¹.toReal < s then
    (besovCriticalToContinuous n p).comp (besovEmbedS hgt p q 1)
  else
    have hEq : s = (n : ℝ) * p⁻¹.toReal ∧ q = 1 := hcrit.resolve_left hgt
    (besovCriticalToContinuous n p).comp
      ((besovCastS hEq.1 p 1).comp
        (besovEmbedQ s p (q₁ := q) (q₂ := 1) (le_of_eq hEq.2)))

theorem continuousToDist_besovAlgToContinuous {n : ℕ} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (u : BesovSpace n s p q) :
    continuousToDist n (besovAlgToContinuous s p q hcrit u) = u.toDist := by
  unfold besovAlgToContinuous
  split_ifs with hgt
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      continuousToDist_besovCriticalToContinuous, besovEmbedS_toDist]
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      continuousToDist_besovCriticalToContinuous, besovCastS_toDist, besovEmbedQ_toDist]

theorem besovAlgToContinuous_injective {n : ℕ} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1)) :
    Function.Injective (besovAlgToContinuous s p q hcrit) := fun u v h => by
  apply BesovSpace.ext
  rw [← continuousToDist_besovAlgToContinuous hcrit u,
    ← continuousToDist_besovAlgToContinuous hcrit v, h]

/-- Pointwise multiplication on `BesovSpace n s p q` in the Banach algebra regime
`s > 0` and `s > n/p ∨ (s = n/p ∧ q = 1)`. -/
def besovAlgMul {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (u v : BesovSpace n s p q) : BesovSpace n s p q :=
  ⟨continuousToDist n (besovAlgToContinuous s p q hcrit u * besovAlgToContinuous s p q hcrit v), by
    have hmul := besovNorm_moser_tame_product (n := n) hs (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q)
      (continuousToLp n ⊤ (besovAlgToContinuous s p q hcrit u))
      (continuousToLp n ⊤ (besovAlgToContinuous s p q hcrit v))
    rw [lpMulTop_continuousToLp] at hmul
    change besovNorm s p q (lpToDist n ⊤ (continuousToLp n ⊤
      (besovAlgToContinuous s p q hcrit u * besovAlgToContinuous s p q hcrit v))) < ⊤
    have hu_d : lpToDist n ⊤ (continuousToLp n ⊤ (besovAlgToContinuous s p q hcrit u)) =
        u.toDist := continuousToDist_besovAlgToContinuous hcrit u
    have hv_d : lpToDist n ⊤ (continuousToLp n ⊤ (besovAlgToContinuous s p q hcrit v)) =
        v.toDist := continuousToDist_besovAlgToContinuous hcrit v
    rw [hu_d, hv_d] at hmul
    refine lt_of_le_of_lt hmul (ENNReal.mul_lt_top (moserTameConst_ne_top n s).lt_top ?_)
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (Lp.eLpNorm_lt_top _) v.mem,
       ENNReal.mul_lt_top (Lp.eLpNorm_lt_top _) u.mem⟩⟩

theorem besovAlgToContinuous_mul {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (u v : BesovSpace n s p q) :
    besovAlgToContinuous s p q hcrit (besovAlgMul hs hcrit u v) =
      besovAlgToContinuous s p q hcrit u * besovAlgToContinuous s p q hcrit v := by
  apply continuousToDist_injective n
  rw [continuousToDist_besovAlgToContinuous]; rfl

/-- Multiplicative unit `1 ∈ BesovSpace n s p q` (constant function `1` on `𝕋ⁿ`). -/
def besovAlgOne (n : ℕ) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ q)] :
    BesovSpace n s p q :=
  ⟨smoothToDist n 1, by
    have hzero : ∀ j : ℤ, j ≠ -1 → lpBlockFun j (smoothToDist n 1) = 0 := fun j hj => by
      have hsp : lpBlockSmooth j (smoothToDist n 1) = 0 := by
        apply (smoothFourierEquiv n).injective; ext m
        change (lpBlockSmooth j (smoothToDist n 1)).fourierCoeff m = (smoothToSchw n 0) m
        rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist]
        by_cases hm : m = 0
        · subst hm
          have hnorm0 : ‖freqToEuc (0 : Freq n)‖ = 0 := by
            rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqNormSq]; simp
          have hb0 : dyadicBump j (freqToEuc (0 : Freq n)) = 0 := by
            by_cases hlt : j < -1
            · simp [dyadicBump, hlt]
            · exact dyadicBump_eq_zero_of_norm_le (by omega) (by rw [hnorm0]; positivity)
          simp [hb0]
        · have h1m : (1 : SmoothPeriodic n).fourierCoeff m = 0 := by
            have h1e : (1 : SmoothPeriodic n) = SmoothPeriodic.fourierChar 0 := by
              ext x; change (1 : ℂ) = Complex.exp _; simp
            rw [h1e, SmoothPeriodic.fourierCoeff_fourierChar]; simp [Ne.symm hm]
          simp [h1m]
      unfold lpBlockFun; rw [hsp, smoothPeriodic_onTorus_zero]
    have hle : besovNorm s p q (smoothToDist n 1) ≤
        besovNorm s p 1 (smoothToDist n 1) :=
      besovNorm_mono_q s p le_rfl (Fact.out : 1 ≤ q) (smoothToDist n 1)
    refine lt_of_le_of_lt hle ?_
    rw [besovNorm, besovSeqNorm_one, tsum_eq_single (-1 : ℤ) (fun j hj => by
      rw [hzero j hj, eLpNorm_zero, mul_zero])]
    exact ENNReal.mul_lt_top (dyadicWeight_ne_top s (-1)).lt_top
      ((lpBlockFun_continuous (-1) (smoothToDist n 1)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top⟩

theorem besovAlgToContinuous_one {n : ℕ} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1)) :
    besovAlgToContinuous s p q hcrit (besovAlgOne n s p q) = 1 := by
  apply continuousToDist_injective n
  rw [continuousToDist_besovAlgToContinuous]
  change smoothToDist n 1 = continuousToDist n 1
  rw [← lpToDist_comp_smoothToLp n ⊤ 1]
  unfold continuousToDist; simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  congr 1

theorem besovAlgMul_comm {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (u v : BesovSpace n s p q) :
    besovAlgMul hs hcrit u v = besovAlgMul hs hcrit v u := by
  apply besovAlgToContinuous_injective hcrit
  rw [besovAlgToContinuous_mul, besovAlgToContinuous_mul, mul_comm]

theorem besovAlgMul_assoc {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (u v w : BesovSpace n s p q) :
    besovAlgMul hs hcrit (besovAlgMul hs hcrit u v) w =
      besovAlgMul hs hcrit u (besovAlgMul hs hcrit v w) := by
  apply besovAlgToContinuous_injective hcrit
  simp only [besovAlgToContinuous_mul, mul_assoc]

theorem besovAlgMul_add {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (u v w : BesovSpace n s p q) :
    besovAlgMul hs hcrit u (v + w) = besovAlgMul hs hcrit u v + besovAlgMul hs hcrit u w := by
  apply besovAlgToContinuous_injective hcrit
  simp only [besovAlgToContinuous_mul, map_add, mul_add]

theorem besovAlgMul_smul {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (c : ℂ) (u v : BesovSpace n s p q) :
    besovAlgMul hs hcrit (c • u) v = c • besovAlgMul hs hcrit u v := by
  apply besovAlgToContinuous_injective hcrit
  simp only [besovAlgToContinuous_mul, map_smul, smul_mul_assoc]

theorem besovAlgOne_mul {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (u : BesovSpace n s p q) :
    besovAlgMul hs hcrit (besovAlgOne n s p q) u = u := by
  apply besovAlgToContinuous_injective hcrit
  rw [besovAlgToContinuous_mul, besovAlgToContinuous_one, one_mul]

/-- **Banach algebra submultiplicativity bound (`Theorem 4.1 (3b)`)**:
whenever `s > 0` and `s > n/p ∨ (s = n/p ∧ q = 1)` (in particular for `C_*^s = B^s_{∞,∞}`,
`s > 0`), there exists `C > 0` such that `‖u * v‖_{B^s_{p,q}} ≤ C ‖u‖_{B^s_{p,q}} ‖v‖_{B^s_{p,q}}`.
-/
theorem besovAlgMul_norm_le {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : BesovSpace n s p q,
      ‖besovAlgMul hs hcrit u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let ι := besovAlgToContinuous s p q hcrit
  set C : ℝ := 2 * (moserTameConst n s).toReal * ‖ι‖ + 1
  refine ⟨C, by positivity, fun u v => ?_⟩
  have hmul := besovNorm_moser_tame_product (n := n) hs (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q)
    (continuousToLp n ⊤ (ι u)) (continuousToLp n ⊤ (ι v))
  rw [lpMulTop_continuousToLp] at hmul
  have hu_d : lpToDist n ⊤ (continuousToLp n ⊤ (ι u)) = u.toDist :=
    continuousToDist_besovAlgToContinuous hcrit u
  have hv_d : lpToDist n ⊤ (continuousToLp n ⊤ (ι v)) = v.toDist :=
    continuousToDist_besovAlgToContinuous hcrit v
  rw [hu_d, hv_d] at hmul
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (moserTameConst_ne_top n s)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (Lp.eLpNorm_lt_top _).ne v.mem.ne,
        ENNReal.mul_ne_top (Lp.eLpNorm_lt_top _).ne u.mem.ne⟩)) hmul
  rw [ENNReal.toReal_mul, ENNReal.toReal_add
    (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top _).ne v.mem.ne)
    (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top _).ne u.mem.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def,
    continuousToLp_top_isometry n (ι u), continuousToLp_top_isometry n (ι v)] at htr
  change (besovNorm s p q (continuousToDist n (ι u * ι v))).toReal ≤ C * ‖u‖ * ‖v‖
  have hle_u : ‖ι u‖ ≤ ‖ι‖ * ‖u‖ := ι.le_opNorm u
  have hle_v : ‖ι v‖ ≤ ‖ι‖ * ‖v‖ := ι.le_opNorm v
  have h1 : (moserTameConst n s).toReal * (‖ι u‖ * ‖v‖ + ‖ι v‖ * ‖u‖) ≤
      (moserTameConst n s).toReal * (‖ι‖ * ‖u‖ * ‖v‖ + ‖ι‖ * ‖v‖ * ‖u‖) := by
    gcongr
  have h2 : (moserTameConst n s).toReal * (‖ι‖ * ‖u‖ * ‖v‖ + ‖ι‖ * ‖v‖ * ‖u‖) =
      (2 * (moserTameConst n s).toReal * ‖ι‖) * ‖u‖ * ‖v‖ := by ring
  have h3 : (2 * (moserTameConst n s).toReal * ‖ι‖) * ‖u‖ * ‖v‖ ≤ C * ‖u‖ * ‖v‖ := by
    dsimp only [C]
    have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
    nlinarith
  exact htr.trans (h1.trans (h2.le.trans h3))

/-- **Zygmund spaces `C_*^s(𝕋ⁿ) = B^s_{∞,∞}(𝕋ⁿ)` are Banach algebras for every `s > 0`**. -/
theorem holderZygmund_banach_algebra (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ (mul : BesovSpace n s ⊤ ⊤ → BesovSpace n s ⊤ ⊤ → BesovSpace n s ⊤ ⊤) (C : ℝ),
      0 < C ∧
      (∀ u v, besovAlgToContinuous s ⊤ ⊤ (Or.inl (by simpa using hs)) (mul u v) =
        besovAlgToContinuous s ⊤ ⊤ (Or.inl (by simpa using hs)) u *
        besovAlgToContinuous s ⊤ ⊤ (Or.inl (by simpa using hs)) v) ∧
      (∀ u v, ‖mul u v‖ ≤ C * ‖u‖ * ‖v‖) := by
  have hcrit : (n : ℝ) * (⊤ : ℝ≥0∞)⁻¹.toReal < s ∨
      (s = (n : ℝ) * (⊤ : ℝ≥0∞)⁻¹.toReal ∧ (⊤ : ℝ≥0∞) = 1) := Or.inl (by simpa using hs)
  obtain ⟨C, hC, hbd⟩ := besovAlgMul_norm_le (n := n) hs (p := ⊤) (q := ⊤) hcrit
  exact ⟨besovAlgMul hs hcrit, C, hC, fun u v => besovAlgToContinuous_mul hs hcrit u v, hbd⟩

/-! ### Part 5: Theorem 4.1 (`thm:book-bony-paraproduct`) -/

/-- **Theorem 4.1 (Bony Decomposition, Paraproduct, and Resonant Remainder)**.
Faithful to `thm:book-bony-paraproduct` in Analysis Book Three on `𝕋ⁿ`:
1. Exact Bony decomposition `a * u = T_a u + T_u a + R(a, u)` with sharp annular support
   (`Δ_ℓ(S_{j-2} a · Δ_j u) = 0` for `|ℓ - j| ≥ 3`) and ball support
   (`Δ_ℓ(Δ_j a · Δ_k u) = 0` for `|j - k| ≤ 2, ℓ > k + 4`).
2. Paraproduct bounds: `L^{p₁} × B^s_{p₂, q} → B^s_{p, q}` for all `s ∈ ℝ`, and
   `B^t_{p₁, q₁} × B^s_{p₂, q₂} → B^{s+t}_{p, q}` for `t < 0`.
3. Resonant remainder bounds: `B^t_{p₁, q₁} × B^s_{p₂, q₂} → B^{s+t}_{p, q}` for `s + t > 0`,
   and endpoint `B^t_{p₁, q₁} × B^{-t}_{p₂, q₂} → B^0_{p, ∞}` for `s + t = 0, 1/q₁ + 1/q₂ ≥ 1`.
4. Moser tame product (`s > 0`) and Banach algebra structure of `B^s_{p,q}(𝕋ⁿ)` for `s > 0`
   with `s > n/p ∨ (s = n/p ∧ q = 1)` (including `C_*^s = B^s_{∞,∞}` for all `s > 0`). -/
theorem thm_bony_decomposition_paraproduct (n : ℕ) :
    ((∀ φ ψ : SmoothPeriodic n,
        smoothToDist n (φ * ψ) =
          paraproduct (smoothToDist n φ) (smoothToDist n ψ) +
          paraproduct (smoothToDist n ψ) (smoothToDist n φ) +
          resonantRem (smoothToDist n φ) (smoothToDist n ψ)) ∧
      (∀ {ℓ j : ℤ}, 3 ≤ |ℓ - j| → ∀ a u : PeriodicDist n,
        lpBlock ℓ (smoothToDist n (paraproductTerm j a u)) = 0) ∧
      (∀ {ℓ j k : ℤ}, |j - k| ≤ 2 → k + 4 < ℓ → ∀ a u : PeriodicDist n,
        lpBlock ℓ (smoothToDist n (lpBlockSmooth j a * lpBlockSmooth k u)) = 0)) ∧
    ((∀ (s : ℝ) {p p₁ p₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)], 1 ≤ p → 1 ≤ q → p⁻¹ = p₁⁻¹ + p₂⁻¹ →
        ∀ (a : Lp ℂ p₁ (torusMeasure n)) (u : PeriodicDist n),
          besovNorm s p q (paraproduct (lpToDist n p₁ a) u) ≤
            ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s *
              eLpNorm (a : Torus n → ℂ) p₁ (torusMeasure n) * besovNorm s p₂ q u) ∧
      (∀ {s t : ℝ}, t < 0 → ∀ {p p₁ p₂ q q₁ q₂ : ℝ≥0∞},
        1 ≤ p → 1 ≤ p₁ → 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q →
        p⁻¹ = p₁⁻¹ + p₂⁻¹ → q⁻¹ = min 1 (q₁⁻¹ + q₂⁻¹) →
        ∀ a u : PeriodicDist n,
          besovNorm (s + t) p q (paraproduct a u) ≤
            ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (s + t) *
              paraproductSeqConst t * besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u)) ∧
    ((∀ {s t : ℝ}, 0 < s + t → ∀ {p p₁ p₂ q q₁ q₂ : ℝ≥0∞},
        1 ≤ p → 1 ≤ p₁ → 1 ≤ p₂ → 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q →
        p⁻¹ = p₁⁻¹ + p₂⁻¹ → q⁻¹ = min 1 (q₁⁻¹ + q₂⁻¹) →
        ∀ a u : PeriodicDist n,
          besovNorm (s + t) p q (resonantRem a u) ≤
            ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s t 4 *
              besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u) ∧
      (∀ {s t : ℝ}, s + t = 0 → ∀ {p p₁ p₂ q₁ q₂ : ℝ≥0∞},
        1 ≤ p → 1 ≤ p₁ → 1 ≤ p₂ → 1 ≤ q₁ → 1 ≤ q₂ →
        p⁻¹ = p₁⁻¹ + p₂⁻¹ → (1 : ℝ≥0∞) ≤ q₁⁻¹ + q₂⁻¹ →
        ∀ a u : PeriodicDist n,
          besovNorm 0 p ⊤ (resonantRem a u) ≤
            ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 t *
              besovNorm t p₁ q₁ a * besovNorm s p₂ q₂ u)) ∧
    ((∀ {s : ℝ}, 0 < s → ∀ {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
        ∀ u v : Lp ℂ ⊤ (torusMeasure n),
          besovNorm s p q (lpToDist n ⊤ (lpMulTop u v)) ≤
            moserTameConst n s *
              (eLpNorm (u : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ v) +
               eLpNorm (v : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q (lpToDist n ⊤ u))) ∧
      (∀ {s : ℝ} (hs : 0 < s) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
        (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1)),
          ∃ C : ℝ, 0 < C ∧ ∀ u v : BesovSpace n s p q,
            besovAlgToContinuous s p q hcrit (besovAlgMul hs hcrit u v) =
              besovAlgToContinuous s p q hcrit u * besovAlgToContinuous s p q hcrit v ∧
            ‖besovAlgMul hs hcrit u v‖ ≤ C * ‖u‖ * ‖v‖)) := by
  refine ⟨⟨fun φ ψ => bony_decomp_smooth φ ψ,
      fun hℓj a u => lpBlock_paraproductTerm_eq_zero hℓj a u,
      fun hjk hℓk a u => lpBlock_resonant_mul_eq_zero hjk hℓk a u⟩,
    ⟨by
        intro s p p₁ p₂ q _ hp hq hprel a u
        exact besovNorm_paraproduct_lp_le s hp hq hprel a u,
      by
        intro s t ht p p₁ p₂ q q₁ q₂ hp hp₁ hq₁ hq₂ hq hprel hqrel a u
        exact besovNorm_paraproduct_neg_le ht hp hp₁ hq₁ hq₂ hq hprel
          (hqrel.le.trans (min_le_right _ _)) a u⟩,
    ⟨by
        intro s t hst p p₁ p₂ q q₁ q₂ hp hp₁ hp₂ hq₁ hq₂ hq hprel hqrel a u
        exact besovNorm_resonantRem_le hst hp hp₁ hp₂ hq₁ hq₂ hq hprel
          (hqrel.le.trans (min_le_right _ _)) a u,
      by
        intro s t hst p p₁ p₂ q₁ q₂ hp hp₁ hp₂ hq₁ hq₂ hprel hqrel a u
        exact besovNorm_resonantRem_endpoint_le hst hp hp₁ hp₂ hq₁ hq₂ hprel hqrel a u⟩,
    ⟨by
        intro s hs p q hp hq u v
        exact besovNorm_moser_tame_product hs hp hq u v,
      fun hs p q _ _ hcrit => by
        obtain ⟨C, hC, hbd⟩ := besovAlgMul_norm_le hs hcrit
        exact ⟨C, hC, fun u v => ⟨besovAlgToContinuous_mul hs hcrit u v, hbd u v⟩⟩⟩⟩

end BotgeAnalysis3Lean.Paradifferential
