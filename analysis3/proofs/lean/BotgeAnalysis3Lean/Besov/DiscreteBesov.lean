/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.YoungMinkowski
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Discrete Weighted Besov Sequence Spaces

This module provides the reusable weighted `ℓ^q(ℤ_{\ge -1})` sequence-space toolkit consumed by
Besov embeddings, Bony paraproducts, and Meyer paralinearization:

* `dyadicWeight`, `besovWeightedSeq`, and `besovSeqNorm`: weighted `ℓ^q` norm of
  `j ↦ 2^{js} a_j` over `{j : ℤ | -1 ≤ j}` for all `1 ≤ q ≤ ∞`, with monotonicity, homogeneity,
  Minkowski subadditivity (`besovSeqNorm_add_le`), countable subadditivity
  (`besovSeqNorm_tsum_le`), and Fatou's lemma (`besovSeqNorm_le_of_liminf`).
* Scale embeddings and compactness tools: `besovSeqNorm_mono_q`
  (`q₁ ≤ q₂ → ‖·‖_{s,q₂} ≤ ‖·‖_{s,q₁}`),
  `besovSeqNorm_lt_s` (`s₂ < s₁`), log-convex interpolation `besovSeqNorm_interp`
  (Theorem 2.2 (3)), and high-frequency tail decay `besovSeqNorm_tail_le`.
* Banded operator invariance (`besovSeqNorm_banded_le`) for partition independence, Bessel
  lifting, and paradifferential operator mapping.
* Bilinear discrete convolution estimates via `Core.ennrealDiscreteYoung_le` and discrete Hölder
  (`ennrealLpNorm_count_mul_le`): `discrete_paraproduct_seq_le`, `discrete_remainder_seq_le`,
  `discrete_remainder_endpoint_le`, and `discrete_meyer_seq_le`.
* Discrete `ℓ^q` duality (`besovSeqNorm_duality_le`) for `1 ≤ q, q' ≤ ∞` with `q⁻¹ + q'⁻¹ = 1`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core

namespace BotgeAnalysis3Lean.Besov

/-! ### Counting-measure `essSup` and discrete `ℓ^q` helpers -/

/-- Almost everywhere with respect to `Measure.count` on `ℤ` means everywhere. -/
theorem ae_count_int_iff {p : ℤ → Prop} :
    (∀ᵐ j ∂(Measure.count : Measure ℤ), p j) ↔ ∀ j : ℤ, p j := by
  refine ⟨fun h j => ?_, fun h => Eventually.of_forall h⟩
  rw [ae_iff] at h
  by_contra hpj
  have hsub : ({j} : Set ℤ) ⊆ {k : ℤ | ¬ p k} := Set.singleton_subset_iff.mpr hpj
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc
      (1 : ℝ≥0∞) = Measure.count ({j} : Set ℤ) := by rw [Measure.count_singleton]
      _ ≤ Measure.count {k : ℤ | ¬ p k} := measure_mono hsub
      _ = 0 := h
  exact not_lt_of_ge h1 zero_lt_one

/-- On `(ℤ, Measure.count)`, `essSup` equals the pointwise supremum `⨆ j : ℤ, u j`. -/
theorem essSup_count_int (u : ℤ → ℝ≥0∞) :
    essSup u (Measure.count : Measure ℤ) = ⨆ j : ℤ, u j := by
  apply le_antisymm
  · exact essSup_le_of_ae_le _ (Eventually.of_forall fun j => le_iSup u j)
  · refine iSup_le fun j => ?_
    exact ae_count_int_iff.mp (ae_le_essSup (f := u) (μ := (Measure.count : Measure ℤ))) j

/-- Explicit formula for `ennrealLpNorm u ∞ Measure.count` as a pointwise supremum. -/
theorem ennrealLpNorm_count_top (u : ℤ → ℝ≥0∞) :
    ennrealLpNorm u ∞ (Measure.count : Measure ℤ) = ⨆ j : ℤ, u j := by
  rw [ennrealLpNorm_top, essSup_count_int]

/-- Explicit formula for `ennrealLpNorm u 1 Measure.count` as a `tsum`. -/
theorem ennrealLpNorm_count_one (u : ℤ → ℝ≥0∞) :
    ennrealLpNorm u 1 (Measure.count : Measure ℤ) = ∑' j : ℤ, u j := by
  rw [ennrealLpNorm_one, lintegral_count]

/-- Explicit formula for `ennrealLpNorm u q Measure.count` for `0 < q < ∞`. -/
theorem ennrealLpNorm_count_of_ne_zero_ne_top {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ∞)
    (u : ℤ → ℝ≥0∞) :
    ennrealLpNorm u q (Measure.count : Measure ℤ) =
      (∑' j : ℤ, u j ^ q.toReal) ^ (1 / q.toReal) := by
  simp [ennrealLpNorm, hq0, hqt, lintegral_count]

/-- Pointwise dominance: every entry `u j` is bounded by `ennrealLpNorm u q Measure.count`
for `1 ≤ q ≤ ∞`. -/
theorem le_ennrealLpNorm_count {q : ℝ≥0∞} (hq : 1 ≤ q) (u : ℤ → ℝ≥0∞) (j : ℤ) :
    u j ≤ ennrealLpNorm u q (Measure.count : Measure ℤ) := by
  by_cases hqt : q = ∞
  · subst hqt
    rw [ennrealLpNorm_count_top]
    exact le_iSup u j
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    rw [ennrealLpNorm_count_of_ne_zero_ne_top hq0 hqt]
    calc
      u j = (u j ^ q.toReal) ^ (1 / q.toReal) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one]
      _ ≤ (∑' k : ℤ, u k ^ q.toReal) ^ (1 / q.toReal) :=
            ENNReal.rpow_le_rpow (le_tsum (fun k : ℤ => u k ^ q.toReal) j)
              (one_div_nonneg.mpr hqr.le)

/-- Homogeneity of `ennrealLpNorm` on `(ℤ, Measure.count)` for `1 ≤ q ≤ ∞`. -/
theorem ennrealLpNorm_count_const_mul {q : ℝ≥0∞} (hq : 1 ≤ q) (c : ℝ≥0∞) (u : ℤ → ℝ≥0∞) :
    ennrealLpNorm (fun j => c * u j) q (Measure.count : Measure ℤ) =
      c * ennrealLpNorm u q (Measure.count : Measure ℤ) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  by_cases hqt : q = ∞
  · subst hqt
    rw [ennrealLpNorm_count_top, ennrealLpNorm_count_top, ENNReal.mul_iSup]
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    rw [ennrealLpNorm_count_of_ne_zero_ne_top hq0 hqt,
      ennrealLpNorm_count_of_ne_zero_ne_top hq0 hqt]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hqr.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one]

/-- Monotonicity of discrete `ℓ^q` norms in the exponent: if `1 ≤ q₁ ≤ q₂ ≤ ∞`, then
`‖u‖_{ℓ^{q₂}(ℤ)} ≤ ‖u‖_{ℓ^{q₁}(ℤ)}`. -/
theorem ennrealLpNorm_count_anti_q {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (h12 : q₁ ≤ q₂)
    (u : ℤ → ℝ≥0∞) :
    ennrealLpNorm u q₂ (Measure.count : Measure ℤ) ≤
      ennrealLpNorm u q₁ (Measure.count : Measure ℤ) := by
  by_cases hq₂t : q₂ = ∞
  · subst hq₂t
    rw [ennrealLpNorm_count_top]
    exact iSup_le fun j => le_ennrealLpNorm_count hq₁ u j
  · have hq₁t : q₁ ≠ ∞ := ne_top_of_le_ne_top hq₂t h12
    have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
    have hq₂0 : q₂ ≠ 0 := (zero_lt_one.trans_le (hq₁.trans h12)).ne'
    have h1r : 0 < q₁.toReal := ENNReal.toReal_pos hq₁0 hq₁t
    have h2r : 0 < q₂.toReal := ENNReal.toReal_pos hq₂0 hq₂t
    have h12r : q₁.toReal ≤ q₂.toReal := (ENNReal.toReal_le_toReal hq₁t hq₂t).mpr h12
    set M := ennrealLpNorm u q₁ (Measure.count : Measure ℤ)
    by_cases hM0 : M = 0
    · have hu0 : ∀ j : ℤ, u j = 0 := fun j =>
        le_antisymm ((le_ennrealLpNorm_count hq₁ u j).trans_eq hM0) zero_le
      rw [ennrealLpNorm_count_of_ne_zero_ne_top hq₂0 hq₂t]
      simp only [hu0, ENNReal.zero_rpow_of_pos h2r, tsum_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr h2r), zero_le]
    by_cases hMt : M = ∞
    · rw [hMt]; exact le_top
    have hdiv_le : ∀ j : ℤ, (u j / M) ^ q₂.toReal ≤ (u j / M) ^ q₁.toReal := fun j => by
      have hle1 : u j / M ≤ 1 := ENNReal.div_le_of_le_mul (by
        rw [one_mul]; exact le_ennrealLpNorm_count hq₁ u j)
      have hsub : 0 ≤ q₂.toReal - q₁.toReal := sub_nonneg.mpr h12r
      calc
        (u j / M) ^ q₂.toReal
            = (u j / M) ^ (q₁.toReal + (q₂.toReal - q₁.toReal)) := by rw [add_sub_cancel]
        _ = (u j / M) ^ q₁.toReal * (u j / M) ^ (q₂.toReal - q₁.toReal) :=
              ENNReal.rpow_add_of_nonneg q₁.toReal (q₂.toReal - q₁.toReal) h1r.le hsub
        _ ≤ (u j / M) ^ q₁.toReal * (1 : ℝ≥0∞) ^ (q₂.toReal - q₁.toReal) := by
              gcongr
        _ = (u j / M) ^ q₁.toReal := by rw [ENNReal.one_rpow, mul_one]
    have hsum1 : ∑' j : ℤ, (u j / M) ^ q₁.toReal = 1 := by
      have hpow_ne0 : M ^ q₁.toReal ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hM0) hMt).ne'
      have hpow_net : M ^ q₁.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg h1r.le hMt
      have hMpow : ∑' j : ℤ, u j ^ q₁.toReal = M ^ q₁.toReal := by
        simp only [M, ennrealLpNorm_count_of_ne_zero_ne_top hq₁0 hq₁t, ← ENNReal.rpow_mul,
          one_div_mul_cancel h1r.ne', ENNReal.rpow_one]
      calc
        ∑' j : ℤ, (u j / M) ^ q₁.toReal
            = ∑' j : ℤ, u j ^ q₁.toReal / M ^ q₁.toReal := by
              refine tsum_congr fun j => ENNReal.div_rpow_of_nonneg (u j) M h1r.le
        _ = (∑' j : ℤ, u j ^ q₁.toReal) / M ^ q₁.toReal := by
              simp_rw [div_eq_mul_inv]
              exact ENNReal.tsum_mul_right
        _ = M ^ q₁.toReal / M ^ q₁.toReal := by rw [hMpow]
        _ = 1 := ENNReal.div_self hpow_ne0 hpow_net
    have hsum2 : ∑' j : ℤ, (u j / M) ^ q₂.toReal ≤ 1 :=
      (tsum_le_tsum hdiv_le).trans_eq hsum1
    have hsum2' : ∑' j : ℤ, u j ^ q₂.toReal ≤ M ^ q₂.toReal := by
      have hpow_ne0 : M ^ q₂.toReal ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hM0) hMt).ne'
      have hpow_net : M ^ q₂.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg h2r.le hMt
      have hrew : (∑' j : ℤ, u j ^ q₂.toReal) / M ^ q₂.toReal ≤ 1 := by
        calc
          (∑' j : ℤ, u j ^ q₂.toReal) / M ^ q₂.toReal
              = ∑' j : ℤ, u j ^ q₂.toReal / M ^ q₂.toReal := by
                simp_rw [div_eq_mul_inv]
                exact ENNReal.tsum_mul_right.symm
          _ = ∑' j : ℤ, (u j / M) ^ q₂.toReal := by
                refine tsum_congr fun j => (ENNReal.div_rpow_of_nonneg (u j) M h2r.le).symm
          _ ≤ 1 := hsum2
      have hmul := ENNReal.div_le_iff_le_mul (Or.inl hpow_ne0) (Or.inl hpow_net) |>.mp hrew
      simpa using hmul
    rw [ennrealLpNorm_count_of_ne_zero_ne_top hq₂0 hq₂t]
    calc
      (∑' j : ℤ, u j ^ q₂.toReal) ^ (1 / q₂.toReal)
          ≤ (M ^ q₂.toReal) ^ (1 / q₂.toReal) :=
            ENNReal.rpow_le_rpow hsum2' (one_div_nonneg.mpr h2r.le)
      _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel h2r.ne', ENNReal.rpow_one]

/-- General discrete Hölder inequality on `(ℤ, Measure.count)`: for any `1 ≤ q₁, q₂, q ≤ ∞`
satisfying `q⁻¹ ≤ q₁⁻¹ + q₂⁻¹` (in particular whenever `q⁻¹ = min 1 (q₁⁻¹ + q₂⁻¹)` or
`q = 1, q₁⁻¹ + q₂⁻¹ ≥ 1`),
`‖u * v‖_{ℓ^q(ℤ)} ≤ ‖u‖_{ℓ^{q₁}(ℤ)} * ‖v‖_{ℓ^{q₂}(ℤ)}`. -/
theorem ennrealLpNorm_count_mul_le {q₁ q₂ q : ℝ≥0∞}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq : 1 ≤ q) (hrel : q⁻¹ ≤ q₁⁻¹ + q₂⁻¹)
    (u v : ℤ → ℝ≥0∞) :
    ennrealLpNorm (fun j => u j * v j) q (Measure.count : Measure ℤ) ≤
      ennrealLpNorm u q₁ (Measure.count : Measure ℤ) *
        ennrealLpNorm v q₂ (Measure.count : Measure ℤ) := by
  by_cases hq₁t : q₁ = ∞
  · subst hq₁t
    rw [ENNReal.inv_top, zero_add] at hrel
    have h2q : q₂ ≤ q := ENNReal.inv_le_inv.mp hrel
    calc
      ennrealLpNorm (fun j => u j * v j) q Measure.count
          ≤ ennrealLpNorm (fun j => ennrealLpNorm u ∞ Measure.count * v j) q Measure.count := by
            refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) q
            have hle := le_ennrealLpNorm_count le_top u j
            gcongr
      _ = ennrealLpNorm u ∞ Measure.count * ennrealLpNorm v q Measure.count :=
            ennrealLpNorm_count_const_mul hq _ v
      _ ≤ ennrealLpNorm u ∞ Measure.count * ennrealLpNorm v q₂ Measure.count := by
            have hle := ennrealLpNorm_count_anti_q hq₂ h2q v
            gcongr
  by_cases hq₂t : q₂ = ∞
  · subst hq₂t
    rw [ENNReal.inv_top, add_zero] at hrel
    have h1q : q₁ ≤ q := ENNReal.inv_le_inv.mp hrel
    calc
      ennrealLpNorm (fun j => u j * v j) q Measure.count
          ≤ ennrealLpNorm (fun j => ennrealLpNorm v ∞ Measure.count * u j) q Measure.count := by
            refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) q
            rw [mul_comm (u j)]
            have hle := le_ennrealLpNorm_count le_top v j
            gcongr
      _ = ennrealLpNorm v ∞ Measure.count * ennrealLpNorm u q Measure.count :=
            ennrealLpNorm_count_const_mul hq _ u
      _ ≤ ennrealLpNorm v ∞ Measure.count * ennrealLpNorm u q₁ Measure.count := by
            have hle := ennrealLpNorm_count_anti_q hq₁ h1q u
            gcongr
      _ = ennrealLpNorm u q₁ Measure.count * ennrealLpNorm v ∞ Measure.count := mul_comm _ _
  -- Now both `q₁ < ∞` and `q₂ < ∞`.
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  have hq₂0 : q₂ ≠ 0 := (zero_lt_one.trans_le hq₂).ne'
  have h1r : 0 < q₁.toReal := ENNReal.toReal_pos hq₁0 hq₁t
  have h2r : 0 < q₂.toReal := ENNReal.toReal_pos hq₂0 hq₂t
  by_cases hsum_ge : (1 : ℝ≥0∞) ≤ q₁⁻¹ + q₂⁻¹
  · -- Subcase `1/q₁ + 1/q₂ ≥ 1`: reduce to `q = 1` via `ℓ^1 ↪ ℓ^q`, then Hölder with
    -- conjugate exponent `q₂' = (1 - q₁⁻¹)⁻¹ ≥ q₂`.
    have hq1_le : ennrealLpNorm (fun j => u j * v j) q Measure.count ≤
        ennrealLpNorm (fun j => u j * v j) 1 Measure.count :=
      ennrealLpNorm_count_anti_q le_rfl hq _
    refine hq1_le.trans ?_
    by_cases hq₁_one : q₁ = 1
    · subst hq₁_one
      rw [ennrealLpNorm_count_one, ennrealLpNorm_count_one]
      calc
        ∑' j : ℤ, u j * v j
            ≤ ∑' j : ℤ, u j * ennrealLpNorm v q₂ Measure.count :=
              tsum_le_tsum fun j => by
                have hle := le_ennrealLpNorm_count hq₂ v j
                gcongr
        _ = (∑' j : ℤ, u j) * ennrealLpNorm v q₂ Measure.count := ENNReal.tsum_mul_right
    · have h1r_gt : 1 < q₁.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq₁t).mpr
          (lt_of_le_of_ne hq₁ (Ne.symm hq₁_one))
      have hconj : q₁.toReal.HolderConjugate q₁.toReal.conjExponent :=
        Real.HolderConjugate.conjExponent h1r_gt
      have hq₂'_pos : 0 < q₁.toReal.conjExponent := hconj.symm.pos
      have hq₂_le_conj : q₂ ≤ ENNReal.ofReal q₁.toReal.conjExponent := by
        have hsum_real : 1 ≤ q₁.toReal⁻¹ + q₂.toReal⁻¹ := by
          have := (ENNReal.toReal_le_toReal ENNReal.one_ne_top
            (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hq₁0,
              ENNReal.inv_ne_top.mpr hq₂0⟩)).mpr hsum_ge
          rw [ENNReal.toReal_one, ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hq₁0)
            (ENNReal.inv_ne_top.mpr hq₂0), ENNReal.toReal_inv, ENNReal.toReal_inv] at this
          exact this
        have hinv_le : q₁.toReal.conjExponent⁻¹ ≤ q₂.toReal⁻¹ := by
          have := hconj.inv_add_inv_eq_one
          linarith
        have hreal_le : q₂.toReal ≤ q₁.toReal.conjExponent :=
          (inv_le_inv₀ hq₂'_pos h2r).mp hinv_le
        rw [← ENNReal.ofReal_toReal hq₂t]
        exact ENNReal.ofReal_le_ofReal hreal_le
      have hhold : ∑' j : ℤ, u j * v j ≤
          (∑' j : ℤ, u j ^ q₁.toReal) ^ (1 / q₁.toReal) *
            (∑' j : ℤ, v j ^ q₁.toReal.conjExponent) ^ (1 / q₁.toReal.conjExponent) := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) hconj
          (f := u) (g := v)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        simpa only [lintegral_count, Pi.mul_apply] using h
      calc
        ennrealLpNorm (fun j => u j * v j) 1 Measure.count
            = ∑' j : ℤ, u j * v j := ennrealLpNorm_count_one _
        _ ≤ ennrealLpNorm u q₁ Measure.count *
              ennrealLpNorm v (ENNReal.ofReal q₁.toReal.conjExponent) Measure.count := by
              rw [ennrealLpNorm_count_of_ne_zero_ne_top hq₁0 hq₁t,
                ennrealLpNorm_count_of_ne_zero_ne_top (ENNReal.ofReal_pos.mpr hq₂'_pos).ne'
                  ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq₂'_pos.le]
              exact hhold
        _ ≤ ennrealLpNorm u q₁ Measure.count * ennrealLpNorm v q₂ Measure.count := by
              have hle := ennrealLpNorm_count_anti_q hq₂ hq₂_le_conj v
              gcongr
  · -- Subcase `1/q₁ + 1/q₂ < 1`: define `r = (q₁⁻¹ + q₂⁻¹)⁻¹ > 1`, so `r ≤ q` and
    -- `‖u * v‖_{ℓ^q} ≤ ‖u * v‖_{ℓ^r} ≤ ‖u‖_{ℓ^{q₁}} * ‖v‖_{ℓ^{q₂}}`.
    push Not at hsum_ge
    set r : ℝ≥0∞ := (q₁⁻¹ + q₂⁻¹)⁻¹
    have hsum_pos : 0 < q₁⁻¹ + q₂⁻¹ :=
      pos_iff_ne_zero.mpr (by simp [hq₁t])
    have hr_gt1 : 1 < r := by
      simpa [r] using ENNReal.one_lt_inv.mpr hsum_ge
    have hr_ne_top : r ≠ ∞ := ENNReal.inv_ne_top.mpr hsum_pos.ne'
    have hr0 : r ≠ 0 := (zero_lt_one.trans hr_gt1).ne'
    have hr_le_q : r ≤ q := by
      have hinv : q⁻¹ ≤ r⁻¹ := by simpa [r] using hrel
      exact ENNReal.inv_le_inv.mp hinv
    have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_ne_top
    have hinv_eq : r.toReal / q₁.toReal + r.toReal / q₂.toReal = 1 := by
      have hsum_real : r.toReal⁻¹ = q₁.toReal⁻¹ + q₂.toReal⁻¹ := by
        have h := congr_arg ENNReal.toReal (show r⁻¹ = q₁⁻¹ + q₂⁻¹ by simp [r])
        rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hq₁0)
          (ENNReal.inv_ne_top.mpr hq₂0)] at h
        simp_rw [ENNReal.toReal_inv] at h
        exact h
      field_simp [hrr.ne', h1r.ne', h2r.ne'] at hsum_real ⊢
      linarith
    have hp1_gt1 : 1 < q₁.toReal / r.toReal := by
      rw [one_lt_div hrr]
      have hlt : q₁⁻¹ < q₁⁻¹ + q₂⁻¹ :=
        ENNReal.lt_add_right (ENNReal.inv_ne_top.mpr hq₁0) (ENNReal.inv_pos.mpr hq₂t).ne'
      have hlt' : r < q₁ := by
        have := ENNReal.inv_lt_inv.mpr hlt
        simpa [r] using this
      exact (ENNReal.toReal_lt_toReal hr_ne_top hq₁t).mpr hlt'
    have hconj : (q₁.toReal / r.toReal).HolderConjugate (q₂.toReal / r.toReal) := by
      refine Real.holderConjugate_iff.mpr ⟨hp1_gt1, ?_⟩
      simpa only [inv_div] using hinv_eq
    have hhold : ∑' j : ℤ, (u j * v j) ^ r.toReal ≤
        (∑' j : ℤ, (u j ^ r.toReal) ^ (q₁.toReal / r.toReal)) ^ (1 / (q₁.toReal / r.toReal)) *
          (∑' j : ℤ, (v j ^ r.toReal) ^ (q₂.toReal / r.toReal)) ^
            (1 / (q₂.toReal / r.toReal)) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) hconj
        (f := fun j => u j ^ r.toReal) (g := fun j => v j ^ r.toReal)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      simp only [lintegral_count] at h
      refine (le_of_eq (tsum_congr fun j =>
        ENNReal.mul_rpow_of_nonneg (u j) (v j) hrr.le)).trans h
    have hpow_r : ennrealLpNorm (fun j => u j * v j) r Measure.count ≤
        ennrealLpNorm u q₁ Measure.count * ennrealLpNorm v q₂ Measure.count := by
      rw [ennrealLpNorm_count_of_ne_zero_ne_top hr0 hr_ne_top,
        ennrealLpNorm_count_of_ne_zero_ne_top hq₁0 hq₁t,
        ennrealLpNorm_count_of_ne_zero_ne_top hq₂0 hq₂t]
      have hsimp :
          (∑' j : ℤ, (u j ^ r.toReal) ^ (q₁.toReal / r.toReal)) ^ (1 / (q₁.toReal / r.toReal)) *
              (∑' j : ℤ, (v j ^ r.toReal) ^ (q₂.toReal / r.toReal)) ^
                (1 / (q₂.toReal / r.toReal)) =
            (∑' j : ℤ, u j ^ q₁.toReal) ^ (r.toReal / q₁.toReal) *
              (∑' j : ℤ, v j ^ q₂.toReal) ^ (r.toReal / q₂.toReal) := by
        have e1 : ∀ j, (u j ^ r.toReal) ^ (q₁.toReal / r.toReal) = u j ^ q₁.toReal := fun j => by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hrr.ne']
        have e2 : ∀ j, (v j ^ r.toReal) ^ (q₂.toReal / r.toReal) = v j ^ q₂.toReal := fun j => by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hrr.ne']
        simp_rw [e1, e2, one_div_div]
      rw [hsimp] at hhold
      calc
        (∑' j : ℤ, (u j * v j) ^ r.toReal) ^ (1 / r.toReal)
            ≤ ((∑' j : ℤ, u j ^ q₁.toReal) ^ (r.toReal / q₁.toReal) *
                (∑' j : ℤ, v j ^ q₂.toReal) ^ (r.toReal / q₂.toReal)) ^ (1 / r.toReal) :=
              ENNReal.rpow_le_rpow hhold (one_div_nonneg.mpr hrr.le)
        _ = (∑' j : ℤ, u j ^ q₁.toReal) ^ ((r.toReal / q₁.toReal) * (1 / r.toReal)) *
              (∑' j : ℤ, v j ^ q₂.toReal) ^ ((r.toReal / q₂.toReal) * (1 / r.toReal)) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hrr.le),
                ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        _ = (∑' j : ℤ, u j ^ q₁.toReal) ^ (1 / q₁.toReal) *
              (∑' j : ℤ, v j ^ q₂.toReal) ^ (1 / q₂.toReal) := by
              have c1 : (r.toReal / q₁.toReal) * (1 / r.toReal) = 1 / q₁.toReal := by
                field_simp [hrr.ne', h1r.ne']
              have c2 : (r.toReal / q₂.toReal) * (1 / r.toReal) = 1 / q₂.toReal := by
                field_simp [hrr.ne', h2r.ne']
              rw [c1, c2]
    exact (ennrealLpNorm_count_anti_q hr_gt1.le hr_le_q _).trans hpow_r

/-! ### Dyadic geometric series in `ℝ≥0∞` -/

/-- Exact geometric sum `∑_{j ≥ N} 2^{-j α} = 2^{-N α} / (1 - 2^{-α})` in `ℝ≥0∞` for `α > 0`. -/
theorem tsum_two_rpow_ge {α : ℝ} (hα : 0 < α) (N : ℤ) :
    ∑' j : ℤ, (if N ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) else 0) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * α) / (1 - (2 : ℝ) ^ (-α))) := by
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hshift :
      ∑' j : ℤ, (if N ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) else 0) =
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * α) * r ^ k) := by
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (-((N + (k : ℤ) : ℤ) : ℝ) * α)) =
          ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * α) * r ^ k) := fun k => by
      congr 1
      have hpow : r ^ k = (2 : ℝ) ^ (-(k : ℝ) * α) := by
        simp only [r, ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [hpow, ← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    apply le_antisymm
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      classical
      let sf := s.filter (fun j : ℤ => N ≤ j)
      have h1 : ∑ j ∈ s, (if N ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) else 0) =
          ∑ j ∈ sf, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) := by
        rw [Finset.sum_filter]
      rw [h1]
      let g : ℤ → ℕ := fun j => (j - N).toNat
      have hinj : Set.InjOn g (sf : Set ℤ) := by
        intro j₁ hj₁ j₂ hj₂ hEq
        have h1' : N ≤ j₁ := (Finset.mem_filter.mp hj₁).2
        have h2' : N ≤ j₂ := (Finset.mem_filter.mp hj₂).2
        dsimp only [g] at hEq
        omega
      have h2 : ∑ j ∈ sf, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) =
          ∑ k ∈ sf.image g, ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * α) * r ^ k) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hNj : N ≤ j := (Finset.mem_filter.mp hj).2
        have hjEq : N + ((g j : ℕ) : ℤ) = j := by dsimp only [g]; omega
        rw [← hterm (g j), hjEq]
      rw [h2]
      exact sum_le_tsum (sf.image g)
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      classical
      let e : ℕ → ℤ := fun k => N + (k : ℤ)
      have hinj : Set.InjOn e (s : Set ℕ) := fun k₁ _ k₂ _ h => by dsimp only [e] at h; omega
      have h1 : ∑ k ∈ s, ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * α) * r ^ k) =
          ∑ j ∈ s.image e,
            (if N ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) else 0) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hle : N ≤ e k := by dsimp only [e]; omega
        rw [ite_eq_left_iff.mpr fun h => False.elim (h hle)]
        exact (hterm k).symm
      rw [h1]
      exact sum_le_tsum (s.image e)
  rw [hshift]
  have hsum_r : Summable (fun k : ℕ => (2 : ℝ) ^ (-(N : ℝ) * α) * r ^ k) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_r, tsum_mul_left,
    tsum_geometric_of_lt_one hr_pos.le hr_lt1, div_eq_mul_inv]

/-- Exact geometric sum `∑_{j ≤ N} 2^{j α} = 2^{N α} / (1 - 2^{-α})` in `ℝ≥0∞` for `α > 0`. -/
theorem tsum_two_rpow_le {α : ℝ} (hα : 0 < α) (N : ℤ) :
    ∑' j : ℤ, (if j ≤ N then ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) else 0) =
      ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * α) / (1 - (2 : ℝ) ^ (-α))) := by
  have hneg := tsum_two_rpow_ge hα (-N)
  have hcomp :
      ∑' j : ℤ, (if j ≤ N then ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) else 0) =
        ∑' j : ℤ, (if -N ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) else 0) := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun j => ?_
    simp only [Equiv.neg_apply, Int.cast_neg]
    by_cases h : -N ≤ j
    · have h' : -j ≤ N := by omega
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ -j ≤ N := by omega
      simp only [h, h', ↓reduceIte]
  rw [hcomp, hneg]
  congr 2
  simp only [Int.cast_neg, neg_neg]

/-! ### Dyadic weights and `besovSeqNorm` -/

/-- Dyadic weight `2^{j s}` in `ℝ≥0∞`, supported on `j ≥ -1` (and `0` for `j < -1`). -/
def dyadicWeight (s : ℝ) (j : ℤ) : ℝ≥0∞ :=
  if -1 ≤ j then ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) else 0

theorem dyadicWeight_of_ge {s : ℝ} {j : ℤ} (hj : -1 ≤ j) :
    dyadicWeight s j = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) := by
  simp [dyadicWeight, hj]

theorem dyadicWeight_of_lt {s : ℝ} {j : ℤ} (hj : j < -1) :
    dyadicWeight s j = 0 := by
  simp [dyadicWeight, not_le.mpr hj]

theorem dyadicWeight_ne_top (s : ℝ) (j : ℤ) : dyadicWeight s j ≠ ∞ := by
  unfold dyadicWeight
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

theorem dyadicWeight_pos {s : ℝ} {j : ℤ} (hj : -1 ≤ j) : 0 < dyadicWeight s j := by
  rw [dyadicWeight_of_ge hj]
  exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)

theorem dyadicWeight_add (s t : ℝ) (j : ℤ) :
    dyadicWeight (s + t) j = dyadicWeight s j * dyadicWeight t j := by
  unfold dyadicWeight
  split_ifs
  · rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
    congr 2; ring
  · simp

theorem dyadicWeight_zero_of_ge {j : ℤ} (hj : -1 ≤ j) : dyadicWeight 0 j = 1 := by
  simp [dyadicWeight, hj]

/-- Weighted dyadic sequence `j ↦ dyadicWeight s j * a j` (automatically zero for `j < -1`). -/
def besovWeightedSeq (s : ℝ) (a : ℤ → ℝ≥0∞) (j : ℤ) : ℝ≥0∞ :=
  dyadicWeight s j * a j

/-- Weighted `ℓ^q(ℤ_{\ge -1})` Besov sequence norm:
for `q = ∞`, `⨆ j ≥ -1, 2^{js} a_j`;
for `1 ≤ q < ∞`, `(∑_{j ≥ -1} (2^{js} a_j)^q)^{1/q}`;
and `0` for `q = 0`. -/
def besovSeqNorm (s : ℝ) (q : ℝ≥0∞) (a : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  ennrealLpNorm (besovWeightedSeq s a) q (Measure.count : Measure ℤ)

theorem besovSeqNorm_top (s : ℝ) (a : ℤ → ℝ≥0∞) :
    besovSeqNorm s ∞ a = ⨆ j : ℤ, dyadicWeight s j * a j :=
  ennrealLpNorm_count_top (besovWeightedSeq s a)

theorem besovSeqNorm_one (s : ℝ) (a : ℤ → ℝ≥0∞) :
    besovSeqNorm s 1 a = ∑' j : ℤ, dyadicWeight s j * a j :=
  ennrealLpNorm_count_one (besovWeightedSeq s a)

theorem besovSeqNorm_of_ne_zero_ne_top (s : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ∞)
    (a : ℤ → ℝ≥0∞) :
    besovSeqNorm s q a = (∑' j : ℤ, (dyadicWeight s j * a j) ^ q.toReal) ^ (1 / q.toReal) :=
  ennrealLpNorm_count_of_ne_zero_ne_top hq0 hqt (besovWeightedSeq s a)

theorem dyadicWeight_mul_le_besovSeqNorm {s : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (a : ℤ → ℝ≥0∞) (j : ℤ) :
    dyadicWeight s j * a j ≤ besovSeqNorm s q a :=
  le_ennrealLpNorm_count hq (besovWeightedSeq s a) j

theorem besovSeqNorm_mono {s : ℝ} {q : ℝ≥0∞} {a b : ℤ → ℝ≥0∞}
    (h : ∀ j : ℤ, -1 ≤ j → a j ≤ b j) :
    besovSeqNorm s q a ≤ besovSeqNorm s q b := by
  refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) q
  by_cases hj : -1 ≤ j
  · have hle := h j hj
    dsimp only [besovWeightedSeq]
    gcongr
  · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]

theorem besovSeqNorm_congr {s : ℝ} {q : ℝ≥0∞} {a b : ℤ → ℝ≥0∞}
    (h : ∀ j : ℤ, -1 ≤ j → a j = b j) :
    besovSeqNorm s q a = besovSeqNorm s q b :=
  le_antisymm (besovSeqNorm_mono fun j hj => (h j hj).le)
    (besovSeqNorm_mono fun j hj => (h j hj).ge)

theorem besovSeqNorm_zero (s : ℝ) (q : ℝ≥0∞) : besovSeqNorm s q 0 = 0 := by
  unfold besovSeqNorm ennrealLpNorm
  split_ifs with h0 htop
  · rfl
  · rw [essSup_count_int]
    simp [besovWeightedSeq]
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos h0 htop
    simp only [besovWeightedSeq, Pi.zero_apply, mul_zero, ENNReal.zero_rpow_of_pos hqr,
      lintegral_const, zero_mul, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqr)]

theorem besovSeqNorm_smul (s : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (c : ℝ≥0∞) (a : ℤ → ℝ≥0∞) :
    besovSeqNorm s q (fun j => c * a j) = c * besovSeqNorm s q a := by
  have hrew : besovWeightedSeq s (fun j => c * a j) = fun j => c * besovWeightedSeq s a j := by
    ext j; simp [besovWeightedSeq, mul_left_comm]
  unfold besovSeqNorm
  rw [hrew]
  exact ennrealLpNorm_count_const_mul hq c (besovWeightedSeq s a)

/-- Countable subadditivity (Minkowski / Fatou) for `besovSeqNorm` over `ℕ` and all `1 ≤ q ≤ ∞`. -/
theorem besovSeqNorm_tsum_le (s : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (f : ℕ → ℤ → ℝ≥0∞) :
    besovSeqNorm s q (fun j => ∑' k : ℕ, f k j) ≤ ∑' k : ℕ, besovSeqNorm s q (f k) := by
  have hrew : besovWeightedSeq s (fun j => ∑' k : ℕ, f k j) =
      fun j => ∫⁻ k, besovWeightedSeq s (f k) j ∂(Measure.count : Measure ℕ) := by
    ext j
    simp [besovWeightedSeq, lintegral_count, ENNReal.tsum_mul_left]
  unfold besovSeqNorm
  rw [hrew]
  have hmink := ennreal_minkowski_integral_le (μ := (Measure.count : Measure ℤ))
    (ν := (Measure.count : Measure ℕ)) hq
    (g := fun j k => besovWeightedSeq s (f k) j)
    Measurable.of_discrete.aemeasurable
  simpa only [lintegral_count] using hmink

/-- Finite-sum Minkowski inequality for `besovSeqNorm` (`1 ≤ q ≤ ∞`). -/
theorem besovSeqNorm_finset_sum_le {ι : Type*} (s : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (S : Finset ι) (f : ι → ℤ → ℝ≥0∞) :
    besovSeqNorm s q (fun j => ∑ k ∈ S, f k j) ≤ ∑ k ∈ S, besovSeqNorm s q (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change besovSeqNorm s q 0 ≤ 0
    exact (besovSeqNorm_zero s q).le
  | insert a S ha ih =>
    have hadd : ∀ u v : ℤ → ℝ≥0∞,
        besovSeqNorm s q (fun j => u j + v j) ≤ besovSeqNorm s q u + besovSeqNorm s q v := by
      intro u v
      let g : ℕ → ℤ → ℝ≥0∞ := fun k => if k = 0 then u else if k = 1 then v else 0
      have htsum_uv : ∀ j, ∑' k : ℕ, g k j = u j + v j := fun j => by
        rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
        · simp [g]
        · intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [g, hk.1, hk.2]
      have htsum_n : ∑' k : ℕ, besovSeqNorm s q (g k) =
          besovSeqNorm s q u + besovSeqNorm s q v := by
        rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
        · simp [g]
        · intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [g, hk.1, hk.2, besovSeqNorm_zero]
      have hle := besovSeqNorm_tsum_le s hq g
      simp_rw [htsum_uv] at hle
      exact hle.trans_eq htsum_n
    calc
      besovSeqNorm s q (fun j => ∑ k ∈ insert a S, f k j)
          = besovSeqNorm s q (fun j => f a j + ∑ k ∈ S, f k j) :=
            besovSeqNorm_congr fun j _ => Finset.sum_insert ha
      _ ≤ besovSeqNorm s q (f a) + besovSeqNorm s q (fun j => ∑ k ∈ S, f k j) := hadd _ _
      _ ≤ besovSeqNorm s q (f a) + ∑ k ∈ S, besovSeqNorm s q (f k) := by gcongr
      _ = ∑ k ∈ insert a S, besovSeqNorm s q (f k) :=
            (Finset.sum_insert (f := fun k => besovSeqNorm s q (f k)) ha).symm

/-- Minkowski triangle inequality for `besovSeqNorm` (`1 ≤ q ≤ ∞`). -/
theorem besovSeqNorm_add_le (s : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (a b : ℤ → ℝ≥0∞) :
    besovSeqNorm s q (fun j => a j + b j) ≤ besovSeqNorm s q a + besovSeqNorm s q b := by
  have h := besovSeqNorm_finset_sum_le s hq ({false, true} : Finset Bool)
    (fun t => if t then b else a)
  simpa [add_comm] using h

private theorem liminf_const_mul_ennreal {c : ℝ≥0∞} (hc : c ≠ ∞) (u : ℕ → ℝ≥0∞) :
    c * liminf u atTop = liminf (fun k => c * u k) atTop := by
  by_cases hc0 : c = 0
  · subst hc0
    simp [liminf_const]
  · simp only [Filter.liminf_eq_iSup_iInf_of_nat]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun n => ?_
    simpa only [iInf_subtype'] using
      (ENNReal.mul_iInf (f := fun i : {i : ℕ // n ≤ i} => u i.1) (fun h => False.elim (hc h)))

/-- Fatou's lemma for `besovSeqNorm` (`1 ≤ q ≤ ∞`), used in Besov completeness proofs. -/
theorem besovSeqNorm_le_of_liminf (s : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (f : ℕ → ℤ → ℝ≥0∞) :
    besovSeqNorm s q (fun j => liminf (fun k => f k j) atTop) ≤
      liminf (fun k => besovSeqNorm s q (f k)) atTop := by
  by_cases hqt : q = ∞
  · subst hqt
    rw [besovSeqNorm_top]
    simp_rw [besovSeqNorm_top]
    refine iSup_le fun j => ?_
    rw [liminf_const_mul_ennreal (dyadicWeight_ne_top s j)]
    simp only [Filter.liminf_eq_iSup_iInf_of_nat]
    refine iSup_le fun n => le_iSup_of_le n ?_
    refine le_iInf fun k => le_iInf fun hnk => ?_
    exact (iInf_le_of_le k (iInf_le _ hnk)).trans (le_iSup (fun m => dyadicWeight s m * f k m) j)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    have hqr_inv : 0 < 1 / q.toReal := one_div_pos.mpr hqr
    have hrpow_liminf : ∀ (α : ℝ), 0 < α → ∀ (u : ℕ → ℝ≥0∞),
        (liminf u atTop) ^ α = liminf (fun k => u k ^ α) atTop := fun α hα u => by
      let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
        { toFun := fun x => x ^ α
          invFun := fun x => x ^ (1 / α)
          left_inv := fun x => by
            dsimp only
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hα.ne', ENNReal.rpow_one]
          right_inv := fun x => by
            dsimp only
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hα.ne', ENNReal.rpow_one]
          map_rel_iff' := fun {a b} => by
            constructor
            · intro h
              change a ^ α ≤ b ^ α at h
              have h' := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hα.le)
              simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hα.ne', ENNReal.rpow_one] using h'
            · intro h
              exact ENNReal.rpow_le_rpow h hα.le }
      change e (liminf u atTop) = liminf (fun k => e (u k)) atTop
      simp only [Filter.liminf_eq_iSup_iInf_of_nat, _root_.map_iSup, _root_.map_iInf]
    rw [besovSeqNorm_of_ne_zero_ne_top s hq0 hqt]
    simp_rw [besovSeqNorm_of_ne_zero_ne_top s hq0 hqt]
    rw [← hrpow_liminf (1 / q.toReal) hqr_inv]
    refine ENNReal.rpow_le_rpow ?_ hqr_inv.le
    have hrew : ∀ j : ℤ, (dyadicWeight s j * liminf (fun k => f k j) atTop) ^ q.toReal =
        liminf (fun k => (dyadicWeight s j * f k j) ^ q.toReal) atTop := fun j => by
      rw [liminf_const_mul_ennreal (dyadicWeight_ne_top s j), hrpow_liminf q.toReal hqr]
    simp_rw [hrew]
    have hfatou :
        ∫⁻ j, liminf (fun k => (dyadicWeight s j * f k j) ^ q.toReal) atTop
            ∂(Measure.count : Measure ℤ) ≤
          liminf (fun k => ∫⁻ j, (dyadicWeight s j * f k j) ^ q.toReal
            ∂(Measure.count : Measure ℤ)) atTop :=
      lintegral_liminf_le' (fun _ => Measurable.of_discrete.aemeasurable)
    simpa only [lintegral_count] using hfatou

/-! ### Scale embeddings, log-convex interpolation, and tail decay -/

/-- Monotonicity of `besovSeqNorm` in the secondary exponent `q`: if `1 ≤ q₁ ≤ q₂ ≤ ∞`, then
`besovSeqNorm s q₂ a ≤ besovSeqNorm s q₁ a` (i.e. `B^s_{p,q₁} ↪ B^s_{p,q₂}`). -/
theorem besovSeqNorm_mono_q (s : ℝ) {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (h12 : q₁ ≤ q₂)
    (a : ℤ → ℝ≥0∞) :
    besovSeqNorm s q₂ a ≤ besovSeqNorm s q₁ a :=
  ennrealLpNorm_count_anti_q hq₁ h12 (besovWeightedSeq s a)

/-- Explicit scale-embedding constant `2^{s₁ - s₂} / (1 - 2^{-(s₁ - s₂)})` for `s₂ < s₁`. -/
def besovScaleConst (s₁ s₂ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (s₁ - s₂) / (1 - (2 : ℝ) ^ (-(s₁ - s₂))))

/-- Strict-regularity `ℓ^∞ → ℓ^1` embedding: if `s₂ < s₁`, then
`besovSeqNorm s₂ 1 a ≤ besovScaleConst s₁ s₂ * besovSeqNorm s₁ ∞ a`. -/
theorem besovSeqNorm_one_le_top_of_lt {s₁ s₂ : ℝ} (hs : s₂ < s₁) (a : ℤ → ℝ≥0∞) :
    besovSeqNorm s₂ 1 a ≤ besovScaleConst s₁ s₂ * besovSeqNorm s₁ ∞ a := by
  have hd : 0 < s₁ - s₂ := sub_pos.mpr hs
  rw [besovSeqNorm_one]
  have hpt : ∀ j : ℤ, dyadicWeight s₂ j * a j ≤
      (if (-1 : ℤ) ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (s₁ - s₂))) else 0) *
        besovSeqNorm s₁ ∞ a := fun j => by
    by_cases hj : (-1 : ℤ) ≤ j
    · simp only [hj, ↓reduceIte]
      have hw : dyadicWeight s₂ j =
          ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (s₁ - s₂))) * dyadicWeight s₁ j := by
        rw [dyadicWeight_of_ge hj, dyadicWeight_of_ge hj,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
        congr 2; ring
      rw [hw, mul_assoc]
      have hle := dyadicWeight_mul_le_besovSeqNorm (s := s₁) le_top a j
      gcongr
    · simp [dyadicWeight_of_lt (not_le.mp hj)]
  calc
    ∑' j : ℤ, dyadicWeight s₂ j * a j
        ≤ ∑' j : ℤ, (if (-1 : ℤ) ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (s₁ - s₂)))
            else 0) * besovSeqNorm s₁ ∞ a := tsum_le_tsum hpt
    _ = (∑' j : ℤ, if (-1 : ℤ) ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (s₁ - s₂)))
          else 0) * besovSeqNorm s₁ ∞ a := ENNReal.tsum_mul_right
    _ = besovScaleConst s₁ s₂ * besovSeqNorm s₁ ∞ a := by
          rw [tsum_two_rpow_ge hd (-1)]
          unfold besovScaleConst
          congr 2
          simp

/-- General strict-regularity scale embedding: for `s₂ < s₁` and any `1 ≤ q₁, q₂ ≤ ∞`,
`besovSeqNorm s₂ q₂ a ≤ besovScaleConst s₁ s₂ * besovSeqNorm s₁ q₁ a`. -/
theorem besovSeqNorm_lt_s {s₁ s₂ : ℝ} (hs : s₂ < s₁) {q₁ q₂ : ℝ≥0∞}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (a : ℤ → ℝ≥0∞) :
    besovSeqNorm s₂ q₂ a ≤ besovScaleConst s₁ s₂ * besovSeqNorm s₁ q₁ a := by
  calc
    besovSeqNorm s₂ q₂ a ≤ besovSeqNorm s₂ 1 a := besovSeqNorm_mono_q s₂ le_rfl hq₂ a
    _ ≤ besovScaleConst s₁ s₂ * besovSeqNorm s₁ ∞ a := besovSeqNorm_one_le_top_of_lt hs a
    _ ≤ besovScaleConst s₁ s₂ * besovSeqNorm s₁ q₁ a := by
          have hle := besovSeqNorm_mono_q s₁ hq₁ le_top a
          gcongr

/-- Explicit constant `C(s₀, s₁, θ) = (1 - 2^{-θ(s₁ - s₀)})⁻¹ + (1 - 2^{-(1-θ)(s₁ - s₀)})⁻¹`
in the log-convex Besov sequence interpolation inequality (Theorem 2.2 (3)). -/
def besovInterpConst (s₀ s₁ θ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(θ * (s₁ - s₀))))⁻¹ +
    (1 - (2 : ℝ) ^ (-((1 - θ) * (s₁ - s₀))))⁻¹)

/-- **Log-convex Besov sequence interpolation** (Theorem 2.2 (3)):
for `s₀ < s₁`, `θ ∈ (0, 1)`, and `s = (1 - θ) * s₀ + θ * s₁`,
`besovSeqNorm s 1 a ≤ besovInterpConst s₀ s₁ θ * (besovSeqNorm s₀ ∞ a)^{1 - θ} *
(besovSeqNorm s₁ ∞ a)^θ`. -/
theorem besovSeqNorm_interp {s₀ s₁ θ : ℝ} (hs : s₀ < s₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a : ℤ → ℝ≥0∞) :
    besovSeqNorm ((1 - θ) * s₀ + θ * s₁) 1 a ≤
      besovInterpConst s₀ s₁ θ *
        (besovSeqNorm s₀ ∞ a) ^ (1 - θ) * (besovSeqNorm s₁ ∞ a) ^ θ := by
  set M₀ := besovSeqNorm s₀ ∞ a
  set M₁ := besovSeqNorm s₁ ∞ a
  set s := (1 - θ) * s₀ + θ * s₁
  set d := s₁ - s₀
  set α := θ * d
  set β := (1 - θ) * d
  have hd : 0 < d := sub_pos.mpr hs
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hα : 0 < α := mul_pos hθ0 hd
  have hβ : 0 < β := mul_pos h1mθ hd
  have hs_sub0 : s - s₀ = α := by simp only [s, α, d]; ring
  have hs1_sub : s₁ - s = β := by simp only [s, β, d]; ring
  have hC_pos : 0 < besovInterpConst s₀ s₁ θ := by
    unfold besovInterpConst
    have h1 : (2 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
    have h2 : (2 : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ)
    exact ENNReal.ofReal_pos.mpr (add_pos (inv_pos.mpr (sub_pos.mpr h1))
      (inv_pos.mpr (sub_pos.mpr h2)))
  by_cases hM₀0 : M₀ = 0
  · have ha0 : ∀ j : ℤ, -1 ≤ j → a j = 0 := fun j hj => by
      have hle : dyadicWeight s₀ j * a j ≤ 0 :=
        (dyadicWeight_mul_le_besovSeqNorm le_top a j).trans_eq hM₀0
      rcases mul_eq_zero.mp (le_antisymm hle zero_le) with hw0 | ha0
      · exact False.elim ((dyadicWeight_pos hj).ne' hw0)
      · exact ha0
    have hz : besovSeqNorm s 1 a = 0 :=
      (besovSeqNorm_congr (b := 0) ha0).trans (besovSeqNorm_zero s 1)
    rw [hz]; exact zero_le
  by_cases hM₁0 : M₁ = 0
  · have ha0 : ∀ j : ℤ, -1 ≤ j → a j = 0 := fun j hj => by
      have hle : dyadicWeight s₁ j * a j ≤ 0 :=
        (dyadicWeight_mul_le_besovSeqNorm le_top a j).trans_eq hM₁0
      rcases mul_eq_zero.mp (le_antisymm hle zero_le) with hw0 | ha0
      · exact False.elim ((dyadicWeight_pos hj).ne' hw0)
      · exact ha0
    have hz : besovSeqNorm s 1 a = 0 :=
      (besovSeqNorm_congr (b := 0) ha0).trans (besovSeqNorm_zero s 1)
    rw [hz]; exact zero_le
  by_cases hM₀t : M₀ = ∞
  · have hM₁p : M₁ ^ θ ≠ 0 := by
      rw [ne_eq, ENNReal.rpow_eq_zero_iff]
      push Not
      exact ⟨fun h => False.elim (hM₁0 h), fun _ => hθ0.le⟩
    rw [hM₀t, ENNReal.top_rpow_of_pos h1mθ, ENNReal.mul_top hC_pos.ne', ENNReal.top_mul hM₁p]
    exact le_top
  by_cases hM₁t : M₁ = ∞
  · have hM₀p : M₀ ^ (1 - θ) ≠ 0 := by
      rw [ne_eq, ENNReal.rpow_eq_zero_iff]
      push Not
      exact ⟨fun h => False.elim (hM₀0 h), fun _ => h1mθ.le⟩
    have hprod_ne0 : besovInterpConst s₀ s₁ θ * M₀ ^ (1 - θ) ≠ 0 :=
      mul_ne_zero hC_pos.ne' hM₀p
    rw [hM₁t, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top hprod_ne0]
    exact le_top
  -- Main finite nonzero case: `0 < M₀, M₁ < ∞`.
  set m₀ := M₀.toReal
  set m₁ := M₁.toReal
  have hm₀ : 0 < m₀ := ENNReal.toReal_pos hM₀0 hM₀t
  have hm₁ : 0 < m₁ := ENNReal.toReal_pos hM₁0 hM₁t
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let N : ℤ := Int.floor (Real.log (m₁ / m₀) / (d * Real.log 2))
  have hN_le : (N : ℝ) ≤ Real.log (m₁ / m₀) / (d * Real.log 2) := Int.floor_le _
  have hN_gt : Real.log (m₁ / m₀) / (d * Real.log 2) < (N : ℝ) + 1 := Int.lt_floor_add_one _
  have hlow_real : (2 : ℝ) ^ ((N : ℝ) * α) * m₀ ≤ m₀ ^ (1 - θ) * m₁ ^ θ := by
    have h1 : (N : ℝ) * d * Real.log 2 ≤ Real.log (m₁ / m₀) := by
      have := (le_div_iff₀ (mul_pos hd hlog2)).mp hN_le
      linarith
    have h2 : (2 : ℝ) ^ ((N : ℝ) * d) ≤ m₁ / m₀ := by
      rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (div_pos hm₁ hm₀)]
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (2 : ℝ) ^ ((N : ℝ) * α) ≤ (m₁ / m₀) ^ θ := by
      have hpow : (2 : ℝ) ^ ((N : ℝ) * α) = ((2 : ℝ) ^ ((N : ℝ) * d)) ^ θ := by
        rw [← Real.rpow_mul two_pos.le]; congr 1; simp only [α]; ring
      rw [hpow]
      exact Real.rpow_le_rpow (Real.rpow_pos_of_pos two_pos _).le h2 hθ0.le
    calc
      (2 : ℝ) ^ ((N : ℝ) * α) * m₀
          ≤ (m₁ / m₀) ^ θ * m₀ := mul_le_mul_of_nonneg_right h3 hm₀.le
      _ = m₁ ^ θ / m₀ ^ θ * m₀ := by rw [Real.div_rpow hm₁.le hm₀.le]
      _ = m₀ ^ (1 - θ) * m₁ ^ θ := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hm₀.le]
            have hm0_split : m₀ ^ (-θ) * m₀ = m₀ ^ (1 - θ) := by
              calc
                m₀ ^ (-θ) * m₀ = m₀ ^ (-θ) * m₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = m₀ ^ (-θ + 1) := (Real.rpow_add hm₀ (-θ) 1).symm
                _ = m₀ ^ (1 - θ) := by congr 1; ring
            calc m₁ ^ θ * m₀ ^ (-θ) * m₀ = (m₀ ^ (-θ) * m₀) * m₁ ^ θ := by ring
              _ = m₀ ^ (1 - θ) * m₁ ^ θ := by rw [hm0_split]
  have hhi_real : (2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) * m₁ ≤ m₀ ^ (1 - θ) * m₁ ^ θ := by
    have h1 : Real.log (m₁ / m₀) ≤ ((N + 1 : ℤ) : ℝ) * d * Real.log 2 := by
      have := (div_lt_iff₀ (mul_pos hd hlog2)).mp hN_gt
      push_cast
      linarith
    have h2 : m₁ / m₀ ≤ (2 : ℝ) ^ (((N + 1 : ℤ) : ℝ) * d) := by
      rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (div_pos hm₁ hm₀)]
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (m₁ / m₀) ^ (1 - θ) ≤ (2 : ℝ) ^ (((N + 1 : ℤ) : ℝ) * β) := by
      have hpow : (2 : ℝ) ^ (((N + 1 : ℤ) : ℝ) * β) =
          ((2 : ℝ) ^ (((N + 1 : ℤ) : ℝ) * d)) ^ (1 - θ) := by
        rw [← Real.rpow_mul two_pos.le]; congr 1; simp only [β]; ring
      rw [hpow]
      exact Real.rpow_le_rpow (div_pos hm₁ hm₀).le h2 h1mθ.le
    have h4 : (2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) * (m₁ / m₀) ^ (1 - θ) ≤ 1 := by
      have hneg_inv : (2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) =
          ((2 : ℝ) ^ (((N + 1 : ℤ) : ℝ) * β))⁻¹ := by
        rw [← Real.rpow_neg two_pos.le]; congr 1; ring
      rw [hneg_inv, inv_mul_le_iff₀ (Real.rpow_pos_of_pos two_pos _), mul_one]
      exact h3
    calc
      (2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) * m₁
          = ((2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) * (m₁ / m₀) ^ (1 - θ)) *
              (m₀ ^ (1 - θ) * m₁ ^ θ) := by
            rw [Real.div_rpow hm₁.le hm₀.le]
            have hm1_split : m₁ ^ (1 - θ) * m₁ ^ θ = m₁ := by
              rw [← Real.rpow_add hm₁, sub_add_cancel, Real.rpow_one]
            have hm0_ne : m₀ ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos hm₀ _).ne'
            calc
              (2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) * m₁
                  = (2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) * (m₁ ^ (1 - θ) * m₁ ^ θ) := by
                    rw [hm1_split]
              _ = (2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) * (m₁ ^ (1 - θ) / m₀ ^ (1 - θ)) *
                    (m₀ ^ (1 - θ) * m₁ ^ θ) := by
                    field_simp [hm0_ne]
      _ ≤ 1 * (m₀ ^ (1 - θ) * m₁ ^ θ) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = m₀ ^ (1 - θ) * m₁ ^ θ := one_mul _
  -- Split the `ℓ^1` sum at threshold `N`: `j ≤ N` uses `M₀`, `N + 1 ≤ j` uses `M₁`.
  have hsplit : ∀ j : ℤ, dyadicWeight s j * a j ≤
      (if j ≤ N then ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) else 0) * M₀ +
        (if N + 1 ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * β)) else 0) * M₁ := fun j => by
    by_cases hj : (-1 : ℤ) ≤ j
    · by_cases hjN : j ≤ N
      · have hnot : ¬ N + 1 ≤ j := by omega
        simp only [hjN, hnot, ↓reduceIte, zero_mul, add_zero]
        have hw : dyadicWeight s j =
            ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) * dyadicWeight s₀ j := by
          rw [dyadicWeight_of_ge hj, dyadicWeight_of_ge hj,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
          congr 2; rw [← hs_sub0]; ring
        rw [hw, mul_assoc]
        have hle := dyadicWeight_mul_le_besovSeqNorm (s := s₀) le_top a j
        gcongr
      · have hge : N + 1 ≤ j := by omega
        simp only [hjN, hge, ↓reduceIte, zero_mul, zero_add]
        have hw : dyadicWeight s j =
            ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * β)) * dyadicWeight s₁ j := by
          rw [dyadicWeight_of_ge hj, dyadicWeight_of_ge hj,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
          congr 2; rw [← hs1_sub]; ring
        rw [hw, mul_assoc]
        have hle := dyadicWeight_mul_le_besovSeqNorm (s := s₁) le_top a j
        gcongr
    · simp [dyadicWeight_of_lt (not_le.mp hj)]
  have hsum_le : besovSeqNorm s 1 a ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * α) / (1 - (2 : ℝ) ^ (-α))) * M₀ +
        ENNReal.ofReal ((2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) / (1 - (2 : ℝ) ^ (-β))) * M₁ := by
    rw [besovSeqNorm_one]
    calc
      ∑' j : ℤ, dyadicWeight s j * a j
          ≤ ∑' j : ℤ, ((if j ≤ N then ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) else 0) * M₀ +
              (if N + 1 ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * β)) else 0) * M₁) :=
            tsum_le_tsum hsplit
      _ = (∑' j : ℤ, (if j ≤ N then ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) else 0)) * M₀ +
            (∑' j : ℤ, (if N + 1 ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * β)) else 0)) *
              M₁ := by
            rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * α) / (1 - (2 : ℝ) ^ (-α))) * M₀ +
            ENNReal.ofReal ((2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) / (1 - (2 : ℝ) ^ (-β))) * M₁ := by
            rw [tsum_two_rpow_le hα N, tsum_two_rpow_ge hβ (N + 1)]
  have hden_α : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
  have hden_β : 0 < 1 - (2 : ℝ) ^ (-β) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ))
  have hM_prod : ENNReal.ofReal (m₀ ^ (1 - θ) * m₁ ^ θ) = M₀ ^ (1 - θ) * M₁ ^ θ := by
    rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hm₀ _).le,
      ← ENNReal.ofReal_rpow_of_pos hm₀, ← ENNReal.ofReal_rpow_of_pos hm₁,
      ENNReal.ofReal_toReal hM₀t, ENNReal.ofReal_toReal hM₁t]
  refine hsum_le.trans ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal hM₀t, ← ENNReal.ofReal_toReal hM₁t]
  change ENNReal.ofReal _ * ENNReal.ofReal m₀ + ENNReal.ofReal _ * ENNReal.ofReal m₁ ≤ _
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_pos_of_pos two_pos _).le hden_α.le),
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_pos_of_pos two_pos _).le hden_β.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    mul_assoc, ← hM_prod, besovInterpConst,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (2 : ℝ) ^ ((N : ℝ) * α) / (1 - (2 : ℝ) ^ (-α)) * m₀ ≤
      (1 - (2 : ℝ) ^ (-α))⁻¹ * (m₀ ^ (1 - θ) * m₁ ^ θ) := by
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlow_real (inv_nonneg.mpr hden_α.le)
  have h2 : (2 : ℝ) ^ (-((N + 1 : ℤ) : ℝ) * β) / (1 - (2 : ℝ) ^ (-β)) * m₁ ≤
      (1 - (2 : ℝ) ^ (-β))⁻¹ * (m₀ ^ (1 - θ) * m₁ ^ θ) := by
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hhi_real (inv_nonneg.mpr hden_β.le)
  linarith

/-- High-frequency tail decay (for Rellich–Kondrachov compactness, Theorem 2.2 (4)):
if `s₂ < s₁`, `1 ≤ q₂ ≤ ∞`, and `a j = 0` for all `j ≤ N - 2`, then
`besovSeqNorm s₂ q₂ a ≤ besovScaleConst s₁ s₂ * 2^{-N(s₁ - s₂)} * besovSeqNorm s₁ ∞ a`. -/
theorem besovSeqNorm_tail_le {s₁ s₂ : ℝ} (hs : s₂ < s₁) {q₂ : ℝ≥0∞} (hq₂ : 1 ≤ q₂)
    (N : ℤ) {a : ℤ → ℝ≥0∞} (htail : ∀ j : ℤ, j ≤ N - 2 → a j = 0) :
    besovSeqNorm s₂ q₂ a ≤
      besovScaleConst s₁ s₂ * ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * (s₁ - s₂))) *
        besovSeqNorm s₁ ∞ a := by
  have hd : 0 < s₁ - s₂ := sub_pos.mpr hs
  refine (besovSeqNorm_mono_q s₂ le_rfl hq₂ a).trans ?_
  rw [besovSeqNorm_one]
  have hpt : ∀ j : ℤ, dyadicWeight s₂ j * a j ≤
      (if N - 1 ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (s₁ - s₂))) else 0) *
        besovSeqNorm s₁ ∞ a := fun j => by
    by_cases hj : (-1 : ℤ) ≤ j
    · by_cases hNj : N - 1 ≤ j
      · simp only [hNj, ↓reduceIte]
        have hw : dyadicWeight s₂ j =
            ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (s₁ - s₂))) * dyadicWeight s₁ j := by
          rw [dyadicWeight_of_ge hj, dyadicWeight_of_ge hj,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
          congr 2; ring
        rw [hw, mul_assoc]
        have hle := dyadicWeight_mul_le_besovSeqNorm (s := s₁) le_top a j
        gcongr
      · have hle : j ≤ N - 2 := by omega
        simp [htail j hle]
    · simp [dyadicWeight_of_lt (not_le.mp hj)]
  calc
    ∑' j : ℤ, dyadicWeight s₂ j * a j
        ≤ ∑' j : ℤ, (if N - 1 ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (s₁ - s₂)))
            else 0) * besovSeqNorm s₁ ∞ a := tsum_le_tsum hpt
    _ = (∑' j : ℤ, if N - 1 ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (s₁ - s₂)))
          else 0) * besovSeqNorm s₁ ∞ a := ENNReal.tsum_mul_right
    _ = besovScaleConst s₁ s₂ * ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * (s₁ - s₂))) *
          besovSeqNorm s₁ ∞ a := by
          rw [tsum_two_rpow_ge hd (N - 1)]
          congr 1
          unfold besovScaleConst
          have hden : 0 < 1 - (2 : ℝ) ^ (-(s₁ - s₂)) :=
            sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hd))
          rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_pos_of_pos two_pos _).le hden.le)]
          congr 1
          rw [div_mul_eq_mul_div, ← Real.rpow_add two_pos]
          congr 2
          push_cast
          ring

/-! ### Banded operator invariance -/

/-- Explicit constant `(2 N₀ + 1) * 2^{N₀ |s|}` for banded operator invariance. -/
def besovBandedConst (N₀ : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * N₀ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((N₀ : ℝ) * |s|))

/-- **Banded operator invariance** (used for partition independence, Bessel lifting, and `T_a`
mapping): if `a k = 0` for `k < -1` and `b ℓ ≤ C * ∑_{k ∈ [ℓ - N₀, ℓ + N₀]} a k` for all
`ℓ ≥ -1`, then `besovSeqNorm s q b ≤ C * besovBandedConst N₀ s * besovSeqNorm s q a`
for every `s ∈ ℝ` and `1 ≤ q ≤ ∞`. -/
theorem besovSeqNorm_banded_le {N₀ : ℕ} {s : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {C : ℝ≥0∞} {a b : ℤ → ℝ≥0∞} (ha_supp : ∀ k : ℤ, k < -1 → a k = 0)
    (hb : ∀ ℓ : ℤ, -1 ≤ ℓ →
      b ℓ ≤ C * ∑ k ∈ Finset.Icc (ℓ - (N₀ : ℤ)) (ℓ + (N₀ : ℤ)), a k) :
    besovSeqNorm s q b ≤ C * besovBandedConst N₀ s * besovSeqNorm s q a := by
  let h : ℤ → ℝ≥0∞ := fun m =>
    if |m| ≤ (N₀ : ℤ) then ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * s)) else 0
  have hpt : ∀ ℓ : ℤ, besovWeightedSeq s b ℓ ≤
      C * ennrealDiscreteConv h (besovWeightedSeq s a) ℓ := fun ℓ => by
    by_cases hℓ : (-1 : ℤ) ≤ ℓ
    · calc
        besovWeightedSeq s b ℓ = dyadicWeight s ℓ * b ℓ := rfl
        _ ≤ dyadicWeight s ℓ * (C * ∑ k ∈ Finset.Icc (ℓ - (N₀ : ℤ)) (ℓ + (N₀ : ℤ)), a k) := by
              have hle := hb ℓ hℓ
              gcongr
        _ = C * ∑ k ∈ Finset.Icc (ℓ - (N₀ : ℤ)) (ℓ + (N₀ : ℤ)), dyadicWeight s ℓ * a k := by
              rw [mul_left_comm, Finset.mul_sum]
        _ ≤ C * ennrealDiscreteConv h (besovWeightedSeq s a) ℓ := by
              gcongr
              unfold ennrealDiscreteConv
              calc
                ∑ k ∈ Finset.Icc (ℓ - (N₀ : ℤ)) (ℓ + (N₀ : ℤ)), dyadicWeight s ℓ * a k
                    = ∑ k ∈ Finset.Icc (ℓ - (N₀ : ℤ)) (ℓ + (N₀ : ℤ)),
                        h (ℓ - k) * besovWeightedSeq s a k := by
                      refine Finset.sum_congr rfl fun k hk => ?_
                      have hk_mem := Finset.mem_Icc.mp hk
                      have habs : |ℓ - k| ≤ (N₀ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
                      by_cases hk1 : (-1 : ℤ) ≤ k
                      · simp only [h, habs, ↓reduceIte, besovWeightedSeq, dyadicWeight_of_ge hℓ,
                          dyadicWeight_of_ge hk1, ← mul_assoc,
                          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
                          ← Real.rpow_add two_pos]
                        congr 3
                        push_cast
                        ring
                      · simp [besovWeightedSeq, ha_supp k (not_le.mp hk1)]
                _ ≤ ∑' k : ℤ, h (ℓ - k) * besovWeightedSeq s a k := sum_le_tsum _
    · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hℓ)]
  have hsum_h : ennrealLpNorm h 1 (Measure.count : Measure ℤ) ≤ besovBandedConst N₀ s := by
    rw [ennrealLpNorm_count_one]
    rw [tsum_eq_sum (s := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ))]
    · calc
        ∑ m ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), h m
            ≤ ∑ _m ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ),
                ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm' := Finset.mem_Icc.mp hm
              have habs : |m| ≤ (N₀ : ℤ) := abs_le.mpr hm'
              simp only [h, habs, ↓reduceIte]
              refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
              have hm_abs : |(m : ℝ)| ≤ (N₀ : ℝ) := by exact_mod_cast habs
              calc
                (m : ℝ) * s ≤ |(m : ℝ) * s| := le_abs_self _
                _ = |(m : ℝ)| * |s| := abs_mul _ _
                _ ≤ (N₀ : ℝ) * |s| := mul_le_mul_of_nonneg_right hm_abs (abs_nonneg s)
        _ = ((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card : ℝ≥0∞) *
              ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = besovBandedConst N₀ s := by
              have hcard : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card = 2 * N₀ + 1 := by
                rw [Int.card_Icc]; omega
              rw [hcard, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _), besovBandedConst]
    · intro m hm
      have hnot : ¬ |m| ≤ (N₀ : ℤ) := fun habs => hm (Finset.mem_Icc.mpr (abs_le.mp habs))
      simp [h, hnot]
  have hyoung := ennrealDiscreteYoung_le le_rfl hq hq (by simp) h (besovWeightedSeq s a)
  calc
    besovSeqNorm s q b
        ≤ ennrealLpNorm (fun ℓ => C * ennrealDiscreteConv h (besovWeightedSeq s a) ℓ) q
            Measure.count := ennrealLpNorm_mono_ae (Eventually.of_forall hpt) q
    _ = C * ennrealLpNorm (ennrealDiscreteConv h (besovWeightedSeq s a)) q Measure.count :=
          ennrealLpNorm_count_const_mul hq C _
    _ ≤ C * (ennrealLpNorm h 1 Measure.count * besovSeqNorm s q a) := by
          gcongr
          exact hyoung
    _ ≤ C * (besovBandedConst N₀ s * besovSeqNorm s q a) := by
          gcongr
    _ = C * besovBandedConst N₀ s * besovSeqNorm s q a := (mul_assoc _ _ _).symm

/-! ### Bilinear discrete convolution estimates (Bony paraproduct, remainder, Meyer) -/

/-- Explicit paraproduct sequence constant `2^{3t} / (1 - 2^t)` for `t < 0`. -/
def paraproductSeqConst (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (3 * t) / (1 - (2 : ℝ) ^ t))

/-- **Discrete paraproduct sequence estimate** (Theorem 4.1 (1)):
for `t < 0`, `1 ≤ q₁, q₂, q ≤ ∞` with `q⁻¹ ≤ q₁⁻¹ + q₂⁻¹` (e.g. `q⁻¹ = min 1 (q₁⁻¹ + q₂⁻¹)`),
`besovSeqNorm (s + t) q (fun j => (∑_{k=-1}^{j-3} a_k) * b_j) ≤
paraproductSeqConst t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b`. -/
theorem discrete_paraproduct_seq_le {s t : ℝ} (ht : t < 0)
    {q₁ q₂ q : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq : 1 ≤ q)
    (hrel : q⁻¹ ≤ q₁⁻¹ + q₂⁻¹) (a b : ℤ → ℝ≥0∞) :
    besovSeqNorm (s + t) q (fun j => (∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), a k) * b j) ≤
      paraproductSeqConst t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b := by
  let h : ℤ → ℝ≥0∞ := fun m =>
    if (3 : ℤ) ≤ m then ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t)) else 0
  let u : ℤ → ℝ≥0∞ := fun j =>
    dyadicWeight t j * ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), a k
  have hpt : ∀ j : ℤ,
      besovWeightedSeq (s + t) (fun j => (∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), a k) * b j) j =
        u j * besovWeightedSeq s b j := fun j => by
    simp only [besovWeightedSeq, u, dyadicWeight_add]
    ring
  have hu_le : ∀ j : ℤ, u j ≤ ennrealDiscreteConv h (besovWeightedSeq t a) j := fun j => by
    by_cases hj : (-1 : ℤ) ≤ j
    · unfold u ennrealDiscreteConv
      rw [Finset.mul_sum]
      calc
        ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), dyadicWeight t j * a k
            = ∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), h (j - k) * besovWeightedSeq t a k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk' := Finset.mem_Icc.mp hk
              have h3 : (3 : ℤ) ≤ j - k := by omega
              simp only [h, h3, ↓reduceIte, besovWeightedSeq, dyadicWeight_of_ge hj,
                dyadicWeight_of_ge hk'.1, ← mul_assoc,
                ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
                ← Real.rpow_add two_pos]
              congr 3
              push_cast
              ring
        _ ≤ ∑' k : ℤ, h (j - k) * besovWeightedSeq t a k := sum_le_tsum _
    · simp [u, dyadicWeight_of_lt (not_le.mp hj)]
  have hsum_h : ennrealLpNorm h 1 (Measure.count : Measure ℤ) = paraproductSeqConst t := by
    rw [ennrealLpNorm_count_one]
    have hrew : h = fun m : ℤ =>
        if (3 : ℤ) ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (-t))) else 0 := by
      ext m; by_cases hm : (3 : ℤ) ≤ m <;> simp [h, hm]
    rw [hrew, tsum_two_rpow_ge (neg_pos.mpr ht) 3]
    unfold paraproductSeqConst
    congr 2
    · congr 1; push_cast; ring
    · rw [neg_neg]
  have hu_norm : ennrealLpNorm u q₁ Measure.count ≤
      paraproductSeqConst t * besovSeqNorm t q₁ a := by
    calc
      ennrealLpNorm u q₁ Measure.count
          ≤ ennrealLpNorm (ennrealDiscreteConv h (besovWeightedSeq t a)) q₁ Measure.count :=
            ennrealLpNorm_mono_ae (Eventually.of_forall hu_le) q₁
      _ ≤ ennrealLpNorm h 1 Measure.count * besovSeqNorm t q₁ a :=
            ennrealDiscreteYoung_le le_rfl hq₁ hq₁ (by simp) h (besovWeightedSeq t a)
      _ = paraproductSeqConst t * besovSeqNorm t q₁ a := by rw [hsum_h]
  calc
    besovSeqNorm (s + t) q (fun j => (∑ k ∈ Finset.Icc (-1 : ℤ) (j - 3), a k) * b j)
        = ennrealLpNorm (fun j => u j * besovWeightedSeq s b j) q Measure.count :=
          ennrealLpNorm_congr_ae (Eventually.of_forall hpt) q
    _ ≤ ennrealLpNorm u q₁ Measure.count * besovSeqNorm s q₂ b :=
          ennrealLpNorm_count_mul_le hq₁ hq₂ hq hrel u (besovWeightedSeq s b)
    _ ≤ paraproductSeqConst t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b := by
          gcongr

/-- Explicit constant `5 * 2^{2|t|} * 2^{N₁(s+t)} / (1 - 2^{-(s+t)})` for the resonant
remainder sequence estimate (`s + t > 0`). -/
def remainderSeqConst (s t : ℝ) (N₁ : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ ((N₁ : ℝ) * (s + t)) / (1 - (2 : ℝ) ^ (-(s + t)))) *
    besovBandedConst 2 t

/-- **Discrete resonant-remainder sequence estimate** (Theorem 4.1 (2), `s + t > 0`):
for `s + t > 0`, `N₁ : ℤ`, `1 ≤ q₁, q₂, q ≤ ∞` with `q⁻¹ ≤ q₁⁻¹ + q₂⁻¹`, and sequences `a, b`
supported on `j ≥ -1`,
`besovSeqNorm (s + t) q (fun ℓ => ∑'_{k ≥ ℓ - N₁} ∑_{|j - k| ≤ 2} a_j b_k) ≤
remainderSeqConst s t N₁ * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b`. -/
theorem discrete_remainder_seq_le {s t : ℝ} (hst : 0 < s + t) (N₁ : ℤ)
    {q₁ q₂ q : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq : 1 ≤ q)
    (hrel : q⁻¹ ≤ q₁⁻¹ + q₂⁻¹) {a b : ℤ → ℝ≥0∞}
    (ha_supp : ∀ j : ℤ, j < -1 → a j = 0) (hb_supp : ∀ k : ℤ, k < -1 → b k = 0) :
    besovSeqNorm (s + t) q
        (fun ℓ => ∑' k : ℤ,
          if ℓ - N₁ ≤ k then ∑ j ∈ Finset.Icc (k - 2) (k + 2), a j * b k else 0) ≤
      remainderSeqConst s t N₁ * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b := by
  let u : ℤ → ℝ≥0∞ := fun k =>
    if (-1 : ℤ) ≤ k then ∑ j ∈ Finset.Icc (k - 2) (k + 2), a j else 0
  let c : ℤ → ℝ≥0∞ := fun k => besovWeightedSeq t u k * besovWeightedSeq s b k
  let h : ℤ → ℝ≥0∞ := fun m =>
    if m ≤ N₁ then ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (s + t))) else 0
  have hu_norm : besovSeqNorm t q₁ u ≤ besovBandedConst 2 t * besovSeqNorm t q₁ a := by
    have hband := besovSeqNorm_banded_le (N₀ := 2) (s := t) hq₁ (C := 1) ha_supp
      (b := u) (fun k hk => by simp [u, hk])
    simpa only [one_mul] using hband
  have hc_norm : ennrealLpNorm c q Measure.count ≤
      besovBandedConst 2 t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b := by
    calc
      ennrealLpNorm c q Measure.count
          ≤ besovSeqNorm t q₁ u * besovSeqNorm s q₂ b :=
            ennrealLpNorm_count_mul_le hq₁ hq₂ hq hrel
              (besovWeightedSeq t u) (besovWeightedSeq s b)
      _ ≤ besovBandedConst 2 t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b := by
            gcongr
  have hpt : ∀ ℓ : ℤ,
      besovWeightedSeq (s + t)
        (fun ℓ => ∑' k : ℤ,
          if ℓ - N₁ ≤ k then ∑ j ∈ Finset.Icc (k - 2) (k + 2), a j * b k else 0) ℓ ≤
        ennrealDiscreteConv h c ℓ := fun ℓ => by
    by_cases hℓ : (-1 : ℤ) ≤ ℓ
    · unfold besovWeightedSeq ennrealDiscreteConv
      dsimp only
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k => ?_
      by_cases hk : ℓ - N₁ ≤ k
      · simp only [hk, ↓reduceIte]
        by_cases hk1 : (-1 : ℤ) ≤ k
        · have hm : ℓ - k ≤ N₁ := by omega
          simp only [h, hm, ↓reduceIte, c, besovWeightedSeq, u, hk1,
            ← Finset.sum_mul, dyadicWeight_of_ge hℓ, dyadicWeight_of_ge hk1]
          have hw :
              ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * (s + t))) =
                ENNReal.ofReal ((2 : ℝ) ^ (((ℓ - k : ℤ) : ℝ) * (s + t))) *
                  (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * t)) *
                    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
              ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 2
            push_cast
            ring
          rw [hw]
          ring_nf
          exact le_rfl
        · have hb0 : b k = 0 := hb_supp k (not_le.mp hk1)
          simp [hb0]
      · simp [hk]
    · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hℓ)]
  have hsum_h : ennrealLpNorm h 1 (Measure.count : Measure ℤ) =
      ENNReal.ofReal ((2 : ℝ) ^ ((N₁ : ℝ) * (s + t)) / (1 - (2 : ℝ) ^ (-(s + t)))) := by
    rw [ennrealLpNorm_count_one]
    exact tsum_two_rpow_le hst N₁
  calc
    besovSeqNorm (s + t) q
        (fun ℓ => ∑' k : ℤ,
          if ℓ - N₁ ≤ k then ∑ j ∈ Finset.Icc (k - 2) (k + 2), a j * b k else 0)
        ≤ ennrealLpNorm (ennrealDiscreteConv h c) q Measure.count :=
          ennrealLpNorm_mono_ae (Eventually.of_forall hpt) q
    _ ≤ ennrealLpNorm h 1 Measure.count * ennrealLpNorm c q Measure.count :=
          ennrealDiscreteYoung_le le_rfl hq hq (by simp) h c
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((N₁ : ℝ) * (s + t)) / (1 - (2 : ℝ) ^ (-(s + t)))) *
          (besovBandedConst 2 t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b) := by
          rw [hsum_h]
          gcongr
    _ = remainderSeqConst s t N₁ * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b := by
          unfold remainderSeqConst
          ring

/-- **Endpoint resonant-remainder sequence estimate** (Theorem 4.1 (2), `s + t = 0`, `q = ∞`):
for `s + t = 0`, `1 ≤ q₁, q₂ ≤ ∞` with `1 ≤ q₁⁻¹ + q₂⁻¹`, and sequences `a, b` supported on
`j ≥ -1`, the resonant-remainder sum is uniformly bounded in `ℓ`:
`besovSeqNorm 0 ∞ (fun ℓ => ∑'_{k ≥ ℓ - N₁} ∑_{|j - k| ≤ 2} a_j b_k) ≤
besovBandedConst 2 t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b`. -/
theorem discrete_remainder_endpoint_le {s t : ℝ} (hst : s + t = 0) (N₁ : ℤ)
    {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hrel : (1 : ℝ≥0∞) ≤ q₁⁻¹ + q₂⁻¹)
    {a b : ℤ → ℝ≥0∞}
    (ha_supp : ∀ j : ℤ, j < -1 → a j = 0) (hb_supp : ∀ k : ℤ, k < -1 → b k = 0) :
    besovSeqNorm 0 ∞
        (fun ℓ => ∑' k : ℤ,
          if ℓ - N₁ ≤ k then ∑ j ∈ Finset.Icc (k - 2) (k + 2), a j * b k else 0) ≤
      besovBandedConst 2 t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b := by
  let u : ℤ → ℝ≥0∞ := fun k =>
    if (-1 : ℤ) ≤ k then ∑ j ∈ Finset.Icc (k - 2) (k + 2), a j else 0
  let c : ℤ → ℝ≥0∞ := fun k => besovWeightedSeq t u k * besovWeightedSeq s b k
  have hu_norm : besovSeqNorm t q₁ u ≤ besovBandedConst 2 t * besovSeqNorm t q₁ a := by
    have hband := besovSeqNorm_banded_le (N₀ := 2) (s := t) hq₁ (C := 1) ha_supp
      (b := u) (fun k hk => by simp [u, hk])
    simpa only [one_mul] using hband
  have hc_sum : ∑' k : ℤ, c k ≤
      besovBandedConst 2 t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b := by
    calc
      ∑' k : ℤ, c k = ennrealLpNorm c 1 Measure.count := (ennrealLpNorm_count_one c).symm
      _ ≤ besovSeqNorm t q₁ u * besovSeqNorm s q₂ b :=
            ennrealLpNorm_count_mul_le hq₁ hq₂ le_rfl (by simpa using hrel)
              (besovWeightedSeq t u) (besovWeightedSeq s b)
      _ ≤ besovBandedConst 2 t * besovSeqNorm t q₁ a * besovSeqNorm s q₂ b := by
            gcongr
  rw [besovSeqNorm_top]
  refine iSup_le fun ℓ => ?_
  by_cases hℓ : (-1 : ℤ) ≤ ℓ
  · rw [dyadicWeight_zero_of_ge hℓ, one_mul]
    refine (tsum_le_tsum fun k => ?_).trans hc_sum
    by_cases hk : ℓ - N₁ ≤ k
    · simp only [hk, ↓reduceIte]
      by_cases hk1 : (-1 : ℤ) ≤ k
      · simp only [c, besovWeightedSeq, u, hk1, ↓reduceIte, ← Finset.sum_mul,
          dyadicWeight_of_ge hk1]
        have hw1 :
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * t)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) = 1 := by
          rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos,
            show (k : ℝ) * t + (k : ℝ) * s = (k : ℝ) * (s + t) by ring, hst, mul_zero,
            Real.rpow_zero, ENNReal.ofReal_one]
        refine le_of_eq ?_
        calc
          (∑ j ∈ Finset.Icc (k - 2) (k + 2), a j) * b k
              = 1 * ((∑ j ∈ Finset.Icc (k - 2) (k + 2), a j) * b k) := (one_mul _).symm
          _ = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * t)) *
                (∑ j ∈ Finset.Icc (k - 2) (k + 2), a j) *
                (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) * b k) := by
                rw [← hw1]; ring
      · simp [hb_supp k (not_le.mp hk1)]
    · simp [hk]
  · simp [dyadicWeight_of_lt (not_le.mp hℓ)]

/-- Explicit Meyer sequence constant `(1 - 2^{-s})⁻¹ + 2^{-(k-s)} / (1 - 2^{-(k-s)})`
for `0 < s < k`. -/
def meyerSeqConst (s k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - (2 : ℝ) ^ (-s))⁻¹ +
    (2 : ℝ) ^ (-(k - s)) / (1 - (2 : ℝ) ^ (-(k - s))))

/-- **Discrete Meyer sequence estimate** (used in `Paralinearization.lean` for both Moser
composition and Bony paralinearization): for `0 < s < k`, `1 ≤ q ≤ ∞`, and `a` supported on
`j ≥ -1`,
`besovSeqNorm s q (fun ℓ => ∑'_{j ≥ ℓ} a_j + ∑'_{j < ℓ} 2^{(j - ℓ) k} a_j) ≤
meyerSeqConst s k * besovSeqNorm s q a`. -/
theorem discrete_meyer_seq_le {s k : ℝ} (hs : 0 < s) (hk : s < k)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {a : ℤ → ℝ≥0∞} (ha_supp : ∀ j : ℤ, j < -1 → a j = 0) :
    besovSeqNorm s q
        (fun ℓ => (∑' j : ℤ, if ℓ ≤ j then a j else 0) +
          (∑' j : ℤ, if j < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ : ℤ) : ℝ) * k)) * a j
            else 0)) ≤
      meyerSeqConst s k * besovSeqNorm s q a := by
  have hks : 0 < k - s := sub_pos.mpr hk
  let h₁ : ℤ → ℝ≥0∞ := fun m => if m ≤ 0 then ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * s)) else 0
  let h₂ : ℤ → ℝ≥0∞ := fun m =>
    if (1 : ℤ) ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (k - s))) else 0
  let h : ℤ → ℝ≥0∞ := fun m => h₁ m + h₂ m
  have hpt : ∀ ℓ : ℤ,
      besovWeightedSeq s
        (fun ℓ => (∑' j : ℤ, if ℓ ≤ j then a j else 0) +
          (∑' j : ℤ, if j < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ : ℤ) : ℝ) * k)) * a j
            else 0)) ℓ ≤
        ennrealDiscreteConv h (besovWeightedSeq s a) ℓ := fun ℓ => by
    by_cases hℓ : (-1 : ℤ) ≤ ℓ
    · unfold besovWeightedSeq ennrealDiscreteConv
      dsimp only
      rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_le_tsum fun j => ?_
      by_cases hj : (-1 : ℤ) ≤ j
      · by_cases hℓj : ℓ ≤ j
        · have hnot : ¬ j < ℓ := not_lt.mpr hℓj
          have hm1 : ℓ - j ≤ 0 := by omega
          have hm2 : ¬ (1 : ℤ) ≤ ℓ - j := by omega
          simp only [hℓj, hnot, ↓reduceIte, mul_zero, add_zero, h, h₁, h₂, hm1, hm2,
            dyadicWeight_of_ge hℓ, dyadicWeight_of_ge hj, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
          refine le_of_eq ?_
          congr 3
          push_cast
          ring
        · have hlt : j < ℓ := not_le.mp hℓj
          have hm1 : ¬ ℓ - j ≤ 0 := by omega
          have hm2 : (1 : ℤ) ≤ ℓ - j := by omega
          simp only [hℓj, hlt, ↓reduceIte, mul_zero, zero_add, h, h₁, h₂, hm1, hm2,
            dyadicWeight_of_ge hℓ, dyadicWeight_of_ge hj, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
          refine le_of_eq ?_
          congr 3
          push_cast
          ring
      · have ha0 : a j = 0 := ha_supp j (not_le.mp hj)
        by_cases hℓj : ℓ ≤ j
        · simp [hℓj, not_lt.mpr hℓj, ha0]
        · simp [hℓj, not_le.mp hℓj, ha0]
    · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hℓ)]
  have hsum_h : ennrealLpNorm h 1 (Measure.count : Measure ℤ) = meyerSeqConst s k := by
    rw [ennrealLpNorm_count_one]
    have hadd : ∑' m : ℤ, h m = (∑' m : ℤ, h₁ m) + (∑' m : ℤ, h₂ m) := tsum_add
    rw [hadd, tsum_two_rpow_le hs 0, tsum_two_rpow_ge hks 1]
    have hd1 : 0 < 1 - (2 : ℝ) ^ (-s) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs))
    have hd2 : 0 < 1 - (2 : ℝ) ^ (-(k - s)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hks))
    rw [← ENNReal.ofReal_add (div_nonneg (Real.rpow_pos_of_pos two_pos _).le hd1.le)
      (div_nonneg (Real.rpow_pos_of_pos two_pos _).le hd2.le)]
    unfold meyerSeqConst
    congr 1
    simp [one_div]
  calc
    besovSeqNorm s q
        (fun ℓ => (∑' j : ℤ, if ℓ ≤ j then a j else 0) +
          (∑' j : ℤ, if j < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ : ℤ) : ℝ) * k)) * a j
            else 0))
        ≤ ennrealLpNorm (ennrealDiscreteConv h (besovWeightedSeq s a)) q Measure.count :=
          ennrealLpNorm_mono_ae (Eventually.of_forall hpt) q
    _ ≤ ennrealLpNorm h 1 Measure.count * besovSeqNorm s q a :=
          ennrealDiscreteYoung_le le_rfl hq hq (by simp) h (besovWeightedSeq s a)
    _ = meyerSeqConst s k * besovSeqNorm s q a := by rw [hsum_h]

/-! ### Discrete `ℓ^q` duality helper -/

/-- **Discrete `ℓ^q` duality (weighted Hölder pairing)**:
for every `s ∈ ℝ` and `1 ≤ q, q' ≤ ∞` with `q⁻¹ + q'⁻¹ = 1` (or more generally `1 ≤ q⁻¹ + q'⁻¹`),
`∑' j, (dyadicWeight (-s) j * b j) * (dyadicWeight s j * a j) ≤
besovSeqNorm (-s) q' b * besovSeqNorm s q a`. -/
theorem besovSeqNorm_duality_weighted_le (s : ℝ) {q q' : ℝ≥0∞}
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (hconj : q'⁻¹ + q⁻¹ = 1) (a b : ℤ → ℝ≥0∞) :
    ∑' j : ℤ, (dyadicWeight (-s) j * b j) * (dyadicWeight s j * a j) ≤
      besovSeqNorm (-s) q' b * besovSeqNorm s q a := by
  have h := ennrealLpNorm_count_mul_le hq' hq le_rfl (by rw [hconj, inv_one])
    (besovWeightedSeq (-s) b) (besovWeightedSeq s a)
  simpa only [ennrealLpNorm_count_one, besovWeightedSeq, besovSeqNorm] using h

/-- **Discrete `ℓ^q` duality (unweighted pairing over `j ≥ -1`)**:
for every `s ∈ ℝ` and `1 ≤ q, q' ≤ ∞` with `q'⁻¹ + q⁻¹ = 1`,
`∑' j, (if -1 ≤ j then b j * a j else 0) ≤ besovSeqNorm (-s) q' b * besovSeqNorm s q a`. -/
theorem besovSeqNorm_duality_le (s : ℝ) {q q' : ℝ≥0∞}
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (hconj : q'⁻¹ + q⁻¹ = 1) (a b : ℤ → ℝ≥0∞) :
    ∑' j : ℤ, (if (-1 : ℤ) ≤ j then b j * a j else 0) ≤
      besovSeqNorm (-s) q' b * besovSeqNorm s q a := by
  refine (le_of_eq ?_).trans (besovSeqNorm_duality_weighted_le s hq hq' hconj a b)
  refine tsum_congr fun j => ?_
  by_cases hj : (-1 : ℤ) ≤ j
  · simp only [hj, ↓reduceIte, dyadicWeight_of_ge hj]
    have hw : ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * -s)) *
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
      simp
    calc
      b j * a j = 1 * (b j * a j) := (one_mul _).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * -s)) * b j *
            (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * a j) := by
            rw [← hw]; ring
  · simp [hj, dyadicWeight_of_lt (not_le.mp hj)]

end BotgeAnalysis3Lean.Besov
