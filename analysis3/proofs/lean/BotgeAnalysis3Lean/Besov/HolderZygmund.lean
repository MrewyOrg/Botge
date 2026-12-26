/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.HolderZygmundKernel

/-!
# Hölder–Zygmund Characterization `C_*^s(𝕋ⁿ) = B^s_{∞, ∞}(𝕋ⁿ)`

This module formalizes Theorem 2.3 (`thm:book-holder-zygmund`) of Analysis Book Three on
`𝕋ⁿ = UnitAddTorus (Fin n)`, building on the kernel machinery of
`BotgeAnalysis3Lean.Besov.HolderZygmundKernel`:

1. **Step 1 (`C^{0, α} = B^α_{∞, ∞}`)**: `distHolderZeroNorm_equiv_besovNorm` for `0 < α < 1`.
2. **Step 2 (Derivative equivalence and `C^{k, α} = B^{k + α}_{∞, ∞}`)**:
   `besovNorm_succ_equiv_deriv` (`s ∈ ℝ`, `1 ≤ p, q ≤ ∞`) and `holderNorm_equiv_besovNorm`.
3. **Step 3 (Zygmund endpoint `s = 1` and inclusion chain)**:
   `distZygmundNorm_equiv_besovNorm_one` (`B^1_{∞, ∞} = Λ_*`), `besovOneTopOne_to_c1`
   (`B^1_{∞, 1} ↪ C^1`), `w1InfNorm_le_c1Norm` (`C^1 ↪ W^{1, ∞}`), and `zygmundNorm_le_w1InfNorm`
   (`W^{1, ∞} ↪ Λ_* = B^1_{∞, ∞}`).
4. **Theorem 2.3**: `BotgeAnalysis3Lean.Besov.thm_holder_zygmund_besov`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley

namespace BotgeAnalysis3Lean.Besov

/-! ### Step 1: `C^{0, α}(𝕋ⁿ) = B^α_{∞, ∞}(𝕋ⁿ)` for `0 < α < 1` -/

/-- Explicit forward constant in `‖f‖_{B^α_{∞, ∞}} ≤ C ‖f‖_{C^{0, α}}`. -/
def holderToBesovConst (n : ℕ) (α : ℝ) : ℝ :=
  max ((2 : ℝ) ^ (-α) * lpUniformConst n)
    (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) + 1

theorem holderToBesovConst_pos (n : ℕ) (α : ℝ) : 0 < holderToBesovConst n α := by
  unfold holderToBesovConst
  have h1 : 0 ≤ (2 : ℝ) ^ (-α) * lpUniformConst n :=
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (lpUniformConst_nonneg n)
  linarith [le_max_left ((2 : ℝ) ^ (-α) * lpUniformConst n)
    (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α)]

/-- **`C^{0, α}(𝕋ⁿ) ↪ B^α_{∞, ∞}(𝕋ⁿ)`** (`Theorem 2.3 (1)`, Step 1 forward). -/
theorem besovNorm_le_holderZeroNorm {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : C(Torus n, ℂ)) :
    besovNorm α (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (continuousToDist n f) ≤
      ENNReal.ofReal (holderToBesovConst n α) * holderZeroNorm α f := by
  rw [besovNorm, besovSeqNorm_top]
  refine iSup_le fun j => ?_
  by_cases hj : -1 ≤ j
  · by_cases hj1 : j = -1
    · subst hj1
      rw [dyadicWeight_of_ge (le_refl (-1 : ℤ))]
      have hblock : eLpNorm (lpBlockFun (-1) (continuousToDist n f)) (∞ : ℝ≥0∞) (torusMeasure n) ≤
          ENNReal.ofReal (lpUniformConst n) * (⨆ x : Torus n, ‖f x‖ₑ) := by
        have h := eLpNorm_lpBlock_le (p := (∞ : ℝ≥0∞)) (-1) (continuousToLp n (∞ : ℝ≥0∞) f)
        rwa [eLpNorm_congr_ae (continuousToLp_coeFn (p := (∞ : ℝ≥0∞)) f),
          eLpNorm_top_continuousMap_eq f, ← iSup_eNorm_continuousMap_eq f] at h
      calc ENNReal.ofReal ((2 : ℝ) ^ (((-1 : ℤ) : ℝ) * α)) *
              eLpNorm (lpBlockFun (-1) (continuousToDist n f)) (∞ : ℝ≥0∞) (torusMeasure n)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (-α)) *
              (ENNReal.ofReal (lpUniformConst n) * (⨆ x : Torus n, ‖f x‖ₑ)) := by
            simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
            exact mul_le_mul' le_rfl hblock
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-α) * lpUniformConst n) * (⨆ x : Torus n, ‖f x‖ₑ) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
        _ ≤ ENNReal.ofReal (holderToBesovConst n α) * holderZeroNorm α f := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (le_add_right le_rfl)
            unfold holderToBesovConst
            linarith [le_max_left ((2 : ℝ) ^ (-α) * lpUniformConst n)
              (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α)]
    · have hj0 : 0 ≤ j := by omega
      by_cases hH : holderZeroNorm α f = ∞
      · rw [hH, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (holderToBesovConst_pos n α)).ne']
        exact le_top
      set H : ℝ := (holderZeroNorm α f).toReal
      have hH_eq : ENNReal.ofReal H = holderZeroNorm α f := ENNReal.ofReal_toReal hH
      have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
      have hdiff_le : ∀ (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)),
          ‖f (torusMk (x - y.ofLp)) - f (torusMk x)‖ ≤ H * ‖y‖ ^ α := fun x y => by
        have hsub_mk : torusMk (x - y.ofLp) = torusMk x + (-torusMk y.ofLp) := by
          ext i; change ((x i - y.ofLp i : ℝ) : UnitAddCircle) = _
          rw [← sub_eq_add_neg]; exact QuotientAddGroup.mk_sub _ (x i) (y.ofLp i)
        rw [hsub_mk]
        change ‖fwdDiff (-torusMk y.ofLp) f (torusMk x)‖ ≤ H * ‖y‖ ^ α
        by_cases hy0 : -torusMk y.ofLp = 0
        · rw [hy0, fwdDiff, add_zero, sub_self, norm_zero]
          exact mul_nonneg hH0 (Real.rpow_nonneg (norm_nonneg y) α)
        · have htn_pos : 0 < torusNorm (-torusMk y.ofLp) :=
            lt_of_le_of_ne (torusNorm_nonneg _) (Ne.symm (mt torusNorm_eq_zero.mp hy0))
          have hsemi : (⨆ t : Torus n, ‖fwdDiff (-torusMk y.ofLp) f t‖ₑ) /
              ENNReal.ofReal (torusNorm (-torusMk y.ofLp) ^ α) ≤ holderZeroNorm α f :=
            (le_iSup₂ (f := fun (h : Torus n) (_ : h ≠ 0) =>
              (⨆ t : Torus n, ‖fwdDiff h f t‖ₑ) / ENNReal.ofReal (torusNorm h ^ α))
              (-torusMk y.ofLp) hy0).trans (le_add_left le_rfl)
          have hmul := (ENNReal.div_le_iff_le_mul
            (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos htn_pos α)).ne')
            (Or.inl ENNReal.ofReal_ne_top)).mp hsemi
          have hpt_enn : ‖fwdDiff (-torusMk y.ofLp) f (torusMk x)‖ₑ ≤
              ENNReal.ofReal (H * torusNorm (-torusMk y.ofLp) ^ α) :=
            (le_iSup (fun t => ‖fwdDiff (-torusMk y.ofLp) f t‖ₑ) (torusMk x)).trans
              (hmul.trans_eq (by rw [← hH_eq, ENNReal.ofReal_mul hH0]))
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpt_enn
          rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
            ENNReal.toReal_ofReal (mul_nonneg hH0 (Real.rpow_nonneg htn_pos.le α))] at htr
          exact htr.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (torusNorm_nonneg _)
              (by rw [torusNorm_neg]; exact torusNorm_torusMk_le y.ofLp) hα0.le) hH0)
      have hint_w : Integrable
          (fun w : EuclideanSpace ℝ (Fin n) => ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) volume := by
        refine (((𝓕⁻ (phiSchwartz n)).integrable_pow_mul volume 0).add
          ((𝓕⁻ (phiSchwartz n)).integrable_pow_mul volume 1)).mono'
          (((𝓕⁻ (phiSchwartz n)).continuous.norm).mul
            (continuous_norm.rpow_const fun _ => Or.inr hα0.le)).aestronglyMeasurable
          (Eventually.of_forall fun w => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg w) α))]
        have hw_le : ‖w‖ ^ α ≤ 1 + ‖w‖ := by
          by_cases h1w : ‖w‖ ≤ 1
          · exact (Real.rpow_le_one (norm_nonneg w) h1w hα0.le).trans (by linarith [norm_nonneg w])
          · push Not at h1w
            have hle : ‖w‖ ^ α ≤ ‖w‖ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1w.le hα1.le
            rw [Real.rpow_one] at hle; linarith
        calc ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α
            ≤ ‖(𝓕⁻ (phiSchwartz n)) w‖ * (1 + ‖w‖) :=
              mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
          _ = ‖w‖ ^ 0 * ‖(𝓕⁻ (phiSchwartz n)) w‖ + ‖w‖ ^ 1 * ‖(𝓕⁻ (phiSchwartz n)) w‖ := by ring
      set I_α : ℝ := ∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α
      have hI_nn : 0 ≤ I_α := integral_nonneg fun _ =>
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) α)
      have heLp : eLpNorm (lpBlockFun j (continuousToDist n f)) (∞ : ℝ≥0∞) (torusMeasure n) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α) * I_α * H) := by
        simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞)) (μ := torusMeasure n)
          (lpBlockFun_aestronglyMeasurable j _) (Eventually.of_forall fun t => by
            obtain ⟨x, rfl⟩ := torusMk_surjective n t
            rw [lpBlockFun_continuousToDist_eq_diff_integral hj0 f x]
            exact (norm_integral_scaled_phi_le (j := j) hint_w _ (hdiff_le x)).trans_eq
              (by rw [neg_mul]))
      rw [dyadicWeight_of_ge hj]
      calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) *
              eLpNorm (lpBlockFun j (continuousToDist n f)) (∞ : ℝ≥0∞) (torusMeasure n)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α) * I_α * H) := mul_le_mul' le_rfl heLp
        _ = ENNReal.ofReal (I_α * H) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
            congr 1
            have hc : (2 : ℝ) ^ ((j : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * α) = 1 := by
              rw [← Real.rpow_add two_pos]; simp
            calc (2 : ℝ) ^ ((j : ℝ) * α) * ((2 : ℝ) ^ (-(j : ℝ) * α) * I_α * H)
                = ((2 : ℝ) ^ ((j : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * α)) * (I_α * H) := by ring
              _ = I_α * H := by rw [hc, one_mul]
        _ = ENNReal.ofReal I_α * holderZeroNorm α f := by
            rw [ENNReal.ofReal_mul hI_nn, hH_eq]
        _ ≤ ENNReal.ofReal (holderToBesovConst n α) * holderZeroNorm α f := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            unfold holderToBesovConst
            linarith [le_max_right ((2 : ℝ) ^ (-α) * lpUniformConst n) I_α]
  · rw [dyadicWeight_of_lt (not_le.mp hj), zero_mul]; exact zero_le

/-- Sum of Bernstein first-derivative constants `(8/3) * ∑_i bernsteinDerivConst n (e_i)`. -/
def gradBernsteinConst (n : ℕ) : ℝ :=
  (8 / 3 : ℝ) * ∑ i : Fin n, bernsteinDerivConst n (Pi.single i 1)

theorem gradBernsteinConst_nonneg (n : ℕ) : 0 ≤ gradBernsteinConst n :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => bernsteinDerivConst_nonneg n _)

/-- Explicit backward constant in `‖f‖_{C^{0, α}} ≤ C ‖f‖_{B^α_{∞, ∞}}` (`0 < α < 1`). -/
def besovToHolderConst (n : ℕ) (α : ℝ) : ℝ :=
  (besovScaleConst α 0).toReal +
    gradBernsteinConst n / (1 - (2 : ℝ) ^ (-(1 - α))) +
    2 / (1 - (2 : ℝ) ^ (-α)) + 1

theorem besovToHolderConst_pos (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < besovToHolderConst n α := by
  unfold besovToHolderConst
  have h1 : 0 < 1 - (2 : ℝ) ^ (-(1 - α)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (sub_pos.mpr hα1)))
  have h2 : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0))
  have h3 := gradBernsteinConst_nonneg n
  have h4 : 0 ≤ (besovScaleConst α 0).toReal := ENNReal.toReal_nonneg
  positivity

/-- Shared helper: for `s > 0` and `u ∈ B^s_{∞, ∞}(𝕋ⁿ)`, its continuous representative
`f = besovZeroTopOneToContinuous (besovEmbedS u)` satisfies `‖f‖_∞ ≤ (besovScaleConst s 0) ‖u‖`
and `‖Δ_j u‖_∞ ≤ 2^{-js} ‖u‖` for every `j ≥ -1`. -/
theorem besov_pos_top_bounds {n : ℕ} {s : ℝ} (hs : 0 < s)
    (u : BesovSpace n s (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)) :
    (⨆ t : Torus n, ‖besovZeroTopOneToContinuous n
        (besovEmbedS hs (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1 u) t‖ₑ) ≤
      ENNReal.ofReal ((besovScaleConst s 0).toReal * ‖u‖) ∧
    ∀ j : ℤ, -1 ≤ j →
      ‖(lpBlockSmooth j u.toDist).onTorus‖ ≤ (2 : ℝ) ^ (-(j : ℝ) * s) * ‖u‖ := by
  let u01 := besovEmbedS hs (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1 u
  constructor
  · rw [iSup_eNorm_continuousMap_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖besovZeroTopOneToContinuous n u01‖ ≤ ‖u01‖ :=
      (norm_tsum_le_tsum_norm (summable_lpBlock_continuousMap u01).1).trans
        (summable_lpBlock_continuousMap u01).2
    have h2 : ‖u01‖ ≤ (besovScaleConst s 0).toReal * ‖u‖ := by
      change (besovNorm 0 ∞ 1 u.toDist).toReal ≤ (besovScaleConst s 0).toReal * ‖u‖
      rw [BesovSpace.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (besovNorm_lt_s hs (∞ : ℝ≥0∞) le_top le_rfl u.toDist)
    exact h1.trans h2
  · intro j hj
    have h1 := dyadicWeight_mul_le_besovSeqNorm (s := s) (q := ∞) le_top
      (fun k => eLpNorm (lpBlockFun k u.toDist) (∞ : ℝ≥0∞) (torusMeasure n)) j
    rw [dyadicWeight_of_ge hj, lpBlockFun, eLpNorm_top_continuousMap_eq,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le] at h1
    have htr := ENNReal.toReal_mono u.mem.ne h1
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
      (norm_nonneg _))] at htr
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * s) := Real.rpow_pos_of_pos two_pos _
    have hneg_inv : (2 : ℝ) ^ (-(j : ℝ) * s) = ((2 : ℝ) ^ ((j : ℝ) * s))⁻¹ := by
      rw [← Real.rpow_neg two_pos.le]; congr 1; ring
    rw [hneg_inv, inv_mul_eq_div, le_div_iff₀' hpos]
    exact htr

/-- **`B^α_{∞, ∞}(𝕋ⁿ) ↪ C^{0, α}(𝕋ⁿ)`** (`Theorem 2.3 (1)`, Step 1 backward). -/
theorem holderZeroNorm_le_besovNorm {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace n α (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)) :
    ∃ f : C(Torus n, ℂ), continuousToDist n f = u.toDist ∧
      holderZeroNorm α f ≤
        ENNReal.ofReal (besovToHolderConst n α) *
          besovNorm α (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u.toDist := by
  let u01 := besovEmbedS hα0 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1 u
  let f := besovZeroTopOneToContinuous n u01
  obtain ⟨hf_sup, hblock_le⟩ := besov_pos_top_bounds hα0 u
  refine ⟨f, (continuousToDist_besovZeroTopOneToContinuous u01).trans
    (besovEmbedS_toDist hα0 _ _ _ u), ?_⟩
  set M : ℝ := ‖u‖
  have hM0 : 0 ≤ M := norm_nonneg u
  have hdiff_bern : ∀ (h : Torus n) (j : ℤ), -1 ≤ j → ∀ x : Torus n,
      ‖fwdDiff h (lpBlockFun j u.toDist) x‖ ≤
        gradBernsteinConst n * torusNorm h * M * (2 : ℝ) ^ ((j : ℝ) * (1 - α)) := fun h j hj x => by
    obtain ⟨v, hv_mk, hv_norm⟩ := exists_lift_torusNorm h
    obtain ⟨x₀, rfl⟩ := torusMk_surjective n x
    have hadd_mk : torusMk x₀ + torusMk v = torusMk (x₀ + v) := by
      ext i; exact (QuotientAddGroup.mk_add _ (x₀ i) (v i)).symm
    rw [fwdDiff]
    conv_lhs => rw [← hv_mk, hadd_mk]
    change ‖(lpBlockSmooth j u.toDist).onTorus (torusMk (x₀ + v)) -
        (lpBlockSmooth j u.toDist).onTorus (torusMk x₀)‖ ≤ _
    rw [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.onTorus_torusMk]
    have hftc := norm_sub_smoothPeriodic_le (lpBlockSmooth j u.toDist) x₀ v
    rw [hv_norm] at hftc
    set lam : ℝ := (8 / 3 : ℝ) * (2 : ℝ) ^ j
    have hlam : 0 < lam := mul_pos (by norm_num) (zpow_pos two_pos j)
    have hsum_bern :
        (∑ i : Fin n, ‖(SmoothPeriodic.multiDeriv (Pi.single i 1)
            (lpBlockSmooth j u.toDist)).onTorus‖) ≤
          gradBernsteinConst n * (2 : ℝ) ^ j * ‖(lpBlockSmooth j u.toDist).onTorus‖ := by
      have hterm : ∀ i : Fin n,
          ‖(SmoothPeriodic.multiDeriv (Pi.single i 1) (lpBlockSmooth j u.toDist)).onTorus‖ ≤
            bernsteinDerivConst n (Pi.single i 1) * lam *
              ‖(lpBlockSmooth j u.toDist).onTorus‖ := fun i => by
        have hb := bernstein_ball_deriv (Pi.single i 1) (p := (∞ : ℝ≥0∞)) le_top hlam
          (lpBlockSmooth j u.toDist)
          (fun m hm => lpBlockSmooth_fourierCoeff_eq_zero_of_gt hj u.toDist hm)
        rw [eLpNorm_top_continuousMap_eq, eLpNorm_top_continuousMap_eq,
          show multiIndexAbs (Pi.single i 1 : MultiIndex n) = 1 by simp [multiIndexAbs],
          pow_one, ← ENNReal.ofReal_mul (mul_nonneg (bernsteinDerivConst_nonneg n _) hlam.le)] at hb
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
        rwa [ENNReal.toReal_ofReal (norm_nonneg _),
          ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (bernsteinDerivConst_nonneg n _) hlam.le)
            (norm_nonneg _))] at htr
      calc _ ≤ ∑ i : Fin n, bernsteinDerivConst n (Pi.single i 1) * lam *
              ‖(lpBlockSmooth j u.toDist).onTorus‖ := Finset.sum_le_sum fun i _ => hterm i
        _ = gradBernsteinConst n * (2 : ℝ) ^ j * ‖(lpBlockSmooth j u.toDist).onTorus‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; unfold gradBernsteinConst; dsimp only [lam]
            ring
    have hexp : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℝ) * α) = (2 : ℝ) ^ ((j : ℝ) * (1 - α)) := by
      rw [← Real.rpow_intCast 2 j, ← Real.rpow_add two_pos]; congr 1; ring
    calc ‖lpBlockSmooth j u.toDist (x₀ + v) - lpBlockSmooth j u.toDist x₀‖
        ≤ torusNorm h * (gradBernsteinConst n * (2 : ℝ) ^ j *
            ((2 : ℝ) ^ (-(j : ℝ) * α) * M)) :=
          hftc.trans (mul_le_mul_of_nonneg_left (hsum_bern.trans (mul_le_mul_of_nonneg_left
            (hblock_le j hj) (mul_nonneg (gradBernsteinConst_nonneg n) (zpow_pos two_pos j).le)))
            (torusNorm_nonneg h))
      _ = gradBernsteinConst n * torusNorm h * M *
            ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℝ) * α)) := by ring
      _ = gradBernsteinConst n * torusNorm h * M * (2 : ℝ) ^ ((j : ℝ) * (1 - α)) := by rw [hexp]
  have hden1 : 0 < 1 - (2 : ℝ) ^ (-(1 - α)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (sub_pos.mpr hα1)))
  have hden2 : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0))
  have hsemi : (⨆ h : Torus n, ⨆ (_ : h ≠ 0),
        (⨆ x : Torus n, ‖fwdDiff h f x‖ₑ) / ENNReal.ofReal (torusNorm h ^ α)) ≤
      ENNReal.ofReal ((gradBernsteinConst n / (1 - (2 : ℝ) ^ (-(1 - α))) +
        2 / (1 - (2 : ℝ) ^ (-α))) * M) := by
    refine iSup_le fun h => iSup_le fun hh => ?_
    have htn_pos : 0 < torusNorm h :=
      lt_of_le_of_ne (torusNorm_nonneg h) (Ne.symm (mt torusNorm_eq_zero.mp hh))
    refine (ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos htn_pos α)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (add_nonneg (div_nonneg (gradBernsteinConst_nonneg n)
      hden1.le) (div_nonneg (by norm_num) hden2.le)) hM0)]
    refine iSup_le fun x => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff_sum : HasSum (fun k : ℕ => fwdDiff h (lpBlockFun ((k : ℤ) - 1) u.toDist) x)
        (fwdDiff h f x) :=
      ((hasSum_lpBlock_continuousMap u01).map (ContinuousMap.evalCLM ℂ (x + h)).toAddMonoidHom
        (ContinuousMap.evalCLM ℂ (x + h)).continuous).sub
      ((hasSum_lpBlock_continuousMap u01).map (ContinuousMap.evalCLM ℂ x).toAddMonoidHom
        (ContinuousMap.evalCLM ℂ x).continuous)
    have htriv_k : ∀ k : ℕ, ‖fwdDiff h (lpBlockFun ((k : ℤ) - 1) u.toDist) x‖ ≤
        2 * ‖(lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖ := fun k => by
      dsimp only [fwdDiff, lpBlockFun]
      exact (norm_sub_le _ _).trans (by
        linarith [ContinuousMap.norm_coe_le_norm (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus
          (x + h),
          ContinuousMap.norm_coe_le_norm (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus x])
    have hs : Summable (fun k : ℕ => ‖fwdDiff h (lpBlockFun ((k : ℤ) - 1) u.toDist) x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htriv_k
        ((summable_lpBlock_continuousMap u01).1.mul_left 2)
    have hsplit := tsum_dyadic_split_le (sub_pos.mpr hα1) hα0 htn_pos
      (mul_nonneg (mul_nonneg (gradBernsteinConst_nonneg n) htn_pos.le) hM0)
      (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hM0) (fun _ => norm_nonneg _) hs
      (fun k => hdiff_bern h ((k : ℤ) - 1) (by omega) x)
      (fun k => ((htriv_k k).trans (mul_le_mul_of_nonneg_left (hblock_le _ (by omega))
        zero_le_two)).trans_eq (by ring))
    have hr_exp : torusNorm h * torusNorm h ^ (-(1 - α)) = torusNorm h ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one (torusNorm h)]
      rw [← Real.rpow_add htn_pos]; congr 1; ring
    rw [← hdiff_sum.tsum_eq]
    refine (norm_tsum_le_tsum_norm hs).trans (hsplit.trans_eq ?_)
    calc gradBernsteinConst n * torusNorm h * M / (1 - (2 : ℝ) ^ (-(1 - α))) *
            torusNorm h ^ (-(1 - α)) + 2 * M / (1 - (2 : ℝ) ^ (-α)) * torusNorm h ^ α
        = gradBernsteinConst n / (1 - (2 : ℝ) ^ (-(1 - α))) * M *
            (torusNorm h * torusNorm h ^ (-(1 - α))) +
          2 / (1 - (2 : ℝ) ^ (-α)) * M * torusNorm h ^ α := by ring
      _ = _ := by rw [hr_exp]; ring
  calc holderZeroNorm α f
      ≤ ENNReal.ofReal ((besovScaleConst α 0).toReal * M) +
          ENNReal.ofReal ((gradBernsteinConst n / (1 - (2 : ℝ) ^ (-(1 - α))) +
            2 / (1 - (2 : ℝ) ^ (-α))) * M) := add_le_add hf_sup hsemi
    _ = ENNReal.ofReal (((besovScaleConst α 0).toReal +
          gradBernsteinConst n / (1 - (2 : ℝ) ^ (-(1 - α))) +
          2 / (1 - (2 : ℝ) ^ (-α))) * M) := by
        rw [← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hM0)
          (mul_nonneg (add_nonneg (div_nonneg (gradBernsteinConst_nonneg n) hden1.le)
            (div_nonneg (by norm_num) hden2.le)) hM0)]; congr 1; ring
    _ ≤ ENNReal.ofReal (besovToHolderConst n α * M) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by unfold besovToHolderConst; linarith) hM0)
    _ = ENNReal.ofReal (besovToHolderConst n α) *
          besovNorm α (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u.toDist := by
        rw [ENNReal.ofReal_mul (besovToHolderConst_pos n hα0 hα1).le, BesovSpace.ofReal_norm_eq u]

/-- **Equivalence `C^{0, α}(𝕋ⁿ) = B^α_{∞, ∞}(𝕋ⁿ)`** for all `u : PeriodicDist n` and `0 < α < 1`. -/
theorem distHolderZeroNorm_equiv_besovNorm {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u : PeriodicDist n) :
    besovNorm α (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u ≤
        ENNReal.ofReal (holderToBesovConst n α) * distHolderZeroNorm α u ∧
      distHolderZeroNorm α u ≤
        ENNReal.ofReal (besovToHolderConst n α) * besovNorm α (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u := by
  constructor
  · rw [distHolderZeroNorm, ENNReal.mul_iInf_of_ne
      (ENNReal.ofReal_pos.mpr (holderToBesovConst_pos n α)).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun f => ?_
    rw [ENNReal.mul_iInf_of_ne
      (ENNReal.ofReal_pos.mpr (holderToBesovConst_pos n α)).ne' ENNReal.ofReal_ne_top]
    exact le_iInf fun hf => hf ▸ besovNorm_le_holderZeroNorm hα0 hα1 f
  · by_cases hmem : MemBesov α (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u
    · obtain ⟨f, hf, hle⟩ := holderZeroNorm_le_besovNorm hα0 hα1 ⟨u, hmem⟩
      dsimp only at hf hle
      rw [← hf] at hle
      rwa [← hf, distHolderZeroNorm_continuousToDist]
    · rw [top_le_iff.mp (not_lt.mp hmem),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (besovToHolderConst_pos n hα0 hα1)).ne']
      exact le_top

/-! ### Step 2: Besov derivative equivalence and `C^{k, α}(𝕋ⁿ) = B^{k + α}_{∞, ∞}(𝕋ⁿ)` -/

/-- Littlewood–Paley blocks commute with distributional derivatives: `Δ_j (∂^α u) = ∂^α (Δ_j u)`. -/
theorem lpBlockSmooth_distDeriv {n : ℕ} (j : ℤ) (α : MultiIndex n) (u : PeriodicDist n) :
    lpBlockSmooth j (PeriodicDist.distDeriv α u) =
      SmoothPeriodic.multiDeriv α (lpBlockSmooth j u) := by
  apply (smoothFourierEquiv n).injective; ext m
  change (lpBlockSmooth j (PeriodicDist.distDeriv α u)).fourierCoeff m =
    (SmoothPeriodic.multiDeriv α (lpBlockSmooth j u)).fourierCoeff m
  rw [fourierCoeff_lpBlockSmooth, PeriodicDist.fourierCoeff_distDeriv,
    SmoothPeriodic.fourierCoeff_multiDeriv, fourierCoeff_lpBlockSmooth]
  ring

/-- **Besov derivative equivalence** (`Theorem 2.3`, Step 2):
for all `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`,
`‖u‖_{B^s_{p, q}} ≍ ‖u‖_{B^{s - 1}_{p, q}} + ∑_i ‖∂_i u‖_{B^{s - 1}_{p, q}}`. -/
theorem besovNorm_succ_equiv_deriv (n : ℕ) (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : PeriodicDist n,
      ENNReal.ofReal c * besovNorm s p q u ≤
          besovNorm (s - 1) p q u +
            ∑ i : Fin n, besovNorm (s - 1) p q (PeriodicDist.distDeriv (Pi.single i 1) u) ∧
        besovNorm (s - 1) p q u +
            ∑ i : Fin n, besovNorm (s - 1) p q (PeriodicDist.distDeriv (Pi.single i 1) u) ≤
          ENNReal.ofReal C * besovNorm s p q u := by
  set C : ℝ := 2 + gradBernsteinConst n + 1
  have hC_pos : 0 < C := by linarith [gradBernsteinConst_nonneg n]
  obtain ⟨c_rev, hc_rev_pos, hrev⟩ :=
    bernstein_annulus_reverse_deriv (n := n) (c₁ := 3 / 4) (c₂ := 8 / 3) (by norm_num)
      (by norm_num) 1
  set c : ℝ := min 1 c_rev
  have hc_pos : 0 < c := lt_min zero_lt_one hc_rev_pos
  refine ⟨c, C, hc_pos, hC_pos, fun u => ⟨?_, ?_⟩⟩
  · have hpt : ∀ j : ℤ, -1 ≤ j →
        ENNReal.ofReal c * (dyadicWeight s j * eLpNorm (lpBlockFun j u) p (torusMeasure n)) ≤
          dyadicWeight (s - 1) j * eLpNorm (lpBlockFun j u) p (torusMeasure n) +
            ∑ i : Fin n, dyadicWeight (s - 1) j *
              eLpNorm (lpBlockFun j (PeriodicDist.distDeriv (Pi.single i 1) u)) p
                (torusMeasure n) := fun j hj => by
      by_cases hj1 : j = -1
      · subst hj1
        have hw : dyadicWeight s (-1) ≤ dyadicWeight (s - 1) (-1) := by
          rw [dyadicWeight_of_ge le_rfl, dyadicWeight_of_ge le_rfl]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (by simp))
        have hc1 : ENNReal.ofReal c ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
        calc ENNReal.ofReal c *
                (dyadicWeight s (-1) * eLpNorm (lpBlockFun (-1) u) p (torusMeasure n))
            ≤ 1 * (dyadicWeight (s - 1) (-1) * eLpNorm (lpBlockFun (-1) u) p (torusMeasure n)) :=
              mul_le_mul' hc1 (mul_le_mul' hw le_rfl)
          _ ≤ _ := by rw [one_mul]; exact le_add_right le_rfl
      · have hj0 : 0 ≤ j := by omega
        have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
        have hsupp : ∀ m : Freq n,
            ¬((3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc m‖ ∧
              ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j) →
            (lpBlockSmooth j u).fourierCoeff m = 0 := fun m hm => by
          rw [fourierCoeff_lpBlockSmooth]
          rw [not_and_or, not_le, not_le] at hm
          rcases hm with hlo | hhi
          · rw [dyadicBump_eq_zero_of_norm_le hj0 hlo.le, Complex.ofReal_zero, zero_mul]
          · rw [dyadicBump_eq_zero_of_norm_ge hj0 hhi.le, Complex.ofReal_zero, zero_mul]
        have hrb := hrev hp hlam (lpBlockSmooth j u) hsupp; rw [pow_one] at hrb
        have hsup_le :
            ((multiIndexSphere n 1).sup fun α =>
              eLpNorm (SmoothPeriodic.multiDeriv α (lpBlockSmooth j u)).onTorus p
                (torusMeasure n)) ≤
              ∑ i : Fin n, eLpNorm (lpBlockFun j (PeriodicDist.distDeriv (Pi.single i 1) u)) p
                (torusMeasure n) := by
          refine Finset.sup_le fun α hα => ?_
          have hα1 : multiIndexAbs α = 1 := mem_multiIndexSphere_iff.mp hα
          have hne : ∃ i : Fin n, α i ≠ 0 := by
            by_contra hall; push Not at hall
            have h0 : multiIndexAbs α = 0 := by simp [multiIndexAbs, hall]
            omega
          obtain ⟨i, hi⟩ := hne
          have hα_eq : α = Pi.single i 1 := funext fun k => by
            by_cases hki : k = i
            · subst hki
              have hle : α k ≤ 1 := by
                rw [← hα1]
                exact Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
              simp only [Pi.single_eq_same]; omega
            · rw [Pi.single_eq_of_ne hki]
              have hpair : α i + α k ≤ multiIndexAbs α := by
                have hle := Finset.sum_le_sum_of_subset (f := α)
                  (Finset.subset_univ ({i, k} : Finset (Fin n)))
                rwa [Finset.sum_pair (Ne.symm hki)] at hle
              omega
          rw [hα_eq, ← lpBlockSmooth_distDeriv j (Pi.single i 1) u]
          exact Finset.single_le_sum (f := fun k =>
            eLpNorm (lpBlockFun j (PeriodicDist.distDeriv (Pi.single k 1) u)) p (torusMeasure n))
            (fun _ _ => zero_le) (Finset.mem_univ i)
        have hmul_w := mul_le_mul' (le_refl (dyadicWeight (s - 1) j))
          ((mul_le_mul' (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) c_rev) hlam.le)) le_rfl).trans
            (hrb.trans hsup_le))
        rw [Finset.mul_sum] at hmul_w
        refine (le_of_eq ?_).trans (hmul_w.trans (le_add_left le_rfl))
        rw [dyadicWeight_of_ge hj, dyadicWeight_of_ge hj, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul hc_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
        congr 2; rw [← Real.rpow_intCast 2 j]
        calc c * (2 : ℝ) ^ ((j : ℝ) * s)
            = c * ((2 : ℝ) ^ ((j : ℝ) * (s - 1)) * (2 : ℝ) ^ (j : ℝ)) := by
              rw [← Real.rpow_add two_pos]; congr 2; ring
          _ = (2 : ℝ) ^ ((j : ℝ) * (s - 1)) * (c * (2 : ℝ) ^ (j : ℝ)) := by ring
    have hmono : ENNReal.ofReal c * besovNorm s p q u ≤
        besovSeqNorm (s - 1) q (fun j =>
          eLpNorm (lpBlockFun j u) p (torusMeasure n) +
            ∑ i : Fin n, eLpNorm (lpBlockFun j (PeriodicDist.distDeriv (Pi.single i 1) u)) p
              (torusMeasure n)) := by
      rw [besovNorm, ← besovSeqNorm_smul s hq (ENNReal.ofReal c)]
      refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) q
      by_cases hj : -1 ≤ j
      · simp only [besovWeightedSeq, mul_add, Finset.mul_sum]
        rw [mul_left_comm]; exact hpt j hj
      · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]
    exact hmono.trans ((besovSeqNorm_add_le (s - 1) hq _ _).trans
      (add_le_add le_rfl (besovSeqNorm_finset_sum_le (s - 1) hq Finset.univ _)))
  · have h1 : besovNorm (s - 1) p q u ≤ ENNReal.ofReal 2 * besovNorm s p q u := by
      rw [besovNorm, besovNorm, ← besovSeqNorm_smul s hq (ENNReal.ofReal 2)]
      refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) q
      by_cases hj : -1 ≤ j
      · simp only [besovWeightedSeq, dyadicWeight_of_ge hj]
        rw [mul_left_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have h2j : (2 : ℝ) ^ (-(j : ℝ)) ≤ 2 := by
          have hjr : (-1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          calc (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = 2 := Real.rpow_one 2
        calc (2 : ℝ) ^ ((j : ℝ) * (s - 1))
            = (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * s) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
          _ ≤ 2 * (2 : ℝ) ^ ((j : ℝ) * s) :=
              mul_le_mul_of_nonneg_right h2j (Real.rpow_pos_of_pos two_pos _).le
      · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]
    have h2 : ∀ i : Fin n,
        besovNorm (s - 1) p q (PeriodicDist.distDeriv (Pi.single i 1) u) ≤
          ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single i 1)) *
            besovNorm s p q u := fun i => by
      rw [besovNorm, besovNorm, ← besovSeqNorm_smul s hq]
      refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) q
      by_cases hj : -1 ≤ j
      · set lam : ℝ := (8 / 3 : ℝ) * (2 : ℝ) ^ j
        have hlam : 0 < lam := mul_pos (by norm_num) (zpow_pos two_pos j)
        have hb := bernstein_ball_deriv (Pi.single i 1) hp hlam (lpBlockSmooth j u)
          (fun m hm => lpBlockSmooth_fourierCoeff_eq_zero_of_gt hj u hm)
        rw [show multiIndexAbs (Pi.single i 1 : MultiIndex n) = 1 by simp [multiIndexAbs],
          pow_one, ← lpBlockSmooth_distDeriv j (Pi.single i 1) u] at hb
        simp only [besovWeightedSeq, dyadicWeight_of_ge hj]
        refine (mul_le_mul' le_rfl hb).trans_eq ?_
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
        congr 2; dsimp only [lam]; rw [← Real.rpow_intCast 2 j]
        have hexp : (2 : ℝ) ^ ((j : ℝ) * (s - 1)) * (2 : ℝ) ^ (j : ℝ) =
            (2 : ℝ) ^ ((j : ℝ) * s) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        calc (2 : ℝ) ^ ((j : ℝ) * (s - 1)) *
              (bernsteinDerivConst n (Pi.single i 1) * ((8 / 3 : ℝ) * (2 : ℝ) ^ (j : ℝ)))
            = ((2 : ℝ) ^ ((j : ℝ) * (s - 1)) * (2 : ℝ) ^ (j : ℝ)) *
                ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single i 1)) := by ring
          _ = _ := by rw [hexp]
      · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]
    calc _ ≤ ENNReal.ofReal 2 * besovNorm s p q u +
            ∑ i : Fin n, ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single i 1)) *
              besovNorm s p q u := add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
      _ = ENNReal.ofReal (2 + gradBernsteinConst n) * besovNorm s p q u := by
          rw [← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
            mul_nonneg (by norm_num) (bernsteinDerivConst_nonneg n _)),
            ← ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun i _ =>
              mul_nonneg (by norm_num) (bernsteinDerivConst_nonneg n _)),
            ← Finset.mul_sum, ← gradBernsteinConst]
      _ ≤ ENNReal.ofReal C * besovNorm s p q u :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)) le_rfl

/-- Composition of distributional derivatives: `∂^α (∂^β u) = ∂^{α + β} u`. -/
theorem distDeriv_comp {n : ℕ} (α β : MultiIndex n) (u : PeriodicDist n) :
    PeriodicDist.distDeriv α (PeriodicDist.distDeriv β u) =
      PeriodicDist.distDeriv (α + β) u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α (PeriodicDist.distDeriv β u)) m =
    PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv (α + β) u) m
  rw [PeriodicDist.fourierCoeff_distDeriv, PeriodicDist.fourierCoeff_distDeriv,
    PeriodicDist.fourierCoeff_distDeriv, ← mul_assoc]
  congr 1
  simp only [fourierDerivSymbol, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- **Higher-order Hölder–Besov equivalence `B^{k + α}_{∞, ∞}(𝕋ⁿ) = C^{k, α}(𝕋ⁿ)`**
(`Theorem 2.3 (1)`). -/
theorem holderNorm_equiv_besovNorm (n k : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : PeriodicDist n,
      ENNReal.ofReal c * besovNorm ((k : ℝ) + α) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u ≤
          holderNorm k α u ∧
        holderNorm k α u ≤
          ENNReal.ofReal C * besovNorm ((k : ℝ) + α) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u := by
  induction k with
  | zero =>
    refine ⟨(holderToBesovConst n α)⁻¹, besovToHolderConst n α,
      inv_pos.mpr (holderToBesovConst_pos n α), besovToHolderConst_pos n hα0 hα1, fun u => ?_⟩
    have hball0 : SmoothPeriodic.multiIndexBall n 0 = {0} := by
      ext β; simp only [SmoothPeriodic.mem_multiIndexBall_iff, Finset.mem_singleton]
      exact ⟨fun h => funext fun i => by
        have hle := (Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans h
        simp only [Pi.zero_apply]; omega, fun h => by subst h; simp [multiIndexAbs]⟩
    have hd0 : PeriodicDist.distDeriv (0 : MultiIndex n) u = u := by
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv 0 u) m =
        PeriodicDist.fourierCoeff n u m
      rw [PeriodicDist.fourierCoeff_distDeriv, fourierDerivSymbol]; simp
    rw [show holderNorm 0 α u = distHolderZeroNorm α u by simp [holderNorm, hball0, hd0],
      Nat.cast_zero, zero_add]
    obtain ⟨h1, h2⟩ := distHolderZeroNorm_equiv_besovNorm hα0 hα1 u
    refine ⟨(mul_le_mul' (le_refl (ENNReal.ofReal (holderToBesovConst n α)⁻¹)) h1).trans_eq ?_, h2⟩
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (holderToBesovConst_pos n α).le),
      inv_mul_cancel₀ (holderToBesovConst_pos n α).ne', ENNReal.ofReal_one, one_mul]
  | succ k ih =>
    obtain ⟨c₀, C₀, hc₀, hC₀, hih⟩ := ih
    obtain ⟨c₁, C₁, hc₁, hC₁, hstep⟩ := besovNorm_succ_equiv_deriv n (((k + 1 : ℕ) : ℝ) + α)
      (p := (∞ : ℝ≥0∞)) (q := (∞ : ℝ≥0∞)) le_top le_top
    rw [show (((k + 1 : ℕ) : ℝ) + α) - 1 = (k : ℝ) + α by push_cast; ring] at hstep
    have hsplit : ∀ u : PeriodicDist n,
        holderNorm (k + 1) α u ≤
            holderNorm k α u +
              ∑ i : Fin n, holderNorm k α (PeriodicDist.distDeriv (Pi.single i 1) u) ∧
          holderNorm k α u +
              ∑ i : Fin n, holderNorm k α (PeriodicDist.distDeriv (Pi.single i 1) u) ≤
            ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * holderNorm (k + 1) α u := fun u => by
      constructor
      · have hsub : SmoothPeriodic.multiIndexBall n (k + 1) ⊆
            SmoothPeriodic.multiIndexBall n k ∪
              Finset.univ.biUnion fun i : Fin n =>
                (SmoothPeriodic.multiIndexBall n k).image (· + Pi.single i 1) := by
          intro β hβ
          rw [SmoothPeriodic.mem_multiIndexBall_iff] at hβ; rw [Finset.mem_union]
          by_cases hle : multiIndexAbs β ≤ k
          · exact Or.inl (SmoothPeriodic.mem_multiIndexBall_iff.mpr hle)
          · right
            have hne : ∃ i : Fin n, 0 < β i := by
              by_contra hall; push Not at hall
              have h0 : multiIndexAbs β = 0 := by
                simp [multiIndexAbs, fun i => Nat.eq_zero_of_le_zero (hall i)]
              omega
            obtain ⟨i, hi⟩ := hne
            refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
              ⟨Function.update β i (β i - 1), ?_, ?_⟩⟩
            · rw [SmoothPeriodic.mem_multiIndexBall_iff]
              have hsum : multiIndexAbs (Function.update β i (β i - 1)) + 1 = multiIndexAbs β := by
                simp only [multiIndexAbs]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
                  ← Finset.add_sum_erase Finset.univ β (Finset.mem_univ i),
                  Finset.sum_congr rfl fun j hj =>
                    Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
                omega
              omega
            · ext j; by_cases hji : j = i
              · subst hji; simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
              · simp [Pi.add_apply, Function.update_of_ne hji, Pi.single_eq_of_ne hji]
        have hsum_union_le : ∀ (A B : Finset (MultiIndex n)) (g : MultiIndex n → ℝ≥0∞),
            ∑ β ∈ A ∪ B, g β ≤ (∑ β ∈ A, g β) + ∑ β ∈ B, g β := fun A B g =>
          le_self_add.trans_eq (Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g))
        have hsum_biUnion_le : ∀ (s : Finset (Fin n)) (t : Fin n → Finset (MultiIndex n))
            (g : MultiIndex n → ℝ≥0∞),
            ∑ β ∈ s.biUnion t, g β ≤ ∑ i ∈ s, ∑ β ∈ t i, g β := fun s t g => by
          classical
          refine Finset.induction_on s (by simp) fun a s ha ih => ?_
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          exact (hsum_union_le _ _ _).trans (add_le_add le_rfl ih)
        calc holderNorm (k + 1) α u
            ≤ ∑ β ∈ SmoothPeriodic.multiIndexBall n k ∪
                  Finset.univ.biUnion (fun i : Fin n =>
                    (SmoothPeriodic.multiIndexBall n k).image (· + Pi.single i 1)),
                distHolderZeroNorm α (PeriodicDist.distDeriv β u) :=
              Finset.sum_le_sum_of_subset hsub
          _ ≤ holderNorm k α u +
                ∑ i : Fin n, ∑ β ∈ (SmoothPeriodic.multiIndexBall n k).image (· + Pi.single i 1),
                  distHolderZeroNorm α (PeriodicDist.distDeriv β u) :=
              (hsum_union_le _ _ _).trans (add_le_add le_rfl (hsum_biUnion_le _ _ _))
          _ = holderNorm k α u +
                ∑ i : Fin n, holderNorm k α (PeriodicDist.distDeriv (Pi.single i 1) u) := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
              exact Finset.sum_congr rfl fun γ _ => by rw [distDeriv_comp]
      · have hle0 : holderNorm k α u ≤ holderNorm (k + 1) α u :=
          Finset.sum_le_sum_of_subset fun β hβ =>
            SmoothPeriodic.mem_multiIndexBall_iff.mpr
              ((SmoothPeriodic.mem_multiIndexBall_iff.mp hβ).trans (Nat.le_succ k))
        have hlei : ∀ i : Fin n,
            holderNorm k α (PeriodicDist.distDeriv (Pi.single i 1) u) ≤
              holderNorm (k + 1) α u := fun i => by
          rw [show holderNorm k α (PeriodicDist.distDeriv (Pi.single i 1) u) =
              ∑ β ∈ (SmoothPeriodic.multiIndexBall n k).image (· + Pi.single i 1),
                distHolderZeroNorm α (PeriodicDist.distDeriv β u) by
            rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
            exact Finset.sum_congr rfl fun γ _ => by rw [distDeriv_comp]]
          refine Finset.sum_le_sum_of_subset fun β hβ => ?_
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hβ
          rw [SmoothPeriodic.mem_multiIndexBall_iff] at hγ ⊢
          rw [multiIndexAbs]; simp_rw [Pi.add_apply]; rw [Finset.sum_add_distrib]
          simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
          change multiIndexAbs γ + 1 ≤ k + 1; omega
        calc _ ≤ holderNorm (k + 1) α u + ∑ _i : Fin n, holderNorm (k + 1) α u :=
              add_le_add hle0 (Finset.sum_le_sum fun i _ => hlei i)
          _ = ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * holderNorm (k + 1) α u := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
              rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one, add_mul, one_mul, add_comm]
    refine ⟨c₀ * c₁ / ((n + 1 : ℕ) : ℝ), C₀ * C₁, by positivity, by positivity, fun u => ?_⟩
    obtain ⟨hs_lo, hs_hi⟩ := hstep u
    obtain ⟨hsp_hi, hsp_lo⟩ := hsplit u
    constructor
    · have hcomb : ENNReal.ofReal (c₀ * c₁) *
            besovNorm (((k + 1 : ℕ) : ℝ) + α) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u ≤
          ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * holderNorm (k + 1) α u := by
        calc _ = ENNReal.ofReal c₀ * (ENNReal.ofReal c₁ *
                besovNorm (((k + 1 : ℕ) : ℝ) + α) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u) := by
              rw [ENNReal.ofReal_mul hc₀.le, mul_assoc]
          _ ≤ ENNReal.ofReal c₀ * (besovNorm ((k : ℝ) + α) ∞ ∞ u +
                ∑ i : Fin n, besovNorm ((k : ℝ) + α) ∞ ∞
                  (PeriodicDist.distDeriv (Pi.single i 1) u)) := mul_le_mul' le_rfl hs_lo
          _ ≤ holderNorm k α u +
                ∑ i : Fin n, holderNorm k α (PeriodicDist.distDeriv (Pi.single i 1) u) := by
              rw [mul_add, Finset.mul_sum]
              exact add_le_add (hih u).1 (Finset.sum_le_sum fun i _ => (hih _).1)
          _ ≤ _ := hsp_lo
      have hpos_n : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹))) hcomb
      refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
      · rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_n.le)]; congr 2; ring
      · rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_n.le),
          inv_mul_cancel₀ hpos_n.ne', ENNReal.ofReal_one, one_mul]
    · calc holderNorm (k + 1) α u
          ≤ ENNReal.ofReal C₀ * (besovNorm ((k : ℝ) + α) ∞ ∞ u +
              ∑ i : Fin n, besovNorm ((k : ℝ) + α) ∞ ∞
                (PeriodicDist.distDeriv (Pi.single i 1) u)) := by
            rw [mul_add, Finset.mul_sum]
            exact hsp_hi.trans (add_le_add (hih u).2 (Finset.sum_le_sum fun i _ => (hih _).2))
        _ ≤ ENNReal.ofReal (C₀ * C₁) *
              besovNorm (((k + 1 : ℕ) : ℝ) + α) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u := by
            rw [ENNReal.ofReal_mul hC₀.le, mul_assoc]; exact mul_le_mul' le_rfl hs_hi

/-! ### Step 3: Zygmund endpoint `B^1_{∞, ∞}(𝕋ⁿ) = Λ_*(𝕋ⁿ)` and inclusion chain -/

/-- Explicit forward constant in `‖f‖_{B^1_{∞, ∞}} ≤ C ‖f‖_{Λ_*}`. -/
def zygmundToBesovConst (n : ℕ) : ℝ :=
  max ((1 / 2 : ℝ) * lpUniformConst n)
    ((1 / 2 : ℝ) * ∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖) + 1

theorem zygmundToBesovConst_pos (n : ℕ) : 0 < zygmundToBesovConst n := by
  unfold zygmundToBesovConst
  have h1 : 0 ≤ (1 / 2 : ℝ) * lpUniformConst n :=
    mul_nonneg (by norm_num) (lpUniformConst_nonneg n)
  linarith [le_max_left ((1 / 2 : ℝ) * lpUniformConst n)
    ((1 / 2 : ℝ) * ∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖)]

/-- **`Λ_*(𝕋ⁿ) ↪ B^1_{∞, ∞}(𝕋ⁿ)`** (`Theorem 2.3 (2)`, forward). -/
theorem besovNorm_one_le_zygmundNorm {n : ℕ} (f : C(Torus n, ℂ)) :
    besovNorm 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (continuousToDist n f) ≤
      ENNReal.ofReal (zygmundToBesovConst n) * zygmundNorm f := by
  rw [besovNorm, besovSeqNorm_top]
  refine iSup_le fun j => ?_
  by_cases hj : -1 ≤ j
  · by_cases hj1 : j = -1
    · subst hj1
      rw [dyadicWeight_of_ge (le_refl (-1 : ℤ))]
      have hblock : eLpNorm (lpBlockFun (-1) (continuousToDist n f)) (∞ : ℝ≥0∞) (torusMeasure n) ≤
          ENNReal.ofReal (lpUniformConst n) * (⨆ x : Torus n, ‖f x‖ₑ) := by
        have h := eLpNorm_lpBlock_le (p := (∞ : ℝ≥0∞)) (-1) (continuousToLp n (∞ : ℝ≥0∞) f)
        rwa [eLpNorm_congr_ae (continuousToLp_coeFn (p := (∞ : ℝ≥0∞)) f),
          eLpNorm_top_continuousMap_eq f, ← iSup_eNorm_continuousMap_eq f] at h
      have hpow : (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (1 : ℝ)) = 1 / 2 := by norm_num
      calc ENNReal.ofReal ((2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (1 : ℝ))) *
              eLpNorm (lpBlockFun (-1) (continuousToDist n f)) (∞ : ℝ≥0∞) (torusMeasure n)
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) * lpUniformConst n) * (⨆ x : Torus n, ‖f x‖ₑ) := by
            rw [hpow, ENNReal.ofReal_mul (by norm_num), mul_assoc]; exact mul_le_mul' le_rfl hblock
        _ ≤ ENNReal.ofReal (zygmundToBesovConst n) * zygmundNorm f := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (le_add_right le_rfl)
            unfold zygmundToBesovConst
            linarith [le_max_left ((1 / 2 : ℝ) * lpUniformConst n)
              ((1 / 2 : ℝ) * ∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖)]
    · have hj0 : 0 ≤ j := by omega
      by_cases hZ : zygmundNorm f = ∞
      · rw [hZ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zygmundToBesovConst_pos n)).ne']
        exact le_top
      set Z : ℝ := (zygmundNorm f).toReal
      have hZ_eq : ENNReal.ofReal Z = zygmundNorm f := ENNReal.ofReal_toReal hZ
      have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
      have hsec_le : ∀ (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)),
          ‖secondDiff (torusMk y.ofLp) f (torusMk x)‖ ≤ Z * ‖y‖ ^ (1 : ℝ) := fun x y => by
        rw [Real.rpow_one]
        by_cases hy0 : torusMk y.ofLp = 0
        · rw [hy0, secondDiff, add_zero, sub_zero,
            show f (torusMk x) - 2 * f (torusMk x) + f (torusMk x) = 0 by ring, norm_zero]
          exact mul_nonneg hZ0 (norm_nonneg y)
        · have htn_pos : 0 < torusNorm (torusMk y.ofLp) :=
            lt_of_le_of_ne (torusNorm_nonneg _) (Ne.symm (mt torusNorm_eq_zero.mp hy0))
          have hsemi : (⨆ t : Torus n, ‖secondDiff (torusMk y.ofLp) f t‖ₑ) /
              ENNReal.ofReal (torusNorm (torusMk y.ofLp)) ≤ zygmundNorm f :=
            (le_iSup₂ (f := fun (h : Torus n) (_ : h ≠ 0) =>
              (⨆ t : Torus n, ‖secondDiff h f t‖ₑ) / ENNReal.ofReal (torusNorm h))
              (torusMk y.ofLp) hy0).trans (le_add_left le_rfl)
          have hmul := (ENNReal.div_le_iff_le_mul
            (Or.inl (ENNReal.ofReal_pos.mpr htn_pos).ne')
            (Or.inl ENNReal.ofReal_ne_top)).mp hsemi
          have hpt_enn : ‖secondDiff (torusMk y.ofLp) f (torusMk x)‖ₑ ≤
              ENNReal.ofReal (Z * torusNorm (torusMk y.ofLp)) :=
            (le_iSup (fun t => ‖secondDiff (torusMk y.ofLp) f t‖ₑ) (torusMk x)).trans
              (hmul.trans_eq (by rw [← hZ_eq, ENNReal.ofReal_mul hZ0]))
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpt_enn
          rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
            ENNReal.toReal_ofReal (mul_nonneg hZ0 htn_pos.le)] at htr
          exact htr.trans (mul_le_mul_of_nonneg_left (torusNorm_torusMk_le y.ofLp) hZ0)
      have hint_w : Integrable
          (fun w : EuclideanSpace ℝ (Fin n) =>
            ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ (1 : ℝ)) volume :=
        ((𝓕⁻ (phiSchwartz n)).integrable_pow_mul volume 1).congr
          (Eventually.of_forall fun w => by dsimp only; rw [pow_one, Real.rpow_one, mul_comm])
      set I₁ : ℝ := ∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖
      have hI₁_eq : (∫ w : EuclideanSpace ℝ (Fin n),
          ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ (1 : ℝ)) = I₁ := by simp [I₁]
      have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have heLp : eLpNorm (lpBlockFun j (continuousToDist n f)) (∞ : ℝ≥0∞) (torusMeasure n) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * (1 : ℝ)) * I₁ * Z) := by
        simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞)) (μ := torusMeasure n)
          (lpBlockFun_aestronglyMeasurable j _) (Eventually.of_forall fun t => by
            obtain ⟨x, rfl⟩ := torusMk_surjective n t
            rw [lpBlockFun_continuousToDist_eq_secondDiff_integral hj0 f x, norm_mul,
              show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
            have hle := norm_integral_scaled_phi_le (j := j) hint_w _ (hsec_le x)
            rw [hI₁_eq, mul_one] at hle
            exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq (by ring))
      rw [dyadicWeight_of_ge hj]
      calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (1 : ℝ))) *
              eLpNorm (lpBlockFun j (continuousToDist n f)) (∞ : ℝ≥0∞) (torusMeasure n)
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) * I₁ * Z) := by
            refine (mul_le_mul' le_rfl heLp).trans_eq ?_
            rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
            congr 1
            have hc : (2 : ℝ) ^ ((j : ℝ) * (1 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) * (1 : ℝ)) = 1 := by
              rw [← Real.rpow_add two_pos]; simp
            calc (2 : ℝ) ^ ((j : ℝ) * (1 : ℝ)) *
                  ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * (1 : ℝ)) * I₁ * Z)
                = ((2 : ℝ) ^ ((j : ℝ) * (1 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) * (1 : ℝ))) *
                    ((1 / 2 : ℝ) * I₁ * Z) := by ring
              _ = (1 / 2 : ℝ) * I₁ * Z := by rw [hc, one_mul]
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * I₁) * zygmundNorm f := by
            rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hI₁_nn), hZ_eq]
        _ ≤ ENNReal.ofReal (zygmundToBesovConst n) * zygmundNorm f := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            unfold zygmundToBesovConst
            linarith [le_max_right ((1 / 2 : ℝ) * lpUniformConst n) ((1 / 2 : ℝ) * I₁)]
  · rw [dyadicWeight_of_lt (not_le.mp hj), zero_mul]; exact zero_le

/-- Sum of second-order Bernstein constants `(8/3)^2 ∑_{i, l} bernsteinDerivConst n (e_i + e_l)`. -/
def hessBernsteinConst (n : ℕ) : ℝ :=
  (8 / 3 : ℝ) ^ 2 *
    ∑ i : Fin n, ∑ l : Fin n, bernsteinDerivConst n (Pi.single i 1 + Pi.single l 1)

theorem hessBernsteinConst_nonneg (n : ℕ) : 0 ≤ hessBernsteinConst n :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    bernsteinDerivConst_nonneg n _)

/-- Explicit backward constant in `‖f‖_{Λ_*} ≤ C ‖f‖_{B^1_{∞, ∞}}`. -/
def besovToZygmundConst (n : ℕ) : ℝ :=
  (besovScaleConst 1 0).toReal + 2 * hessBernsteinConst n + 8 + 1

theorem besovToZygmundConst_pos (n : ℕ) : 0 < besovToZygmundConst n := by
  unfold besovToZygmundConst
  linarith [hessBernsteinConst_nonneg n, ENNReal.toReal_nonneg (a := besovScaleConst 1 0)]

/-- **`B^1_{∞, ∞}(𝕋ⁿ) ↪ Λ_*(𝕋ⁿ)`** (`Theorem 2.3 (2)`, backward). -/
theorem zygmundNorm_le_besovNorm_one {n : ℕ} (u : BesovSpace n 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)) :
    ∃ f : C(Torus n, ℂ), continuousToDist n f = u.toDist ∧
      zygmundNorm f ≤
        ENNReal.ofReal (besovToZygmundConst n) *
          besovNorm 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u.toDist := by
  let u01 := besovEmbedS zero_lt_one (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1 u
  let f := besovZeroTopOneToContinuous n u01
  obtain ⟨hf_sup, hblock_le⟩ := besov_pos_top_bounds zero_lt_one u
  refine ⟨f, (continuousToDist_besovZeroTopOneToContinuous u01).trans
    (besovEmbedS_toDist zero_lt_one _ _ _ u), ?_⟩
  set M : ℝ := ‖u‖
  have hM0 : 0 ≤ M := norm_nonneg u
  have hsec_bern : ∀ (h : Torus n) (j : ℤ), -1 ≤ j → ∀ x : Torus n,
      ‖secondDiff h (lpBlockFun j u.toDist) x‖ ≤
        hessBernsteinConst n * torusNorm h ^ 2 * M * (2 : ℝ) ^ ((j : ℝ) * (1 : ℝ)) :=
    fun h j hj x => by
      obtain ⟨v, hv_mk, hv_norm⟩ := exists_lift_torusNorm h
      obtain ⟨x₀, rfl⟩ := torusMk_surjective n x
      have hadd_mk : torusMk x₀ + torusMk v = torusMk (x₀ + v) := by
        ext i; exact (QuotientAddGroup.mk_add _ (x₀ i) (v i)).symm
      have hsub_mk : torusMk x₀ - torusMk v = torusMk (x₀ - v) := by
        ext i; exact (QuotientAddGroup.mk_sub _ (x₀ i) (v i)).symm
      rw [secondDiff]
      conv_lhs => rw [← hv_mk, hadd_mk, hsub_mk]
      change ‖(lpBlockSmooth j u.toDist).onTorus (torusMk (x₀ + v)) -
          2 * (lpBlockSmooth j u.toDist).onTorus (torusMk x₀) +
          (lpBlockSmooth j u.toDist).onTorus (torusMk (x₀ - v))‖ ≤ _
      rw [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.onTorus_torusMk,
        SmoothPeriodic.onTorus_torusMk]
      have hftc := norm_secondDiff_smoothPeriodic_le (lpBlockSmooth j u.toDist) x₀ v
      rw [hv_norm] at hftc
      set lam : ℝ := (8 / 3 : ℝ) * (2 : ℝ) ^ j
      have hlam : 0 < lam := mul_pos (by norm_num) (zpow_pos two_pos j)
      have hsum_bern :
          (∑ i : Fin n, ∑ l : Fin n,
              ‖(SmoothPeriodic.multiDeriv (Pi.single i 1 + Pi.single l 1)
                (lpBlockSmooth j u.toDist)).onTorus‖) ≤
            hessBernsteinConst n * ((2 : ℝ) ^ j) ^ 2 * ‖(lpBlockSmooth j u.toDist).onTorus‖ := by
        have hterm : ∀ i l : Fin n,
            ‖(SmoothPeriodic.multiDeriv (Pi.single i 1 + Pi.single l 1)
                (lpBlockSmooth j u.toDist)).onTorus‖ ≤
              bernsteinDerivConst n (Pi.single i 1 + Pi.single l 1) * lam ^ 2 *
                ‖(lpBlockSmooth j u.toDist).onTorus‖ := fun i l => by
          have habs : multiIndexAbs (Pi.single i 1 + Pi.single l 1 : MultiIndex n) = 2 := by
            rw [multiIndexAbs]; simp_rw [Pi.add_apply]; rw [Finset.sum_add_distrib]
            simp [Finset.sum_pi_single']
          have hb := bernstein_ball_deriv (Pi.single i 1 + Pi.single l 1) (p := (∞ : ℝ≥0∞))
            le_top hlam (lpBlockSmooth j u.toDist)
            (fun m hm => lpBlockSmooth_fourierCoeff_eq_zero_of_gt hj u.toDist hm)
          rw [eLpNorm_top_continuousMap_eq, eLpNorm_top_continuousMap_eq, habs,
            ← ENNReal.ofReal_mul (mul_nonneg (bernsteinDerivConst_nonneg n _) (sq_nonneg _))] at hb
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
          rwa [ENNReal.toReal_ofReal (norm_nonneg _),
            ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (bernsteinDerivConst_nonneg n _)
              (sq_nonneg _)) (norm_nonneg _))] at htr
        calc _ ≤ ∑ i : Fin n, ∑ l : Fin n,
                bernsteinDerivConst n (Pi.single i 1 + Pi.single l 1) * lam ^ 2 *
                  ‖(lpBlockSmooth j u.toDist).onTorus‖ :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hterm i l
          _ = hessBernsteinConst n * ((2 : ℝ) ^ j) ^ 2 * ‖(lpBlockSmooth j u.toDist).onTorus‖ := by
              simp_rw [← Finset.sum_mul]
              unfold hessBernsteinConst; dsimp only [lam]; ring
      have hexp : ((2 : ℝ) ^ j) ^ 2 * (2 : ℝ) ^ (-(j : ℝ) * (1 : ℝ)) =
          (2 : ℝ) ^ ((j : ℝ) * (1 : ℝ)) := by
        rw [mul_one, mul_one, ← Real.rpow_intCast 2 j, sq, mul_assoc, ← Real.rpow_add two_pos,
          add_neg_cancel, Real.rpow_zero, mul_one]
      calc _ ≤ torusNorm h ^ 2 * (hessBernsteinConst n * ((2 : ℝ) ^ j) ^ 2 *
              ((2 : ℝ) ^ (-(j : ℝ) * (1 : ℝ)) * M)) :=
            hftc.trans (mul_le_mul_of_nonneg_left (hsum_bern.trans (mul_le_mul_of_nonneg_left
              (hblock_le j hj) (mul_nonneg (hessBernsteinConst_nonneg n) (sq_nonneg _))))
              (sq_nonneg _))
        _ = hessBernsteinConst n * torusNorm h ^ 2 * M *
              (((2 : ℝ) ^ j) ^ 2 * (2 : ℝ) ^ (-(j : ℝ) * (1 : ℝ))) := by ring
        _ = _ := by rw [hexp]
  have hsemi : (⨆ h : Torus n, ⨆ (_ : h ≠ 0),
        (⨆ x : Torus n, ‖secondDiff h f x‖ₑ) / ENNReal.ofReal (torusNorm h)) ≤
      ENNReal.ofReal ((2 * hessBernsteinConst n + 8) * M) := by
    refine iSup_le fun h => iSup_le fun hh => ?_
    have htn_pos : 0 < torusNorm h :=
      lt_of_le_of_ne (torusNorm_nonneg h) (Ne.symm (mt torusNorm_eq_zero.mp hh))
    refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr htn_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith [hessBernsteinConst_nonneg n]) hM0)]
    refine iSup_le fun x => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff_sum : HasSum (fun k : ℕ => secondDiff h (lpBlockFun ((k : ℤ) - 1) u.toDist) x)
        (secondDiff h f x) :=
      (((hasSum_lpBlock_continuousMap u01).map (ContinuousMap.evalCLM ℂ (x + h)).toAddMonoidHom
          (ContinuousMap.evalCLM ℂ (x + h)).continuous).sub
        (((hasSum_lpBlock_continuousMap u01).map (ContinuousMap.evalCLM ℂ x).toAddMonoidHom
          (ContinuousMap.evalCLM ℂ x).continuous).mul_left (2 : ℂ))).add
        ((hasSum_lpBlock_continuousMap u01).map (ContinuousMap.evalCLM ℂ (x - h)).toAddMonoidHom
          (ContinuousMap.evalCLM ℂ (x - h)).continuous)
    have htriv_k : ∀ k : ℕ, ‖secondDiff h (lpBlockFun ((k : ℤ) - 1) u.toDist) x‖ ≤
        4 * ‖(lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus‖ := fun k => by
      dsimp only [secondDiff, lpBlockFun]
      have h1 := norm_add_le ((lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus (x + h) -
        2 * (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus x)
        ((lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus (x - h))
      have h2 := norm_sub_le ((lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus (x + h))
        (2 * (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus x)
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h2
      linarith [ContinuousMap.norm_coe_le_norm (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus
        (x + h), ContinuousMap.norm_coe_le_norm (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus x,
        ContinuousMap.norm_coe_le_norm (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus (x - h)]
    have hs : Summable (fun k : ℕ => ‖secondDiff h (lpBlockFun ((k : ℤ) - 1) u.toDist) x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htriv_k
        ((summable_lpBlock_continuousMap u01).1.mul_left 4)
    have hsplit := tsum_dyadic_split_le zero_lt_one zero_lt_one htn_pos
      (mul_nonneg (mul_nonneg (hessBernsteinConst_nonneg n) (sq_nonneg _)) hM0)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM0) (fun _ => norm_nonneg _) hs
      (fun k => hsec_bern h ((k : ℤ) - 1) (by omega) x)
      (fun k => ((htriv_k k).trans (mul_le_mul_of_nonneg_left (hblock_le _ (by omega))
        (by norm_num : (0 : ℝ) ≤ 4))).trans_eq (by ring))
    have hden : (1 : ℝ) - (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
    rw [← hdiff_sum.tsum_eq]
    refine (norm_tsum_le_tsum_norm hs).trans (hsplit.trans_eq ?_)
    rw [hden, Real.rpow_neg htn_pos.le, Real.rpow_one]
    field_simp [htn_pos.ne']; ring
  calc zygmundNorm f
      ≤ ENNReal.ofReal ((besovScaleConst 1 0).toReal * M) +
          ENNReal.ofReal ((2 * hessBernsteinConst n + 8) * M) := add_le_add hf_sup hsemi
    _ = ENNReal.ofReal (((besovScaleConst 1 0).toReal + 2 * hessBernsteinConst n + 8) * M) := by
        rw [← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hM0)
          (mul_nonneg (by linarith [hessBernsteinConst_nonneg n]) hM0)]; congr 1; ring
    _ ≤ ENNReal.ofReal (besovToZygmundConst n * M) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by unfold besovToZygmundConst; linarith) hM0)
    _ = ENNReal.ofReal (besovToZygmundConst n) *
          besovNorm 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u.toDist := by
        rw [ENNReal.ofReal_mul (besovToZygmundConst_pos n).le, BesovSpace.ofReal_norm_eq u]

/-- **Equivalence `B^1_{∞, ∞}(𝕋ⁿ) = Λ_*(𝕋ⁿ)`** (`Theorem 2.3 (2)`). -/
theorem distZygmundNorm_equiv_besovNorm_one (n : ℕ) (u : PeriodicDist n) :
    besovNorm 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u ≤
        ENNReal.ofReal (zygmundToBesovConst n) * distZygmundNorm u ∧
      distZygmundNorm u ≤
        ENNReal.ofReal (besovToZygmundConst n) * besovNorm 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u := by
  constructor
  · rw [distZygmundNorm, ENNReal.mul_iInf_of_ne
      (ENNReal.ofReal_pos.mpr (zygmundToBesovConst_pos n)).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun f => ?_
    rw [ENNReal.mul_iInf_of_ne
      (ENNReal.ofReal_pos.mpr (zygmundToBesovConst_pos n)).ne' ENNReal.ofReal_ne_top]
    exact le_iInf fun hf => hf ▸ besovNorm_one_le_zygmundNorm f
  · by_cases hmem : MemBesov 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u
    · obtain ⟨f, hf, hle⟩ := zygmundNorm_le_besovNorm_one ⟨u, hmem⟩
      dsimp only at hf hle
      rw [← hf] at hle
      rwa [← hf, distZygmundNorm_continuousToDist]
    · rw [top_le_iff.mp (not_lt.mp hmem),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (besovToZygmundConst_pos n)).ne']
      exact le_top

/-! ### Continuous chain `B^1_{∞, 1}(𝕋ⁿ) ↪ C^1(𝕋ⁿ) ↪ W^{1, ∞}(𝕋ⁿ) ↪ B^1_{∞, ∞}(𝕋ⁿ)` -/

/-- **`B^1_{∞, 1}(𝕋ⁿ) ↪ C^1(𝕋ⁿ)`**: every `u ∈ B^1_{∞, 1}(𝕋ⁿ)` is represented by a `C^1(𝕋ⁿ)`
function `f` with `c1Norm f ≤ (2 + gradBernsteinConst n) * ‖u‖_{B^1_{∞, 1}}`. -/
theorem besovOneTopOne_to_c1 {n : ℕ} (u : BesovSpace n 1 (∞ : ℝ≥0∞) 1) :
    ∃ f : C1Periodic n, continuousToDist n f.toFun = u.toDist ∧
      c1Norm f ≤
        ENNReal.ofReal (2 + gradBernsteinConst n) *
          besovNorm 1 (∞ : ℝ≥0∞) 1 u.toDist := by
  have h01_le : besovNorm 0 (∞ : ℝ≥0∞) 1 u.toDist ≤
      ENNReal.ofReal 2 * besovNorm 1 (∞ : ℝ≥0∞) 1 u.toDist := by
    rw [besovNorm, besovNorm, ← besovSeqNorm_smul 1 le_rfl (ENNReal.ofReal 2)]
    refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) 1
    by_cases hj : -1 ≤ j
    · simp only [besovWeightedSeq, dyadicWeight_of_ge hj, mul_zero, Real.rpow_zero, mul_one,
        ENNReal.ofReal_one, one_mul]
      rw [mul_left_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      have h1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (j : ℝ) := by
        have hjr : (-1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have h2j : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (j : ℝ) := by
          calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hjr
        linarith
      calc eLpNorm (lpBlockFun j u.toDist) (∞ : ℝ≥0∞) (torusMeasure n)
          = 1 * eLpNorm (lpBlockFun j u.toDist) (∞ : ℝ≥0∞) (torusMeasure n) := (one_mul _).symm
        _ ≤ _ := mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1)
            le_rfl
    · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]
  let u01 : BesovSpace n 0 (∞ : ℝ≥0∞) 1 :=
    ⟨u.toDist, h01_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
  let f0 : C(Torus n, ℂ) := besovZeroTopOneToContinuous n u01
  have hdi_le : ∀ i : Fin n,
      besovNorm 0 (∞ : ℝ≥0∞) 1 (PeriodicDist.distDeriv (Pi.single i 1) u.toDist) ≤
        ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single i 1)) *
          besovNorm 1 (∞ : ℝ≥0∞) 1 u.toDist := fun i => by
    rw [besovNorm, besovNorm, ← besovSeqNorm_smul 1 le_rfl]
    refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) 1
    by_cases hj : -1 ≤ j
    · set lam : ℝ := (8 / 3 : ℝ) * (2 : ℝ) ^ j
      have hlam : 0 < lam := mul_pos (by norm_num) (zpow_pos two_pos j)
      have hb := bernstein_ball_deriv (Pi.single i 1) (p := (∞ : ℝ≥0∞)) le_top hlam
        (lpBlockSmooth j u.toDist)
        (fun m hm => lpBlockSmooth_fourierCoeff_eq_zero_of_gt hj u.toDist hm)
      rw [show multiIndexAbs (Pi.single i 1 : MultiIndex n) = 1 by simp [multiIndexAbs],
        pow_one, ← lpBlockSmooth_distDeriv j (Pi.single i 1) u.toDist] at hb
      simp only [besovWeightedSeq, dyadicWeight_of_ge hj, mul_zero, Real.rpow_zero, mul_one,
        ENNReal.ofReal_one, one_mul]
      refine hb.trans_eq ?_
      simp only [← mul_assoc]
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
      congr 2; dsimp only [lam]; rw [Real.rpow_intCast]; ring
    · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]
  let di : Fin n → BesovSpace n 0 (∞ : ℝ≥0∞) 1 := fun i =>
    ⟨PeriodicDist.distDeriv (Pi.single i 1) u.toDist,
      (hdi_le i).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
  let df : Fin n → C(Torus n, ℂ) := fun i => besovZeroTopOneToContinuous n (di i)
  let S : ℕ → (Fin n → ℝ) → ℂ := fun N x =>
    ∑ k ∈ Finset.range N, (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus (torusMk x)
  let S' : ℕ → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℂ) := fun N x =>
    ∑ i : Fin n,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
        (∑ k ∈ Finset.range N,
          (lpBlockSmooth ((k : ℤ) - 1) (di i).toDist).onTorus (torusMk x))
  let G' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℂ) := fun x =>
    ∑ i : Fin n,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
        (df i (torusMk x))
  have hS_hasDeriv : ∀ (N : ℕ) (x : Fin n → ℝ), HasFDerivAt (S N) (S' N x) x := fun N x => by
    have hterm : ∀ k : ℕ, HasFDerivAt
        (fun y : Fin n → ℝ => (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus (torusMk y))
        (∑ i : Fin n,
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
            ((lpBlockSmooth ((k : ℤ) - 1) (di i).toDist).onTorus (torusMk x))) x := fun k => by
      have hfn : (fun y : Fin n → ℝ =>
            (lpBlockSmooth ((k : ℤ) - 1) u.toDist).onTorus (torusMk y)) =
          lpBlockSmooth ((k : ℤ) - 1) u.toDist :=
        funext fun y => SmoothPeriodic.onTorus_torusMk _ y
      rw [hfn]
      have hg :=
        ((lpBlockSmooth ((k : ℤ) - 1) u.toDist).smooth.differentiable (by simp) x).hasFDerivAt
      have heq_fderiv : fderiv ℝ (lpBlockSmooth ((k : ℤ) - 1) u.toDist) x =
          ∑ i : Fin n,
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
              ((lpBlockSmooth ((k : ℤ) - 1) (di i).toDist).onTorus (torusMk x)) := by
        ext v
        have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
        have hder : (lpBlockSmooth ((k : ℤ) - 1) (di i).toDist).onTorus (torusMk x) =
            fderiv ℝ (lpBlockSmooth ((k : ℤ) - 1) u.toDist) x (Pi.single i 1) := by
          rw [SmoothPeriodic.onTorus_torusMk]
          change (lpBlockSmooth ((k : ℤ) - 1)
            (PeriodicDist.distDeriv (Pi.single i 1) u.toDist)) x = _
          rw [lpBlockSmooth_distDeriv, SmoothPeriodic.multiDeriv_single i 1]; rfl
        rw [hder]
      rwa [heq_fderiv] at hg
    refine (HasFDerivAt.fun_sum (u := Finset.range N) fun k _ => hterm k).congr_fderiv ?_
    ext v
    simp only [S', sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.smul_sum]
    exact Finset.sum_comm
  have hS_pt : ∀ x : Fin n → ℝ, Tendsto (fun N => S N x) atTop (𝓝 (f0 (torusMk x))) := fun x =>
    (((ContinuousMap.evalCLM ℂ (torusMk x)).continuous.tendsto _).comp
      (hasSum_lpBlock_continuousMap u01).tendsto_sum_nat).congr fun N => by simp [S, u01]
  have hS'_unif : TendstoUniformly S' G' atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hsum_tend : Tendsto (fun N : ℕ =>
        ∑ i : Fin n,
          ‖∑ k ∈ Finset.range N, (lpBlockSmooth ((k : ℤ) - 1) (di i).toDist).onTorus - df i‖)
        atTop (𝓝 0) := by
      simpa [df, besovZeroTopOneToContinuous] using tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_iff_norm_sub_tendsto_zero.mp (hasSum_lpBlock_continuousMap (di i)).tendsto_sum_nat
    filter_upwards [hsum_tend.eventually (gt_mem_nhds hε)] with N hN x
    rw [dist_eq_norm, norm_sub_rev]
    refine lt_of_le_of_lt ?_ hN
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      fun v => ?_
    have hdiff_app : (S' N x - G' x) v =
        ∑ i : Fin n, v i • ((∑ k ∈ Finset.range N,
            (lpBlockSmooth ((k : ℤ) - 1) (di i).toDist).onTorus - df i) (torusMk x)) := by
      simp only [S', G', sub_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        ← Finset.sum_sub_distrib, ← smul_sub]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ContinuousMap.coe_sum]
    rw [hdiff_app, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
  let f : C1Periodic n :=
    { toFun := f0
      derivFun := df
      hasFDerivAt := fun x => hasFDerivAt_of_tendstoUniformly hS'_unif hS_hasDeriv hS_pt x }
  refine ⟨f, continuousToDist_besovZeroTopOneToContinuous u01, ?_⟩
  have hnorm_f0 : (⨆ x : Torus n, ‖f0 x‖ₑ) ≤
      ENNReal.ofReal 2 * besovNorm 1 (∞ : ℝ≥0∞) 1 u.toDist := by
    rw [iSup_eNorm_continuousMap_eq f0]
    have h1 : ‖f0‖ ≤ ‖u01‖ :=
      (norm_tsum_le_tsum_norm (summable_lpBlock_continuousMap u01).1).trans
        (summable_lpBlock_continuousMap u01).2
    exact (ENNReal.ofReal_le_ofReal h1).trans ((BesovSpace.ofReal_norm_eq u01).le.trans h01_le)
  have hnorm_df : ∀ i : Fin n,
      (⨆ x : Torus n, ‖df i x‖ₑ) ≤
        ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single i 1)) *
          besovNorm 1 (∞ : ℝ≥0∞) 1 u.toDist := fun i => by
    rw [iSup_eNorm_continuousMap_eq (df i)]
    have h1 : ‖df i‖ ≤ ‖di i‖ :=
      (norm_tsum_le_tsum_norm (summable_lpBlock_continuousMap (di i)).1).trans
        (summable_lpBlock_continuousMap (di i)).2
    exact (ENNReal.ofReal_le_ofReal h1).trans
      ((BesovSpace.ofReal_norm_eq (di i)).le.trans (hdi_le i))
  calc c1Norm f
      ≤ ENNReal.ofReal 2 * besovNorm 1 (∞ : ℝ≥0∞) 1 u.toDist +
          ∑ i : Fin n, ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single i 1)) *
            besovNorm 1 (∞ : ℝ≥0∞) 1 u.toDist :=
        add_le_add hnorm_f0 (Finset.sum_le_sum fun i _ => hnorm_df i)
    _ = ENNReal.ofReal (2 + gradBernsteinConst n) * besovNorm 1 (∞ : ℝ≥0∞) 1 u.toDist := by
        rw [← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          mul_nonneg (by norm_num) (bernsteinDerivConst_nonneg n _)),
          ← ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (by norm_num) (bernsteinDerivConst_nonneg n _)),
          ← Finset.mul_sum, ← gradBernsteinConst]

/-- **`C^1(𝕋ⁿ) ↪ W^{1, ∞}(𝕋ⁿ)`**: `w1InfNorm f.toFun ≤ c1Norm f` for every `f ∈ C^1(𝕋ⁿ)`. -/
theorem w1InfNorm_le_c1Norm {n : ℕ} (f : C1Periodic n) :
    w1InfNorm f.toFun ≤ c1Norm f := by
  refine add_le_add le_rfl (iSup_le fun h => iSup_le fun hh => ?_)
  have htn_pos : 0 < torusNorm h :=
    lt_of_le_of_ne (torusNorm_nonneg h) (Ne.symm (mt torusNorm_eq_zero.mp hh))
  refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr htn_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr (iSup_le fun x => ?_)
  obtain ⟨v, hv_mk, hv_norm⟩ := exists_lift_torusNorm h
  obtain ⟨x₀, rfl⟩ := torusMk_surjective n x
  have hadd_mk : torusMk x₀ + torusMk v = torusMk (x₀ + v) := by
    ext i; exact (QuotientAddGroup.mk_add _ (x₀ i) (v i)).symm
  rw [fwdDiff]
  conv_lhs => rw [← hv_mk, hadd_mk]
  let γ : ℝ → ℂ := fun t => f.toFun (torusMk (x₀ + t • v))
  let γ' : ℝ → ℂ := fun t => ∑ i : Fin n, (v i : ℂ) * f.derivFun i (torusMk (x₀ + t • v))
  have hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t => by
    have hline : HasDerivAt (fun r : ℝ => x₀ + r • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
    have hcomp := (f.hasFDerivAt (x₀ + t • v)).comp_hasDerivAt t hline
    have hval : (∑ i : Fin n,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
          (f.derivFun i (torusMk (x₀ + t • v)))) v = γ' t := by
      simp only [sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Complex.real_smul, γ']
    rwa [hval] at hcomp
  have hcont : Continuous γ' :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((f.derivFun i).continuous.comp
        ((torusMk_continuous n).comp (continuous_const.add (continuous_id.smul continuous_const))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 1)
  have h10 : γ 1 - γ 0 = f.toFun (torusMk (x₀ + v)) - f.toFun (torusMk x₀) := by simp [γ]
  have hnorm_le : ‖f.toFun (torusMk (x₀ + v)) - f.toFun (torusMk x₀)‖ ≤
      (∑ i : Fin n, ‖f.derivFun i‖) * torusNorm h := by
    rw [← h10, ← hftc, mul_comm]
    have hpt : ∀ t : ℝ, ‖γ' t‖ ≤ torusNorm h * ∑ i : Fin n, ‖f.derivFun i‖ := fun t => by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real]
      have hv_le : ‖v i‖ ≤ torusNorm h := by
        rw [← hv_norm, EuclideanSpace.norm_eq]
        calc ‖v i‖ = Real.sqrt (‖v i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2) :=
              Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      exact mul_le_mul hv_le (ContinuousMap.norm_coe_le_norm (f.derivFun i) _)
        (norm_nonneg _) (torusNorm_nonneg h)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun t _ => hpt t)
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖f.toFun (torusMk (x₀ + v)) - f.toFun (torusMk x₀)‖
      ≤ ENNReal.ofReal ((∑ i : Fin n, ‖f.derivFun i‖) * torusNorm h) :=
        ENNReal.ofReal_le_ofReal hnorm_le
    _ = (∑ i : Fin n, ⨆ t : Torus n, ‖f.derivFun i t‖ₑ) * ENNReal.ofReal (torusNorm h) := by
        rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => norm_nonneg _),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        simp_rw [← iSup_eNorm_continuousMap_eq]

/-- **`W^{1, ∞}(𝕋ⁿ) ↪ Λ_*(𝕋ⁿ)`**: `zygmundNorm f ≤ 2 * w1InfNorm f`. -/
theorem zygmundNorm_le_w1InfNorm {n : ℕ} (f : Torus n → ℂ) :
    zygmundNorm f ≤ 2 * w1InfNorm f := by
  have h1 : (⨆ x : Torus n, ‖f x‖ₑ) ≤ 2 * (⨆ x : Torus n, ‖f x‖ₑ) :=
    le_mul_of_one_le_left zero_le (by norm_num)
  have h2 : (⨆ h : Torus n, ⨆ (_ : h ≠ 0),
        (⨆ x : Torus n, ‖secondDiff h f x‖ₑ) / ENNReal.ofReal (torusNorm h)) ≤
      2 * (⨆ h : Torus n, ⨆ (_ : h ≠ 0),
        (⨆ x : Torus n, ‖fwdDiff h f x‖ₑ) / ENNReal.ofReal (torusNorm h)) := by
    refine iSup_le fun h => iSup_le fun hh => ?_
    have hsup_sec : (⨆ x : Torus n, ‖secondDiff h f x‖ₑ) ≤
        (⨆ x : Torus n, ‖fwdDiff h f x‖ₑ) + (⨆ x : Torus n, ‖fwdDiff (-h) f x‖ₑ) :=
      iSup_le fun x => by
        have heq : secondDiff h f x = fwdDiff h f x + fwdDiff (-h) f x := by
          simp only [secondDiff, fwdDiff, ← sub_eq_add_neg]; ring
        rw [heq]
        exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun t => ‖fwdDiff h f t‖ₑ) x)
          (le_iSup (fun t => ‖fwdDiff (-h) f t‖ₑ) x))
    calc (⨆ x : Torus n, ‖secondDiff h f x‖ₑ) / ENNReal.ofReal (torusNorm h)
        ≤ (⨆ x : Torus n, ‖fwdDiff h f x‖ₑ) / ENNReal.ofReal (torusNorm h) +
            (⨆ x : Torus n, ‖fwdDiff (-h) f x‖ₑ) / ENNReal.ofReal (torusNorm (-h)) :=
          (ENNReal.div_le_div_right hsup_sec _).trans_eq (by rw [ENNReal.add_div, torusNorm_neg])
      _ ≤ 2 * _ := by
          rw [two_mul]
          exact add_le_add (le_iSup_of_le h (le_iSup_of_le hh le_rfl))
            (le_iSup_of_le (-h) (le_iSup_of_le (neg_ne_zero.mpr hh) le_rfl))
  rw [zygmundNorm, w1InfNorm, mul_add]
  exact add_le_add h1 h2

/-! ### Theorem 2.3: Hölder–Zygmund Characterization -/

/-- **Theorem 2.3 (Hölder–Zygmund characterization `C_*^s(𝕋ⁿ) = B^s_{∞, ∞}(𝕋ⁿ)`).**
Packages:
1. For every `k : ℕ` and `0 < α < 1`, `B^{k + α}_{∞, ∞}(𝕋ⁿ) = C^{k, α}(𝕋ⁿ)` with equivalent norms.
2. At `s = 1`, `B^1_{∞, ∞}(𝕋ⁿ) = Λ_*(𝕋ⁿ)` with equivalent norms, sitting in the continuous chain
   `B^1_{∞, 1}(𝕋ⁿ) ↪ C^1(𝕋ⁿ) ↪ W^{1, ∞}(𝕋ⁿ) ↪ B^1_{∞, ∞}(𝕋ⁿ)`. -/
theorem thm_holder_zygmund_besov (n : ℕ) :
    (∀ (k : ℕ) {α : ℝ}, 0 < α → α < 1 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : PeriodicDist n,
          ENNReal.ofReal c * besovNorm ((k : ℝ) + α) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u ≤
              holderNorm k α u ∧
            holderNorm k α u ≤
              ENNReal.ofReal C * besovNorm ((k : ℝ) + α) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : PeriodicDist n,
        ENNReal.ofReal c * besovNorm 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u ≤ distZygmundNorm u ∧
          distZygmundNorm u ≤ ENNReal.ofReal C * besovNorm 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : BesovSpace n 1 (∞ : ℝ≥0∞) 1,
        ∃ f : C1Periodic n, continuousToDist n f.toFun = u.toDist ∧
          c1Norm f ≤ ENNReal.ofReal C₁ * besovNorm 1 (∞ : ℝ≥0∞) 1 u.toDist) ∧
    (∀ f : C1Periodic n, w1InfNorm f.toFun ≤ c1Norm f) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ f : C(Torus n, ℂ),
        besovNorm 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (continuousToDist n f) ≤
          ENNReal.ofReal C₂ * w1InfNorm f) := by
  refine ⟨fun k {_} hα0 hα1 => holderNorm_equiv_besovNorm n k hα0 hα1,
    ⟨(zygmundToBesovConst n)⁻¹, besovToZygmundConst n,
      inv_pos.mpr (zygmundToBesovConst_pos n), besovToZygmundConst_pos n, fun u => ?_⟩,
    ⟨2 + gradBernsteinConst n, by linarith [gradBernsteinConst_nonneg n],
      fun u => besovOneTopOne_to_c1 u⟩,
    fun f => w1InfNorm_le_c1Norm f,
    ⟨2 * zygmundToBesovConst n, mul_pos two_pos (zygmundToBesovConst_pos n), fun f => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := distZygmundNorm_equiv_besovNorm_one n u
    refine ⟨(mul_le_mul' (le_refl (ENNReal.ofReal (zygmundToBesovConst n)⁻¹)) h1).trans_eq ?_, h2⟩
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (zygmundToBesovConst_pos n).le),
      inv_mul_cancel₀ (zygmundToBesovConst_pos n).ne', ENNReal.ofReal_one, one_mul]
  · calc besovNorm 1 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (continuousToDist n f)
        ≤ ENNReal.ofReal (zygmundToBesovConst n) * (2 * w1InfNorm f) :=
          (besovNorm_one_le_zygmundNorm f).trans (mul_le_mul' le_rfl (zygmundNorm_le_w1InfNorm f))
      _ = ENNReal.ofReal (2 * zygmundToBesovConst n) * w1InfNorm f := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring

end BotgeAnalysis3Lean.Besov
