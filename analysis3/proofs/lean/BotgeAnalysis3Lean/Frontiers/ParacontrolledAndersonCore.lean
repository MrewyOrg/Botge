/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.ParacontrolledCommutatorConsistency
public import BotgeAnalysis3Lean.Paradifferential.BonyParaproduct

/-!
# Paracontrolled Anderson Operator Core

Core definitions and algebraic estimates for **Theorem 5.3** (`thm:book-paracontrolled-anderson`)
on the `n`-torus `𝕋ⁿ`:

* Hölder–Besov continuous representative `besovHolderToCont : B^s_{∞,∞} →L[ℂ] C(𝕋ⁿ)` (`0 < s`).
* Bilinearity of `resonantRem` under `ResonantSummable` and symmetric Bony product
  `bonyMul a b = T_a b + T_b a + R(a, b)` with exact agreement with pointwise multiplication
  for smooth factors (`bonyMul_eq_mul_of_smooth_right`).
* `EnhancedDriver n α` (`Ξ = (ξ, ξ₂)`) and its canonical smooth lift `EnhancedDriver.canonical`.
* Exact 6-term `paracontrolledProd Ξ m hm u uSharp` and its classical consistency identity
  `paracontrolledProd_canonical_eq_mul` for smooth noise `ξ`.
* Paracontrolled exponents `gipEps`, `gipAlpha'`, `gipBeta'` and the 6-term linear operator
  `andersonRemainderCLM Ξ m hm` with `m^{-ε}` contraction decay.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Hölder–Besov continuous embedding and `bonyMul` -/

/-- Continuous representative embedding `C_*^s(𝕋ⁿ) →L[ℂ] C(𝕋ⁿ)` for `0 < s`. -/
def besovHolderToCont (n : ℕ) {s : ℝ} (hs : 0 < s) :
    BesovSpace n s ∞ ∞ →L[ℂ] C(Torus n, ℂ) :=
  (besovZeroTopOneToContinuous n).comp (besovEmbedS hs ∞ ∞ 1)

theorem continuousToDist_besovHolderToCont {n : ℕ} {s : ℝ} (hs : 0 < s)
    (u : BesovSpace n s ∞ ∞) :
    continuousToDist n (besovHolderToCont n hs u) = u.toDist := by
  unfold besovHolderToCont
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [continuousToDist_besovZeroTopOneToContinuous, besovEmbedS_toDist]

theorem besovHolderToCont_injective (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Function.Injective (besovHolderToCont n hs) := fun u v h => by
  apply BesovSpace.ext
  rw [← continuousToDist_besovHolderToCont hs u,
    ← continuousToDist_besovHolderToCont hs v, h]

theorem besovNorm_paraproduct_holder_le (n : ℕ) {s t : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a u : PeriodicDist n,
      besovNorm t ∞ ∞ (paraproduct a u) ≤
        ENNReal.ofReal C * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ u := by
  set C : ℝ := lpUniformConst n ^ 2 * (besovBandedConst 2 t).toReal *
    (besovScaleConst s 0).toReal + 1
  have hC_pos : 0 < C := by
    have h1 := lpUniformConst_pos n
    have h2 : 0 ≤ (besovBandedConst 2 t).toReal := ENNReal.toReal_nonneg
    have h3 : 0 ≤ (besovScaleConst s 0).toReal := ENNReal.toReal_nonneg
    positivity
  refine ⟨C, hC_pos, fun a u => ?_⟩
  by_cases ha : besovNorm s ∞ ∞ a = ⊤
  · by_cases hu0 : besovNorm t ∞ ∞ u = 0
    · rw [(besovNorm_eq_zero_iff t le_top le_top u).mp hu0, map_zero, besovNorm_zero]
      exact zero_le
    · rw [ha, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne', ENNReal.top_mul hu0]
      exact le_top
  let aB : BesovSpace n s ∞ ∞ := ⟨a, lt_top_iff_ne_top.mpr ha⟩
  let aC : C(Torus n, ℂ) := besovHolderToCont n hs aB
  have ha_eq : lpToDist n ∞ (continuousToLp n ∞ aC) = a :=
    continuousToDist_besovHolderToCont hs aB
  have h1 := besovNorm_paraproduct_lp_le (n := n) t (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞)
    le_top le_top (by simp) (continuousToLp n ∞ aC) u
  rw [ha_eq] at h1
  have haC_le : eLpNorm (continuousToLp n ∞ aC : Torus n → ℂ) ∞ (torusMeasure n) ≤
      ENNReal.ofReal (besovScaleConst s 0).toReal * besovNorm s ∞ ∞ a := by
    rw [eLpNorm_congr_ae (continuousToLp_coeFn (p := ∞) aC), eLpNorm_top_continuousMap_eq]
    have hnorm : ‖aC‖ ≤ ‖besovEmbedS hs ∞ ∞ 1 aB‖ := by
      have h0 : ‖besovZeroTopOneToContinuous n (besovEmbedS hs ∞ ∞ 1 aB)‖ ≤
          ∑' k : ℕ, ‖(lpBlockSmooth ((k : ℤ) - 1) (besovEmbedS hs ∞ ∞ 1 aB).toDist).onTorus‖ :=
        norm_tsum_le_tsum_norm (summable_lpBlock_continuousMap _).1
      exact h0.trans (summable_lpBlock_continuousMap _).2
    have hle2 : ‖besovEmbedS hs ∞ ∞ 1 aB‖ ≤ (besovScaleConst s 0).toReal * ‖aB‖ := by
      have hlt := besovNorm_lt_s hs ∞ (q₁ := ∞) (q₂ := 1) le_top le_rfl a
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) hlt
      rwa [ENNReal.toReal_mul] at htr
    refine (ENNReal.ofReal_le_ofReal (hnorm.trans hle2)).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, BesovSpace.ofReal_norm_eq]
  have hconst_le :
      ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 t *
        ENNReal.ofReal (besovScaleConst s 0).toReal ≤ ENNReal.ofReal C := by
    have hb_ne : besovBandedConst 2 t ≠ ⊤ := by
      unfold besovBandedConst; exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hb_ne,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)
  calc besovNorm t ∞ ∞ (paraproduct a u)
      ≤ ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 t *
          eLpNorm (continuousToLp n ∞ aC : Torus n → ℂ) ∞ (torusMeasure n) *
          besovNorm t ∞ ∞ u := h1
    _ ≤ ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 t *
          (ENNReal.ofReal (besovScaleConst s 0).toReal * besovNorm s ∞ ∞ a) *
          besovNorm t ∞ ∞ u := mul_le_mul_left (mul_le_mul_right haC_le _) _
    _ = (ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 t *
          ENNReal.ofReal (besovScaleConst s 0).toReal) *
          besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ u := by ring
    _ ≤ ENNReal.ofReal C * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ u :=
        mul_le_mul_left (mul_le_mul_left hconst_le _) _

private theorem resonantSummable_add_left {n : ℕ} {a₁ a₂ u : PeriodicDist n}
    (h1 : ResonantSummable a₁ u) (h2 : ResonantSummable a₂ u) :
    ResonantSummable (a₁ + a₂) u := by
  unfold ResonantSummable at h1 h2 ⊢
  have hle : (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
        eLpNorm (lpBlockSmooth j (a₁ + a₂) * lpBlockSmooth k u).onTorus 1 (torusMeasure n)) ≤
      (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
        eLpNorm (lpBlockSmooth j a₁ * lpBlockSmooth k u).onTorus 1 (torusMeasure n)) +
      (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
        eLpNorm (lpBlockSmooth j a₂ * lpBlockSmooth k u).onTorus 1 (torusMeasure n)) := by
    rw [← tsum_add]
    refine tsum_le_tsum fun k => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hfun : ((lpBlockSmooth j (a₁ + a₂) * lpBlockSmooth k u).onTorus : Torus n → ℂ) =
        fun x => (lpBlockSmooth j a₁ * lpBlockSmooth k u).onTorus x +
          (lpBlockSmooth j a₂ * lpBlockSmooth k u).onTorus x := funext fun x => by
      rw [map_add, smoothPeriodic_add_mul, SmoothPeriodic.onTorus_add, ContinuousMap.add_apply]
    rw [hfun]
    exact eLpNorm_add_le le_rfl
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)

private theorem resonantSummable_smul_left {n : ℕ} (c : ℂ) {a u : PeriodicDist n}
    (h : ResonantSummable a u) : ResonantSummable (c • a) u := by
  unfold ResonantSummable at h ⊢
  have heq : ∀ k j : ℤ,
      eLpNorm (lpBlockSmooth j (c • a) * lpBlockSmooth k u).onTorus 1 (torusMeasure n) =
        ‖c‖ₑ * eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n) :=
    fun k j => by
      have hfun : ((lpBlockSmooth j (c • a) * lpBlockSmooth k u).onTorus : Torus n → ℂ) =
          c • ((lpBlockSmooth j a * lpBlockSmooth k u).onTorus : Torus n → ℂ) := funext fun x => by
        rw [map_smul, smoothPeriodic_smul_mul, SmoothPeriodic.onTorus_smul,
          ContinuousMap.smul_apply, Pi.smul_apply]
      rw [hfun, eLpNorm_const_smul]
  simp_rw [heq, ← Finset.mul_sum, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top h

theorem resonantRem_add_left {n : ℕ} {a₁ a₂ u : PeriodicDist n}
    (h1 : ResonantSummable a₁ u) (h2 : ResonantSummable a₂ u) :
    resonantRem (a₁ + a₂) u = resonantRem a₁ u + resonantRem a₂ u := by
  have h12 := resonantSummable_add_left h1 h2
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (resonantRem (a₁ + a₂) u) m =
    PeriodicDist.fourierCoeff n (resonantRem a₁ u + resonantRem a₂ u) m
  rw [map_add, TempSeq.add_apply, fourierCoeff_resonantRem h12,
    fourierCoeff_resonantRem h1, fourierCoeff_resonantRem h2]
  have hterm : ∀ k : ℤ, (resonantTerm k (a₁ + a₂) u).fourierCoeff m =
      (resonantTerm k a₁ u).fourierCoeff m + (resonantTerm k a₂ u).fourierCoeff m := fun k => by
    unfold resonantTerm
    rw [smooth_finset_sum_fc, smooth_finset_sum_fc, smooth_finset_sum_fc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_add, smoothPeriodic_add_mul, SmoothPeriodic.fourierCoeff_add]
  simp_rw [hterm]
  exact (resonantTerm_summable_norm h1 m).1.of_norm.tsum_add
    (resonantTerm_summable_norm h2 m).1.of_norm

theorem resonantRem_add_right {n : ℕ} {a u₁ u₂ : PeriodicDist n}
    (h1 : ResonantSummable a u₁) (h2 : ResonantSummable a u₂) :
    resonantRem a (u₁ + u₂) = resonantRem a u₁ + resonantRem a u₂ := by
  rw [resonantRem_comm a (u₁ + u₂), resonantRem_comm a u₁, resonantRem_comm a u₂]
  exact resonantRem_add_left (resonantSummable_symm h1) (resonantSummable_symm h2)

theorem resonantRem_smul_left {n : ℕ} (c : ℂ) {a u : PeriodicDist n}
    (h : ResonantSummable a u) :
    resonantRem (c • a) u = c • resonantRem a u := by
  have hc := resonantSummable_smul_left c h
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (resonantRem (c • a) u) m =
    PeriodicDist.fourierCoeff n (c • resonantRem a u) m
  rw [map_smul, TempSeq.smul_apply, fourierCoeff_resonantRem hc, fourierCoeff_resonantRem h]
  have hterm : ∀ k : ℤ, (resonantTerm k (c • a) u).fourierCoeff m =
      c * (resonantTerm k a u).fourierCoeff m := fun k => by
    unfold resonantTerm
    rw [smooth_finset_sum_fc, smooth_finset_sum_fc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, smoothPeriodic_smul_mul, SmoothPeriodic.fourierCoeff_smul]
  simp_rw [hterm, tsum_mul_left]

theorem resonantRem_smul_right {n : ℕ} (c : ℂ) {a u : PeriodicDist n}
    (h : ResonantSummable a u) :
    resonantRem a (c • u) = c • resonantRem a u := by
  rw [resonantRem_comm a (c • u), resonantRem_comm a u]
  exact resonantRem_smul_left c (resonantSummable_symm h)

theorem resonantRem_sub_left {n : ℕ} {a₁ a₂ u : PeriodicDist n}
    (h1 : ResonantSummable a₁ u) (h2 : ResonantSummable a₂ u) :
    resonantRem (a₁ - a₂) u = resonantRem a₁ u - resonantRem a₂ u := by
  rw [sub_eq_add_neg, show -a₂ = (-1 : ℂ) • a₂ by simp,
    resonantRem_add_left h1 (resonantSummable_smul_left (-1) h2),
    resonantRem_smul_left (-1) h2]
  simp [sub_eq_add_neg]

theorem resonantRem_sub_right {n : ℕ} {a u₁ u₂ : PeriodicDist n}
    (h1 : ResonantSummable a u₁) (h2 : ResonantSummable a u₂) :
    resonantRem a (u₁ - u₂) = resonantRem a u₁ - resonantRem a u₂ := by
  rw [resonantRem_comm a (u₁ - u₂), resonantRem_comm a u₁, resonantRem_comm a u₂]
  exact resonantRem_sub_left (resonantSummable_symm h1) (resonantSummable_symm h2)

/-- Symmetric Bony product `a ⋄ b = T_a b + T_b a + R(a, b)` on `𝒟'(𝕋ⁿ)`. -/
def bonyMul {n : ℕ} (a b : PeriodicDist n) : PeriodicDist n :=
  paraproduct a b + paraproduct b a + resonantRem a b

theorem bonyMul_comm {n : ℕ} (a b : PeriodicDist n) : bonyMul a b = bonyMul b a := by
  unfold bonyMul; rw [resonantRem_comm]; abel

theorem bonyMul_add_left {n : ℕ} {a₁ a₂ b : PeriodicDist n}
    (h1 : ResonantSummable a₁ b) (h2 : ResonantSummable a₂ b) :
    bonyMul (a₁ + a₂) b = bonyMul a₁ b + bonyMul a₂ b := by
  unfold bonyMul
  rw [map_add, LinearMap.add_apply, map_add, resonantRem_add_left h1 h2]; abel

theorem bonyMul_add_right {n : ℕ} {a b₁ b₂ : PeriodicDist n}
    (h1 : ResonantSummable a b₁) (h2 : ResonantSummable a b₂) :
    bonyMul a (b₁ + b₂) = bonyMul a b₁ + bonyMul a b₂ := by
  rw [bonyMul_comm a (b₁ + b₂), bonyMul_comm a b₁, bonyMul_comm a b₂]
  exact bonyMul_add_left (resonantSummable_symm h1) (resonantSummable_symm h2)

theorem bonyMul_smul_left {n : ℕ} (c : ℂ) {a b : PeriodicDist n}
    (h : ResonantSummable a b) :
    bonyMul (c • a) b = c • bonyMul a b := by
  unfold bonyMul
  rw [map_smul, LinearMap.smul_apply, map_smul, resonantRem_smul_left c h, smul_add, smul_add]

theorem bonyMul_sub_left {n : ℕ} {a₁ a₂ b : PeriodicDist n}
    (h1 : ResonantSummable a₁ b) (h2 : ResonantSummable a₂ b) :
    bonyMul (a₁ - a₂) b = bonyMul a₁ b - bonyMul a₂ b := by
  unfold bonyMul
  rw [map_sub, LinearMap.sub_apply, map_sub, resonantRem_sub_left h1 h2]; abel

theorem bonyMul_sub_right {n : ℕ} {a b₁ b₂ : PeriodicDist n}
    (h1 : ResonantSummable a b₁) (h2 : ResonantSummable a b₂) :
    bonyMul a (b₁ - b₂) = bonyMul a b₁ - bonyMul a b₂ := by
  rw [bonyMul_comm a (b₁ - b₂), bonyMul_comm a b₁, bonyMul_comm a b₂]
  exact bonyMul_sub_left (resonantSummable_symm h1) (resonantSummable_symm h2)

/-- Bony product estimate `C_*^s × C_*^t → C_*^{min t (s+t)}` when `s > 0` and `s + t > 0`. -/
theorem besovNorm_bonyMul_le (n : ℕ) {s t : ℝ} (hs : 0 < s) (ht : t < 0) (hst : 0 < s + t) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : PeriodicDist n,
      besovNorm t ∞ ∞ (bonyMul a b) ≤
        ENNReal.ofReal C * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
  obtain ⟨Cp, hCp, hp_bd⟩ := besovNorm_paraproduct_holder_le n (s := s) (t := t) hs
  set C1 : ℝ := (lpUniformConst n) * (besovBandedConst 2 (s + t)).toReal *
    (paraproductSeqConst t).toReal * (besovScaleConst (s + t) t).toReal
  set C2 : ℝ := (lpUniformConst n) * (remainderSeqConst s t 4).toReal *
    (besovScaleConst (s + t) t).toReal
  set C : ℝ := Cp + C1 + C2 + 1
  have hC_pos : 0 < C := by
    have := lpUniformConst_pos n
    have : 0 ≤ C1 := by positivity
    have : 0 ≤ C2 := by positivity
    positivity
  refine ⟨C, hC_pos, fun a b => ?_⟩
  unfold bonyMul
  have h1 := hp_bd a b
  have h2 : besovNorm t ∞ ∞ (paraproduct b a) ≤
      ENNReal.ofReal C1 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
    have hneg := besovNorm_paraproduct_neg_le (n := n) (s := s) (t := t) ht
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top le_top le_top (by simp) (by simp) b a
    have hlt := besovNorm_lt_s (n := n) (by linarith : t < s + t) ∞ (q₁ := ∞) (q₂ := ∞)
      le_top le_top (paraproduct b a)
    have hcb : besovBandedConst 2 (s + t) ≠ ⊤ := by
      unfold besovBandedConst; exact ENNReal.ofReal_ne_top
    have hcp : paraproductSeqConst t ≠ ⊤ := by
      unfold paraproductSeqConst; exact ENNReal.ofReal_ne_top
    have hcs : besovScaleConst (s + t) t ≠ ⊤ := by
      unfold besovScaleConst; exact ENNReal.ofReal_ne_top
    have hlu : 0 ≤ lpUniformConst n := (lpUniformConst_pos n).le
    calc besovNorm t ∞ ∞ (paraproduct b a)
        ≤ besovScaleConst (s + t) t * besovNorm (s + t) ∞ ∞ (paraproduct b a) := hlt
      _ ≤ besovScaleConst (s + t) t *
            (ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (s + t) *
              paraproductSeqConst t * besovNorm t ∞ ∞ b * besovNorm s ∞ ∞ a) :=
          mul_le_mul_right hneg _
      _ = (ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (s + t) *
            paraproductSeqConst t * besovScaleConst (s + t) t) *
            besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by ring
      _ = ENNReal.ofReal C1 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
          congr 2
          conv_lhs =>
            rw [← ENNReal.ofReal_toReal hcb, ← ENNReal.ofReal_toReal hcp,
              ← ENNReal.ofReal_toReal hcs,
              ← ENNReal.ofReal_mul hlu,
              ← ENNReal.ofReal_mul (mul_nonneg hlu ENNReal.toReal_nonneg),
              ← ENNReal.ofReal_mul
                (mul_nonneg (mul_nonneg hlu ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)]
  have h3 : besovNorm t ∞ ∞ (resonantRem a b) ≤
      ENNReal.ofReal C2 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
    have hres := besovNorm_resonantRem_le (n := n) (s := s) (t := t) hst
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top le_top le_top le_top (by simp) (by simp) b a
    have hlt := besovNorm_lt_s (n := n) (by linarith : t < s + t) ∞ (q₁ := ∞) (q₂ := ∞)
      le_top le_top (resonantRem b a)
    have hcr : remainderSeqConst s t 4 ≠ ⊤ := by
      unfold remainderSeqConst besovBandedConst
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hcs : besovScaleConst (s + t) t ≠ ⊤ := by
      unfold besovScaleConst; exact ENNReal.ofReal_ne_top
    have hlu : 0 ≤ lpUniformConst n := (lpUniformConst_pos n).le
    rw [resonantRem_comm a b]
    calc besovNorm t ∞ ∞ (resonantRem b a)
        ≤ besovScaleConst (s + t) t * besovNorm (s + t) ∞ ∞ (resonantRem b a) := hlt
      _ ≤ besovScaleConst (s + t) t *
            (ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s t 4 *
              besovNorm t ∞ ∞ b * besovNorm s ∞ ∞ a) := mul_le_mul_right hres _
      _ = (ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s t 4 *
            besovScaleConst (s + t) t) *
            besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by ring
      _ = ENNReal.ofReal C2 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
          congr 2
          conv_lhs =>
            rw [← ENNReal.ofReal_toReal hcr, ← ENNReal.ofReal_toReal hcs,
              ← ENNReal.ofReal_mul hlu,
              ← ENNReal.ofReal_mul (mul_nonneg hlu ENNReal.toReal_nonneg)]
  have hC1_nn : 0 ≤ C1 := by
    have := lpUniformConst_pos n; dsimp only [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by
    have := lpUniformConst_pos n; dsimp only [C2]; positivity
  calc besovNorm t ∞ ∞ (paraproduct a b + paraproduct b a + resonantRem a b)
      ≤ besovNorm t ∞ ∞ (paraproduct a b) + besovNorm t ∞ ∞ (paraproduct b a) +
          besovNorm t ∞ ∞ (resonantRem a b) :=
        (besovNorm_add_le t le_top le_top _ _).trans
          (add_le_add_left (besovNorm_add_le t le_top le_top _ _) _)
    _ ≤ ENNReal.ofReal Cp * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b +
          ENNReal.ofReal C1 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b +
          ENNReal.ofReal C2 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b :=
        add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (Cp + C1 + C2) * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
        rw [ENNReal.ofReal_add (add_nonneg hCp.le hC1_nn) hC2_nn,
          ENNReal.ofReal_add hCp.le hC1_nn]; ring
    _ ≤ ENNReal.ofReal C * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b :=
        mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)) _) _

/-- Bony product estimate `C_*^s × C_*^t → C_*^t` for positive regularities `0 < t < s`. -/
theorem besovNorm_bonyMul_pos_le (n : ℕ) {s t : ℝ} (ht : 0 < t) (hts : t < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : PeriodicDist n,
      besovNorm t ∞ ∞ (bonyMul a b) ≤
        ENNReal.ofReal C * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
  have hs : 0 < s := ht.trans hts
  obtain ⟨Cp1, hCp1, hp1⟩ := besovNorm_paraproduct_holder_le n (s := s) (t := t) hs
  obtain ⟨Cp2, hCp2, hp2⟩ := besovNorm_paraproduct_holder_le n (s := t) (t := s) ht
  set C1 : ℝ := Cp2 * (besovScaleConst s t).toReal
  set C2 : ℝ := lpUniformConst n * (remainderSeqConst s t 4).toReal *
    (besovScaleConst (s + t) t).toReal
  set C : ℝ := Cp1 + C1 + C2 + 1
  have hC_pos : 0 < C := by
    have := lpUniformConst_pos n
    have : 0 ≤ C1 := by positivity
    have : 0 ≤ C2 := by positivity
    positivity
  refine ⟨C, hC_pos, fun a b => ?_⟩
  unfold bonyMul
  have h1 := hp1 a b
  have h2 : besovNorm t ∞ ∞ (paraproduct b a) ≤
      ENNReal.ofReal C1 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
    have hlt := besovNorm_lt_s (n := n) hts ∞ (q₁ := ∞) (q₂ := ∞) le_top le_top (paraproduct b a)
    have hcs : besovScaleConst s t ≠ ⊤ := by
      unfold besovScaleConst; exact ENNReal.ofReal_ne_top
    calc besovNorm t ∞ ∞ (paraproduct b a)
        ≤ besovScaleConst s t * besovNorm s ∞ ∞ (paraproduct b a) := hlt
      _ ≤ besovScaleConst s t * (ENNReal.ofReal Cp2 * besovNorm t ∞ ∞ b * besovNorm s ∞ ∞ a) :=
          mul_le_mul_right (hp2 b a) _
      _ = ENNReal.ofReal C1 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
          conv_lhs =>
            rw [← ENNReal.ofReal_toReal hcs]
          rw [show ENNReal.ofReal (besovScaleConst s t).toReal *
              (ENNReal.ofReal Cp2 * besovNorm t ∞ ∞ b * besovNorm s ∞ ∞ a) =
              (ENNReal.ofReal (besovScaleConst s t).toReal * ENNReal.ofReal Cp2) *
                besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b by ring,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            show (besovScaleConst s t).toReal * Cp2 = C1 by dsimp [C1]; ring]
  have h3 : besovNorm t ∞ ∞ (resonantRem a b) ≤
      ENNReal.ofReal C2 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
    have hres := besovNorm_resonantRem_le (n := n) (s := s) (t := t) (by linarith)
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top le_top le_top le_top (by simp) (by simp) b a
    have hlt := besovNorm_lt_s (n := n) (by linarith : t < s + t) ∞ (q₁ := ∞) (q₂ := ∞)
      le_top le_top (resonantRem b a)
    have hcr : remainderSeqConst s t 4 ≠ ⊤ := by
      unfold remainderSeqConst besovBandedConst
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hcs : besovScaleConst (s + t) t ≠ ⊤ := by
      unfold besovScaleConst; exact ENNReal.ofReal_ne_top
    have hlu : 0 ≤ lpUniformConst n := (lpUniformConst_pos n).le
    rw [resonantRem_comm a b]
    calc besovNorm t ∞ ∞ (resonantRem b a)
        ≤ besovScaleConst (s + t) t * besovNorm (s + t) ∞ ∞ (resonantRem b a) := hlt
      _ ≤ besovScaleConst (s + t) t *
            (ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s t 4 *
              besovNorm t ∞ ∞ b * besovNorm s ∞ ∞ a) := mul_le_mul_right hres _
      _ = ENNReal.ofReal C2 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
          conv_lhs =>
            rw [← ENNReal.ofReal_toReal hcr, ← ENNReal.ofReal_toReal hcs]
          have hc : ENNReal.ofReal (besovScaleConst (s + t) t).toReal *
              (ENNReal.ofReal (lpUniformConst n) *
                ENNReal.ofReal (remainderSeqConst s t 4).toReal) = ENNReal.ofReal C2 := by
            dsimp only [C2]
            rw [← ENNReal.ofReal_mul hlu,
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
            congr 1; ring
          rw [show ENNReal.ofReal (besovScaleConst (s + t) t).toReal *
              (ENNReal.ofReal (lpUniformConst n) *
                ENNReal.ofReal (remainderSeqConst s t 4).toReal *
                besovNorm t ∞ ∞ b * besovNorm s ∞ ∞ a) =
              (ENNReal.ofReal (besovScaleConst (s + t) t).toReal *
                (ENNReal.ofReal (lpUniformConst n) *
                  ENNReal.ofReal (remainderSeqConst s t 4).toReal)) *
                besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b by ring, hc]
  have hC1_nn : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by
    have := lpUniformConst_pos n; dsimp only [C2]; positivity
  calc besovNorm t ∞ ∞ (paraproduct a b + paraproduct b a + resonantRem a b)
      ≤ besovNorm t ∞ ∞ (paraproduct a b) + besovNorm t ∞ ∞ (paraproduct b a) +
          besovNorm t ∞ ∞ (resonantRem a b) :=
        (besovNorm_add_le t le_top le_top _ _).trans
          (add_le_add_left (besovNorm_add_le t le_top le_top _ _) _)
    _ ≤ ENNReal.ofReal Cp1 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b +
          ENNReal.ofReal C1 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b +
          ENNReal.ofReal C2 * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b :=
        add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (Cp1 + C1 + C2) * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b := by
        rw [ENNReal.ofReal_add (add_nonneg hCp1.le hC1_nn) hC2_nn,
          ENNReal.ofReal_add hCp1.le hC1_nn]; ring
    _ ≤ ENNReal.ofReal C * besovNorm s ∞ ∞ a * besovNorm t ∞ ∞ b :=
        mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)) _) _

theorem lpToDist_continuousToLp_smooth {n : ℕ} (φ : SmoothPeriodic n) :
    lpToDist n ∞ (continuousToLp n ∞ φ.onTorus) = smoothToDist n φ := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (lpToDist n ∞ (continuousToLp n ∞ φ.onTorus)) m =
    PeriodicDist.fourierCoeff n (smoothToDist n φ) m
  rw [fourierCoeff_lpToDist, fourierCoeff_smoothToDist]
  unfold torusFourierCoeff SmoothPeriodic.fourierCoeff
  have hae := continuousToLp_coeFn (p := ∞) φ.onTorus
  have heq : (∫ t : Torus n, UnitAddTorus.mFourier (-m) t •
        (continuousToLp n ∞ φ.onTorus : Torus n → ℂ) t ∂(torusMeasure n)) =
      ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • φ.onTorus t ∂(torusMeasure n) :=
    integral_congr_ae (hae.mono fun t ht => by dsimp only; rw [ht])
  exact heq

/-- Exact agreement `a ⋄ φ = a · φ` for `a ∈ C_*^s(𝕋ⁿ)` (`0 < s`) and `φ ∈ C^∞(𝕋ⁿ)`. -/
theorem bonyMul_eq_mul_of_smooth_right {n : ℕ} {s : ℝ} (hs : 0 < s)
    (a : BesovSpace n s ∞ ∞) (φ : SmoothPeriodic n) :
    bonyMul a.toDist (smoothToDist n φ) =
      continuousToDist n (besovHolderToCont n hs a * φ.onTorus) := by
  set aC : C(Torus n, ℂ) := besovHolderToCont n hs a
  have ha_eq : lpToDist n ∞ (continuousToLp n ∞ aC) = a.toDist :=
    continuousToDist_besovHolderToCont hs a
  have hφ_eq : lpToDist n ∞ (continuousToLp n ∞ φ.onTorus) = smoothToDist n φ :=
    lpToDist_continuousToLp_smooth φ
  have ha_01 : MemBesov 0 1 1 (lpToDist n ∞ (continuousToLp n ∞ aC)) := by
    rw [ha_eq]
    exact (besovEmbedHolderP 0 1 (le_top : (1 : ℝ≥0∞) ≤ ∞)
      (besovEmbedS hs ∞ ∞ 1 a)).mem
  have hφ_01 : MemBesov 0 1 1 (lpToDist n ∞ (continuousToLp n ∞ φ.onTorus)) := by
    rw [hφ_eq]; exact memBesov_smoothToDist φ 0 le_rfl le_rfl
  have hdecomp := bony_decomp_lpMulTop ha_01 hφ_01
  rw [lpMulTop_continuousToLp, ha_eq, hφ_eq] at hdecomp
  exact hdecomp.symm

/-! ### 2. Paracontrolled exponents, enhanced driver, and 6-term product -/

/-- Exponent margin `ε = (3α - 2)/10 ∈ (0, 1/10)` for `2/3 < α < 1`. -/
def gipEps (α : ℝ) : ℝ := (3 * α - 2) / 10

/-- Rough-solution regularity `α' = α - ε`. -/
def gipAlpha' (α : ℝ) : ℝ := α - gipEps α

/-- Paracontrolled-remainder regularity `β' = 2α - 2ε`. -/
def gipBeta' (α : ℝ) : ℝ := 2 * α - 2 * gipEps α

/-- Enhanced noise driver `Ξ = (ξ, ξ₂) ∈ C_*^{α-2}(𝕋ⁿ) × C_*^{2α-2}(𝕋ⁿ)`. -/
structure EnhancedDriver (n : ℕ) (α : ℝ) where
  /-- Base noise distribution `ξ ∈ C_*^{α-2}(𝕋ⁿ)`. -/
  xi : PeriodicDist n
  /-- Renormalized resonant product `ξ₂ = R(ξ, (1 - Δ)^{-1} ξ) ∈ C_*^{2α-2}(𝕋ⁿ)`. -/
  xi2 : PeriodicDist n
  /-- Besov membership of `ξ`. -/
  xiMem : MemBesov (α - 2) ∞ ∞ xi
  /-- Besov membership of `ξ₂`. -/
  xi2Mem : MemBesov (2 * α - 2) ∞ ∞ xi2

/-- Combined driver norm `max (‖ξ‖_{C_*^{α-2}}, ‖ξ₂‖_{C_*^{2α-2}})`. -/
def EnhancedDriver.driverNorm {n : ℕ} {α : ℝ} (Ξ : EnhancedDriver n α) : ℝ :=
  max (besovNorm (α - 2) ∞ ∞ Ξ.xi).toReal (besovNorm (2 * α - 2) ∞ ∞ Ξ.xi2).toReal

/-- Combined driver metric `max (‖ξ₁ - ξ₂‖_{C_*^{α-2}}, ‖ξ₁₂ - ξ₂₂‖_{C_*^{2α-2}})`. -/
def EnhancedDriver.driverDist {n : ℕ} {α : ℝ} (Ξ₁ Ξ₂ : EnhancedDriver n α) : ℝ :=
  max (besovNorm (α - 2) ∞ ∞ (Ξ₁.xi - Ξ₂.xi)).toReal
    (besovNorm (2 * α - 2) ∞ ∞ (Ξ₁.xi2 - Ξ₂.xi2)).toReal

theorem EnhancedDriver.driverNorm_nonneg {n : ℕ} {α : ℝ} (Ξ : EnhancedDriver n α) :
    0 ≤ Ξ.driverNorm := le_max_of_le_left ENNReal.toReal_nonneg

theorem EnhancedDriver.driverDist_nonneg {n : ℕ} {α : ℝ} (Ξ₁ Ξ₂ : EnhancedDriver n α) :
    0 ≤ Ξ₁.driverDist Ξ₂ := le_max_of_le_left ENNReal.toReal_nonneg

/-- Smooth periodic lift of `R_m (smoothToDist n φ)`. -/
def smoothResOp {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (φ : SmoothPeriodic n) : SmoothPeriodic n :=
  (smoothFourierEquiv n).symm ⟨fun k => resWeight m k * φ.fourierCoeff k, fun K => by
    obtain ⟨C, hC⟩ := (smoothFourierEquiv n φ).decay' K
    refine ⟨C, fun k => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (resWeight_pos hm k).le]
    calc freqBracket k ^ K * (resWeight m k * ‖φ.fourierCoeff k‖)
        ≤ freqBracket k ^ K * (1 * ‖φ.fourierCoeff k‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (resWeight_le_one hm k) (norm_nonneg _))
            (by have := freqBracket_pos k; positivity)
      _ = freqBracket k ^ K * ‖φ.fourierCoeff k‖ := by ring
      _ ≤ C := hC k⟩

theorem smoothToDist_smoothResOp {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (φ : SmoothPeriodic n) :
    smoothToDist n (smoothResOp m hm φ) = resOp m hm (smoothToDist n φ) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext k
  change PeriodicDist.fourierCoeff n (smoothToDist n (smoothResOp m hm φ)) k =
    PeriodicDist.fourierCoeff n (resOp m hm (smoothToDist n φ)) k
  rw [fourierCoeff_smoothToDist, fourierCoeff_resOp, fourierCoeff_smoothToDist]
  exact congrArg (fun s : SchwSeq n => s k) ((smoothFourierEquiv n).apply_symm_apply _)

/-- Smooth periodic lift of `R(a, smoothToDist n φ)` when `a ∈ C_*^β(𝕋ⁿ)`. -/
def smoothResRem {n : ℕ} {β : ℝ} {a : PeriodicDist n}
    (ha : MemBesov β ∞ ∞ a) (φ : SmoothPeriodic n) : SmoothPeriodic n :=
  (smoothFourierEquiv n).symm ⟨fun k =>
    PeriodicDist.fourierCoeff n (resonantRem a (smoothToDist n φ)) k, fun K => by
      have hφ := memBesov_smoothToDist φ ((K : ℝ) + |β| + 2) le_top le_top
      set γ : ℝ := (K : ℝ) + |β| + 2 + β
      have hres := besovNorm_resonantRem_le (s := (K : ℝ) + |β| + 2) (t := β)
        (by linarith [neg_abs_le β]) le_top le_top le_top le_top le_top le_top
        (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
        (by simp) (by simp) a (smoothToDist n φ)
      have hfin : besovNorm γ ∞ ∞ (resonantRem a (smoothToDist n φ)) < ⊤ :=
        hres.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
            unfold remainderSeqConst besovBandedConst
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) ha) hφ)
      have hbd := besovNorm_fourierCoeff_le γ le_top le_top (resonantRem a (smoothToDist n φ))
      refine ⟨2 * (4 : ℝ) ^ |γ| *
        (besovNorm γ ∞ ∞ (resonantRem a (smoothToDist n φ))).toReal, fun k => ?_⟩
      have hk := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) (hbd k)
      rw [toReal_eNorm, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by have := freqBracket_pos k; positivity)] at hk
      have hle : (freqBracket k) ^ (K : ℝ) ≤ (freqBracket k) ^ γ :=
        Real.rpow_le_rpow_of_exponent_le (freqBracket_ge_one k) (by linarith [neg_abs_le β])
      have hinv : (freqBracket k) ^ γ * (freqBracket k) ^ (-γ) = 1 := by
        rw [← Real.rpow_add (freqBracket_pos k)]; simp
      have hmul : (freqBracket k) ^ K *
          ‖PeriodicDist.fourierCoeff n (resonantRem a (smoothToDist n φ)) k‖ ≤
          (freqBracket k) ^ γ *
            ‖PeriodicDist.fourierCoeff n (resonantRem a (smoothToDist n φ)) k‖ := by
        rw [← Real.rpow_natCast]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      exact hmul.trans <| (mul_le_mul_of_nonneg_left hk
        (Real.rpow_pos_of_pos (freqBracket_pos k) γ).le).trans_eq <| by
        calc (freqBracket k) ^ γ *
              (2 * (4 : ℝ) ^ |γ| * (freqBracket k) ^ (-γ) *
                (besovNorm γ ∞ ∞ (resonantRem a (smoothToDist n φ))).toReal)
            = 2 * (4 : ℝ) ^ |γ| *
                (besovNorm γ ∞ ∞ (resonantRem a (smoothToDist n φ))).toReal *
                ((freqBracket k) ^ γ * (freqBracket k) ^ (-γ)) := by ring
          _ = _ := by rw [hinv, mul_one]⟩

theorem smoothToDist_smoothResRem {n : ℕ} {β : ℝ} {a : PeriodicDist n}
    (ha : MemBesov β ∞ ∞ a) (φ : SmoothPeriodic n) :
    smoothToDist n (smoothResRem ha φ) = resonantRem a (smoothToDist n φ) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext k
  change PeriodicDist.fourierCoeff n (smoothToDist n (smoothResRem ha φ)) k =
    PeriodicDist.fourierCoeff n (resonantRem a (smoothToDist n φ)) k
  rw [fourierCoeff_smoothToDist]
  exact congrArg (fun s : SchwSeq n => s k) ((smoothFourierEquiv n).apply_symm_apply _)

/-- Canonical enhanced driver `Ξ = (ξ, R(ξ, (1 - Δ)^{-1} ξ))` for smooth noise `ξ ∈ C^∞(𝕋ⁿ)`. -/
def EnhancedDriver.canonical {n : ℕ} {α : ℝ} (ξ : SmoothPeriodic n) : EnhancedDriver n α where
  xi := smoothToDist n ξ
  xi2 := resonantRem (smoothToDist n ξ) (resOp 1 le_rfl (smoothToDist n ξ))
  xiMem := memBesov_smoothToDist ξ (α - 2) le_top le_top
  xi2Mem := by
    have hsm := smoothToDist_smoothResOp 1 le_rfl ξ
    rw [← hsm]
    have hmem := memBesov_smoothToDist
      (smoothResRem (memBesov_smoothToDist ξ 0 le_top le_top) (smoothResOp 1 le_rfl ξ))
      (2 * α - 2) le_top le_top
    rw [smoothToDist_smoothResRem] at hmem
    exact hmem

/-- Exact 6-term paracontrolled product `u · ξ` (`NO` redundant `T_{uSharp} ξ` term). -/
def paracontrolledProd {n : ℕ} {α : ℝ} (Ξ : EnhancedDriver n α)
    (m : ℝ) (hm : 1 ≤ m) (u uSharp : PeriodicDist n) : PeriodicDist n :=
  let Xm := resOp m hm Ξ.xi
  let X1 := resOp 1 le_rfl Ξ.xi
  paraproduct u Ξ.xi +
  paraproduct Ξ.xi u +
  resonantRem uSharp Ξ.xi +
  gipComm u Xm Ξ.xi +
  bonyMul u Ξ.xi2 +
  bonyMul u (resonantRem (Xm - X1) Ξ.xi)

/-- Classical consistency: for smooth `ξ` and `u = T_u X_m + uSharp` with `u ∈ C_*^{α'}`,
`uSharp ∈ C_*^{β'}` (`2/3 < α < 1`), `paracontrolledProd` equals `u · ξ` exactly. -/
theorem paracontrolledProd_canonical_eq_mul {n : ℕ} {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1)
    (ξ : SmoothPeriodic n) (m : ℝ) (hm : 1 ≤ m)
    (u : BesovSpace n (gipAlpha' α) ∞ ∞) (uSharp : BesovSpace n (gipBeta' α) ∞ ∞)
    (hpara : u.toDist = paraproduct u.toDist (resOp m hm (smoothToDist n ξ)) + uSharp.toDist) :
    paracontrolledProd (EnhancedDriver.canonical (α := α) ξ) m hm u.toDist uSharp.toDist =
      continuousToDist n (besovHolderToCont n (by unfold gipAlpha' gipEps; linarith) u *
        ξ.onTorus) := by
  have hε0 : 0 < gipEps α := by unfold gipEps; linarith
  have hα'0 : 0 < gipAlpha' α := by unfold gipAlpha' gipEps; linarith
  have hα'1 : gipAlpha' α < 1 := by unfold gipAlpha' gipEps; linarith
  set uC : C(Torus n, ℂ) := besovHolderToCont n hα'0 u
  have huC : continuousToDist n uC = u.toDist := continuousToDist_besovHolderToCont hα'0 u
  set Xm_sm := smoothResOp m hm ξ
  set X1_sm := smoothResOp 1 le_rfl ξ
  have hXm : smoothToDist n Xm_sm = resOp m hm (smoothToDist n ξ) :=
    smoothToDist_smoothResOp m hm ξ
  have hX1 : smoothToDist n X1_sm = resOp 1 le_rfl (smoothToDist n ξ) :=
    smoothToDist_smoothResOp 1 le_rfl ξ
  have hXm_mem : MemBesov 0 ∞ ∞ (resOp m hm (smoothToDist n ξ)) := by
    rw [← hXm]; exact memBesov_smoothToDist Xm_sm 0 le_top le_top
  have hX1_mem : MemBesov 0 ∞ ∞ (resOp 1 le_rfl (smoothToDist n ξ)) := by
    rw [← hX1]; exact memBesov_smoothToDist X1_sm 0 le_top le_top
  have hgip := gipComm_eq_sub_of_smooth_right hα'0 hα'1 u.mem hXm_mem ξ uC huC
  dsimp only at hgip
  set R1_sm := smoothResRem hX1_mem ξ
  set Rm_sm := smoothResRem hXm_mem ξ
  set Rd_sm := smoothResRem (by
    rw [← hXm, ← hX1, ← map_sub]; exact memBesov_smoothToDist (Xm_sm - X1_sm) 0 le_top le_top :
    MemBesov 0 ∞ ∞ (resOp m hm (smoothToDist n ξ) - resOp 1 le_rfl (smoothToDist n ξ))) ξ
  have hxi2_eq : (EnhancedDriver.canonical (α := α) ξ).xi2 = smoothToDist n R1_sm := by
    change resonantRem (smoothToDist n ξ) (resOp 1 le_rfl (smoothToDist n ξ)) = _
    rw [resonantRem_comm, smoothToDist_smoothResRem hX1_mem ξ]
  have hRdiff_eq : resonantRem (resOp m hm (smoothToDist n ξ) - resOp 1 le_rfl (smoothToDist n ξ))
      (smoothToDist n ξ) = smoothToDist n Rd_sm :=
    (smoothToDist_smoothResRem _ ξ).symm
  have hRm_eq : smoothToDist n Rm_sm =
      resonantRem (resOp m hm (smoothToDist n ξ)) (smoothToDist n ξ) :=
    smoothToDist_smoothResRem hXm_mem ξ
  have hR_sum_sm : Rm_sm.onTorus = R1_sm.onTorus + Rd_sm.onTorus := by
    have hd : smoothToDist n Rm_sm = smoothToDist n (R1_sm + Rd_sm) := by
      rw [map_add, hRm_eq, smoothToDist_smoothResRem hX1_mem ξ, smoothToDist_smoothResRem _ ξ,
        ← resonantRem_add_left
          (resonantSummable_of_pos (s := 1) (t := 0) (by norm_num)
            (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
            le_top le_top le_top (by simp) hX1_mem (memBesov_smoothToDist ξ 1 le_top le_top))
          (resonantSummable_of_pos (s := 1) (t := 0) (by norm_num)
            (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
            le_top le_top le_top (by simp) (by
              rw [← hXm, ← hX1, ← map_sub]
              exact memBesov_smoothToDist (Xm_sm - X1_sm) 0 le_top le_top)
            (memBesov_smoothToDist ξ 1 le_top le_top))]
      congr 1; abel
    have hsp := smoothToDist_injective n hd
    rw [hsp, SmoothPeriodic.onTorus_add]
  have hRm_gip :
      (⟨fun k => PeriodicDist.fourierCoeff n
          (resonantRem (resOp m hm (smoothToDist n ξ)) (smoothToDist n ξ)) k,
        smoothResonantRemDecay hXm_mem ξ⟩ : SchwSeq n) =
      smoothFourierEquiv n Rm_sm := by
    ext k; exact (congrArg (fun s : SchwSeq n => s k)
      ((smoothFourierEquiv n).apply_symm_apply
        ⟨fun k => PeriodicDist.fourierCoeff n
            (resonantRem (resOp m hm (smoothToDist n ξ)) (smoothToDist n ξ)) k,
          smoothResonantRemDecay hXm_mem ξ⟩)).symm
  have hbm1 := bonyMul_eq_mul_of_smooth_right hα'0 u R1_sm
  have hbm2 := bonyMul_eq_mul_of_smooth_right hα'0 u Rd_sm
  have hbm_lhs := bonyMul_eq_mul_of_smooth_right hα'0 u ξ
  have hres_add : resonantRem (paraproduct u.toDist (resOp m hm (smoothToDist n ξ)))
        (smoothToDist n ξ) + resonantRem uSharp.toDist (smoothToDist n ξ) =
      resonantRem u.toDist (smoothToDist n ξ) := by
    have hTu_mem : MemBesov 0 ∞ ∞ (paraproduct u.toDist (resOp m hm (smoothToDist n ξ))) := by
      have h1 := besovNorm_paraproduct_lp_le (n := n) 0 (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞)
        le_top le_top (by simp) (continuousToLp n ∞ uC) (resOp m hm (smoothToDist n ξ))
      rw [show lpToDist n ∞ (continuousToLp n ∞ uC) = u.toDist from huC] at h1
      exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top (by unfold besovBandedConst; exact ENNReal.ofReal_lt_top))
        (Lp.eLpNorm_lt_top _)) hXm_mem)
    have h1 := resonantSummable_of_pos (s := 1) (t := 0) (by norm_num)
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top (by simp) hTu_mem (memBesov_smoothToDist ξ 1 le_top le_top)
    have h2 := resonantSummable_of_pos (s := 1) (t := gipBeta' α)
      (by unfold gipBeta' gipEps; linarith)
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top (by simp) uSharp.mem (memBesov_smoothToDist ξ 1 le_top le_top)
    rw [← resonantRem_add_left h1 h2, ← hpara]
  have hcancel :
      gipComm u.toDist (resOp m hm (smoothToDist n ξ)) (smoothToDist n ξ) +
      bonyMul u.toDist (EnhancedDriver.canonical (α := α) ξ).xi2 +
      bonyMul u.toDist (resonantRem
        (resOp m hm (smoothToDist n ξ) - resOp 1 le_rfl (smoothToDist n ξ))
        (smoothToDist n ξ)) =
      resonantRem (paraproduct u.toDist (resOp m hm (smoothToDist n ξ))) (smoothToDist n ξ) := by
    rw [hgip, hxi2_eq, hRdiff_eq, hbm1, hbm2]
    have hsm_eq :
        (smoothFourierEquiv n).symm
          ⟨fun k => PeriodicDist.fourierCoeff n
              (resonantRem (resOp m hm (smoothToDist n ξ)) (smoothToDist n ξ)) k,
            smoothResonantRemDecay hXm_mem ξ⟩ = Rm_sm :=
      (smoothFourierEquiv n).injective
        (by rw [(smoothFourierEquiv n).apply_symm_apply]; exact hRm_gip)
    have hdist_cancel :
        continuousToDist n (uC * R1_sm.onTorus) + continuousToDist n (uC * Rd_sm.onTorus) =
          continuousToDist n (uC * Rm_sm.onTorus) := by
      rw [← map_add, ← mul_add, ← hR_sum_sm]
    have hsub_eq :
        resonantRem (paraproduct u.toDist (resOp m hm (smoothToDist n ξ))) (smoothToDist n ξ) -
          continuousToDist n (uC * Rm_sm.onTorus) +
        continuousToDist n (uC * R1_sm.onTorus) + continuousToDist n (uC * Rd_sm.onTorus) =
        resonantRem (paraproduct u.toDist (resOp m hm (smoothToDist n ξ))) (smoothToDist n ξ) := by
      rw [add_assoc, hdist_cancel, sub_add_cancel]
    exact (congrArg (fun x =>
      resonantRem (paraproduct u.toDist (resOp m hm (smoothToDist n ξ))) (smoothToDist n ξ) - x +
      continuousToDist n (uC * R1_sm.onTorus) + continuousToDist n (uC * Rd_sm.onTorus))
      (congrArg (continuousToDist n) (congrArg (uC * ·) (congrArg SmoothPeriodic.onTorus
        hsm_eq)))).trans hsub_eq
  unfold paracontrolledProd
  change paraproduct u.toDist (smoothToDist n ξ) + paraproduct (smoothToDist n ξ) u.toDist +
    resonantRem uSharp.toDist (smoothToDist n ξ) +
    gipComm u.toDist (resOp m hm (smoothToDist n ξ)) (smoothToDist n ξ) +
    bonyMul u.toDist (EnhancedDriver.canonical (α := α) ξ).xi2 +
    bonyMul u.toDist (resonantRem
      (resOp m hm (smoothToDist n ξ) - resOp 1 le_rfl (smoothToDist n ξ))
      (smoothToDist n ξ)) = _
  calc _ = paraproduct u.toDist (smoothToDist n ξ) + paraproduct (smoothToDist n ξ) u.toDist +
          resonantRem uSharp.toDist (smoothToDist n ξ) +
          (gipComm u.toDist (resOp m hm (smoothToDist n ξ)) (smoothToDist n ξ) +
           bonyMul u.toDist (EnhancedDriver.canonical (α := α) ξ).xi2 +
           bonyMul u.toDist (resonantRem
             (resOp m hm (smoothToDist n ξ) - resOp 1 le_rfl (smoothToDist n ξ))
             (smoothToDist n ξ))) := by abel
    _ = paraproduct u.toDist (smoothToDist n ξ) + paraproduct (smoothToDist n ξ) u.toDist +
          (resonantRem (paraproduct u.toDist (resOp m hm (smoothToDist n ξ))) (smoothToDist n ξ) +
           resonantRem uSharp.toDist (smoothToDist n ξ)) := by rw [hcancel]; abel
    _ = bonyMul u.toDist (smoothToDist n ξ) := by rw [hres_add]; rfl
    _ = continuousToDist n (uC * ξ.onTorus) := hbm_lhs

/-! ### 3. The 6-term remainder operator with `m^{-ε}` decay -/

/-- Exact 6-term remainder `R_m (u · ξ) - T_u (R_m ξ)` entering the paracontrolled fixed point. -/
def andersonRemDist {n : ℕ} {α : ℝ} (Ξ : EnhancedDriver n α) (m : ℝ) (hm : 1 ≤ m)
    (u uSharp : PeriodicDist n) : PeriodicDist n :=
  let Xm := resOp m hm Ξ.xi
  let X1 := resOp 1 le_rfl Ξ.xi
  (resOp m hm (paraproduct u Ξ.xi) - paraproduct u Xm) +
  resOp m hm (paraproduct Ξ.xi u) +
  resOp m hm (resonantRem uSharp Ξ.xi) +
  resOp m hm (gipComm u Xm Ξ.xi) +
  resOp m hm (bonyMul u Ξ.xi2) +
  resOp m hm (bonyMul u (resonantRem (Xm - X1) Ξ.xi))

/-- Master 6-term Besov estimate for `andersonRemDist` with mass decay `m^{-ε}`. -/
theorem besovNorm_andersonRem_le (n : ℕ) {α : ℝ} (hα0 : 2 / 3 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ) (hm : 1 ≤ m) (xi xi2 u uSharp : PeriodicDist n),
      besovNorm (gipBeta' α) ∞ ∞
        ((resOp m hm (paraproduct u xi) - paraproduct u (resOp m hm xi)) +
         resOp m hm (paraproduct xi u) +
         resOp m hm (resonantRem uSharp xi) +
         resOp m hm (gipComm u (resOp m hm xi) xi) +
         resOp m hm (bonyMul u xi2) +
         resOp m hm (bonyMul u (resonantRem (resOp m hm xi - resOp 1 le_rfl xi) xi))) ≤
        ENNReal.ofReal (C * m ^ (-gipEps α)) *
          (besovNorm (α - 2) ∞ ∞ xi *
              (besovNorm (gipAlpha' α) ∞ ∞ u + besovNorm (gipBeta' α) ∞ ∞ uSharp) +
           besovNorm (2 * α - 2) ∞ ∞ xi2 * besovNorm (gipAlpha' α) ∞ ∞ u +
           besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi *
              besovNorm (gipAlpha' α) ∞ ∞ u) := by
  set ε := gipEps α; set α' := gipAlpha' α; set β' := gipBeta' α
  have hε0 : 0 < ε := by dsimp [ε, gipEps]; linarith
  have hε_lt : ε < 1 / 10 := by dsimp [ε, gipEps]; linarith
  have hα'0 : 0 < α' := by dsimp [α', gipAlpha', ε, gipEps]; linarith
  have hα'1 : α' < 1 := by dsimp [α', gipAlpha', ε, gipEps]; linarith
  have hε_lt_α' : ε < α' := by dsimp [α', gipAlpha', ε, gipEps]; linarith
  obtain ⟨Cr, hCr, hres_bd⟩ := besovNorm_resOp_le n
  obtain ⟨C1, hC1, hcomm_bd⟩ := besovNorm_comm_resOp_paraproduct_le n
    (α := α') (δ := ε) (s := α - 2) hα'0 hα'1 hε0.le (by linarith) le_top le_top
  obtain ⟨C4, hC4, hgip_bd⟩ := besovNorm_gipComm_le n (α := α') (β := α) (γ := α - 2)
    hα'0 hα'1 (by linarith) (by dsimp [α', gipAlpha', ε, gipEps]; linarith)
  obtain ⟨C5, hC5, hbm5_bd⟩ := besovNorm_bonyMul_le n (s := α') (t := 2 * α - 2)
    hα'0 (by linarith) (by dsimp [α', gipAlpha', ε, gipEps]; linarith)
  obtain ⟨C6, hC6, hbm6_bd⟩ := besovNorm_bonyMul_pos_le n (s := α') (t := ε) hε0 hε_lt_α'
  set Kres : ℝ → ℝ := fun δ => Cr * (2 : ℝ) ^ (|2 - δ|)
  set K2 : ℝ := Kres ε * lpUniformConst n * (besovBandedConst 2 (α' + (α - 2))).toReal *
    (paraproductSeqConst (α - 2)).toReal
  set K3 : ℝ := Kres α * lpUniformConst n * (remainderSeqConst β' (α - 2) 4).toReal
  set K4 : ℝ := Kres (α + ε) * C4 * Kres 0
  set K5 : ℝ := Kres (2 * ε) * C5
  set δ1 : ℝ := 2 * α - ε
  set δ2 : ℝ := 2 - 2 * α + 3 * ε
  set K6 : ℝ := Kres δ2 * C6 * lpUniformConst n * (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal
    * Kres δ1 * Kres 0
  set C : ℝ := C1 + K2 + K3 + K4 + K5 + K6 + 1
  have hKres_nn : ∀ δ, 0 ≤ Kres δ := fun δ => by dsimp [Kres]; positivity
  have hC_pos : 0 < C := by
    have := lpUniformConst_pos n
    have : 0 ≤ K2 := by dsimp [K2]; positivity
    have : 0 ≤ K3 := by dsimp [K3]; positivity
    have : 0 ≤ K4 := by dsimp [K4]; positivity
    have : 0 ≤ K5 := by dsimp [K5]; positivity
    have : 0 ≤ K6 := by dsimp [K6]; positivity
    positivity
  refine ⟨C, hC_pos, fun m hm xi xi2 u uSharp => ?_⟩
  have hm1 : 1 ≤ m := hm
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hpow_mono : ∀ δ : ℝ, ε ≤ δ → m ^ (-δ) ≤ m ^ (-ε) := fun δ hδ =>
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have ht1 : besovNorm β' ∞ ∞ (resOp m hm (paraproduct u xi) - paraproduct u (resOp m hm xi)) ≤
      ENNReal.ofReal (C1 * m ^ (-ε)) * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u := by
    have hs_eq : (α - 2) + α' + 2 - ε = β' := by dsimp [α', β', gipAlpha', gipBeta', ε]; ring
    have h := hcomm_bd hm u xi
    rw [hs_eq] at h; exact h.trans_eq (by ring)
  have ht2 : besovNorm β' ∞ ∞ (resOp m hm (paraproduct xi u)) ≤
      ENNReal.ofReal (K2 * m ^ (-ε)) * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u := by
    have hs_eq : α' + (α - 2) + 2 - ε = β' := by dsimp [α', β', gipAlpha', gipBeta', ε]; ring
    have hres := hres_bd (s := α' + (α - 2)) (δ := ε) hm hε0.le (by linarith) le_top le_top
      (paraproduct xi u)
    rw [hs_eq] at hres
    have hp := besovNorm_paraproduct_neg_le (n := n) (s := α') (t := α - 2) (by linarith)
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top le_top le_top (by simp) (by simp) xi u
    have hcb : besovBandedConst 2 (α' + (α - 2)) ≠ ⊤ := by
      unfold besovBandedConst; exact ENNReal.ofReal_ne_top
    have hcp : paraproductSeqConst (α - 2) ≠ ⊤ := by
      unfold paraproductSeqConst; exact ENNReal.ofReal_ne_top
    calc _ ≤ ENNReal.ofReal (Kres ε * m ^ (-ε)) * besovNorm (α' + (α - 2)) ∞ ∞ (paraproduct xi u) :=
          hres
      _ ≤ ENNReal.ofReal (Kres ε * m ^ (-ε)) *
            (ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (α' + (α - 2)) *
              paraproductSeqConst (α - 2) * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) :=
          mul_le_mul_right hp _
      _ = ENNReal.ofReal (K2 * m ^ (-ε)) * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u := by
          have hlu : 0 ≤ lpUniformConst n := (lpUniformConst_pos n).le
          rw [← ENNReal.ofReal_toReal hcb, ← ENNReal.ofReal_toReal hcp]
          simp_rw [← mul_assoc]
          congr 2; dsimp only [K2]
          rw [← ENNReal.ofReal_mul (mul_nonneg (hKres_nn ε) (Real.rpow_nonneg hm0.le _)),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hKres_nn ε)
              (Real.rpow_nonneg hm0.le _)) hlu),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (hKres_nn ε)
              (Real.rpow_nonneg hm0.le _)) hlu) ENNReal.toReal_nonneg)]
          congr 1; ring
  have ht3 : besovNorm β' ∞ ∞ (resOp m hm (resonantRem uSharp xi)) ≤
      ENNReal.ofReal (K3 * m ^ (-ε)) * besovNorm (α - 2) ∞ ∞ xi * besovNorm β' ∞ ∞ uSharp := by
    rw [resonantRem_comm uSharp xi]
    have hs_eq : (β' + (α - 2)) + 2 - α = β' := by dsimp [β', gipBeta', ε, gipEps]; ring
    have hres := hres_bd (s := β' + (α - 2)) (δ := α) hm (by linarith) (by linarith) le_top le_top
      (resonantRem xi uSharp)
    rw [hs_eq] at hres
    have hr := besovNorm_resonantRem_le (n := n) (s := β') (t := α - 2)
      (by dsimp [β', gipBeta', ε, gipEps]; linarith)
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top le_top le_top le_top (by simp) (by simp) xi uSharp
    have hcr : remainderSeqConst β' (α - 2) 4 ≠ ⊤ := by
      unfold remainderSeqConst besovBandedConst
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hlu : 0 ≤ lpUniformConst n := (lpUniformConst_pos n).le
    calc _ ≤ ENNReal.ofReal (Kres α * m ^ (-α)) *
            besovNorm (β' + (α - 2)) ∞ ∞ (resonantRem xi uSharp) := hres
      _ ≤ ENNReal.ofReal (Kres α * m ^ (-α)) *
            (ENNReal.ofReal (lpUniformConst n) * remainderSeqConst β' (α - 2) 4 *
              besovNorm (α - 2) ∞ ∞ xi * besovNorm β' ∞ ∞ uSharp) :=
          mul_le_mul_right hr _
      _ = ENNReal.ofReal (K3 * m ^ (-α)) * besovNorm (α - 2) ∞ ∞ xi * besovNorm β' ∞ ∞ uSharp := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hcr]
          simp_rw [← mul_assoc]; congr 2; dsimp only [K3]
          rw [← ENNReal.ofReal_mul (mul_nonneg (hKres_nn α) (Real.rpow_nonneg hm0.le _)),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hKres_nn α)
              (Real.rpow_nonneg hm0.le _)) hlu)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (K3 * m ^ (-ε)) * besovNorm (α - 2) ∞ ∞ xi * besovNorm β' ∞ ∞ uSharp :=
          mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hpow_mono α (by dsimp [ε, gipEps]; linarith))
              (by dsimp [K3]; positivity))) _) _
  have ht4 : besovNorm β' ∞ ∞ (resOp m hm (gipComm u (resOp m hm xi) xi)) ≤
      ENNReal.ofReal (K4 * m ^ (-ε)) *
        (besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) := by
    have hs_eq : (α' + α + (α - 2)) + 2 - (α + ε) = β' := by
      dsimp [α', β', gipAlpha', gipBeta', ε, gipEps]; ring
    have hres := hres_bd (s := α' + α + (α - 2)) (δ := α + ε) hm (by linarith) (by linarith)
      le_top le_top (gipComm u (resOp m hm xi) xi)
    rw [hs_eq] at hres
    have hXm := hres_bd (s := α - 2) (δ := 0) hm le_rfl (by norm_num) le_top le_top xi
    rw [show (α - 2) + 2 - 0 = α by ring, neg_zero, Real.rpow_zero, mul_one] at hXm
    calc _ ≤ ENNReal.ofReal (Kres (α + ε) * m ^ (-(α + ε))) *
            (ENNReal.ofReal C4 * besovNorm α' ∞ ∞ u * besovNorm α ∞ ∞ (resOp m hm xi) *
              besovNorm (α - 2) ∞ ∞ xi) :=
          hres.trans (mul_le_mul_right (hgip_bd u (resOp m hm xi) xi) _)
      _ ≤ ENNReal.ofReal (Kres (α + ε) * m ^ (-(α + ε))) *
            (ENNReal.ofReal C4 * besovNorm α' ∞ ∞ u *
              (ENNReal.ofReal (Kres 0) * besovNorm (α - 2) ∞ ∞ xi) *
              besovNorm (α - 2) ∞ ∞ xi) :=
          mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hXm _) _) _
      _ = ENNReal.ofReal (K4 * m ^ (-(α + ε))) *
            (besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) := by
          have heq : ENNReal.ofReal (Kres (α + ε) * m ^ (-(α + ε))) *
              ENNReal.ofReal C4 * ENNReal.ofReal (Kres 0) =
              ENNReal.ofReal (K4 * m ^ (-(α + ε))) := by
            dsimp only [K4]
            rw [← ENNReal.ofReal_mul (mul_nonneg (hKres_nn _) (Real.rpow_nonneg hm0.le _)),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          rw [← heq]; ring
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hpow_mono (α + ε) (by linarith))
            (by dsimp [K4]; positivity))) _
  have ht5 : besovNorm β' ∞ ∞ (resOp m hm (bonyMul u xi2)) ≤
      ENNReal.ofReal (K5 * m ^ (-ε)) * besovNorm (2 * α - 2) ∞ ∞ xi2 * besovNorm α' ∞ ∞ u := by
    have hs_eq : (2 * α - 2) + 2 - 2 * ε = β' := by dsimp [β', gipBeta', ε]; ring
    have hres := hres_bd (s := 2 * α - 2) (δ := 2 * ε) hm (by linarith) (by linarith)
      le_top le_top (bonyMul u xi2)
    rw [hs_eq] at hres
    calc _ ≤ ENNReal.ofReal (Kres (2 * ε) * m ^ (-(2 * ε))) *
            (ENNReal.ofReal C5 * besovNorm α' ∞ ∞ u * besovNorm (2 * α - 2) ∞ ∞ xi2) :=
          hres.trans (mul_le_mul_right (hbm5_bd u xi2) _)
      _ = ENNReal.ofReal (K5 * m ^ (-(2 * ε))) * besovNorm (2 * α - 2) ∞ ∞ xi2 *
            besovNorm α' ∞ ∞ u := by
          have heq : ENNReal.ofReal (Kres (2 * ε) * m ^ (-(2 * ε))) * ENNReal.ofReal C5 =
              ENNReal.ofReal (K5 * m ^ (-(2 * ε))) := by
            dsimp only [K5]
            rw [← ENNReal.ofReal_mul (mul_nonneg (hKres_nn _) (Real.rpow_nonneg hm0.le _))]
            congr 1; ring
          rw [← heq]; ring
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hpow_mono (2 * ε) (by linarith))
            (by dsimp [K5]; positivity))) _) _
  have ht6 : besovNorm β' ∞ ∞
        (resOp m hm (bonyMul u (resonantRem (resOp m hm xi - resOp 1 le_rfl xi) xi))) ≤
      ENNReal.ofReal (K6 * m ^ (-ε)) *
        (besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) := by
    have hδ1_0 : 0 ≤ δ1 := by dsimp [δ1, ε, gipEps]; linarith
    have hδ1_2 : δ1 ≤ 2 := by dsimp [δ1, ε, gipEps]; linarith
    have hδ2_0 : 0 ≤ δ2 := by dsimp [δ2, ε, gipEps]; linarith
    have hδ2_2 : δ2 ≤ 2 := by dsimp [δ2, ε, gipEps]; linarith
    have hX1 := hres_bd (s := α - 2) (δ := 0) le_rfl le_rfl (by norm_num) le_top le_top xi
    rw [show (α - 2) + 2 - 0 = α by ring, neg_zero, Real.rpow_zero, mul_one] at hX1
    have hdiff_s : α + 2 - δ1 = 2 - α + ε := by dsimp [δ1]; ring
    have hRmX1 := hres_bd (s := α) (δ := δ1) hm hδ1_0 hδ1_2 le_top le_top (resOp 1 le_rfl xi)
    rw [hdiff_s] at hRmX1
    have hdiff_bd : besovNorm (2 - α + ε) ∞ ∞ (resOp m hm xi - resOp 1 le_rfl xi) ≤
        ENNReal.ofReal (Kres δ1 * Kres 0 * m ^ (2 - δ1)) * besovNorm (α - 2) ∞ ∞ xi := by
      rw [resOp_sub_one_eq m hm xi, besovNorm_smul _ le_top]
      have hcoef : ‖(-((m ^ 2 - 1 : ℝ) : ℂ))‖ₑ ≤ ENNReal.ofReal (m ^ 2) := by
        rw [eNorm_neg, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (by nlinarith : 0 ≤ m ^ 2 - 1)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc _ ≤ ENNReal.ofReal (m ^ 2) *
              (ENNReal.ofReal (Kres δ1 * m ^ (-δ1)) *
                (ENNReal.ofReal (Kres 0) * besovNorm (α - 2) ∞ ∞ xi)) :=
            mul_le_mul' hcoef (hRmX1.trans (mul_le_mul_right hX1 _))
        _ = ENNReal.ofReal (Kres δ1 * Kres 0 * m ^ (2 - δ1)) * besovNorm (α - 2) ∞ ∞ xi := by
            simp_rw [← mul_assoc]; congr 1
            rw [← ENNReal.ofReal_mul (sq_nonneg m), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hp : m ^ 2 * m ^ (-δ1) = m ^ (2 - δ1) := by
              rw [← Real.rpow_natCast m 2, ← Real.rpow_add hm0]; congr 1
            calc m ^ 2 * (Kres δ1 * m ^ (-δ1)) * Kres 0
                = Kres δ1 * Kres 0 * (m ^ 2 * m ^ (-δ1)) := by ring
              _ = _ := by rw [hp]
    have hcr : remainderSeqConst (2 - α + ε) (α - 2) 4 ≠ ⊤ := by
      unfold remainderSeqConst besovBandedConst
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hrem_bd : besovNorm ε ∞ ∞ (resonantRem (resOp m hm xi - resOp 1 le_rfl xi) xi) ≤
        ENNReal.ofReal (lpUniformConst n * (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
          Kres δ1 * Kres 0 * m ^ (2 - δ1)) *
          besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi := by
      rw [resonantRem_comm]
      have hr := besovNorm_resonantRem_le (n := n) (s := 2 - α + ε) (t := α - 2)
        (by linarith) (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
        le_top le_top le_top le_top le_top le_top (by simp) (by simp) xi
        (resOp m hm xi - resOp 1 le_rfl xi)
      rw [show (2 - α + ε) + (α - 2) = ε by ring] at hr
      calc _ ≤ ENNReal.ofReal (lpUniformConst n) * remainderSeqConst (2 - α + ε) (α - 2) 4 *
              besovNorm (α - 2) ∞ ∞ xi *
              (ENNReal.ofReal (Kres δ1 * Kres 0 * m ^ (2 - δ1)) *
                besovNorm (α - 2) ∞ ∞ xi) :=
            hr.trans (mul_le_mul_right hdiff_bd _)
        _ = _ := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hcr]
            have hlu : 0 ≤ lpUniformConst n := (lpUniformConst_pos n).le
            have hc_eq : ENNReal.ofReal (lpUniformConst n) *
                ENNReal.ofReal (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
                ENNReal.ofReal (Kres δ1 * Kres 0 * m ^ (2 - δ1)) =
                ENNReal.ofReal (lpUniformConst n *
                  (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
                  Kres δ1 * Kres 0 * m ^ (2 - δ1)) := by
              rw [← ENNReal.ofReal_mul hlu,
                ← ENNReal.ofReal_mul (mul_nonneg hlu ENNReal.toReal_nonneg)]
              congr 1; ring
            rw [← hc_eq]; ring
    have hs_eq : ε + 2 - δ2 = β' := by dsimp [δ2, β', gipBeta', ε]; ring
    have hres := hres_bd (s := ε) (δ := δ2) hm hδ2_0 hδ2_2 le_top le_top
      (bonyMul u (resonantRem (resOp m hm xi - resOp 1 le_rfl xi) xi))
    rw [hs_eq] at hres
    calc _ ≤ ENNReal.ofReal (Kres δ2 * m ^ (-δ2)) *
            (ENNReal.ofReal C6 * besovNorm α' ∞ ∞ u *
              besovNorm ε ∞ ∞ (resonantRem (resOp m hm xi - resOp 1 le_rfl xi) xi)) :=
          hres.trans (mul_le_mul_right (hbm6_bd u _) _)
      _ ≤ ENNReal.ofReal (Kres δ2 * m ^ (-δ2)) *
            (ENNReal.ofReal C6 * besovNorm α' ∞ ∞ u *
              (ENNReal.ofReal (lpUniformConst n *
                (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
                Kres δ1 * Kres 0 * m ^ (2 - δ1)) *
                besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi)) :=
          mul_le_mul_right (mul_le_mul_right hrem_bd _) _
      _ = ENNReal.ofReal (K6 * m ^ (-(2 * ε))) *
            (besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) := by
          have hp : m ^ (-δ2) * m ^ (2 - δ1) = m ^ (-(2 * ε)) := by
            rw [← Real.rpow_add hm0]; congr 1; dsimp [δ1, δ2]; ring
          have hc_eq : ENNReal.ofReal (Kres δ2 * m ^ (-δ2)) * ENNReal.ofReal C6 *
              ENNReal.ofReal (lpUniformConst n *
                (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
                Kres δ1 * Kres 0 * m ^ (2 - δ1)) =
              ENNReal.ofReal (K6 * m ^ (-(2 * ε))) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (hKres_nn δ2) (Real.rpow_nonneg hm0.le _)),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [K6]
            calc Kres δ2 * m ^ (-δ2) * C6 *
                  (lpUniformConst n * (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
                    Kres δ1 * Kres 0 * m ^ (2 - δ1))
                = Kres δ2 * C6 * lpUniformConst n *
                    (remainderSeqConst (2 - α + ε) (α - 2) 4).toReal *
                    Kres δ1 * Kres 0 * (m ^ (-δ2) * m ^ (2 - δ1)) := by ring
              _ = _ := by rw [hp]
          rw [← hc_eq]; ring
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hpow_mono (2 * ε) (by linarith))
            (by have := lpUniformConst_pos n; dsimp [K6]; positivity))) _
  set A := besovNorm (α - 2) ∞ ∞ xi * (besovNorm α' ∞ ∞ u + besovNorm β' ∞ ∞ uSharp) +
    besovNorm (2 * α - 2) ∞ ∞ xi2 * besovNorm α' ∞ ∞ u +
    besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u
  have hle_sum :
      besovNorm β' ∞ ∞ (resOp m hm (paraproduct u xi) - paraproduct u (resOp m hm xi)) +
      besovNorm β' ∞ ∞ (resOp m hm (paraproduct xi u)) +
      besovNorm β' ∞ ∞ (resOp m hm (resonantRem uSharp xi)) +
      besovNorm β' ∞ ∞ (resOp m hm (gipComm u (resOp m hm xi) xi)) +
      besovNorm β' ∞ ∞ (resOp m hm (bonyMul u xi2)) +
      besovNorm β' ∞ ∞
        (resOp m hm (bonyMul u (resonantRem (resOp m hm xi - resOp 1 le_rfl xi) xi))) ≤
      ENNReal.ofReal (C * m ^ (-ε)) * A := by
    have hK_le : ∀ K : ℝ, 0 ≤ K → K ≤ C →
        ENNReal.ofReal (K * m ^ (-ε)) ≤ ENNReal.ofReal (C * m ^ (-ε)) := fun K _ hKC =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg hm0.le _))
    have hlu := lpUniformConst_pos n
    have hK2_nn : 0 ≤ K2 := by dsimp [K2]; positivity
    have hK3_nn : 0 ≤ K3 := by dsimp [K3]; positivity
    have hK4_nn : 0 ≤ K4 := by dsimp [K4]; positivity
    have hK5_nn : 0 ≤ K5 := by dsimp [K5]; positivity
    have hK6_nn : 0 ≤ K6 := by dsimp [K6]; positivity
    have hmp_nn : 0 ≤ m ^ (-ε) := Real.rpow_nonneg hm0.le _
    calc _ ≤ ENNReal.ofReal (C1 * m ^ (-ε)) * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u +
            ENNReal.ofReal (K2 * m ^ (-ε)) * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u +
            ENNReal.ofReal (K3 * m ^ (-ε)) * besovNorm (α - 2) ∞ ∞ xi * besovNorm β' ∞ ∞ uSharp +
            ENNReal.ofReal (K4 * m ^ (-ε)) *
              (besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) +
            ENNReal.ofReal (K5 * m ^ (-ε)) * besovNorm (2 * α - 2) ∞ ∞ xi2 * besovNorm α' ∞ ∞ u +
            ENNReal.ofReal (K6 * m ^ (-ε)) *
              (besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5) ht6
      _ = ENNReal.ofReal ((C1 + K2) * m ^ (-ε)) *
            (besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) +
          ENNReal.ofReal (K3 * m ^ (-ε)) *
            (besovNorm (α - 2) ∞ ∞ xi * besovNorm β' ∞ ∞ uSharp) +
          ENNReal.ofReal (K5 * m ^ (-ε)) *
            (besovNorm (2 * α - 2) ∞ ∞ xi2 * besovNorm α' ∞ ∞ u) +
          ENNReal.ofReal ((K4 + K6) * m ^ (-ε)) *
            (besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) := by
          rw [add_mul C1 K2,
            ENNReal.ofReal_add (mul_nonneg hC1.le hmp_nn) (mul_nonneg hK2_nn hmp_nn),
            add_mul K4 K6,
            ENNReal.ofReal_add (mul_nonneg hK4_nn hmp_nn) (mul_nonneg hK6_nn hmp_nn)]; ring
      _ ≤ ENNReal.ofReal (C * m ^ (-ε)) *
            (besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) +
          ENNReal.ofReal (C * m ^ (-ε)) *
            (besovNorm (α - 2) ∞ ∞ xi * besovNorm β' ∞ ∞ uSharp) +
          ENNReal.ofReal (C * m ^ (-ε)) *
            (besovNorm (2 * α - 2) ∞ ∞ xi2 * besovNorm α' ∞ ∞ u) +
          ENNReal.ofReal (C * m ^ (-ε)) *
            (besovNorm (α - 2) ∞ ∞ xi * besovNorm (α - 2) ∞ ∞ xi * besovNorm α' ∞ ∞ u) :=
          add_le_add (add_le_add (add_le_add
            (mul_le_mul_left (hK_le (C1 + K2) (add_nonneg hC1.le hK2_nn)
              (by dsimp [C]; linarith)) _)
            (mul_le_mul_left (hK_le K3 hK3_nn (by dsimp [C]; linarith)) _))
            (mul_le_mul_left (hK_le K5 hK5_nn (by dsimp [C]; linarith)) _))
            (mul_le_mul_left (hK_le (K4 + K6) (add_nonneg hK4_nn hK6_nn)
              (by dsimp [C]; linarith)) _)
      _ = ENNReal.ofReal (C * m ^ (-ε)) * A := by dsimp [A]; ring
  exact ((besovNorm_add_le β' le_top le_top _ _).trans <|
    add_le_add_left ((besovNorm_add_le β' le_top le_top _ _).trans <|
      add_le_add_left ((besovNorm_add_le β' le_top le_top _ _).trans <|
        add_le_add_left ((besovNorm_add_le β' le_top le_top _ _).trans <|
          add_le_add_left (besovNorm_add_le β' le_top le_top _ _) _) _) _) _).trans hle_sum

end BotgeAnalysis3Lean.Frontiers
