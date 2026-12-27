/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.ElementarySymbol
public import BotgeAnalysis3Lean.Paradifferential.MetivierAlgebra
public import BotgeAnalysis3Lean.Paradifferential.MultivariateCalculus

/-!
# Paradifferential Symbol Classes `Γ^m_r(𝕋ⁿ)`, Quantization `T_a`, and Mapping Theorem

This module builds the paradifferential symbol classes, elementary-symbol quantization, mapping
estimates (Theorem 4.3 (1) of Analysis Book Three), and symbolic algebra backing Theorem 4.3
(`thm:book-paradifferential-calculus`):

1. Smooth radial cutoffs (`radialCutoff`, `shellCutoff`, `wideShellCutoff`, `extCutoff`) on `ℝⁿ`.
2. `SymbolClass n m r` (`Γ^m_r(𝕋ⁿ)` with spatial Métivier regularity `MetivierSpace n r`,
   matching Métivier Def. 5.1.1: `W^{k, ∞}` for `r = k ∈ ℕ`, `C_*^r` for `r ∉ ℕ`), seminorms
   `symbolSeminorm` / `symbolMultiSeminorm`, global smooth exterior extension `extVal`, and
   physical-frequency elementary-symbol decomposition `elemCoeff` via
   `ElementarySymbol.lem_elementary_symbol_abstract`.
3. Paradifferential quantization `paraBlockSmooth`, `paraBlockFun`, `paraOp` at physical frequency
   `2π k` (`Op(S_{j-2}^x a)(Δ_j u)`), exact Fourier annulus `{(5/12) 2^j < |ξ| < 3 · 2^j}`,
   reduction to Bony's paraproduct (`symOfSpatial`), and the **Mapping Theorem** (4.3 (1)):
   `paraOpCLM : BesovSpace n s p q →L[ℂ] BesovSpace n (s - m) p q` for all `s ∈ ℝ`,
   `1 ≤ p, q ≤ ∞`, plus the weaker `L^∞` spatial-regularity mapping theorem (`weakParaOpCLM`).
4. Closure of `Γ^m_r(𝕋ⁿ)` under `∂_ξ^α`, `∂_x^α`, products, complex conjugation, symbolic
   composition `a #_r b` (`symComp`), and symbolic adjoint `a^{*_r}` (`symAdjoint`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Smooth radial cutoffs on `EuclideanSpace ℝ (Fin n)` -/

section RadialCutoffs

/-- Smooth radial cutoff equal to `1` on `{‖ξ‖ ≤ a}` and `0` on `{‖ξ‖ ≥ b}` (for `0 ≤ a < b`). -/
def radialCutoff {n : ℕ} (a b : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition ((b ^ 2 - ‖ξ‖ ^ 2) / (b ^ 2 - a ^ 2))

theorem contDiff_radialCutoff (n : ℕ) (a b : ℝ) :
    ContDiff ℝ ∞ (radialCutoff (n := n) a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem radialCutoff_eq_one_of_norm_le {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ≤ a) : radialCutoff a b ξ = 1 := by
  unfold radialCutoff
  refine Real.smoothTransition.one_of_one_le ?_
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  rw [one_le_div hden]
  have : ‖ξ‖ ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [norm_nonneg ξ]) hξ
  linarith

theorem radialCutoff_eq_zero_of_norm_ge {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : b ≤ ‖ξ‖) : radialCutoff a b ξ = 0 := by
  unfold radialCutoff
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  rw [div_nonpos_iff]
  right
  have : b ^ 2 ≤ ‖ξ‖ ^ 2 := sq_le_sq' (by linarith) hξ
  exact ⟨by linarith, hden.le⟩

/-- Smooth shell cutoff equal to `1` on `{7/12 ≤ ‖ζ‖ ≤ 17/6}` and supported in
`{1/2 ≤ ‖ζ‖ ≤ 7/2} ⊆ {1/2 ≤ ‖ζ‖ ≤ 4}`. -/
def shellCutoff {n : ℕ} (ζ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((radialCutoff (17 / 6) (7 / 2) ζ - radialCutoff (1 / 2) (7 / 12) ζ : ℝ) : ℂ)

theorem contDiff_shellCutoff (n : ℕ) : ContDiff ℝ ∞ (shellCutoff (n := n)) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_radialCutoff n (17 / 6) (7 / 2)).sub (contDiff_radialCutoff n (1 / 2) (7 / 12)))

theorem shellCutoff_eq_one {n : ℕ} {ζ : EuclideanSpace ℝ (Fin n)}
    (hlo : (7 / 12 : ℝ) ≤ ‖ζ‖) (hhi : ‖ζ‖ ≤ 17 / 6) : shellCutoff ζ = 1 := by
  unfold shellCutoff
  rw [radialCutoff_eq_one_of_norm_le (by norm_num) (by norm_num) hhi,
    radialCutoff_eq_zero_of_norm_ge (by norm_num) (by norm_num) hlo]
  simp

theorem shellCutoff_support_subset (n : ℕ) :
    Function.support (shellCutoff (n := n)) ⊆
      {ζ : EuclideanSpace ℝ (Fin n) | (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 4} := by
  intro ζ hζ
  by_contra h
  apply hζ
  unfold shellCutoff
  have hcases : ‖ζ‖ < 1 / 2 ∨ 4 < ‖ζ‖ := by
    by_contra h2; push Not at h2; exact h h2
  rcases hcases with h1 | h2
  · rw [radialCutoff_eq_one_of_norm_le (by norm_num) (by norm_num) (by linarith),
      radialCutoff_eq_one_of_norm_le (by norm_num) (by norm_num) h1.le]
    simp
  · rw [radialCutoff_eq_zero_of_norm_ge (by norm_num) (by norm_num) (by linarith),
      radialCutoff_eq_zero_of_norm_ge (by norm_num) (by norm_num) (by linarith)]
    simp

/-- Smooth wide shell cutoff equal to `1` on `{5/12 ≤ ‖ζ‖ ≤ 3}` and supported in
`{1/3 ≤ ‖ζ‖ ≤ 7/2} ⊆ {1/3 ≤ ‖ζ‖ ≤ 4}` (used for Taylor remainders in Theorem 4.3). -/
def wideShellCutoff {n : ℕ} (ζ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((radialCutoff 3 (7 / 2) ζ - radialCutoff (1 / 3) (5 / 12) ζ : ℝ) : ℂ)

theorem contDiff_wideShellCutoff (n : ℕ) : ContDiff ℝ ∞ (wideShellCutoff (n := n)) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_radialCutoff n 3 (7 / 2)).sub (contDiff_radialCutoff n (1 / 3) (5 / 12)))

theorem wideShellCutoff_eq_one {n : ℕ} {ζ : EuclideanSpace ℝ (Fin n)}
    (hlo : (5 / 12 : ℝ) ≤ ‖ζ‖) (hhi : ‖ζ‖ ≤ 3) : wideShellCutoff ζ = 1 := by
  unfold wideShellCutoff
  rw [radialCutoff_eq_one_of_norm_le (by norm_num) (by norm_num) hhi,
    radialCutoff_eq_zero_of_norm_ge (by norm_num) (by norm_num) hlo]
  simp

theorem wideShellCutoff_support_subset (n : ℕ) :
    Function.support (wideShellCutoff (n := n)) ⊆
      {ζ : EuclideanSpace ℝ (Fin n) | (1 / 3 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 4} := by
  intro ζ hζ
  by_contra h
  apply hζ
  unfold wideShellCutoff
  have hcases : ‖ζ‖ < 1 / 3 ∨ 4 < ‖ζ‖ := by
    by_contra h2; push Not at h2; exact h h2
  rcases hcases with h1 | h2
  · rw [radialCutoff_eq_one_of_norm_le (by norm_num) (by norm_num) (by linarith),
      radialCutoff_eq_one_of_norm_le (by norm_num) (by norm_num) h1.le]
    simp
  · rw [radialCutoff_eq_zero_of_norm_ge (by norm_num) (by norm_num) (by linarith),
      radialCutoff_eq_zero_of_norm_ge (by norm_num) (by norm_num) (by linarith)]
    simp

/-- Smooth exterior cutoff equal to `0` on `{‖ξ‖ ≤ 1/3}` and `1` on `{‖ξ‖ ≥ 1/2}`. -/
def extCutoff {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - radialCutoff (1 / 3) (1 / 2) ξ

theorem contDiff_extCutoff (n : ℕ) : ContDiff ℝ ∞ (extCutoff (n := n)) :=
  contDiff_const.sub (contDiff_radialCutoff n (1 / 3) (1 / 2))

theorem extCutoff_eq_zero_of_norm_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ 1 / 3) : extCutoff ξ = 0 := by
  unfold extCutoff
  rw [radialCutoff_eq_one_of_norm_le (by norm_num) (by norm_num) hξ, sub_self]

theorem extCutoff_eq_one_of_norm_ge {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : (1 / 2 : ℝ) ≤ ‖ξ‖) : extCutoff ξ = 1 := by
  unfold extCutoff
  rw [radialCutoff_eq_zero_of_norm_ge (by norm_num) (by norm_num) hξ, sub_zero]

theorem exists_compact_deriv_bound {n : ℕ} (N : ℕ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : Function.support ψ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ N, ∀ ζ : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k ψ ζ‖ ≤ B := by
  have hk_bd : ∀ k : ℕ, ∃ Bk : ℝ, 0 ≤ Bk ∧ ∀ ζ : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k ψ ζ‖ ≤ Bk := fun k => by
    have hcont : Continuous (fun ζ => ‖iteratedFDeriv ℝ k ψ ζ‖) :=
      (hψ.continuous_iteratedFDeriv (m := k) (by simp)).norm
    have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 5).Nonempty :=
      ⟨0, by simp⟩
    obtain ⟨ζ₀, _, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 5).exists_isMaxOn
      hne hcont.continuousOn
    refine ⟨‖iteratedFDeriv ℝ k ψ ζ₀‖, norm_nonneg _, fun ζ => ?_⟩
    by_cases h5 : ‖ζ‖ ≤ 5
    · exact hmax (by simpa [Metric.mem_closedBall, dist_zero_right] using h5)
    · have hopen : {y : EuclideanSpace ℝ (Fin n) | 4 < ‖y‖} ∈ 𝓝 ζ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds
          (show (4 : ℝ) < ‖ζ‖ by linarith [not_le.mp h5])
      have hev : ψ =ᶠ[𝓝 ζ] 0 := by
        filter_upwards [hopen] with y hy
        by_contra hne0
        have h4 : ‖y‖ ≤ 4 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hsupp hne0
        have hy' : (4 : ℝ) < ‖y‖ := hy
        linarith
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      have h0 : ‖iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → ℂ) ζ‖ = 0 := by
        rcases k with _ | k'
        · simp
        · change ‖iteratedFDeriv ℝ (k' + 1) (fun _ => (0 : ℂ)) ζ‖ = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
      rw [h0]; exact norm_nonneg _
  choose Bk hBk0 hBk using hk_bd
  refine ⟨∑ k ∈ Finset.range (N + 1), Bk k, Finset.sum_nonneg fun k _ => hBk0 k, fun k hk ζ => ?_⟩
  exact (hBk k ζ).trans (Finset.single_le_sum (fun j _ => hBk0 j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Uniform `C^N` derivative bound for `shellCutoff` on `ℝⁿ`. -/
def shellCutoffBound (n N : ℕ) : ℝ :=
  Classical.choose (exists_compact_deriv_bound (n := n) N (contDiff_shellCutoff n) fun ζ hζ => by
    simpa [Metric.mem_closedBall, dist_zero_right] using (shellCutoff_support_subset n hζ).2)

theorem isShellCutoff_shellCutoff (n N : ℕ) :
    IsShellCutoff n N (shellCutoff (n := n)) (shellCutoffBound n N) := by
  have hspec := Classical.choose_spec (exists_compact_deriv_bound (n := n) N
    (contDiff_shellCutoff n) fun ζ hζ => by
      simpa [Metric.mem_closedBall, dist_zero_right] using (shellCutoff_support_subset n hζ).2)
  exact ⟨hspec.1, (contDiff_shellCutoff n).of_le (by simp), shellCutoff_support_subset n, hspec.2⟩

/-- Uniform `C^N` derivative bound for `wideShellCutoff` on `ℝⁿ`. -/
def wideShellCutoffBound (n N : ℕ) : ℝ :=
  Classical.choose (exists_compact_deriv_bound (n := n) N (contDiff_wideShellCutoff n)
    fun ζ hζ => by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (wideShellCutoff_support_subset n hζ).2)

theorem wideShellCutoffBound_nonneg (n N : ℕ) : 0 ≤ wideShellCutoffBound n N :=
  (Classical.choose_spec (exists_compact_deriv_bound (n := n) N (contDiff_wideShellCutoff n)
    fun ζ hζ => by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (wideShellCutoff_support_subset n hζ).2)).1

theorem wideShellCutoff_deriv_bound (n N : ℕ) :
    ∀ k ≤ N, ∀ ζ : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (wideShellCutoff (n := n)) ζ‖ ≤ wideShellCutoffBound n N :=
  (Classical.choose_spec (exists_compact_deriv_bound (n := n) N (contDiff_wideShellCutoff n)
    fun ζ hζ => by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (wideShellCutoff_support_subset n hζ).2)).2

end RadialCutoffs

/-! ### 2. Symbol class `Γ^m_r(𝕋ⁿ)`, seminorms, and elementary-symbol decomposition -/

section SymbolClassDef

/-- Scaling identity `‖D^k (y ↦ f (c • y)) x‖ = c^k ‖D^k f (c • x)‖` for `c > 0`. -/
theorem norm_iteratedFDeriv_comp_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)},
      ContDiffAt ℝ k f (c • x) →
      ‖iteratedFDeriv ℝ k (fun y => f (c • y)) x‖ = c ^ k * ‖iteratedFDeriv ℝ k f (c • x)‖
  | 0, _, _, _, _, _, _ => by simp [norm_iteratedFDeriv_zero]
  | k + 1, E, _, _, f, x, hf => by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) => c • y) :=
      continuous_id.const_smul c
    have hev_cd : ∀ᶠ z in 𝓝 (c • x), ContDiffAt ℝ (k + 1) f z := hf.eventually (by simp)
    have hev_fd : fderiv ℝ (fun y => f (c • y)) =ᶠ[𝓝 x]
        fun y => c • fderiv ℝ f (c • y) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds hev_cd] with y hy
      have hy' : ContDiffAt ℝ (k + 1) f (c • y) := hy
      have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => f (c • z))
          ((fderiv ℝ f (c • y)).comp
            (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
        (hy'.differentiableAt (by simp)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul c)
      rw [hcomp.fderiv]; ext v; simp
    have hfd_cd : ContDiffAt ℝ k (fderiv ℝ f) (c • x) :=
      hf.fderiv_right (by exact_mod_cast le_rfl)
    have hsmul_apply :
        iteratedFDeriv ℝ k (fun y => c • fderiv ℝ f (c • y)) x =
          c • iteratedFDeriv ℝ k (fun y => fderiv ℝ f (c • y)) x := by
      simpa only [Pi.smul_def] using iteratedFDeriv_const_smul_apply (a := c)
        (f := fun y => fderiv ℝ f (c • y))
        ((hfd_cd.comp x
          ((c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff.contDiffAt)).of_le
          le_rfl)
    have hih := norm_iteratedFDeriv_comp_smul_pos hc k hfd_cd
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      (hev_fd.iteratedFDeriv ℝ k).eq_of_nhds, hsmul_apply,
      norm_smul, Real.norm_of_nonneg hc.le, hih]
    ring

/-- Paradifferential symbol class `Γ^m_r(𝕋ⁿ)` of order `m : ℝ` and spatial Métivier regularity
`r : ℝ` (Métivier Def. 5.1.1: `W^{k, ∞}(𝕋ⁿ)` when `r = k ∈ ℕ`, `C_*^r(𝕋ⁿ)` when `r ∉ ℕ`). -/
structure SymbolClass (n : ℕ) (m r : ℝ) where
  /-- Symbol value `ξ ↦ a(·, ξ) ∈ MetivierSpace n r`. -/
  val : EuclideanSpace ℝ (Fin n) → MetivierSpace n r
  /-- Infinite `ξ`-smoothness on the exterior open set `{ξ | 1/4 < ‖ξ‖}`. -/
  smooth : ContDiffOn ℝ ∞ val {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  /-- Finite symbol seminorm of every Fréchet order `k : ℕ` on `{‖ξ‖ ≥ 1/2}`. -/
  deriv_bound : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
    (1 / 2 : ℝ) ≤ ‖ξ‖ → (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k val ξ‖ ≤ M

/-- Single-order `k` symbol seminorm
`sup_{‖ξ‖ ≥ 1/2} ⟨ξ⟩^{k - m} ‖D^k_ξ a(·, ξ)‖_{MetivierSpace n r}`. -/
def symbolOrderSeminorm {n : ℕ} {m r : ℝ} (k : ℕ) (a : SymbolClass n m r) : ℝ :=
  sSup { t : ℝ | t = 0 ∨ ∃ ξ : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) ≤ ‖ξ‖ ∧
    t = (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖ }

theorem symbolOrderSeminorm_nonneg {n : ℕ} {m r : ℝ} (k : ℕ) (a : SymbolClass n m r) :
    0 ≤ symbolOrderSeminorm k a := by
  obtain ⟨M, hM0, hM⟩ := a.deriv_bound k
  refine le_csSup ⟨M, ?_⟩ (Or.inl rfl)
  rintro t (rfl | ⟨ξ, hξ, rfl⟩)
  · exact hM0
  · exact hM ξ hξ

theorem symbolOrderSeminorm_le {n : ℕ} {m r : ℝ} (k : ℕ) (a : SymbolClass n m r)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ξ : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) ≤ ‖ξ‖ →
      (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖ ≤ M) :
    symbolOrderSeminorm k a ≤ M := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro t (rfl | ⟨ξ, hξ, rfl⟩)
  · exact hM0
  · exact hM ξ hξ

theorem le_symbolOrderSeminorm {n : ℕ} {m r : ℝ} (k : ℕ) (a : SymbolClass n m r)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : (1 / 2 : ℝ) ≤ ‖ξ‖) :
    (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖ ≤ symbolOrderSeminorm k a := by
  obtain ⟨M, hM0, hM⟩ := a.deriv_bound k
  refine le_csSup ⟨M, ?_⟩ (Or.inr ⟨ξ, hξ, rfl⟩)
  rintro t (rfl | ⟨ζ, hζ, rfl⟩)
  · exact hM0
  · exact hM ζ hζ

/-- Cumulative symbol seminorm `M^m_r(a; N) = ∑_{k ≤ N} symbolOrderSeminorm k a`. -/
def symbolSeminorm {n : ℕ} {m r : ℝ} (N : ℕ) (a : SymbolClass n m r) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), symbolOrderSeminorm k a

theorem symbolSeminorm_nonneg {n : ℕ} {m r : ℝ} (N : ℕ) (a : SymbolClass n m r) :
    0 ≤ symbolSeminorm N a :=
  Finset.sum_nonneg fun k _ => symbolOrderSeminorm_nonneg k a

theorem le_symbolSeminorm {n : ℕ} {m r : ℝ} {N k : ℕ} (hk : k ≤ N)
    (a : SymbolClass n m r) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : (1 / 2 : ℝ) ≤ ‖ξ‖) :
    (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖ ≤ symbolSeminorm N a :=
  (le_symbolOrderSeminorm k a hξ).trans
    (Finset.single_le_sum (fun j _ => symbolOrderSeminorm_nonneg j a)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Multi-index partial derivative bound `‖∂_ξ^β a(·, ξ)‖ ≤ ‖D^{|β|}_ξ a(·, ξ)‖`. -/
theorem norm_partialDerivMulti_le_iteratedFDeriv {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : MultiIndex n) (f : EuclideanSpace ℝ (Fin n) → E) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖partialDerivMulti β f ξ‖ ≤ ‖iteratedFDeriv ℝ (Paradifferential.multiIndexAbs β) f ξ‖ := by
  unfold partialDerivMulti
  refine ((iteratedFDeriv ℝ (Paradifferential.multiIndexAbs β) f ξ).le_opNorm _).trans ?_
  have hprod : ∏ j : Fin (Paradifferential.multiIndexAbs β),
      ‖EuclideanSpace.single (multiIndexTuple β j) (1 : ℝ)‖ = 1 :=
    Finset.prod_eq_one fun j _ => by simp
  rw [hprod, mul_one]

/-- Multi-index symbol seminorm
`sup_{‖ξ‖ ≥ 1/2} ⟨ξ⟩^{|β| - m} ‖∂_ξ^β a(·, ξ)‖_{MetivierSpace n r}`. -/
def symbolMultiSeminorm {n : ℕ} {m r : ℝ} (β : MultiIndex n) (a : SymbolClass n m r) : ℝ :=
  sSup { t : ℝ | t = 0 ∨ ∃ ξ : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) ≤ ‖ξ‖ ∧
    t = (eucBracket ξ) ^ ((Paradifferential.multiIndexAbs β : ℝ) - m) *
      ‖partialDerivMulti β a.val ξ‖ }

theorem symbolMultiSeminorm_le_symbolSeminorm {n : ℕ} {m r : ℝ} (β : MultiIndex n)
    (a : SymbolClass n m r) :
    symbolMultiSeminorm β a ≤ symbolSeminorm (Paradifferential.multiIndexAbs β) a := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro t (rfl | ⟨ξ, hξ, rfl⟩)
  · exact symbolSeminorm_nonneg _ a
  · exact (mul_le_mul_of_nonneg_left (norm_partialDerivMulti_le_iteratedFDeriv β a.val ξ)
      (Real.rpow_nonneg (eucBracket_pos ξ).le _)).trans (le_symbolSeminorm le_rfl a hξ)

/-- Global `C^∞(ℝⁿ, MetivierSpace n r)` exterior extension `ξ ↦ extCutoff ξ • a.val ξ`,
vanishing on `{‖ξ‖ ≤ 1/3}` and agreeing identically with `a.val` on `{‖ξ‖ ≥ 1/2}`. -/
def SymbolClass.extVal {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    (ξ : EuclideanSpace ℝ (Fin n)) : MetivierSpace n r :=
  (extCutoff ξ : ℂ) • a.val ξ

theorem SymbolClass.extVal_eq_of_norm_ge {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : (1 / 2 : ℝ) ≤ ‖ξ‖) : a.extVal ξ = a.val ξ := by
  simp [SymbolClass.extVal, extCutoff_eq_one_of_norm_ge hξ]

theorem SymbolClass.contDiff_extVal {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) :
    ContDiff ℝ ∞ a.extVal := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : (1 / 4 : ℝ) < ‖ξ‖
  · have hU : IsOpen {y : EuclideanSpace ℝ (Fin n) | (1 / 4 : ℝ) < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have ha_at : ContDiffAt ℝ ∞ a.val ξ := a.smooth.contDiffAt (hU.mem_nhds hξ)
    have hc_at : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => (extCutoff y : ℂ)) ξ :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_extCutoff n)).contDiffAt
    exact hc_at.smul ha_at
  · have hopen : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 1 / 3} ∈ 𝓝 ξ :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖ξ‖ < 1 / 3 by linarith [not_lt.mp hξ])
    have hev : a.extVal =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [hopen] with y hy
      have hy' : ‖y‖ < 1 / 3 := hy
      simp [SymbolClass.extVal, extCutoff_eq_zero_of_norm_le hy'.le]
    exact (contDiffAt_const (c := (0 : MetivierSpace n r))).congr_of_eventuallyEq hev

/-- Physical-frequency symbol `ζ ↦ a.val ((2π) • ζ)` aligning `Op(a)` with
`∂^α e_k = (2π i k)^α e_k`. -/
def SymbolClass.physVal {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    (ζ : EuclideanSpace ℝ (Fin n)) : MetivierSpace n r :=
  a.val ((2 * Real.pi) • ζ)

/-- Explicit scaling constant from `a.val` to `a.physVal` at derivative order `N`. -/
def physScaleConst (m : ℝ) (N : ℕ) : ℝ :=
  (2 * Real.pi) ^ (N + |m|)

theorem physScaleConst_pos (m : ℝ) (N : ℕ) : 0 < physScaleConst m N := by
  unfold physScaleConst
  exact Real.rpow_pos_of_pos (by positivity) _

theorem eucBracket_two_pi_smul_bounds {n : ℕ} (ζ : EuclideanSpace ℝ (Fin n)) :
    eucBracket ζ ≤ eucBracket ((2 * Real.pi) • ζ) ∧
      eucBracket ((2 * Real.pi) • ζ) ≤ (2 * Real.pi) * eucBracket ζ := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h2pi_sq : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ h2pi
  have hnorm : ‖(2 * Real.pi) • ζ‖ = (2 * Real.pi) * ‖ζ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  constructor
  · unfold eucBracket
    refine Real.sqrt_le_sqrt ?_
    rw [hnorm, mul_pow]
    nlinarith [sq_nonneg ‖ζ‖, h2pi_sq]
  · calc eucBracket ((2 * Real.pi) • ζ)
        = Real.sqrt (1 + (2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2) := by
            rw [eucBracket, hnorm, mul_pow]
      _ ≤ Real.sqrt ((2 * Real.pi) ^ 2 * (1 + ‖ζ‖ ^ 2)) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ζ‖, h2pi_sq])
      _ = (2 * Real.pi) * eucBracket ζ := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), eucBracket]

/-- `a.physVal` satisfies `AbstractSymbolClass` on `E = MetivierSpace n r` with bound
`physScaleConst m N * symbolSeminorm N a`. -/
theorem abstractSymbolClass_physVal {n : ℕ} {m r : ℝ} (N : ℕ) (a : SymbolClass n m r) :
    AbstractSymbolClass n N m (fun _ => a.physVal) (physScaleConst m N * symbolSeminorm N a) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  refine ⟨mul_nonneg (physScaleConst_pos m N).le (symbolSeminorm_nonneg N a), ?_, ?_⟩
  · intro _ _
    let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (2 * Real.pi) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    have hmaps : MapsTo S U U := fun ζ hζ => by
      change (1 / 4 : ℝ) < ‖(2 * Real.pi) • ζ‖
      rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
      have hζ' : (1 / 4 : ℝ) < ‖ζ‖ := hζ
      nlinarith
    exact (a.smooth.of_le (by simp)).comp S.contDiff.contDiffOn hmaps
  · intro _ _ k hk ζ hζ
    have hnorm : ‖(2 * Real.pi) • ζ‖ = (2 * Real.pi) * ‖ζ‖ := by
      rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
    have h2ζ_ge : (1 / 2 : ℝ) ≤ ‖(2 * Real.pi) • ζ‖ := by rw [hnorm]; nlinarith
    have h2ζ_U : (2 * Real.pi) • ζ ∈ U := by change (1 / 4 : ℝ) < ‖(2 * Real.pi) • ζ‖; linarith
    have ha_at : ContDiffAt ℝ k a.val ((2 * Real.pi) • ζ) :=
      (a.smooth.of_le (by simp)).contDiffAt (hU_open.mem_nhds h2ζ_U)
    change (eucBracket ζ) ^ ((k : ℝ) - m) *
        ‖iteratedFDeriv ℝ k (fun y => a.val ((2 * Real.pi) • y)) ζ‖ ≤ _
    rw [norm_iteratedFDeriv_comp_smul_pos h2pi_pos k ha_at]
    have hsym := le_symbolSeminorm hk a h2ζ_ge
    obtain ⟨hbr_lo, hbr_hi⟩ := eucBracket_two_pi_smul_bounds ζ
    have hratio : (eucBracket ζ / eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) *
        (2 * Real.pi) ^ k ≤ physScaleConst m N := by
      have hq_pos : 0 < eucBracket ζ / eucBracket ((2 * Real.pi) • ζ) :=
        div_pos (eucBracket_pos _) (eucBracket_pos _)
      have hq_le1 : eucBracket ζ / eucBracket ((2 * Real.pi) • ζ) ≤ 1 :=
        (div_le_one (eucBracket_pos _)).mpr hbr_lo
      have hq_inv : (eucBracket ζ / eucBracket ((2 * Real.pi) • ζ))⁻¹ ≤ 2 * Real.pi := by
        rw [inv_div, div_le_iff₀ (eucBracket_pos _)]
        exact hbr_hi
      have hpow_le : (eucBracket ζ / eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) ≤
          (2 * Real.pi) ^ |m| := by
        by_cases hkm : 0 ≤ (k : ℝ) - m
        · exact (Real.rpow_le_one hq_pos.le hq_le1 hkm).trans
            (Real.one_le_rpow h2pi_ge1 (abs_nonneg m))
        · have hneg : 0 ≤ -((k : ℝ) - m) := by linarith
          have hrew : (eucBracket ζ / eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) =
              ((eucBracket ζ / eucBracket ((2 * Real.pi) • ζ))⁻¹) ^ (-((k : ℝ) - m)) := by
            rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le, neg_neg]
          rw [hrew]
          refine (Real.rpow_le_rpow (inv_nonneg.mpr hq_pos.le) hq_inv hneg).trans ?_
          exact Real.rpow_le_rpow_of_exponent_le h2pi_ge1 (by
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            linarith [le_abs_self m])
      calc (eucBracket ζ / eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) * (2 * Real.pi) ^ k
          ≤ (2 * Real.pi) ^ |m| * (2 * Real.pi) ^ N :=
            mul_le_mul hpow_le (pow_le_pow_right₀ h2pi_ge1 hk) (by positivity) (by positivity)
        _ = physScaleConst m N := by
            unfold physScaleConst
            rw [← Real.rpow_natCast (2 * Real.pi) N, ← Real.rpow_add h2pi_pos, add_comm]
    have hsplit : (eucBracket ζ) ^ ((k : ℝ) - m) *
          ((2 * Real.pi) ^ k * ‖iteratedFDeriv ℝ k a.val ((2 * Real.pi) • ζ)‖) =
        ((eucBracket ζ / eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) * (2 * Real.pi) ^ k) *
          ((eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) *
            ‖iteratedFDeriv ℝ k a.val ((2 * Real.pi) • ζ)‖) := by
      rw [Real.div_rpow (eucBracket_pos _).le (eucBracket_pos _).le]
      have hne : (eucBracket ((2 * Real.pi) • ζ)) ^ ((k : ℝ) - m) ≠ 0 :=
        (Real.rpow_pos_of_pos (eucBracket_pos _) _).ne'
      field_simp [hne]
    rw [hsplit]
    exact mul_le_mul hratio hsym
      (mul_nonneg (Real.rpow_nonneg (eucBracket_pos _).le _) (norm_nonneg _))
      (physScaleConst_pos m N).le

/-- Elementary-symbol 8-periodic Fourier coefficient `c_{j, ℓ} ∈ MetivierSpace n r` of `a.physVal`
at dyadic scale `j ≥ 2`. -/
def elemCoeff {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (j : ℤ) (ℓ : Fin n → ℤ) :
    MetivierSpace n r :=
  symCoeff n (rescaledShell m (fun _ => a.physVal) shellCutoff j) ℓ

/-- Uniform rapid decay and exact reconstruction of `elemCoeff` (from Lemma 4.2
`lem_elementary_symbol_abstract`). -/
theorem elemCoeff_decay_and_reconstruct {n : ℕ} {m r : ℝ} (N : ℕ) (a : SymbolClass n m r) :
    (∀ j : ℤ, 2 ≤ j → ∀ ℓ : Fin n → ℤ,
      (symBracket ℓ) ^ N * ‖elemCoeff a j ℓ‖ ≤
        elemSymbolConst n N m (shellCutoffBound n N) *
          (physScaleConst m N * symbolSeminorm N a)) ∧
    (n + 2 ≤ N → ∀ j : ℤ, 2 ≤ j →
      Summable (fun ℓ : Fin n → ℤ => ‖elemCoeff a j ℓ‖) ∧
      ∀ k : Freq n, (7 / 12 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc k‖ →
        ‖freqToEuc k‖ ≤ (17 / 6 : ℝ) * (2 : ℝ) ^ j →
        a.val ((2 * Real.pi) • freqToEuc k) =
          ((2 : ℝ) ^ ((j : ℝ) * m)) •
            ∑' ℓ : Fin n → ℤ,
              symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff a j ℓ) := by
  have habs := lem_elementary_symbol_abstract (abstractSymbolClass_physVal N a)
    (isShellCutoff_shellCutoff n N)
  refine ⟨habs.1, fun hN j hj => ?_⟩
  rcases habs.2 hN j hj with ⟨hsum, hrec⟩
  refine ⟨hsum, fun k hk_lo hk_hi => ?_⟩
  set ζ : EuclideanSpace ℝ (Fin n) := ((2 : ℝ) ^ (-j)) • symFreqToEuc k
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  have hζ_norm : ‖ζ‖ = (2 : ℝ) ^ (-j) * ‖freqToEuc k‖ := by
    simp only [ζ, norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _)]
    rfl
  have hζ_lo : (7 / 12 : ℝ) ≤ ‖ζ‖ := by
    rw [hζ_norm, zpow_neg, inv_mul_eq_div, le_div_iff₀ h2j_pos]; linarith
  have hζ_hi : ‖ζ‖ ≤ 17 / 6 := by
    rw [hζ_norm, zpow_neg, inv_mul_eq_div, div_le_iff₀ h2j_pos]; linarith
  have hζ_cube : ζ ∈ cube4 n := by
    intro i
    have hcoord : |ζ i| ≤ ‖ζ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ i
    rw [Set.mem_Icc, ← abs_le]
    exact hcoord.trans (by linarith)
  have h2ζ : ((2 : ℝ) ^ j) • ζ = freqToEuc k := by
    simp only [ζ, smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
      one_smul]
    rfl
  have h := hrec ζ hζ_cube
  rw [shellCutoff_eq_one hζ_lo hζ_hi, one_smul, h2ζ] at h
  exact h

end SymbolClassDef

/-! ### 4. Weak `L^∞` spatial-regularity Mapping Theorem (`Γ^m_0(𝕋ⁿ)`) -/

/-- `L^∞`-spatial symbol class `Γ^m_0(𝕋ⁿ)` with spatial regularity only in `L^∞(𝕋ⁿ)`, proving
Theorem 4.3 (1) under the strictly weaker `L^∞` seminorm `M^m_0(a; n + 2)`. -/
structure WeakSymbolClass (n : ℕ) (m : ℝ) where
  /-- Symbol value `ξ ↦ a(·, ξ) ∈ L^∞(𝕋ⁿ)`. -/
  val : EuclideanSpace ℝ (Fin n) → Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)
  /-- Infinite `ξ`-smoothness on `{ξ | 1/4 < ‖ξ‖}`. -/
  smooth : ContDiffOn ℝ ∞ val {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  /-- Finite `L^∞` symbol seminorm at every order `k : ℕ`. -/
  deriv_bound : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
    (1 / 2 : ℝ) ≤ ‖ξ‖ → (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k val ξ‖ ≤ M

/-- Cumulative `L^∞` symbol seminorm `M^m_0(a; N)`. -/
def weakSymbolSeminorm {n : ℕ} {m : ℝ} (N : ℕ) (a : WeakSymbolClass n m) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    sSup { t : ℝ | t = 0 ∨ ∃ ξ : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) ≤ ‖ξ‖ ∧
      t = (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖ }

theorem weakSymbolSeminorm_nonneg {n : ℕ} {m : ℝ} (N : ℕ) (a : WeakSymbolClass n m) :
    0 ≤ weakSymbolSeminorm N a := by
  refine Finset.sum_nonneg fun k _ => ?_
  obtain ⟨M, hM0, hM⟩ := a.deriv_bound k
  refine le_csSup ⟨M, ?_⟩ (Or.inl rfl)
  rintro t (rfl | ⟨ξ, hξ, rfl⟩)
  · exact hM0
  · exact hM ξ hξ



/-- Spatial-only (`ξ`-independent) symbol `a(x, ξ) = f(x)` in `Γ^0_r(𝕋ⁿ)`. -/
def symOfSpatial {n : ℕ} {r : ℝ} (f : MetivierSpace n r) : SymbolClass n 0 r where
  val := fun _ => f
  smooth := contDiffOn_const
  deriv_bound := fun k => by
    rcases k with _ | k'
    · refine ⟨‖f‖, norm_nonneg f, fun ξ _ => ?_⟩
      simp [norm_iteratedFDeriv_zero]
    · refine ⟨0, le_rfl, fun ξ _ => ?_⟩
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero, mul_zero]

/-! ### 5. Symbol algebra: `∂_ξ^α`, `∂_x^α`, products, conjugation, `a #_r b`, and `a^{*_r}` -/

section SymbolAlgebra

/-- Continuous linear embedding `MetivierSpace n r →L[ℂ] MetivierSpace n (r - (k : ℝ))` for
every `k : ℕ` with `(k : ℝ) < r`. -/
def metivierSubNatCLM (n : ℕ) {r : ℝ} (k : ℕ) (hk : (k : ℝ) < r) :
    MetivierSpace n r →L[ℂ] MetivierSpace n (r - (k : ℝ)) := by
  have hle : ∀ u : PeriodicDist n,
      metivierNorm (r - (k : ℝ)) u ≤ ENNReal.ofReal ((2 : ℝ) ^ k) * metivierNorm r u := fun u => by
    by_cases hnat : ∃ m : ℕ, r = (m : ℝ)
    · rcases hnat with ⟨m, rfl⟩
      have hkm : k < m := by exact_mod_cast hk
      have hsub : ((m : ℝ) - (k : ℝ)) = ((m - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkm.le]
      rw [hsub, metivierNorm_natCast, metivierNorm_natCast]
      have h1 : sobolevInfNorm (m - k) u ≤ sobolevInfNorm m u :=
        Finset.sum_le_sum_of_subset fun α hα =>
          SmoothPeriodic.mem_multiIndexBall_iff.mpr
            ((SmoothPeriodic.mem_multiIndexBall_iff.mp hα).trans (Nat.sub_le m k))
      have h2k : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ one_le_two)
      simpa using (mul_le_mul' h2k h1)
    · have hnot : ¬∃ m : ℕ, r - (k : ℝ) = (m : ℝ) := by
        rintro ⟨m, hm⟩
        exact hnat ⟨m + k, by push_cast; linarith⟩
      rw [metivierNorm_of_not_nat (fun m hm => hnot ⟨m, hm⟩),
        metivierNorm_of_not_nat (fun m hm => hnat ⟨m, hm⟩)]
      unfold besovNorm
      rw [besovSeqNorm_top, besovSeqNorm_top, ENNReal.mul_iSup]
      refine iSup_le fun j => le_iSup_of_le j ?_
      by_cases hj : -1 ≤ j
      · simp only [dyadicWeight_of_ge hj]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg zero_le_two k)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h1 : -(1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · simp [dyadicWeight_of_lt (not_le.mp hj)]
  exact LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, (hle u.toDist).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ((2 : ℝ) ^ k) fun u => by
      change (metivierNorm (r - (k : ℝ)) u.toDist).toReal ≤ (2 : ℝ) ^ k * ‖u‖
      have h := hle u.toDist
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg zero_le_two k)] at htr

/-- Iterated Fréchet derivative nesting bound
`‖D^k (D^d f) ξ‖ ≤ ‖D^{k + d} f ξ‖` for `C^∞` functions on open sets. -/
private theorem norm_iteratedFDeriv_iteratedFDeriv_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ U) :
    ∀ (d k : ℕ),
      ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ d f) ξ‖ ≤ ‖iteratedFDeriv ℝ (k + d) f ξ‖ := by
  intro d
  induction d with
  | zero =>
    intro k
    let e0 := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) E).symm
    let e0L : E →L[ℝ] EuclideanSpace ℝ (Fin n) [×0]→L[ℝ] E :=
      e0.toLinearIsometry.toContinuousLinearMap
    have heq : iteratedFDeriv ℝ 0 f = e0L ∘ f := by
      ext y v; simp [e0L, e0, iteratedFDeriv_zero_apply]
    rw [heq, add_zero]
    have h1 := e0L.norm_iteratedFDeriv_comp_left
      ((hf.contDiffAt (hU.mem_nhds hξ)).of_le (by simp)) (n := k) le_rfl
    have hnorm : ‖e0L‖ ≤ 1 := e0.toLinearIsometry.norm_toContinuousLinearMap_le
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)
  | succ d ih =>
    intro k
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (d + 1) => EuclideanSpace ℝ (Fin n)) E).symm
    let eL : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) [×d]→L[ℝ] E) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (d + 1) => EuclideanSpace ℝ (Fin n)) E :=
      e.toLinearIsometry.toContinuousLinearMap
    have heq : iteratedFDeriv ℝ (d + 1) f = eL ∘ fderiv ℝ (iteratedFDeriv ℝ d f) := funext fun y =>
      by rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]; rfl
    have h1_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ d f) ξ :=
      (hf.contDiffAt (hU.mem_nhds hξ)).iteratedFDeriv_right (by simp)
    have hfd_at : ContDiffAt ℝ k (fderiv ℝ (iteratedFDeriv ℝ d f)) ξ :=
      (h1_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).of_le (by simp)
    rw [heq]
    have h1 := eL.norm_iteratedFDeriv_comp_left hfd_at (n := k) le_rfl
    have hnorm : ‖eL‖ ≤ 1 := e.toLinearIsometry.norm_toContinuousLinearMap_le
    have h2 : ‖iteratedFDeriv ℝ k (fderiv ℝ (iteratedFDeriv ℝ d f)) ξ‖ =
        ‖iteratedFDeriv ℝ (k + 1) (iteratedFDeriv ℝ d f) ξ‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    calc ‖iteratedFDeriv ℝ k (eL ∘ fderiv ℝ (iteratedFDeriv ℝ d f)) ξ‖
        ≤ ‖eL‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ (iteratedFDeriv ℝ d f)) ξ‖ := h1
      _ ≤ 1 * ‖iteratedFDeriv ℝ k (fderiv ℝ (iteratedFDeriv ℝ d f)) ξ‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (k + 1) (iteratedFDeriv ℝ d f) ξ‖ := by rw [one_mul, h2]
      _ ≤ ‖iteratedFDeriv ℝ (k + 1 + d) f ξ‖ := ih (k + 1)
      _ = ‖iteratedFDeriv ℝ (k + (d + 1)) f ξ‖ := by rw [show k + 1 + d = k + (d + 1) by omega]

/-- Finite-sum linearity of `iteratedFDeriv` at a point `ξ`. -/
private theorem iteratedFDeriv_finset_sum_at {n : ℕ} {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (g : ι → EuclideanSpace ℝ (Fin n) → E) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hg : ∀ i ∈ S, ContDiffAt ℝ k (g i) ξ) :
    iteratedFDeriv ℝ k (fun y => ∑ i ∈ S, g i y) ξ = ∑ i ∈ S, iteratedFDeriv ℝ k (g i) ξ := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rcases k with _ | k'
    · ext; simp
    · change iteratedFDeriv ℝ (k' + 1) (fun _ => (0 : E)) ξ = 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
  | @insert a s ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a s, g i y) = g a + fun y => ∑ i ∈ s, g i y :=
      funext fun y => Finset.sum_insert ha
    have hga : ContDiffAt ℝ k (g a) ξ := hg a (Finset.mem_insert_self a s)
    have hgs : ContDiffAt ℝ k (fun y => ∑ i ∈ s, g i y) ξ :=
      ContDiffAt.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [hfun, Finset.sum_insert ha, iteratedFDeriv_add_apply hga hgs,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- Frequency derivative `∂_ξ^α : Γ^m_r(𝕋ⁿ) → Γ^{m - |α|}_r(𝕋ⁿ)`. -/
def symDerivXi {n : ℕ} {m r : ℝ} (α : MultiIndex n) (a : SymbolClass n m r) :
    SymbolClass n (m - (Paradifferential.multiIndexAbs α : ℝ)) r := by
  let d : ℕ := Paradifferential.multiIndexAbs α
  let L : (EuclideanSpace ℝ (Fin n) [×d]→L[ℝ] MetivierSpace n r) →L[ℝ] MetivierSpace n r :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => EuclideanSpace ℝ (Fin n))
      (MetivierSpace n r) (fun j => EuclideanSpace.single (multiIndexTuple α j) (1 : ℝ))
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun T => ?_
    have h1 := T.le_opNorm (fun j => EuclideanSpace.single (multiIndexTuple α j) (1 : ℝ))
    have hprod : ∏ j : Fin d, ‖EuclideanSpace.single (multiIndexTuple α j) (1 : ℝ)‖ = 1 :=
      Finset.prod_eq_one fun j _ => by simp
    simpa [L, hprod] using h1
  have hval_eq : partialDerivMulti α a.val = fun ξ => L (iteratedFDeriv ℝ d a.val ξ) := rfl
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hcd_fd : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ d a.val) U := fun ξ hξ =>
    ((a.smooth.contDiffAt (hU_open.mem_nhds hξ)).iteratedFDeriv_right (by simp)).contDiffWithinAt
  exact
    { val := partialDerivMulti α a.val
      smooth := by
        rw [hval_eq]
        exact L.contDiff.contDiffOn.comp hcd_fd (mapsTo_univ _ _)
      deriv_bound := fun k => by
        obtain ⟨M, hM0, hM⟩ := a.deriv_bound (k + d)
        refine ⟨M, hM0, fun ξ hξ => ?_⟩
        have hξU : ξ ∈ U := by change (1 / 4 : ℝ) < ‖ξ‖; linarith
        have hfd_at : ContDiffAt ℝ k (iteratedFDeriv ℝ d a.val) ξ :=
          (hcd_fd.contDiffAt (hU_open.mem_nhds hξU)).of_le (by simp)
        have hcomp : ‖iteratedFDeriv ℝ k (partialDerivMulti α a.val) ξ‖ ≤
            ‖iteratedFDeriv ℝ (k + d) a.val ξ‖ := by
          rw [hval_eq]
          have h1 := L.norm_iteratedFDeriv_comp_left hfd_at (n := k) le_rfl
          have h2 := norm_iteratedFDeriv_iteratedFDeriv_le hU_open a.smooth hξU d k
          exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hL_norm).trans h2)
        have hexp : (k : ℝ) - (m - (d : ℝ)) = ((k + d : ℕ) : ℝ) - m := by push_cast; ring
        rw [hexp]
        exact (mul_le_mul_of_nonneg_left hcomp (Real.rpow_nonneg (eucBracket_pos ξ).le _)).trans
          (hM ξ hξ) }

/-- Spatial derivative `∂_x^α : Γ^m_r(𝕋ⁿ) → Γ^m_{r - |α|}(𝕋ⁿ)` for `|α| ≤ r`. -/
def symDerivX {n : ℕ} {m r : ℝ} (α : MultiIndex n)
    (hα : (LittlewoodPaley.multiIndexAbs α : ℝ) ≤ r) (a : SymbolClass n m r) :
    SymbolClass n m (r - (LittlewoodPaley.multiIndexAbs α : ℝ)) := by
  let D : MetivierSpace n r →L[ℝ] MetivierSpace n (r - (LittlewoodPaley.multiIndexAbs α : ℝ)) :=
    (metivierDerivCLM n α hα).restrictScalars ℝ
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  exact
    { val := fun ξ => metivierDerivCLM n α hα (a.val ξ)
      smooth := D.contDiff.contDiffOn.comp a.smooth (mapsTo_univ _ _)
      deriv_bound := fun k => by
        obtain ⟨M, hM0, hM⟩ := a.deriv_bound k
        refine ⟨‖D‖ * M, mul_nonneg (norm_nonneg D) hM0, fun ξ hξ => ?_⟩
        have ha_at : ContDiffAt ℝ k a.val ξ :=
          (a.smooth.contDiffAt (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le
            (by simp)
        have h1 : ‖iteratedFDeriv ℝ k (fun y => D (a.val y)) ξ‖ ≤
            ‖D‖ * ‖iteratedFDeriv ℝ k a.val ξ‖ := D.norm_iteratedFDeriv_comp_left ha_at le_rfl
        calc (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k (fun y => D (a.val y)) ξ‖
            ≤ (eucBracket ξ) ^ ((k : ℝ) - m) * (‖D‖ * ‖iteratedFDeriv ℝ k a.val ξ‖) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (eucBracket_pos ξ).le _)
          _ = ‖D‖ * ((eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖) := by ring
          _ ≤ ‖D‖ * M := mul_le_mul_of_nonneg_left (hM ξ hξ) (norm_nonneg D) }

/-- `ℝ`-bilinear restriction of `metivierMul n hr`. -/
def metivierMulReal (n : ℕ) {r : ℝ} (hr : 0 < r) :
    MetivierSpace n r →L[ℝ] MetivierSpace n r →L[ℝ] MetivierSpace n r :=
  LinearMap.mkContinuous₂
    { toFun := fun u => ((metivierMul n hr u).restrictScalars ℝ).toLinearMap
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
        change metivierMul n hr (u₁ + u₂) v = metivierMul n hr u₁ v + metivierMul n hr u₂ v
        rw [map_add, add_apply]
      map_smul' := fun c u => LinearMap.ext fun v => by
        change metivierMul n hr (c • u) v = c • metivierMul n hr u v
        rw [← Complex.coe_smul, map_smul, smul_apply, Complex.coe_smul] }
    ‖metivierMul n hr‖ fun u v =>
      ((metivierMul n hr u).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((metivierMul n hr).le_opNorm u) (norm_nonneg v))

theorem metivierMulReal_apply (n : ℕ) {r : ℝ} (hr : 0 < r) (u v : MetivierSpace n r) :
    metivierMulReal n hr u v = metivierMul n hr u v := rfl

/-- Pointwise symbol multiplication `Γ^{m₁}_r(𝕋ⁿ) × Γ^{m₂}_r(𝕋ⁿ) → Γ^{m₁ + m₂}_r(𝕋ⁿ)` (`r > 0`). -/
def symMul {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (a : SymbolClass n m₁ r)
    (b : SymbolClass n m₂ r) : SymbolClass n (m₁ + m₂) r where
  val := fun ξ => metivierMulReal n hr (a.val ξ) (b.val ξ)
  smooth := ((metivierMulReal n hr).contDiff.contDiffOn.comp a.smooth (mapsTo_univ _ _)).clm_apply
    b.smooth
  deriv_bound := fun k => by
    let B := metivierMulReal n hr
    let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
    refine ⟨‖B‖ * (2 : ℝ) ^ k * symbolSeminorm k a * symbolSeminorm k b,
      by positivity [symbolSeminorm_nonneg k a, symbolSeminorm_nonneg k b], fun ξ hξ => ?_⟩
    have hξU : ξ ∈ U := by change (1 / 4 : ℝ) < ‖ξ‖; linarith
    have hbil : ‖iteratedFDerivWithin ℝ k (fun y => B (a.val y) (b.val y)) U ξ‖ ≤
        ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i a.val U ξ‖ *
          ‖iteratedFDerivWithin ℝ (k - i) b.val U ξ‖ :=
      B.norm_iteratedFDerivWithin_le_of_bilinear a.smooth b.smooth hU_open.uniqueDiffOn hξU
        (by simp)
    rw [iteratedFDerivWithin_of_isOpen k hU_open hξU] at hbil
    have hpow : ∀ i ≤ k,
        (eucBracket ξ) ^ ((k : ℝ) - (m₁ + m₂)) =
          (eucBracket ξ) ^ ((i : ℝ) - m₁) * (eucBracket ξ) ^ (((k - i : ℕ) : ℝ) - m₂) :=
      fun i hi => by
        rw [← Real.rpow_add (eucBracket_pos ξ), Nat.cast_sub hi]; congr 1; ring
    calc (eucBracket ξ) ^ ((k : ℝ) - (m₁ + m₂)) *
            ‖iteratedFDeriv ℝ k (fun y => B (a.val y) (b.val y)) ξ‖
        ≤ (eucBracket ξ) ^ ((k : ℝ) - (m₁ + m₂)) *
            (‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i a.val U ξ‖ *
              ‖iteratedFDerivWithin ℝ (k - i) b.val U ξ‖) :=
          mul_le_mul_of_nonneg_left hbil (Real.rpow_nonneg (eucBracket_pos ξ).le _)
      _ = ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ((eucBracket ξ) ^ ((i : ℝ) - m₁) * ‖iteratedFDeriv ℝ i a.val ξ‖) *
            ((eucBracket ξ) ^ (((k - i : ℕ) : ℝ) - m₂) *
              ‖iteratedFDeriv ℝ (k - i) b.val ξ‖) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedFDerivWithin_of_isOpen i hU_open hξU,
            iteratedFDerivWithin_of_isOpen (k - i) hU_open hξU, hpow i hik]
          ring
      _ ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            symbolSeminorm k a * symbolSeminorm k b := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg B)
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := le_symbolSeminorm hik a hξ
          have h2 := le_symbolSeminorm (Nat.sub_le k i) b hξ
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
            (mul_nonneg (Real.rpow_nonneg (eucBracket_pos ξ).le _) (norm_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (symbolSeminorm_nonneg k a))
      _ = ‖B‖ * (2 : ℝ) ^ k * symbolSeminorm k a * symbolSeminorm k b := by
          have hbin : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [← Finset.sum_mul, ← Finset.sum_mul, hbin]; ring

/-- Pointwise complex conjugation `a ↦ ā` on `Γ^m_r(𝕋ⁿ)`. -/
def symConj {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) : SymbolClass n m r := by
  let J : MetivierSpace n r →L[ℝ] MetivierSpace n r := metivierConj n r
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  exact
    { val := fun ξ => J (a.val ξ)
      smooth := J.contDiff.contDiffOn.comp a.smooth (mapsTo_univ _ _)
      deriv_bound := fun k => by
        obtain ⟨M, hM0, hM⟩ := a.deriv_bound k
        refine ⟨‖J‖ * M, mul_nonneg (norm_nonneg J) hM0, fun ξ hξ => ?_⟩
        have ha_at : ContDiffAt ℝ k a.val ξ :=
          (a.smooth.contDiffAt (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le
            (by simp)
        calc (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k (fun y => J (a.val y)) ξ‖
            ≤ (eucBracket ξ) ^ ((k : ℝ) - m) * (‖J‖ * ‖iteratedFDeriv ℝ k a.val ξ‖) :=
              mul_le_mul_of_nonneg_left (J.norm_iteratedFDeriv_comp_left ha_at le_rfl)
                (Real.rpow_nonneg (eucBracket_pos ξ).le _)
          _ = ‖J‖ * ((eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖) := by ring
          _ ≤ ‖J‖ * M := mul_le_mul_of_nonneg_left (hM ξ hξ) (norm_nonneg J) }

/-- Order inclusion `Γ^{m₁}_r(𝕋ⁿ) ↪ Γ^{m₂}_r(𝕋ⁿ)` for `m₁ ≤ m₂`. -/
def symWeakenOrder {n : ℕ} {m₁ m₂ r : ℝ} (hm : m₁ ≤ m₂) (a : SymbolClass n m₁ r) :
    SymbolClass n m₂ r where
  val := a.val
  smooth := a.smooth
  deriv_bound := fun k => by
    obtain ⟨M, hM0, hM⟩ := a.deriv_bound k
    refine ⟨M, hM0, fun ξ hξ => ?_⟩
    have hbr_ge1 : (1 : ℝ) ≤ eucBracket ξ := by
      unfold eucBracket; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖ξ‖])
    have hpow : (eucBracket ξ) ^ ((k : ℝ) - m₂) ≤ (eucBracket ξ) ^ ((k : ℝ) - m₁) :=
      Real.rpow_le_rpow_of_exponent_le hbr_ge1 (by linarith)
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hM ξ hξ)

/-- Spatial regularity weakening `Γ^m_r(𝕋ⁿ) ↪ Γ^m_{r - k}(𝕋ⁿ)` for `k : ℕ` with `(k : ℝ) < r`. -/
def symSubNatReg {n : ℕ} {m r : ℝ} (k : ℕ) (hk : (k : ℝ) < r) (a : SymbolClass n m r) :
    SymbolClass n m (r - (k : ℝ)) := by
  let E : MetivierSpace n r →L[ℝ] MetivierSpace n (r - (k : ℝ)) :=
    (metivierSubNatCLM n k hk).restrictScalars ℝ
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  exact
    { val := fun ξ => metivierSubNatCLM n k hk (a.val ξ)
      smooth := E.contDiff.contDiffOn.comp a.smooth (mapsTo_univ _ _)
      deriv_bound := fun j => by
        obtain ⟨M, hM0, hM⟩ := a.deriv_bound j
        refine ⟨‖E‖ * M, mul_nonneg (norm_nonneg E) hM0, fun ξ hξ => ?_⟩
        have ha_at : ContDiffAt ℝ j a.val ξ :=
          (a.smooth.contDiffAt (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le
            (by simp)
        calc (eucBracket ξ) ^ ((j : ℝ) - m) * ‖iteratedFDeriv ℝ j (fun y => E (a.val y)) ξ‖
            ≤ (eucBracket ξ) ^ ((j : ℝ) - m) * (‖E‖ * ‖iteratedFDeriv ℝ j a.val ξ‖) :=
              mul_le_mul_of_nonneg_left (E.norm_iteratedFDeriv_comp_left ha_at le_rfl)
                (Real.rpow_nonneg (eucBracket_pos ξ).le _)
          _ = ‖E‖ * ((eucBracket ξ) ^ ((j : ℝ) - m) * ‖iteratedFDeriv ℝ j a.val ξ‖) := by ring
          _ ≤ ‖E‖ * M := mul_le_mul_of_nonneg_left (hM ξ hξ) (norm_nonneg E) }

/-- Transport a symbol across a definitional equality of spatial regularity exponents. -/
def symCastReg {n : ℕ} {m r₁ r₂ : ℝ} (h : r₁ = r₂) (a : SymbolClass n m r₁) :
    SymbolClass n m r₂ :=
  h ▸ a

/-- Zero symbol in `Γ^m_r(𝕋ⁿ)`. -/
def symZero (n : ℕ) (m r : ℝ) : SymbolClass n m r where
  val := 0
  smooth := contDiffOn_const
  deriv_bound := fun k => ⟨0, le_rfl, fun ξ _ => by
    rcases k with _ | k'
    · simp
    · change _ * ‖iteratedFDeriv ℝ (k' + 1) (fun _ => (0 : MetivierSpace n r)) ξ‖ ≤ 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero, mul_zero]⟩

/-- Sum of two symbols in `Γ^m_r(𝕋ⁿ)`. -/
def symAdd {n : ℕ} {m r : ℝ} (a b : SymbolClass n m r) : SymbolClass n m r where
  val := fun ξ => a.val ξ + b.val ξ
  smooth := a.smooth.add b.smooth
  deriv_bound := fun k => by
    obtain ⟨Ma, hMa0, hMa⟩ := a.deriv_bound k
    obtain ⟨Mb, hMb0, hMb⟩ := b.deriv_bound k
    let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
    refine ⟨Ma + Mb, add_nonneg hMa0 hMb0, fun ξ hξ => ?_⟩
    have ha_at : ContDiffAt ℝ k a.val ξ :=
      (a.smooth.contDiffAt (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le (by simp)
    have hb_at : ContDiffAt ℝ k b.val ξ :=
      (b.smooth.contDiffAt (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le (by simp)
    change (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k (a.val + b.val) ξ‖ ≤ Ma + Mb
    rw [iteratedFDeriv_add_apply ha_at hb_at]
    calc (eucBracket ξ) ^ ((k : ℝ) - m) *
            ‖iteratedFDeriv ℝ k a.val ξ + iteratedFDeriv ℝ k b.val ξ‖
        ≤ (eucBracket ξ) ^ ((k : ℝ) - m) *
            (‖iteratedFDeriv ℝ k a.val ξ‖ + ‖iteratedFDeriv ℝ k b.val ξ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (eucBracket_pos ξ).le _)
      _ = (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖ +
            (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k b.val ξ‖ := by ring
      _ ≤ Ma + Mb := add_le_add (hMa ξ hξ) (hMb ξ hξ)

/-- Complex scalar multiple of a symbol in `Γ^m_r(𝕋ⁿ)`. -/
def symSmul {n : ℕ} {m r : ℝ} (c : ℂ) (a : SymbolClass n m r) : SymbolClass n m r := by
  let Sc : MetivierSpace n r →L[ℝ] MetivierSpace n r :=
    (c • ContinuousLinearMap.id ℂ (MetivierSpace n r)).restrictScalars ℝ
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  exact
    { val := fun ξ => c • a.val ξ
      smooth := Sc.contDiff.contDiffOn.comp a.smooth (mapsTo_univ _ _)
      deriv_bound := fun k => by
        obtain ⟨M, hM0, hM⟩ := a.deriv_bound k
        refine ⟨‖Sc‖ * M, mul_nonneg (norm_nonneg Sc) hM0, fun ξ hξ => ?_⟩
        have ha_at : ContDiffAt ℝ k a.val ξ :=
          (a.smooth.contDiffAt (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le
            (by simp)
        calc (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k (fun y => Sc (a.val y)) ξ‖
            ≤ (eucBracket ξ) ^ ((k : ℝ) - m) * (‖Sc‖ * ‖iteratedFDeriv ℝ k a.val ξ‖) :=
              mul_le_mul_of_nonneg_left (Sc.norm_iteratedFDeriv_comp_left ha_at le_rfl)
                (Real.rpow_nonneg (eucBracket_pos ξ).le _)
          _ = ‖Sc‖ * ((eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k a.val ξ‖) := by ring
          _ ≤ ‖Sc‖ * M := mul_le_mul_of_nonneg_left (hM ξ hξ) (norm_nonneg Sc) }

/-- Residual positive regularity `r₀ = r - (⌈r⌉ - 1) ∈ (0, 1]` shared by all terms `|α| < r`
of `a #_r b` and `a^{*_r}`. -/
def symResidReg (r : ℝ) : ℝ :=
  r - ((Nat.ceil r - 1 : ℕ) : ℝ)

theorem symResidReg_pos {r : ℝ} (hr : 0 < r) : 0 < symResidReg r := by
  unfold symResidReg
  have h1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  have hlt : ((Nat.ceil r - 1 : ℕ) : ℝ) < r := by
    by_contra hle; push Not at hle
    have : Nat.ceil r ≤ Nat.ceil r - 1 := Nat.ceil_le.mpr hle
    omega
  linarith

/-- Single asymptotic term `(i^{|α|} α!)⁻¹ ∂_ξ^α a · ∂_x^α b` of `a #_r b` in
`Γ^{m₁ + m₂}_{symResidReg r}(𝕋ⁿ)` for `|α| < r`. -/
def symCompTerm {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (α : MultiIndex n) (hα : (Paradifferential.multiIndexAbs α : ℝ) < r) :
    SymbolClass n (m₁ + m₂) (symResidReg r) := by
  have hα_abs : Paradifferential.multiIndexAbs α = LittlewoodPaley.multiIndexAbs α := rfl
  have hceil : Paradifferential.multiIndexAbs α < Nat.ceil r := Nat.lt_ceil.mpr hα
  have hdiff_le : Paradifferential.multiIndexAbs α ≤ Nat.ceil r - 1 := by omega
  set d : ℕ := (Nat.ceil r - 1) - Paradifferential.multiIndexAbs α
  have hreg_eq : r - (LittlewoodPaley.multiIndexAbs α : ℝ) - (d : ℝ) = symResidReg r := by
    unfold symResidReg
    have hd : (d : ℝ) = ((Nat.ceil r - 1 : ℕ) : ℝ) - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
      rw [← hα_abs]; exact Nat.cast_sub hdiff_le
    linarith
  have hd_lt : (d : ℝ) < r - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
    linarith [symResidReg_pos hr]
  have ha_sub_lt : ((Nat.ceil r - 1 : ℕ) : ℝ) < r := by
    have hpos := symResidReg_pos hr; unfold symResidReg at hpos; linarith
  let a1 : SymbolClass n (m₁ - (Paradifferential.multiIndexAbs α : ℝ)) (symResidReg r) :=
    symSubNatReg (Nat.ceil r - 1) ha_sub_lt (symDerivXi α a)
  let b0 : SymbolClass n m₂ (r - (LittlewoodPaley.multiIndexAbs α : ℝ) - (d : ℝ)) :=
    symSubNatReg d hd_lt (symDerivX α (by rw [← hα_abs]; exact hα.le) b)
  let b1 : SymbolClass n m₂ (symResidReg r) := symCastReg hreg_eq b0
  let prod0 : SymbolClass n (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂) (symResidReg r) :=
    symMul (symResidReg_pos hr) a1 b1
  let prod1 : SymbolClass n (m₁ + m₂) (symResidReg r) :=
    symWeakenOrder (by linarith [Nat.cast_nonneg (α := ℝ) (Paradifferential.multiIndexAbs α)]) prod0
  exact symSmul (((Complex.I ^ Paradifferential.multiIndexAbs α *
    (multiIndexFact α : ℂ))⁻¹)) prod1

/-- **Symbolic composition** `a #_r b = ∑_{|α| < r} (i^{|α|} α!)⁻¹ ∂_ξ^α a · ∂_x^α b`
in `Γ^{m₁ + m₂}_{symResidReg r}(𝕋ⁿ)`. -/
def symComp {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    SymbolClass n (m₁ + m₂) (symResidReg r) :=
  let S := (multiIndexBall n (Nat.ceil r)).attach
  let term : {α : MultiIndex n // α ∈ multiIndexBall n (Nat.ceil r)} →
      SymbolClass n (m₁ + m₂) (symResidReg r) := fun ⟨α, hα⟩ =>
    symCompTerm hr a b α (Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp hα))
  { val := fun ξ => ∑ x ∈ S, (term x).val ξ
    smooth := ContDiffOn.sum fun x _ => (term x).smooth
    deriv_bound := fun k => by
      let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
      have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
      refine ⟨∑ x ∈ S, symbolSeminorm k (term x),
        Finset.sum_nonneg fun x _ => symbolSeminorm_nonneg k (term x), fun ξ hξ => ?_⟩
      have hcd : ∀ x ∈ S, ContDiffAt ℝ k (term x).val ξ := fun x _ =>
        ((term x).smooth.contDiffAt
          (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le (by simp)
      rw [iteratedFDeriv_finset_sum_at S (fun x y => (term x).val y) k ξ hcd]
      calc (eucBracket ξ) ^ ((k : ℝ) - (m₁ + m₂)) *
              ‖∑ x ∈ S, iteratedFDeriv ℝ k (term x).val ξ‖
          ≤ (eucBracket ξ) ^ ((k : ℝ) - (m₁ + m₂)) *
              ∑ x ∈ S, ‖iteratedFDeriv ℝ k (term x).val ξ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg (eucBracket_pos ξ).le _)
        _ = ∑ x ∈ S, (eucBracket ξ) ^ ((k : ℝ) - (m₁ + m₂)) *
              ‖iteratedFDeriv ℝ k (term x).val ξ‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ S, symbolSeminorm k (term x) :=
            Finset.sum_le_sum fun x _ => le_symbolSeminorm le_rfl (term x) hξ }

/-- Single asymptotic term `(i^{|α|} α!)⁻¹ ∂_ξ^α ∂_x^α ā` of `a^{*_r}` in
`Γ^m_{symResidReg r}(𝕋ⁿ)` for `|α| < r`. -/
def symAdjointTerm {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (α : MultiIndex n) (hα : (Paradifferential.multiIndexAbs α : ℝ) < r) :
    SymbolClass n m (symResidReg r) := by
  have hα_abs : Paradifferential.multiIndexAbs α = LittlewoodPaley.multiIndexAbs α := rfl
  have hceil : Paradifferential.multiIndexAbs α < Nat.ceil r := Nat.lt_ceil.mpr hα
  have hdiff_le : Paradifferential.multiIndexAbs α ≤ Nat.ceil r - 1 := by omega
  set d : ℕ := (Nat.ceil r - 1) - Paradifferential.multiIndexAbs α
  have hreg_eq : r - (LittlewoodPaley.multiIndexAbs α : ℝ) - (d : ℝ) = symResidReg r := by
    unfold symResidReg
    have hd : (d : ℝ) = ((Nat.ceil r - 1 : ℕ) : ℝ) - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
      rw [← hα_abs]; exact Nat.cast_sub hdiff_le
    linarith
  have hd_lt : (d : ℝ) < r - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
    linarith [symResidReg_pos hr]
  let a0 := symDerivX α (by rw [← hα_abs]; exact hα.le) (symDerivXi α (symConj a))
  let a1 := symSubNatReg d hd_lt a0
  let a2 : SymbolClass n (m - (Paradifferential.multiIndexAbs α : ℝ)) (symResidReg r) :=
    symCastReg hreg_eq a1
  let a3 : SymbolClass n m (symResidReg r) :=
    symWeakenOrder (by linarith [Nat.cast_nonneg (α := ℝ) (Paradifferential.multiIndexAbs α)]) a2
  exact symSmul (((Complex.I ^ Paradifferential.multiIndexAbs α *
    (multiIndexFact α : ℂ))⁻¹)) a3

/-- **Symbolic adjoint** `a^{*_r} = ∑_{|α| < r} (i^{|α|} α!)⁻¹ ∂_ξ^α ∂_x^α ā`
in `Γ^m_{symResidReg r}(𝕋ⁿ)`. -/
def symAdjoint {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r) :
    SymbolClass n m (symResidReg r) :=
  let S := (multiIndexBall n (Nat.ceil r)).attach
  let term : {α : MultiIndex n // α ∈ multiIndexBall n (Nat.ceil r)} →
      SymbolClass n m (symResidReg r) := fun ⟨α, hα⟩ =>
    symAdjointTerm hr a α (Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp hα))
  { val := fun ξ => ∑ x ∈ S, (term x).val ξ
    smooth := ContDiffOn.sum fun x _ => (term x).smooth
    deriv_bound := fun k => by
      let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
      have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
      refine ⟨∑ x ∈ S, symbolSeminorm k (term x),
        Finset.sum_nonneg fun x _ => symbolSeminorm_nonneg k (term x), fun ξ hξ => ?_⟩
      have hcd : ∀ x ∈ S, ContDiffAt ℝ k (term x).val ξ := fun x _ =>
        ((term x).smooth.contDiffAt
          (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le (by simp)
      rw [iteratedFDeriv_finset_sum_at S (fun x y => (term x).val y) k ξ hcd]
      calc (eucBracket ξ) ^ ((k : ℝ) - m) * ‖∑ x ∈ S, iteratedFDeriv ℝ k (term x).val ξ‖
          ≤ (eucBracket ξ) ^ ((k : ℝ) - m) * ∑ x ∈ S, ‖iteratedFDeriv ℝ k (term x).val ξ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg (eucBracket_pos ξ).le _)
        _ = ∑ x ∈ S, (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k (term x).val ξ‖ :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ S, symbolSeminorm k (term x) :=
            Finset.sum_le_sum fun x _ => le_symbolSeminorm le_rfl (term x) hξ }

/-- Exact underlying-distribution formula for `symComp` at every `ξ ∈ ℝⁿ`:
`((symComp hr a b).val ξ).toDist = ∑_{|α| < r} (i^{|α|} α!)⁻¹ • (∂_ξ^α a(·, ξ) * ∂_x^α b(·, ξ))`. -/
theorem symComp_val_toDist {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symComp hr a b).val ξ).toDist =
      ∑ α ∈ multiIndexBall n (Nat.ceil r),
        if hα : (Paradifferential.multiIndexAbs α : ℝ) < r then
          (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
            continuousToDist n
              (metivierToContinuous n hr (partialDerivMulti α a.val ξ) *
                metivierToContinuous n (sub_pos.mpr hα)
                  (metivierDerivCLM n α hα.le (b.val ξ)))
        else 0 := by
  unfold symComp
  dsimp only
  have htoDist_sum : ∀ (F : Finset {α : MultiIndex n // α ∈ multiIndexBall n (Nat.ceil r)})
      (g : {α : MultiIndex n // α ∈ multiIndexBall n (Nat.ceil r)} →
        MetivierSpace n (symResidReg r)),
      (∑ x ∈ F, g x).toDist = ∑ x ∈ F, (g x).toDist := fun F g => by
    classical
    induction F using Finset.induction with
    | empty => rfl
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact congrArg ((g x).toDist + ·) ih
  rw [htoDist_sum, ← Finset.sum_attach (multiIndexBall n (Nat.ceil r))]
  refine Finset.sum_congr rfl fun ⟨α, hα⟩ _ => ?_
  have hα_lt : (Paradifferential.multiIndexAbs α : ℝ) < r :=
    Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp hα)
  simp only [hα_lt, ↓reduceDIte]
  unfold symCompTerm symSmul symWeakenOrder symMul symSubNatReg symDerivXi symDerivX
  dsimp only
  change (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
      continuousToDist n
        (metivierToContinuous n (symResidReg_pos hr) _ *
          metivierToContinuous n (symResidReg_pos hr) _) = _
  refine congrArg _ (congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · apply continuousToDist_injective n
    exact (continuousToDist_metivierToContinuous (symResidReg_pos hr) _).trans
      (continuousToDist_metivierToContinuous hr _).symm
  · apply continuousToDist_injective n
    refine (continuousToDist_metivierToContinuous (symResidReg_pos hr) _).trans ?_
    refine Eq.trans ?_ (continuousToDist_metivierToContinuous (sub_pos.mpr hα_lt) _).symm
    have hcast : ∀ {r₁ r₂ : ℝ} (h : r₁ = r₂) (w : SymbolClass n m₂ r₁),
        ((symCastReg h w).val ξ).toDist = (w.val ξ).toDist := by
      rintro r₁ _ rfl w; rfl
    exact hcast _ _

/-- Exact underlying-distribution formula for `symAdjoint` at every `ξ ∈ ℝⁿ`:
`((symAdjoint hr a).val ξ).toDist = ∑_{|α| < r} (i^{|α|} α!)⁻¹ • ∂_x^α (∂_ξ^α ā(·, ξ))`. -/
theorem symAdjoint_val_toDist {n : ℕ} {m r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((symAdjoint hr a).val ξ).toDist =
      ∑ α ∈ multiIndexBall n (Nat.ceil r),
        (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
          PeriodicDist.distDeriv α (partialDerivMulti α (symConj a).val ξ).toDist := by
  unfold symAdjoint
  dsimp only
  have htoDist_sum : ∀ (F : Finset {α : MultiIndex n // α ∈ multiIndexBall n (Nat.ceil r)})
      (g : {α : MultiIndex n // α ∈ multiIndexBall n (Nat.ceil r)} →
        MetivierSpace n (symResidReg r)),
      (∑ x ∈ F, g x).toDist = ∑ x ∈ F, (g x).toDist := fun F g => by
    classical
    induction F using Finset.induction with
    | empty => rfl
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact congrArg ((g x).toDist + ·) ih
  rw [htoDist_sum, ← Finset.sum_attach (multiIndexBall n (Nat.ceil r))]
  refine Finset.sum_congr rfl fun ⟨α, hα⟩ _ => ?_
  unfold symAdjointTerm symSmul symWeakenOrder symSubNatReg symDerivX symDerivXi
  dsimp only
  change (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
      ((symCastReg _ _).val ξ).toDist = _
  congr 1
  have hcast : ∀ {r₁ r₂ : ℝ} (h : r₁ = r₂)
      (w : SymbolClass n (m - (Paradifferential.multiIndexAbs α : ℝ)) r₁),
      ((symCastReg h w).val ξ).toDist = (w.val ξ).toDist := by
    rintro r₁ _ rfl w; rfl
  rw [hcast]
  rfl

end SymbolAlgebra

end BotgeAnalysis3Lean.Paradifferential
