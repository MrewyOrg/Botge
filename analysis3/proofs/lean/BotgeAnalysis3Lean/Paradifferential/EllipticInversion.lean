/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.MetivierInversion

/-!
# Elliptic Symbol Inversion, Principal Parametrix, and Smoothing Remainders

This module constructs the principal elliptic parametrix `b^{(0)} ∈ Γ^{-m}_r(𝕋ⁿ)` and smoothing
building blocks for **Theorem 4.4 (1)** (`thm:book-elliptic-regularity`) of Analysis Book Three:

* Uniform ellipticity predicate `IsEllipticSymbol` for `a ∈ Γ^m_r(𝕋ⁿ)` (`r > 0`).
* Pointwise inverse `ellipticInvVal`, exact Fréchet derivative `hasFDerivAt_ellipticInvVal`,
  `C^∞` smoothness `contDiffOn_ellipticInvVal`, and symbol seminorm bounds
  `exists_norm_iteratedFDeriv_ellipticInvVal_le` of order `-m` on `{‖ξ‖ > R₀}`.
* Principal elliptic parametrix `principalParametrix : SymbolClass n (-m) r` satisfying
  `b^{(0)}(x, ξ) a(x, ξ) = 1` on `{‖ξ‖ ≥ 2 R₀}`.
* Compactly-supported smoothing symbols (`symOfCompactSupport`), identity symbol `symOne`, and
  `T_1 - I` infinite smoothing (`besovNorm_paraOp_symOne_sub_id_le`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Uniform ellipticity and `C^∞` inverse symbol on `{‖ξ‖ > R₀}` -/

private theorem one_le_eucBracket {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 : ℝ) ≤ eucBracket ξ :=
  Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖ξ‖])

private theorem norm_iteratedFDeriv_bilinear_of_isOpen {D E F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {g : D → E} {h : D → F} {N : WithTop ℕ∞} {s : Set D} (hs : IsOpen s)
    (hg : ContDiffOn ℝ N g s) (hh : ContDiffOn ℝ N h s) {x : D} (hx : x ∈ s) {k : ℕ}
    (hk : (k : WithTop ℕ∞) ≤ N) :
    ‖iteratedFDeriv ℝ k (fun y => B (g y) (h y)) x‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k - i) h x‖ := by
  have hle := B.norm_iteratedFDerivWithin_le_of_bilinear hg hh hs.uniqueDiffOn hx hk
  rw [iteratedFDerivWithin_of_isOpen k hs hx] at hle
  refine hle.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (k - i) hs hx]

/-- **Uniform ellipticity** of `a ∈ Γ^m_r(𝕋ⁿ)` (`r > 0`): there exist `c > 0` and `R₀ ≥ 1` such
that `|a(x, ξ)| ≥ c |ξ|^m` for all `‖ξ‖ ≥ R₀` and all `x ∈ 𝕋ⁿ`. -/
def IsEllipticSymbol {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (c R₀ : ℝ) : Prop :=
  0 < c ∧ 1 ≤ R₀ ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ →
    ∀ t : Torus n, c * ‖ξ‖ ^ m ≤ ‖metivierToContinuous n hr (a.val ξ) t‖

/-- Pointwise inverse `ξ ↦ (a.val ξ)⁻¹` on `{‖ξ‖ ≥ R₀}` (extended by `0` inside `{‖ξ‖ < R₀}`). -/
def ellipticInvVal {n : ℕ} {m r c R₀ : ℝ} {hr : 0 < r} {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) (ξ : EuclideanSpace ℝ (Fin n)) : MetivierSpace n r :=
  if hξ : R₀ ≤ ‖ξ‖ then
    metivierInv hr (a.val ξ) ⟨c * ‖ξ‖ ^ m,
      mul_pos ha.1 (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (ha.2.1.trans hξ)) m),
      ha.2.2 ξ hξ⟩
  else 0

theorem ellipticInvVal_mul_eq_one {n : ℕ} {m r c R₀ : ℝ} {hr : 0 < r} {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : R₀ ≤ ‖ξ‖) :
    metivierMul n hr (ellipticInvVal ha ξ) (a.val ξ) = metivierOne n r := by
  unfold ellipticInvVal; simp only [hξ, ↓reduceDIte]
  exact metivierMul_metivierInv_left hr _ _

/-- Order-`0` uniform bound `‖(a.val ξ)⁻¹‖ ≤ K₀ * ⟨ξ⟩^{-m}` on `{‖ξ‖ ≥ R₀}`. -/
theorem exists_norm_ellipticInvVal_le {n : ℕ} {m r c R₀ : ℝ} {hr : 0 < r} {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ →
      ‖ellipticInvVal ha ξ‖ ≤ K₀ * (eucBracket ξ) ^ (-m) := by
  set c₁ : ℝ := c * min 1 ((2 : ℝ) ^ (-m / 2))
  have hc₁ : 0 < c₁ := mul_pos ha.1 (lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _))
  obtain ⟨K₀, hK₀, hinv⟩ := exists_metivier_inv_bound n hr hc₁ (symbolSeminorm_nonneg 0 a)
  refine ⟨K₀, hK₀, fun ξ hξ => ?_⟩
  have hξ_ge1 : (1 : ℝ) ≤ ‖ξ‖ := ha.2.1.trans hξ
  have hξ_half : (1 / 2 : ℝ) ≤ ‖ξ‖ := by linarith
  have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
  set lam : ℝ := (eucBracket ξ) ^ (-m)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hbr_pos (-m)
  let f_sc : MetivierSpace n r := (lam : ℂ) • a.val ξ
  have hf_norm : ‖f_sc‖ ≤ symbolSeminorm 0 a := by
    change ‖(lam : ℂ) • a.val ξ‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    have h0 := le_symbolSeminorm (N := 0) (k := 0) le_rfl a hξ_half
    rw [Nat.cast_zero, zero_sub, norm_iteratedFDeriv_zero] at h0
    exact h0
  have hf_low : ∀ t : Torus n, c₁ ≤ ‖metivierToContinuous n hr f_sc t‖ := fun t => by
    have hsc : metivierToContinuous n hr f_sc =
        (lam : ℂ) • metivierToContinuous n hr (a.val ξ) :=
      map_smul (metivierToContinuous n hr) (lam : ℂ) (a.val ξ)
    rw [hsc, ContinuousMap.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hlam_pos.le]
    have hbr_le : eucBracket ξ ≤ Real.sqrt 2 * ‖ξ‖ := by
      calc eucBracket ξ = Real.sqrt (1 + ‖ξ‖ ^ 2) := rfl
        _ ≤ Real.sqrt (2 * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hξ_ge1])
        _ = Real.sqrt 2 * Real.sqrt (‖ξ‖ ^ 2) := Real.sqrt_mul zero_le_two _
        _ = Real.sqrt 2 * ‖ξ‖ := by rw [Real.sqrt_sq (norm_nonneg ξ)]
    have hbr_ge : ‖ξ‖ ≤ eucBracket ξ := by
      calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
        _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hratio : min 1 ((2 : ℝ) ^ (-m / 2)) ≤ (eucBracket ξ) ^ (-m) * ‖ξ‖ ^ m := by
      have hdiv : (eucBracket ξ) ^ (-m) * ‖ξ‖ ^ m = (‖ξ‖ / eucBracket ξ) ^ m := by
        rw [Real.div_rpow (norm_nonneg ξ) hbr_pos.le, Real.rpow_neg hbr_pos.le, inv_mul_eq_div]
      rw [hdiv]
      rcases le_or_gt 0 m with hm | hm
      · refine (min_le_right 1 _).trans ?_
        have hlo : (Real.sqrt 2)⁻¹ ≤ ‖ξ‖ / eucBracket ξ :=
          (le_div_iff₀ hbr_pos).mpr
            ((inv_mul_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr hbr_le)
        have hpow_eq : (2 : ℝ) ^ (-m / 2) = ((Real.sqrt 2)⁻¹) ^ m := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        rw [hpow_eq]
        exact Real.rpow_le_rpow (by positivity) hlo hm
      · refine (min_le_left 1 _).trans ?_
        have hle1 : ‖ξ‖ / eucBracket ξ ≤ 1 := (div_le_one hbr_pos).mpr hbr_ge
        have hpos : 0 < ‖ξ‖ / eucBracket ξ := div_pos (by linarith) hbr_pos
        have h1 : (1 : ℝ) ^ m ≤ (‖ξ‖ / eucBracket ξ) ^ m :=
          Real.rpow_le_rpow_of_nonpos hpos hle1 hm.le
        simpa using h1
    calc c₁ = c * min 1 ((2 : ℝ) ^ (-m / 2)) := rfl
      _ ≤ c * ((eucBracket ξ) ^ (-m) * ‖ξ‖ ^ m) := mul_le_mul_of_nonneg_left hratio ha.1.le
      _ = lam * (c * ‖ξ‖ ^ m) := by dsimp only [lam]; ring
      _ ≤ lam * ‖metivierToContinuous n hr (a.val ξ) t‖ :=
          mul_le_mul_of_nonneg_left (ha.2.2 ξ hξ t) hlam_pos.le
  obtain ⟨g_sc, hg_sc, hg_norm⟩ := hinv f_sc hf_norm hf_low
  have heq : ellipticInvVal ha ξ = (lam : ℂ) • g_sc := by
    refine metivierMul_inv_unique hr (ellipticInvVal_mul_eq_one ha hξ) ?_
    have hsm : metivierMul n hr ((lam : ℂ) • g_sc) (a.val ξ) = metivierMul n hr g_sc f_sc := by
      change metivierMul n hr ((lam : ℂ) • g_sc) (a.val ξ) =
        metivierMul n hr g_sc ((lam : ℂ) • a.val ξ)
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, map_smul]
    rw [hsm, hg_sc]
  rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, mul_comm]
  exact mul_le_mul_of_nonneg_right hg_norm hlam_pos.le

/-- Left-multiplication bilinear operator `B_comp w L := (metivierMulRealCLM n hr w).comp L`
used to express `fderiv (a⁻¹) = - B_comp a⁻¹ (B_comp a⁻¹ (fderiv a))`. -/
def leftMulCompCLM (n : ℕ) {r : ℝ} (hr : 0 < r) :
    MetivierSpace n r →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] MetivierSpace n r) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] MetivierSpace n r) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (MetivierSpace n r)
    (MetivierSpace n r)).comp (metivierMulRealCLM n hr)

theorem leftMulCompCLM_apply {n : ℕ} {r : ℝ} (hr : 0 < r) (w : MetivierSpace n r)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] MetivierSpace n r) (v : EuclideanSpace ℝ (Fin n)) :
    leftMulCompCLM n hr w L v = metivierMul n hr w (L v) := rfl

/-- Exact Fréchet derivative of `ellipticInvVal ha` on the open exterior `{‖ξ‖ > R₀}`. -/
theorem hasFDerivAt_ellipticInvVal {n : ℕ} {m r c R₀ : ℝ} {hr : 0 < r} {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : R₀ < ‖ξ‖) :
    HasFDerivAt (ellipticInvVal ha)
      (- leftMulCompCLM n hr (ellipticInvVal ha ξ)
        (leftMulCompCLM n hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ))) ξ := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ζ | R₀ < ‖ζ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_sub : U ⊆ {ζ | (1 / 4 : ℝ) < ‖ζ‖} := fun ζ (hζ : R₀ < ‖ζ‖) =>
    show (1 / 4 : ℝ) < ‖ζ‖ by linarith [ha.2.1]
  have ha_diff : HasFDerivAt a.val (fderiv ℝ a.val ξ) ξ :=
    ((a.smooth.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (hU_sub hξ))).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨K₀, hK₀, hinv_bd⟩ := exists_norm_ellipticInvVal_le ha
  set δ : ℝ := min 1 ((‖ξ‖ - R₀) / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hball_sub : Metric.ball ξ δ ⊆ U := fun ζ hζ => by
    have hdist : ‖ζ - ξ‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have htri : ‖ξ‖ - ‖ζ‖ ≤ ‖ζ - ξ‖ := by
      have := norm_sub_norm_le ξ ζ; rwa [norm_sub_rev] at this
    have hle : δ ≤ (‖ξ‖ - R₀) / 2 := min_le_right _ _
    change R₀ < ‖ζ‖; linarith
  have hy_bdd : ∃ My : ℝ, 0 ≤ My ∧ ∀ ζ ∈ Metric.ball ξ δ, ‖ellipticInvVal ha ζ‖ ≤ My := by
    have hbr_ub : ∀ ζ ∈ Metric.ball ξ δ, (eucBracket ζ) ^ (-m) ≤
        max 1 ((1 + (‖ξ‖ + 1) ^ 2) ^ (-m / 2)) := fun ζ hζ => by
      have hge1 : 1 ≤ eucBracket ζ := one_le_eucBracket ζ
      rcases le_or_gt 0 m with hm | hm
      · refine (Real.rpow_le_one_of_one_le_of_nonpos hge1 (neg_nonpos.mpr hm)).trans
          (le_max_left _ _)
      · refine le_trans ?_ (le_max_right 1 _)
        have hdist_δ : ‖ζ - ξ‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
        have hdist : ‖ζ - ξ‖ < 1 := lt_of_lt_of_le hdist_δ (min_le_left _ _)
        have hζ_le : ‖ζ‖ ≤ ‖ξ‖ + 1 := by
          have := norm_sub_norm_le ζ ξ; linarith
        have hsq : 1 + ‖ζ‖ ^ 2 ≤ 1 + (‖ξ‖ + 1) ^ 2 := by nlinarith [norm_nonneg ζ, norm_nonneg ξ]
        have hbr : eucBracket ζ = (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
          unfold eucBracket; rw [Real.sqrt_eq_rpow]
        rw [hbr, ← Real.rpow_mul (by positivity)]
        have hexp : (1 / 2 : ℝ) * (-m) = -m / 2 := by ring
        rw [hexp]
        exact Real.rpow_le_rpow (by positivity) hsq (by linarith)
    refine ⟨K₀ * max 1 ((1 + (‖ξ‖ + 1) ^ 2) ^ (-m / 2)),
      mul_nonneg hK₀ (le_trans zero_le_one (le_max_left _ _)), fun ζ hζ =>
        (hinv_bd ζ (hball_sub hζ).le).trans (mul_le_mul_of_nonneg_left (hbr_ub ζ hζ) hK₀)⟩
  obtain ⟨My, hMy0, hMy⟩ := hy_bdd
  have hsub_id : ∀ ζ ∈ U, ellipticInvVal ha ζ - ellipticInvVal ha ξ =
      - metivierMul n hr (ellipticInvVal ha ζ)
          (metivierMul n hr (a.val ζ - a.val ξ) (ellipticInvVal ha ξ)) := fun ζ hζ => by
    have h1 := ellipticInvVal_mul_eq_one ha (hξ.le)
    have h2 := ellipticInvVal_mul_eq_one ha (hζ.le)
    have hcalc : metivierMul n hr (ellipticInvVal ha ζ)
        (metivierMul n hr (a.val ζ - a.val ξ) (ellipticInvVal ha ξ)) =
        ellipticInvVal ha ξ - ellipticInvVal ha ζ := by
      have hsub1 : metivierMul n hr (a.val ζ - a.val ξ) (ellipticInvVal ha ξ) =
          metivierMul n hr (a.val ζ) (ellipticInvVal ha ξ) -
            metivierMul n hr (a.val ξ) (ellipticInvVal ha ξ) := by
        rw [map_sub]; rfl
      rw [hsub1, map_sub, ← metivierMul_assoc hr, h2, metivierMul_one_left hr,
        metivierMul_comm hr (a.val ξ), h1, metivierMul_one_right hr]
    rw [hcalc, neg_sub]
  have hy_cont : ContinuousAt (ellipticInvVal ha) ξ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have ha_cont := ha_diff.continuousAt
    rw [Metric.continuousAt_iff] at ha_cont
    set Cmul : ℝ := metivierMulConst n hr ^ 2 * My * ‖ellipticInvVal ha ξ‖ + 1
    have hCmul : 0 < Cmul := by
      have h0 : 0 ≤ metivierMulConst n hr ^ 2 * My * ‖ellipticInvVal ha ξ‖ := by
        positivity [metivierMulConst_pos n hr]
      dsimp only [Cmul]; linarith
    obtain ⟨δ₁, hδ₁, hda⟩ := ha_cont (ε / Cmul) (div_pos hε hCmul)
    refine ⟨min δ δ₁, lt_min hδ hδ₁, fun ζ hζ => ?_⟩
    have hζ_ball : ζ ∈ Metric.ball ξ δ := lt_of_lt_of_le hζ (min_le_left _ _)
    have hζ_a : dist (a.val ζ) (a.val ξ) < ε / Cmul := hda (lt_of_lt_of_le hζ (min_le_right _ _))
    rw [dist_eq_norm, hsub_id ζ (hball_sub hζ_ball), norm_neg]
    calc ‖metivierMul n hr (ellipticInvVal ha ζ)
            (metivierMul n hr (a.val ζ - a.val ξ) (ellipticInvVal ha ξ))‖
        ≤ metivierMulConst n hr * ‖ellipticInvVal ha ζ‖ *
            (metivierMulConst n hr * ‖a.val ζ - a.val ξ‖ * ‖ellipticInvVal ha ξ‖) :=
          (norm_metivierMul_le hr _ _).trans (mul_le_mul_of_nonneg_left
            (norm_metivierMul_le hr _ _)
            (mul_nonneg (metivierMulConst_pos n hr).le (norm_nonneg _)))
      _ ≤ (metivierMulConst n hr ^ 2 * My * ‖ellipticInvVal ha ξ‖) * ‖a.val ζ - a.val ξ‖ := by
          have h1 := hMy ζ hζ_ball
          have h2 : 0 ≤ metivierMulConst n hr := (metivierMulConst_pos n hr).le
          have h3 : 0 ≤ ‖a.val ζ - a.val ξ‖ := norm_nonneg _
          have h4 : 0 ≤ ‖ellipticInvVal ha ξ‖ := norm_nonneg _
          have hmul1 : metivierMulConst n hr * ‖ellipticInvVal ha ζ‖ ≤
              metivierMulConst n hr * My := mul_le_mul_of_nonneg_left h1 h2
          calc metivierMulConst n hr * ‖ellipticInvVal ha ζ‖ *
                (metivierMulConst n hr * ‖a.val ζ - a.val ξ‖ * ‖ellipticInvVal ha ξ‖)
              ≤ (metivierMulConst n hr * My) *
                (metivierMulConst n hr * ‖a.val ζ - a.val ξ‖ * ‖ellipticInvVal ha ξ‖) :=
                mul_le_mul_of_nonneg_right hmul1 (by positivity)
            _ = (metivierMulConst n hr ^ 2 * My * ‖ellipticInvVal ha ξ‖) *
                ‖a.val ζ - a.val ξ‖ := by ring
      _ ≤ Cmul * ‖a.val ζ - a.val ξ‖ :=
          mul_le_mul_of_nonneg_right
            (by have hcm : Cmul = metivierMulConst n hr ^ 2 * My * ‖ellipticInvVal ha ξ‖ + 1 := rfl
                linarith) (norm_nonneg _)
      _ < Cmul * (ε / Cmul) :=
          mul_lt_mul_of_pos_left (by rwa [dist_eq_norm] at hζ_a) hCmul
      _ = ε := mul_div_cancel₀ ε hCmul.ne'
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have ha_lo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp ha_diff))
  set C1 : ℝ := metivierMulConst n hr ^ 2 * My * ‖ellipticInvVal ha ξ‖ + 1
  set C2 : ℝ := metivierMulConst n hr ^ 2 * ‖fderiv ℝ a.val ξ‖ * ‖ellipticInvVal ha ξ‖ + 1
  have hC1 : 0 < C1 := by
    have h0 : 0 ≤ metivierMulConst n hr ^ 2 * My * ‖ellipticInvVal ha ξ‖ := by
      positivity [metivierMulConst_pos n hr]
    dsimp only [C1]; linarith
  have hC2 : 0 < C2 := by
    have h0 : 0 ≤ metivierMulConst n hr ^ 2 * ‖fderiv ℝ a.val ξ‖ * ‖ellipticInvVal ha ξ‖ := by
      positivity [metivierMulConst_pos n hr]
    dsimp only [C2]; linarith
  have hev1 : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ξ + h ∈ Metric.ball ξ δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with h hh
    simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hev2 := ha_lo (div_pos (half_pos hε) hC1)
  have hev3 : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖ ≤ (ε / 2) / C2 := by
    have hadd0 : Tendsto (fun h : EuclideanSpace ℝ (Fin n) => ξ + h) (𝓝 0) (𝓝 ξ) := by
      simpa using (continuous_const_add ξ).tendsto (0 : EuclideanSpace ℝ (Fin n))
    have htend_y : Tendsto (fun h : EuclideanSpace ℝ (Fin n) => ellipticInvVal ha (ξ + h))
        (𝓝 0) (𝓝 (ellipticInvVal ha ξ)) := hy_cont.tendsto.comp hadd0
    have h0 := (Metric.tendsto_nhds.mp htend_y) ((ε / 2) / C2) (div_pos (half_pos hε) hC2)
    exact h0.mono fun h hh => by rw [dist_eq_norm] at hh; exact hh.le
  filter_upwards [hev1, hev2, hev3] with h hh_ball hh_a hh_y
  have hζU : ξ + h ∈ U := hball_sub hh_ball
  set A : MetivierSpace n r := metivierMul n hr (ellipticInvVal ha (ξ + h))
    (metivierMul n hr (a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h) (ellipticInvVal ha ξ))
  set B : MetivierSpace n r := metivierMul n hr (ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ)
    (metivierMul n hr (fderiv ℝ a.val ξ h) (ellipticInvVal ha ξ))
  have hrem_eq : ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ -
      (- leftMulCompCLM n hr (ellipticInvVal ha ξ)
        (leftMulCompCLM n hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ))) h = - A - B := by
    have hneg_app : (- leftMulCompCLM n hr (ellipticInvVal ha ξ)
        (leftMulCompCLM n hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ))) h =
        - metivierMul n hr (ellipticInvVal ha ξ)
            (metivierMul n hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ h)) := rfl
    have hcomm_y : metivierMul n hr (ellipticInvVal ha ξ)
        (metivierMul n hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ h)) =
        metivierMul n hr (ellipticInvVal ha ξ)
          (metivierMul n hr (fderiv ℝ a.val ξ h) (ellipticInvVal ha ξ)) := by
      rw [metivierMul_comm hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ h)]
    have hlin1 : A = metivierMul n hr (ellipticInvVal ha (ξ + h))
          (metivierMul n hr (a.val (ξ + h) - a.val ξ) (ellipticInvVal ha ξ)) -
        metivierMul n hr (ellipticInvVal ha (ξ + h))
          (metivierMul n hr (fderiv ℝ a.val ξ h) (ellipticInvVal ha ξ)) := by
      dsimp only [A]
      have hsub1 : metivierMul n hr (a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h)
          (ellipticInvVal ha ξ) =
          metivierMul n hr (a.val (ξ + h) - a.val ξ) (ellipticInvVal ha ξ) -
            metivierMul n hr (fderiv ℝ a.val ξ h) (ellipticInvVal ha ξ) := by
        rw [map_sub]; rfl
      rw [hsub1, map_sub]
    have hlin2 : B = metivierMul n hr (ellipticInvVal ha (ξ + h))
          (metivierMul n hr (fderiv ℝ a.val ξ h) (ellipticInvVal ha ξ)) -
        metivierMul n hr (ellipticInvVal ha ξ)
          (metivierMul n hr (fderiv ℝ a.val ξ h) (ellipticInvVal ha ξ)) := by
      dsimp only [B]; rw [map_sub]; rfl
    calc ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ -
          (- leftMulCompCLM n hr (ellipticInvVal ha ξ)
            (leftMulCompCLM n hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ))) h
        = - metivierMul n hr (ellipticInvVal ha (ξ + h))
              (metivierMul n hr (a.val (ξ + h) - a.val ξ) (ellipticInvVal ha ξ)) +
            metivierMul n hr (ellipticInvVal ha ξ)
              (metivierMul n hr (fderiv ℝ a.val ξ h) (ellipticInvVal ha ξ)) := by
          rw [hsub_id (ξ + h) hζU, hneg_app, sub_neg_eq_add, hcomm_y]
      _ = - A - B := by rw [hlin1, hlin2]; abel
  rw [hrem_eq]
  have ht1 : ‖A‖ ≤ (ε / 2) * ‖h‖ := by
    have h0 : ‖A‖ ≤ metivierMulConst n hr * ‖ellipticInvVal ha (ξ + h)‖ *
        (metivierMulConst n hr * ‖a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h‖ *
          ‖ellipticInvVal ha ξ‖) :=
      (norm_metivierMul_le hr (ellipticInvVal ha (ξ + h)) _).trans (mul_le_mul_of_nonneg_left
        (norm_metivierMul_le hr (a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h)
          (ellipticInvVal ha ξ))
        (mul_nonneg (metivierMulConst_pos n hr).le (norm_nonneg _)))
    have h1 : metivierMulConst n hr * ‖ellipticInvVal ha (ξ + h)‖ *
        (metivierMulConst n hr * ‖a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h‖ *
          ‖ellipticInvVal ha ξ‖) ≤
        C1 * ‖a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h‖ := by
      have hm1 := hMy (ξ + h) hh_ball
      have hmc := (metivierMulConst_pos n hr).le
      have hna := norm_nonneg (a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h)
      have hny := norm_nonneg (ellipticInvVal ha ξ)
      have hmul1 : metivierMulConst n hr * ‖ellipticInvVal ha (ξ + h)‖ ≤
          metivierMulConst n hr * My := mul_le_mul_of_nonneg_left hm1 hmc
      have hC1eq : C1 = metivierMulConst n hr ^ 2 * My * ‖ellipticInvVal ha ξ‖ + 1 := rfl
      calc metivierMulConst n hr * ‖ellipticInvVal ha (ξ + h)‖ *
            (metivierMulConst n hr * ‖a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h‖ *
              ‖ellipticInvVal ha ξ‖)
          ≤ (metivierMulConst n hr * My) *
            (metivierMulConst n hr * ‖a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h‖ *
              ‖ellipticInvVal ha ξ‖) :=
            mul_le_mul_of_nonneg_right hmul1 (by positivity)
        _ = (metivierMulConst n hr ^ 2 * My * ‖ellipticInvVal ha ξ‖) *
              ‖a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h‖ := by ring
        _ ≤ C1 * ‖a.val (ξ + h) - a.val ξ - fderiv ℝ a.val ξ h‖ :=
            mul_le_mul_of_nonneg_right (by linarith) hna
    exact h0.trans (h1.trans ((mul_le_mul_of_nonneg_left hh_a hC1.le).trans_eq (by
      field_simp [hC1.ne'])))
  have ht2 : ‖B‖ ≤ (ε / 2) * ‖h‖ := by
    have h0 : ‖B‖ ≤ metivierMulConst n hr * ‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖ *
        (metivierMulConst n hr * ‖fderiv ℝ a.val ξ h‖ * ‖ellipticInvVal ha ξ‖) :=
      (norm_metivierMul_le hr (ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ) _).trans
        (mul_le_mul_of_nonneg_left
          (norm_metivierMul_le hr (fderiv ℝ a.val ξ h) (ellipticInvVal ha ξ))
          (mul_nonneg (metivierMulConst_pos n hr).le (norm_nonneg _)))
    have hfh : ‖fderiv ℝ a.val ξ h‖ ≤ ‖fderiv ℝ a.val ξ‖ * ‖h‖ := (fderiv ℝ a.val ξ).le_opNorm h
    have h1 : metivierMulConst n hr * ‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖ *
        (metivierMulConst n hr * ‖fderiv ℝ a.val ξ h‖ * ‖ellipticInvVal ha ξ‖) ≤
        (C2 * ‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖) * ‖h‖ := by
      have hmc := (metivierMulConst_pos n hr).le
      have hny := norm_nonneg (ellipticInvVal ha ξ)
      have hnd := norm_nonneg (ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ)
      have hnf := norm_nonneg (fderiv ℝ a.val ξ)
      have hnh := norm_nonneg h
      have hstep : metivierMulConst n hr * ‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖ *
          (metivierMulConst n hr * ‖fderiv ℝ a.val ξ h‖ * ‖ellipticInvVal ha ξ‖) ≤
          metivierMulConst n hr * ‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖ *
          (metivierMulConst n hr * (‖fderiv ℝ a.val ξ‖ * ‖h‖) * ‖ellipticInvVal ha ξ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfh hmc) hny) (mul_nonneg hmc hnd)
      have hC2eq : C2 = metivierMulConst n hr ^ 2 * ‖fderiv ℝ a.val ξ‖ *
          ‖ellipticInvVal ha ξ‖ + 1 := rfl
      calc metivierMulConst n hr * ‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖ *
            (metivierMulConst n hr * ‖fderiv ℝ a.val ξ h‖ * ‖ellipticInvVal ha ξ‖)
          ≤ (metivierMulConst n hr ^ 2 * ‖fderiv ℝ a.val ξ‖ * ‖ellipticInvVal ha ξ‖) *
              (‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖ * ‖h‖) :=
            hstep.trans_eq (by ring)
        _ ≤ C2 * (‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖ * ‖h‖) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hnd hnh)
        _ = (C2 * ‖ellipticInvVal ha (ξ + h) - ellipticInvVal ha ξ‖) * ‖h‖ := by ring
    exact h0.trans (h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh_y hC2.le) (norm_nonneg h)).trans_eq (by
        field_simp [hC2.ne'])))
  calc ‖-A - B‖ ≤ ‖-A‖ + ‖B‖ := norm_sub_le (-A) B
    _ = ‖A‖ + ‖B‖ := by rw [norm_neg]
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add ht1 ht2
    _ = ε * ‖h‖ := by ring

/-- `C^∞` smoothness of `ellipticInvVal ha` on the open exterior `{‖ξ‖ > R₀}`. -/
theorem contDiffOn_ellipticInvVal {n : ℕ} {m r c R₀ : ℝ} {hr : 0 < r} {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ellipticInvVal ha) {ξ | R₀ < ‖ξ‖} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_sub : U ⊆ {ξ | (1 / 4 : ℝ) < ‖ξ‖} := fun ξ (hξ : R₀ < ‖ξ‖) =>
    show (1 / 4 : ℝ) < ‖ξ‖ by linarith [ha.2.1]
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun ξ hξ => (hasFDerivAt_ellipticInvVal ha hξ).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
    refine ⟨fun ξ hξ => (hasFDerivAt_ellipticInvVal ha hξ).differentiableAt.differentiableWithinAt,
      fun htop => by simp at htop, ?_⟩
    have hfderiv_eq : EqOn (fderiv ℝ (ellipticInvVal ha))
        (fun ξ => - leftMulCompCLM n hr (ellipticInvVal ha ξ)
          (leftMulCompCLM n hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ))) U := fun ξ hξ =>
      (hasFDerivAt_ellipticInvVal ha hξ).fderiv
    refine ContDiffOn.congr ?_ hfderiv_eq
    have ha_fderiv : ContDiffOn ℝ (k : ℕ∞) (fderiv ℝ a.val) U := by
      have ha_succ : ContDiffOn ℝ (k + 1 : ℕ) a.val U :=
        (a.smooth.mono hU_sub).of_le (by simp)
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU_open] at ha_succ
      exact ha_succ.2.2
    have hinner : ContDiffOn ℝ (k : ℕ∞)
        (fun ξ => leftMulCompCLM n hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ)) U :=
      (((leftMulCompCLM n hr).contDiff.contDiffOn.comp ih (mapsTo_univ _ _)).clm_apply
        ha_fderiv).of_le (by simp)
    have houter : ContDiffOn ℝ (k : ℕ∞)
        (fun ξ => leftMulCompCLM n hr (ellipticInvVal ha ξ)
          (leftMulCompCLM n hr (ellipticInvVal ha ξ) (fderiv ℝ a.val ξ))) U :=
      (((leftMulCompCLM n hr).contDiff.contDiffOn.comp ih (mapsTo_univ _ _)).clm_apply
        hinner).of_le (by simp)
    exact houter.neg

/-- Polymorphic bilinear-derivative step on an open set `U` (abstract over `M` and `B` so kernel
typechecking never unfolds `MetivierSpace` or `leftMulCompCLM`). -/
private theorem norm_iteratedFDeriv_bilinear_bracket_le {n : ℕ} {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (B : M →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] M) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] M))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {y : EuclideanSpace ℝ (Fin n) → M} {g : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] M)}
    (hy : ContDiffOn ℝ (⊤ : ℕ∞) y U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ U) {N j : ℕ} (hjN : j ≤ N)
    {α β C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hy_bd : ∀ q ≤ j, ‖iteratedFDeriv ℝ q y ξ‖ ≤ C₁ * (eucBracket ξ) ^ (-((q : ℝ) + α)))
    (hg_bd : ∀ q ≤ j, ‖iteratedFDeriv ℝ q g ξ‖ ≤ C₂ * (eucBracket ξ) ^ (-((q : ℝ) + β))) :
    ‖iteratedFDeriv ℝ j (fun ζ => B (y ζ) (g ζ)) ξ‖ ≤
      (‖B‖ * (2 : ℝ) ^ N * C₁ * C₂) * (eucBracket ξ) ^ (-((j : ℝ) + (α + β))) := by
  have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
  have hleib := norm_iteratedFDeriv_bilinear_of_isOpen B hU hy hg hξ (k := j) (by simp)
  refine hleib.trans ?_
  have hterm : ∀ q ∈ Finset.range (j + 1),
      (j.choose q : ℝ) * ‖iteratedFDeriv ℝ q y ξ‖ * ‖iteratedFDeriv ℝ (j - q) g ξ‖ ≤
        (j.choose q : ℝ) * (C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + (α + β)))) := fun q hq => by
    have hqj : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hpow : (eucBracket ξ) ^ (-((q : ℝ) + α)) *
        (eucBracket ξ) ^ (-(((j - q : ℕ) : ℝ) + β)) =
        (eucBracket ξ) ^ (-((j : ℝ) + (α + β))) := by
      rw [← Real.rpow_add hbr_pos]; congr 1
      have hsub : ((j - q : ℕ) : ℝ) = (j : ℝ) - (q : ℝ) := Nat.cast_sub hqj
      rw [hsub]; ring
    calc (j.choose q : ℝ) * ‖iteratedFDeriv ℝ q y ξ‖ * ‖iteratedFDeriv ℝ (j - q) g ξ‖
        ≤ (j.choose q : ℝ) * (C₁ * (eucBracket ξ) ^ (-((q : ℝ) + α))) *
            (C₂ * (eucBracket ξ) ^ (-(((j - q : ℕ) : ℝ) + β))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hy_bd q hqj) (Nat.cast_nonneg _))
            (hg_bd (j - q) (Nat.sub_le j q)) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC₁ (Real.rpow_nonneg hbr_pos.le _)))
      _ = (j.choose q : ℝ) * (C₁ * C₂ * ((eucBracket ξ) ^ (-((q : ℝ) + α)) *
            (eucBracket ξ) ^ (-(((j - q : ℕ) : ℝ) + β)))) := by ring
      _ = _ := by rw [hpow]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg _)).trans ?_
  rw [← Finset.sum_mul]
  have hch : (∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [hch]
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hjN
  have hfac_nn : 0 ≤ C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + (α + β))) :=
    mul_nonneg (mul_nonneg hC₁ hC₂) (Real.rpow_nonneg hbr_pos.le _)
  calc ‖B‖ * ((2 : ℝ) ^ j * (C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + (α + β)))))
      ≤ ‖B‖ * ((2 : ℝ) ^ N * (C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + (α + β))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2j hfac_nn) (norm_nonneg _)
    _ = (‖B‖ * (2 : ℝ) ^ N * C₁ * C₂) * (eucBracket ξ) ^ (-((j : ℝ) + (α + β))) := by ring

/-- Polymorphic strong-induction seminorm bound for any smooth solution of
`Dy = -B(y, B(y, Da))` on an open exterior set `U` (completely abstract over `M` and `B`). -/
private theorem exists_norm_iteratedFDeriv_inv_ode {n : ℕ} {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (B : M →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] M) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] M))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {y g : EuclideanSpace ℝ (Fin n) → M}
    (hy : ContDiffOn ℝ (⊤ : ℕ∞) y U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hode : ∀ ξ ∈ U, fderiv ℝ y ξ = -B (y ξ) (B (y ξ) (fderiv ℝ g ξ)))
    {m : ℝ} {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hy0 : ∀ ξ ∈ U, ‖y ξ‖ ≤ K₀ * (eucBracket ξ) ^ (-m))
    (hg_bd : ∀ k : ℕ, ∃ S : ℝ, 0 ≤ S ∧ ∀ ξ ∈ U,
      (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k g ξ‖ ≤ S) (k : ℕ) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ ξ ∈ U,
      (eucBracket ξ) ^ ((k : ℝ) + m) * ‖iteratedFDeriv ℝ k y ξ‖ ≤ M_k := by
  have hg_fd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ g) U := by
    rw [contDiffOn_infty]
    intro j
    have hg_succ : ContDiffOn ℝ (j + 1 : ℕ) g U := hg.of_le (by simp)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU] at hg_succ
    exact hg_succ.2.2
  have hinner_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun ζ => B (y ζ) (fderiv ℝ g ζ)) U :=
    ((B.contDiff.contDiffOn.comp hy (mapsTo_univ _ _)).clm_apply hg_fd).of_le (by simp)
  choose S_g hSg0 hSg using hg_bd
  suffices hstrong : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ N, ∀ ξ ∈ U,
      (eucBracket ξ) ^ ((j : ℝ) + m) * ‖iteratedFDeriv ℝ j y ξ‖ ≤ C by
    obtain ⟨C, hC0, hC⟩ := hstrong k
    exact ⟨C, hC0, fun ξ hξ => hC k le_rfl ξ hξ⟩
  intro N
  induction N with
  | zero =>
    refine ⟨K₀, hK₀, fun j hj ξ hξ => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [Nat.cast_zero, zero_add, norm_iteratedFDeriv_zero]
    have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
    calc (eucBracket ξ) ^ m * ‖y ξ‖
        ≤ (eucBracket ξ) ^ m * (K₀ * (eucBracket ξ) ^ (-m)) :=
          mul_le_mul_of_nonneg_left (hy0 ξ hξ) (Real.rpow_nonneg hbr_pos.le _)
      _ = K₀ * ((eucBracket ξ) ^ m * (eucBracket ξ) ^ (-m)) := by ring
      _ = K₀ := by rw [← Real.rpow_add hbr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  | succ N ih =>
    obtain ⟨M_N, hMN0, hMN⟩ := ih
    set Sa : ℝ := ∑ q ∈ Finset.range (N + 2), S_g q
    have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun q _ => hSg0 q
    set M_inner : ℝ := ‖B‖ * (2 : ℝ) ^ N * M_N * Sa
    have hMin0 : 0 ≤ M_inner :=
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) hMN0) hSa0
    set M_succ : ℝ := ‖B‖ * (2 : ℝ) ^ N * M_N * M_inner
    refine ⟨max M_N M_succ, le_trans hMN0 (le_max_left _ _), fun j hj ξ hξ => ?_⟩
    by_cases hjN : j ≤ N
    · exact (hMN j hjN ξ hξ).trans (le_max_left _ _)
    · have hj_eq : j = N + 1 := by omega
      subst hj_eq
      refine le_trans ?_ (le_max_right M_N M_succ)
      have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
      have hfderiv_eq : fderiv ℝ y =ᶠ[𝓝 ξ] - (fun ζ => B (y ζ) (B (y ζ) (fderiv ℝ g ζ))) := by
        filter_upwards [hU.mem_nhds hξ] with ζ hζ
        exact hode ζ hζ
      have hiter_eq : ‖iteratedFDeriv ℝ (N + 1) y ξ‖ =
          ‖iteratedFDeriv ℝ N (fun ζ => B (y ζ) (B (y ζ) (fderiv ℝ g ζ))) ξ‖ := by
        rw [← norm_iteratedFDeriv_fderiv,
          (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hfderiv_eq N).eq_of_nhds,
          iteratedFDeriv_neg_apply, norm_neg]
      rw [hiter_eq]
      have hy_bd : ∀ q ≤ N, ‖iteratedFDeriv ℝ q y ξ‖ ≤
          M_N * (eucBracket ξ) ^ (-((q : ℝ) + m)) := fun q hqN => by
        have h1 := hMN q hqN ξ hξ
        have hpos := Real.rpow_pos_of_pos hbr_pos ((q : ℝ) + m)
        rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
      have hg_qbd : ∀ q ≤ N, ‖iteratedFDeriv ℝ q (fderiv ℝ g) ξ‖ ≤
          Sa * (eucBracket ξ) ^ (-((q : ℝ) + (1 - m))) := fun q hqN => by
        rw [norm_iteratedFDeriv_fderiv]
        have h1 : (eucBracket ξ) ^ (((q + 1 : ℕ) : ℝ) - m) * ‖iteratedFDeriv ℝ (q + 1) g ξ‖ ≤
            Sa :=
          (hSg (q + 1) ξ hξ).trans (Finset.single_le_sum (fun i _ => hSg0 i)
            (Finset.mem_range.mpr (by omega)))
        have hexp : ((q + 1 : ℕ) : ℝ) - m = (q : ℝ) + (1 - m) := by push_cast; ring
        rw [hexp] at h1
        have hpos := Real.rpow_pos_of_pos hbr_pos ((q : ℝ) + (1 - m))
        rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
      have hin_bd : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun ζ => B (y ζ) (fderiv ℝ g ζ)) ξ‖ ≤
          M_inner * (eucBracket ξ) ^ (-((i : ℝ) + 1)) := fun i hiN => by
        have h := norm_iteratedFDeriv_bilinear_bracket_le B hU hy hg_fd hξ hiN hMN0 hSa0
          (fun q hq => hy_bd q (hq.trans hiN)) (fun q hq => hg_qbd q (hq.trans hiN))
        rwa [show m + (1 - m) = (1 : ℝ) by ring] at h
      have hout_bd : ‖iteratedFDeriv ℝ N (fun ζ => B (y ζ) (B (y ζ) (fderiv ℝ g ζ))) ξ‖ ≤
          M_succ * (eucBracket ξ) ^ (-(((N + 1 : ℕ) : ℝ) + m)) := by
        have h := norm_iteratedFDeriv_bilinear_bracket_le B hU hy hinner_cd hξ le_rfl hMN0 hMin0
          hy_bd hin_bd
        rwa [show (N : ℝ) + (m + 1) = ((N + 1 : ℕ) : ℝ) + m by push_cast; ring] at h
      calc (eucBracket ξ) ^ (((N + 1 : ℕ) : ℝ) + m) * _
          ≤ (eucBracket ξ) ^ (((N + 1 : ℕ) : ℝ) + m) *
              (M_succ * (eucBracket ξ) ^ (-(((N + 1 : ℕ) : ℝ) + m))) :=
            mul_le_mul_of_nonneg_left hout_bd (Real.rpow_nonneg hbr_pos.le _)
        _ = M_succ * ((eucBracket ξ) ^ (((N + 1 : ℕ) : ℝ) + m) *
              (eucBracket ξ) ^ (-(((N + 1 : ℕ) : ℝ) + m))) := by ring
        _ = M_succ := by rw [← Real.rpow_add hbr_pos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Symbol seminorm bounds on `ellipticInvVal ha` of order `-m` on `{‖ξ‖ > R₀}`. -/
theorem exists_norm_iteratedFDeriv_ellipticInvVal_le {n : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀) (k : ℕ) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ < ‖ξ‖ →
      (eucBracket ξ) ^ ((k : ℝ) + m) * ‖iteratedFDeriv ℝ k (ellipticInvVal ha) ξ‖ ≤ M_k := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_sub : U ⊆ {ξ | (1 / 4 : ℝ) < ‖ξ‖} := fun ξ (hξ : R₀ < ‖ξ‖) =>
    show (1 / 4 : ℝ) < ‖ξ‖ by linarith [ha.2.1]
  obtain ⟨K₀, hK₀, hinv⟩ := exists_norm_ellipticInvVal_le ha
  exact exists_norm_iteratedFDeriv_inv_ode (leftMulCompCLM n hr) hU_open
    (contDiffOn_ellipticInvVal ha) (a.smooth.mono hU_sub)
    (fun ξ hξ => (hasFDerivAt_ellipticInvVal ha hξ).fderiv) hK₀
    (fun ξ hξ => hinv ξ hξ.le)
    (fun j => ⟨symbolSeminorm j a, symbolSeminorm_nonneg j a, fun ξ hξ =>
      le_symbolSeminorm le_rfl a (by change R₀ < ‖ξ‖ at hξ; linarith [ha.2.1])⟩) k

/-- **Principal elliptic parametrix** `b^{(0)}(·, ξ) := (1 - radialCutoff ((5/4) R₀) (2 R₀) ξ) •
(a.val ξ)⁻¹ ∈ Γ^{-m}_r(𝕋ⁿ)`. -/
def principalParametrix {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {a : SymbolClass n m r}
    (ha : IsEllipticSymbol hr a c R₀) : SymbolClass n (-m) r where
  val ξ := (1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ : ℝ) • ellipticInvVal ha ξ
  smooth := by
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun ξ => 1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const.sub (contDiff_radialCutoff n _ _)
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one ha.2.1
    intro ξ _
    by_cases hξ : ‖ξ‖ < (5 / 4 : ℝ) * R₀
    · have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | ‖ζ‖ < (5 / 4 : ℝ) * R₀} :=
        isOpen_lt continuous_norm continuous_const
      refine ((contDiffAt_const (c := (0 : MetivierSpace n r))).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [hopen.mem_nhds hξ] with ζ hζ
      have h1 : radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ζ = 1 :=
        radialCutoff_eq_one_of_norm_le (by linarith) (by linarith) hζ.le
      simp [h1]
    · push Not at hξ
      have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | R₀ < ‖ζ‖} :=
        isOpen_lt continuous_const continuous_norm
      have hξ_gt : R₀ < ‖ξ‖ := by linarith
      exact (hψ_cd.contDiffAt.smul ((contDiffOn_ellipticInvVal ha).contDiffAt
        (hopen.mem_nhds hξ_gt))).contDiffWithinAt
  deriv_bound := fun k => by
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun ξ => 1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const.sub (contDiff_radialCutoff n _ _)
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one ha.2.1
    have hR₀_le : (0 : ℝ) ≤ (5 / 4 : ℝ) * R₀ := by linarith
    have hR₀_lt : (5 / 4 : ℝ) * R₀ < 2 * R₀ := by linarith
    have hψ_bd : ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ q ≤ k, ∀ ξ : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ q ψ ξ‖ ≤ Cψ := by
      have hq_bd : ∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ q ψ ξ‖ ≤ Cq := fun q => by
        have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R₀ + 1)) :=
          isCompact_closedBall _ _
        obtain ⟨Cq, hCq⟩ :=
          (hcomp.image ((hψ_cd.continuous_iteratedFDeriv (by simp)).norm)).bddAbove
        refine ⟨max 1 Cq, le_trans zero_le_one (le_max_left _ _), fun ξ => ?_⟩
        by_cases hξ : ‖ξ‖ ≤ 2 * R₀ + 1
        · exact (hCq ⟨ξ, by simpa [Metric.mem_closedBall, dist_zero_right] using hξ, rfl⟩).trans
            (le_max_right 1 Cq)
        · push Not at hξ
          have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | 2 * R₀ < ‖ζ‖} :=
            isOpen_lt continuous_const continuous_norm
          have heq1 : ψ =ᶠ[𝓝 ξ] fun _ => (1 : ℝ) := by
            filter_upwards [hopen.mem_nhds (show 2 * R₀ < ‖ξ‖ by linarith)] with ζ hζ
            have h0 : radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ζ = 0 :=
              radialCutoff_eq_zero_of_norm_ge hR₀_le hR₀_lt hζ.le
            simp only [ψ, h0, sub_zero]
          rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq1 q).eq_of_nhds]
          cases q with
          | zero => rw [norm_iteratedFDeriv_zero, norm_one]; exact le_max_left 1 Cq
          | succ q' =>
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q'), Pi.zero_apply, norm_zero]
            exact le_trans zero_le_one (le_max_left _ _)
      choose Cq hCq0 hCq using hq_bd
      refine ⟨∑ q ∈ Finset.range (k + 1), Cq q, Finset.sum_nonneg fun q _ => hCq0 q,
        fun q hqk ξ => (hCq q ξ).trans (Finset.single_le_sum (fun j _ => hCq0 j)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hqk)))⟩
    obtain ⟨Cψ, hCψ0, hCψ⟩ := hψ_bd
    have hy_all : ∀ q : ℕ, ∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ < ‖ξ‖ →
        (eucBracket ξ) ^ ((q : ℝ) + m) * ‖iteratedFDeriv ℝ q (ellipticInvVal ha) ξ‖ ≤ Mq :=
      fun q => exists_norm_iteratedFDeriv_ellipticInvVal_le ha q
    choose Mq hMq0 hMq using hy_all
    set M_y : ℝ := ∑ q ∈ Finset.range (k + 1), Mq q
    have hMy0 : 0 ≤ M_y := Finset.sum_nonneg fun q _ => hMq0 q
    set Cbr : ℝ := (1 + (2 * R₀ + 1) ^ 2) ^ ((k : ℝ) / 2)
    have hCbr_pos : 0 < Cbr := by positivity
    refine ⟨max (Mq k) ((2 : ℝ) ^ k * Cψ * M_y * Cbr),
      le_trans (hMq0 k) (le_max_left _ _), fun ξ hξ => ?_⟩
    rw [sub_neg_eq_add]
    by_cases hlow : ‖ξ‖ < (5 / 4 : ℝ) * R₀
    · have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | ‖ζ‖ < (5 / 4 : ℝ) * R₀} :=
        isOpen_lt continuous_norm continuous_const
      have heq0 : (fun ζ => ψ ζ • ellipticInvVal ha ζ) =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [hopen.mem_nhds hlow] with ζ hζ
        have h1 : radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ζ = 1 :=
          radialCutoff_eq_one_of_norm_le hR₀_le hR₀_lt hζ.le
        simp [ψ, h1]
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq0 k).eq_of_nhds]
      have hzero_d :
          iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → MetivierSpace n r) ξ = 0 := by
        cases k with
        | zero => ext; simp
        | succ k' =>
          change iteratedFDeriv ℝ (k' + 1) (fun _ : EuclideanSpace ℝ (Fin n) =>
            (0 : MetivierSpace n r)) ξ = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
      rw [hzero_d, norm_zero, mul_zero]
      exact le_trans (hMq0 k) (le_max_left _ _)
    · push Not at hlow
      by_cases hhi : 2 * R₀ < ‖ξ‖
      · have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | 2 * R₀ < ‖ζ‖} :=
          isOpen_lt continuous_const continuous_norm
        have heqy : (fun ζ => ψ ζ • ellipticInvVal ha ζ) =ᶠ[𝓝 ξ] ellipticInvVal ha := by
          filter_upwards [hopen.mem_nhds hhi] with ζ hζ
          have h0 : radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ζ = 0 :=
            radialCutoff_eq_zero_of_norm_ge hR₀_le hR₀_lt hζ.le
          simp [ψ, h0]
        rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heqy k).eq_of_nhds]
        exact (hMq k ξ (by linarith)).trans (le_max_left _ _)
      · push Not at hhi
        have hξ_gt : R₀ < ‖ξ‖ := by linarith
        have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | R₀ < ‖ζ‖} :=
          isOpen_lt continuous_const continuous_norm
        have hleib := norm_iteratedFDerivWithin_smul_le_leibniz hopen hψ_cd.contDiffOn
          (contDiffOn_ellipticInvVal ha) hξ_gt (k := k) (by simp)
        refine le_trans (mul_le_mul_of_nonneg_left hleib
          (Real.rpow_nonneg (eucBracket_pos ξ).le _))
          (le_trans ?_ (le_max_right (Mq k) _))
        rw [Finset.mul_sum]
        have hterm : ∀ q ∈ Finset.range (k + 1),
            (eucBracket ξ) ^ ((k : ℝ) + m) *
              ((k.choose q : ℝ) * ‖iteratedFDeriv ℝ q ψ ξ‖ *
                ‖iteratedFDeriv ℝ (k - q) (ellipticInvVal ha) ξ‖) ≤
              (k.choose q : ℝ) * (Cψ * M_y * Cbr) := fun q hq => by
          have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
          have hbr_ge1 : 1 ≤ eucBracket ξ := one_le_eucBracket ξ
          have hy_kq : ‖iteratedFDeriv ℝ (k - q) (ellipticInvVal ha) ξ‖ ≤
              M_y * (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) + m)) := by
            have h1 := (hMq (k - q) ξ hξ_gt).trans (Finset.single_le_sum (fun j _ => hMq0 j)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k q))))
            have hpos := Real.rpow_pos_of_pos hbr_pos (((k - q : ℕ) : ℝ) + m)
            rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
          have hpow : (eucBracket ξ) ^ ((k : ℝ) + m) *
              (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) + m)) = (eucBracket ξ) ^ (q : ℝ) := by
            rw [← Real.rpow_add hbr_pos]; congr 1
            rw [Nat.cast_sub hqk]; ring
          have hbr_q : (eucBracket ξ) ^ (q : ℝ) ≤ Cbr := by
            have hq_le_k : (eucBracket ξ) ^ (q : ℝ) ≤ (eucBracket ξ) ^ (k : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbr_ge1 (Nat.cast_le.mpr hqk)
            have hbr_le : eucBracket ξ ≤ (1 + (2 * R₀ + 1) ^ 2) ^ (1 / 2 : ℝ) := by
              unfold eucBracket; rw [Real.sqrt_eq_rpow]
              exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ]) (by norm_num)
            calc (eucBracket ξ) ^ (q : ℝ) ≤ (eucBracket ξ) ^ (k : ℝ) := hq_le_k
              _ ≤ ((1 + (2 * R₀ + 1) ^ 2) ^ (1 / 2 : ℝ)) ^ (k : ℝ) :=
                  Real.rpow_le_rpow hbr_pos.le hbr_le (Nat.cast_nonneg k)
              _ = Cbr := by rw [← Real.rpow_mul (by positivity)]; dsimp only [Cbr]; congr 1; ring
          calc (eucBracket ξ) ^ ((k : ℝ) + m) *
                ((k.choose q : ℝ) * ‖iteratedFDeriv ℝ q ψ ξ‖ *
                  ‖iteratedFDeriv ℝ (k - q) (ellipticInvVal ha) ξ‖)
              ≤ (eucBracket ξ) ^ ((k : ℝ) + m) *
                  ((k.choose q : ℝ) * Cψ *
                    (M_y * (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) + m)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hCψ q hqk ξ)
                  (Nat.cast_nonneg _)) hy_kq (norm_nonneg _) (by positivity)) (by positivity)
            _ = (k.choose q : ℝ) * (Cψ * M_y * ((eucBracket ξ) ^ ((k : ℝ) + m) *
                  (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) + m)))) := by ring
            _ ≤ (k.choose q : ℝ) * (Cψ * M_y * Cbr) := by
                rw [hpow]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hbr_q (mul_nonneg hCψ0 hMy0)) (Nat.cast_nonneg _)
        refine (Finset.sum_le_sum hterm).trans_eq ?_
        rw [← Finset.sum_mul]
        have hch : (∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hch]; ring

theorem principalParametrix_mul_eq_one {n : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {a : SymbolClass n m r} (ha : IsEllipticSymbol hr a c R₀)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 2 * R₀ ≤ ‖ξ‖) :
    metivierMul n hr ((principalParametrix hr ha).val ξ) (a.val ξ) = metivierOne n r := by
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one ha.2.1
  change metivierMul n hr ((1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ : ℝ) •
    ellipticInvVal ha ξ) (a.val ξ) = metivierOne n r
  rw [radialCutoff_eq_zero_of_norm_ge (by linarith) (by linarith) hξ, sub_zero, one_smul]
  exact ellipticInvVal_mul_eq_one ha (by linarith)

/-! ### 2. Compactly-supported smoothing symbols and `T_1 - I` smoothing -/

/-- Any symbol `q ∈ Γ^m_r(𝕋ⁿ)` vanishing on `{‖ξ‖ ≥ R}` belongs to `Γ^{m'}_r(𝕋ⁿ)` for EVERY
order `m' : ℝ` (in particular arbitrary negative order `-N`). -/
def symOfCompactSupport {n : ℕ} {m r : ℝ} (q : SymbolClass n m r) {R : ℝ} (hR : 1 ≤ R)
    (hsupp : ∀ ξ : EuclideanSpace ℝ (Fin n), R ≤ ‖ξ‖ → q.val ξ = 0) (m' : ℝ) :
    SymbolClass n m' r where
  val := q.val
  smooth := q.smooth
  deriv_bound := fun k => by
    obtain ⟨M, hM0, hM⟩ := q.deriv_bound k
    set Cbr : ℝ := max 1 ((1 + (R + 1) ^ 2) ^ ((m - m') / 2))
    refine ⟨Cbr * M, mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hM0, fun ξ hξ => ?_⟩
    by_cases hgt : R < ‖ξ‖
    · have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | R < ‖ζ‖} :=
        isOpen_lt continuous_const continuous_norm
      have heq0 : q.val =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [hopen.mem_nhds hgt] with ζ hζ; exact hsupp ζ hζ.le
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq0 k).eq_of_nhds]
      have hzero_d :
          iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → MetivierSpace n r) ξ = 0 := by
        cases k with
        | zero => ext; simp
        | succ k' =>
          change iteratedFDeriv ℝ (k' + 1) (fun _ : EuclideanSpace ℝ (Fin n) =>
            (0 : MetivierSpace n r)) ξ = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
      rw [hzero_d, norm_zero, mul_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hM0
    · push Not at hgt
      have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
      have hbr_ge1 : 1 ≤ eucBracket ξ := one_le_eucBracket ξ
      have hpow_le : (eucBracket ξ) ^ (m - m') ≤ Cbr := by
        rcases le_or_gt 0 (m - m') with hdiff | hdiff
        · refine le_trans ?_ (le_max_right 1 _)
          have hbr_le : eucBracket ξ ≤ (1 + (R + 1) ^ 2) ^ (1 / 2 : ℝ) := by
            unfold eucBracket; rw [Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ]) (by norm_num)
          calc (eucBracket ξ) ^ (m - m')
              ≤ ((1 + (R + 1) ^ 2) ^ (1 / 2 : ℝ)) ^ (m - m') :=
                Real.rpow_le_rpow hbr_pos.le hbr_le hdiff
            _ = (1 + (R + 1) ^ 2) ^ ((m - m') / 2) := by
                rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hbr_ge1 hdiff.le).trans (le_max_left _ _)
      have hsplit : (eucBracket ξ) ^ ((k : ℝ) - m') =
          (eucBracket ξ) ^ (m - m') * (eucBracket ξ) ^ ((k : ℝ) - m) := by
        rw [← Real.rpow_add hbr_pos]; congr 1; ring
      rw [hsplit, mul_assoc]
      exact mul_le_mul hpow_le (hM ξ hξ) (by positivity) (le_trans zero_le_one (le_max_left _ _))

/-- Constant `1` symbol `1 ∈ Γ^0_r(𝕋ⁿ)`. -/
def symOne (n : ℕ) (r : ℝ) : SymbolClass n 0 r :=
  symOfSpatial (metivierOne n r)

/-- Exact identity `T_1 u - u = - S_2 u` in `𝒟'(𝕋ⁿ)`. -/
theorem paraOp_symOne_sub_eq {n : ℕ} {r : ℝ} (hr : 0 < r) (u : PeriodicDist n) :
    paraOp hr (symOne n r) u - u = - smoothToDist n (lpLowSmooth 2 u) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp hr (symOne n r) u) ξm -
      PeriodicDist.fourierCoeff n u ξm =
    - PeriodicDist.fourierCoeff n (smoothToDist n (lpLowSmooth 2 u)) ξm
  rw [fourierCoeff_paraOp, fourierCoeff_smoothToDist, fourierCoeff_lpLowSmooth]
  have hterm : ∀ j : ℤ, 2 ≤ j →
      (paraBlockSmooth (symOne n r) j u).fourierCoeff ξm =
        (lpBlockSmooth j u).fourierCoeff ξm := fun j hj => by
    unfold symOne
    rw [paraBlockSmooth_symOfSpatial (metivierOne n r) hj u]
    have hlow1 : lpLowSmooth (j - 2) (metivierOne n r).toDist =
        SmoothPeriodic.fourierChar (0 : Freq n) := by
      apply (smoothFourierEquiv n).injective; ext k
      change (lpLowSmooth (j - 2) (smoothToDist n (SmoothPeriodic.fourierChar 0))).fourierCoeff k =
        (SmoothPeriodic.fourierChar (0 : Freq n)).fourierCoeff k
      rw [fourierCoeff_lpLowSmooth, fourierCoeff_smoothToDist,
        SmoothPeriodic.fourierCoeff_fourierChar]
      by_cases hk : (0 : Freq n) = k
      · subst hk
        have hdb : dyadicLowBump (j - 2) (freqToEuc (0 : Freq n)) = 1 := by
          unfold dyadicLowBump
          simp only [show ¬(j - 2 ≤ -1) by omega, ↓reduceIte]
          refine chi_eq_one_of_norm_le ?_
          have h0 : freqToEuc (0 : Freq n) = 0 := by ext i; simp [freqToEuc, freqToReal]
          rw [h0, smul_zero, norm_zero]; norm_num
        simp [hdb]
      · simp [hk]
    rw [hlow1]
    have hmul1 : SmoothPeriodic.fourierChar (0 : Freq n) * lpBlockSmooth j u =
        lpBlockSmooth j u := by
      ext x
      change (SmoothPeriodic.fourierChar (0 : Freq n)) x * (lpBlockSmooth j u) x =
        (lpBlockSmooth j u) x
      have h1 : (SmoothPeriodic.fourierChar (0 : Freq n)) x = 1 := by
        rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
        simp [UnitAddTorus.mFourier]
      rw [h1, one_mul]
    rw [hmul1]
  set J : ℤ := max (max 2 (paraFreqCutoff ξm)) (Int.ceil (2 * ‖freqToEuc ξm‖) + 3)
  have hJ_ge : paraFreqCutoff ξm ≤ J := (le_max_right 2 _).trans (le_max_left _ _)
  have hJ_ge2 : (2 : ℤ) ≤ J := (le_max_left 2 _).trans (le_max_left _ _)
  rw [paraOpCoeff_eq_sum_of_ge (symOne n r) u ξm hJ_ge]
  have hsum_eq : ∑ j ∈ Finset.Icc (2 : ℤ) J, (paraBlockSmooth (symOne n r) j u).fourierCoeff ξm =
      ∑ j ∈ Finset.Ico (2 : ℤ) (J + 1), (lpBlockSmooth j u).fourierCoeff ξm := by
    refine Finset.sum_congr (by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega)
      fun j hj => hterm j (Finset.mem_Icc.mp hj).1
  rw [hsum_eq]
  have hJ1_nn : (0 : ℤ) ≤ J + 1 := by omega
  have hJ1_nat : (((J + 1).toNat : ℕ) : ℤ) = J + 1 := Int.toNat_of_nonneg hJ1_nn
  have htel : (lpLowSmooth (J + 1) u).fourierCoeff ξm =
      (lpLowSmooth 2 u).fourierCoeff ξm +
        ∑ j ∈ Finset.Ico (2 : ℤ) (J + 1), (lpBlockSmooth j u).fourierCoeff ξm := by
    have h2 : lpLowSmooth (J + 1) u =
        lpLowSmooth 2 u + ∑ j ∈ Finset.Ico (2 : ℤ) (J + 1), lpBlockSmooth j u := by
      rw [← hJ1_nat, lpLowSmooth_eq_sum (J + 1).toNat, hJ1_nat,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, lpLowSmooth_eq_sum 2]
      have hdisj : Disjoint (Finset.Ico (-1 : ℤ) 2) (Finset.Ico (2 : ℤ) (J + 1)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_Ico] at hj1 hj2; omega
      have hunion : Finset.Ico (-1 : ℤ) (J + 1) =
          Finset.Ico (-1 : ℤ) 2 ∪ Finset.Ico (2 : ℤ) (J + 1) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
      simp only [Nat.cast_ofNat]
    rw [h2, SmoothPeriodic.fourierCoeff_add, finset_sum_fourierCoeff]
  have hlowJ1 : (lpLowSmooth (J + 1) u).fourierCoeff ξm = PeriodicDist.fourierCoeff n u ξm := by
    rw [fourierCoeff_lpLowSmooth]
    have hdb : dyadicLowBump (J + 1) (freqToEuc ξm) = 1 := by
      unfold dyadicLowBump
      simp only [show ¬(J + 1 ≤ -1) by omega, ↓reduceIte]
      refine chi_eq_one_of_norm_le ?_
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
        inv_mul_le_iff₀ (zpow_pos zero_lt_two _)]
      have h1 : 2 * ‖freqToEuc ξm‖ ≤ (J : ℝ) := by
        have hc : 2 * ‖freqToEuc ξm‖ ≤ (Int.ceil (2 * ‖freqToEuc ξm‖) : ℝ) := Int.le_ceil _
        have hle : (Int.ceil (2 * ‖freqToEuc ξm‖) + 3 : ℝ) ≤ (J : ℝ) := by
          exact_mod_cast le_max_right (max 2 (paraFreqCutoff ξm)) _
        linarith
      have h2 : ((J + 1).toNat : ℝ) ≤ (2 : ℝ) ^ (J + 1).toNat := by
        exact_mod_cast Nat.lt_two_pow_self.le
      rw [← hJ1_nat, zpow_natCast]
      have hcast : ((J + 1).toNat : ℝ) = (J : ℝ) + 1 := by exact_mod_cast hJ1_nat
      linarith
    rw [hdb, Complex.ofReal_one, one_mul]
  rw [hlowJ1] at htel
  rw [← fourierCoeff_lpLowSmooth 2 u ξm]
  linear_combination -htel

/-- `T_1 - I` is infinitely smoothing: maps `B^s_{p, q}(𝕋ⁿ) → B^{s + τ}_{p, q}(𝕋ⁿ)` for ALL
`s, τ ∈ ℝ`, `r > 0`, `1 ≤ p, q ≤ ∞`. -/
theorem besovNorm_paraOp_symOne_sub_id_le {n : ℕ} {r : ℝ} (hr : 0 < r) (s τ : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s + τ) p q (paraOp hr (symOne n r) u - u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
  let S_hi : Finset ℤ := Finset.Icc (-1 : ℤ) 4
  let S_lo : Finset ℤ := Finset.Ico (-1 : ℤ) 2
  set C_hi : ℝ := ∑ ℓ ∈ S_hi, (2 : ℝ) ^ ((ℓ : ℝ) * (s + τ))
  set C_lo : ℝ := ∑ j ∈ S_lo, (2 : ℝ) ^ (-(j : ℝ) * s)
  set C : ℝ := C_hi * lpUniformConst n * C_lo
  have hChi0 : 0 ≤ C_hi := Finset.sum_nonneg fun _ _ => by positivity
  have hClo0 : 0 ≤ C_lo := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C, mul_nonneg (mul_nonneg hChi0 (lpUniformConst_nonneg n)) hClo0, fun u => ?_⟩
  rw [paraOp_symOne_sub_eq hr u, besovNorm_neg]
  have hblock_zero : ∀ ℓ : ℤ, 4 < ℓ →
      eLpNorm (lpBlockFun ℓ (smoothToDist n (lpLowSmooth 2 u))) p (torusMeasure n) = 0 := by
    intro ℓ hℓ
    have hsp : lpBlockSmooth ℓ (smoothToDist n (lpLowSmooth 2 u)) = 0 := by
      apply (smoothFourierEquiv n).injective; ext m
      change (lpBlockSmooth ℓ (smoothToDist n (lpLowSmooth 2 u))).fourierCoeff m =
        (0 : SmoothPeriodic n).fourierCoeff m
      have h0fc : (0 : SmoothPeriodic n).fourierCoeff m = 0 := by
        unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
        rw [smoothPeriodic_onTorus_zero]; simp
      rw [h0fc, fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist,
        fourierCoeff_lpLowSmooth]
      by_cases hm : ‖freqToEuc m‖ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (2 : ℤ)
      · have hdb0 : dyadicBump ℓ (freqToEuc m) = 0 := by
          unfold dyadicBump
          simp only [show ¬(ℓ < -1) by omega, show ℓ ≠ -1 by omega, ↓reduceIte]
          refine phi_eq_zero_of_norm_le ?_
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
            inv_mul_le_iff₀ (zpow_pos zero_lt_two _)]
          have h2ℓ : (2 : ℝ) ^ (5 : ℤ) ≤ (2 : ℝ) ^ ℓ :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          norm_num at hm h2ℓ ⊢; linarith
        simp [hdb0]
      · push Not at hm
        have hlow0 : dyadicLowBump 2 (freqToEuc m) = 0 := by
          unfold dyadicLowBump
          simp only [show ¬((2 : ℤ) ≤ -1) by omega, ↓reduceIte]
          refine chi_eq_zero_of_norm_ge ?_
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
            le_inv_mul_iff₀ (zpow_pos zero_lt_two _)]
          norm_num at hm ⊢; linarith
        simp [hlow0]
    have hfun : lpBlockFun ℓ (smoothToDist n (lpLowSmooth 2 u)) = 0 := by
      unfold lpBlockFun; rw [hsp, smoothPeriodic_onTorus_zero]
    rw [hfun, eLpNorm_zero]
  have hS2_le : eLpNorm (lpLowSmooth 2 u).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal C_lo * besovNorm s p q u := by
    have hsum_on : ((lpLowSmooth 2 u).onTorus : Torus n → ℂ) =
        fun t => ∑ j ∈ S_lo, lpBlockFun j u t := by
      ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, lpLowSmooth_eq_sum 2,
        SmoothPeriodic.onTorus_torusMk, finset_sum_apply_smooth]
      exact Finset.sum_congr rfl fun j _ => (SmoothPeriodic.onTorus_torusMk _ _).symm
    rw [hsum_on]
    refine (eLpNorm_finset_sum_le hp _ _).trans ?_
    have hterm : ∀ j ∈ S_lo, eLpNorm (lpBlockFun j u) p (torusMeasure n) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) * besovNorm s p q u := fun j hj => by
      have hj1 : -1 ≤ j := (Finset.mem_Ico.mp hj).1
      have h1 := dyadicWeight_mul_le_besovSeqNorm (s := s) hq
        (fun i => eLpNorm (lpBlockFun i u) p (torusMeasure n)) j
      rw [dyadicWeight_of_ge hj1] at h1
      have hcancel : ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
        have : -(j : ℝ) * s + (j : ℝ) * s = 0 := by ring
        rw [this, Real.rpow_zero, ENNReal.ofReal_one]
      calc eLpNorm (lpBlockFun j u) p (torusMeasure n)
          = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
                eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) * besovNorm s p q u :=
            mul_le_mul_right h1 _
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  have h1q : besovNorm (s + τ) p q (smoothToDist n (lpLowSmooth 2 u)) ≤
      besovNorm (s + τ) p 1 (smoothToDist n (lpLowSmooth 2 u)) :=
    besovNorm_mono_q (s + τ) p le_rfl hq _
  refine h1q.trans ?_
  unfold besovNorm
  rw [besovSeqNorm_one]
  have htsum_eq : ∑' ℓ : ℤ,
      dyadicWeight (s + τ) ℓ *
        eLpNorm (lpBlockFun ℓ (smoothToDist n (lpLowSmooth 2 u))) p (torusMeasure n) =
      ∑ ℓ ∈ S_hi, dyadicWeight (s + τ) ℓ *
        eLpNorm (lpBlockFun ℓ (smoothToDist n (lpLowSmooth 2 u))) p (torusMeasure n) := by
    refine tsum_eq_sum fun ℓ hℓ => ?_
    simp only [S_hi, Finset.mem_Icc, not_and_or, not_le] at hℓ
    rcases hℓ with hlt | hgt
    · rw [dyadicWeight_of_lt hlt, zero_mul]
    · rw [hblock_zero ℓ hgt, mul_zero]
  change (∑' ℓ : ℤ, dyadicWeight (s + τ) ℓ *
      eLpNorm (lpBlockFun ℓ (smoothToDist n (lpLowSmooth 2 u))) p (torusMeasure n)) ≤ _
  rw [htsum_eq]
  have hterm : ∀ ℓ ∈ S_hi, dyadicWeight (s + τ) ℓ *
        eLpNorm (lpBlockFun ℓ (smoothToDist n (lpLowSmooth 2 u))) p (torusMeasure n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * (s + τ))) *
        (ENNReal.ofReal (lpUniformConst n) * (ENNReal.ofReal C_lo * besovNorm s p q u)) :=
    fun ℓ hℓ => by
      rw [dyadicWeight_of_ge (Finset.mem_Icc.mp hℓ).1]
      exact mul_le_mul_right
        ((eLpNorm_lpBlock_smooth_le hp ℓ (lpLowSmooth 2 u)).trans
          (mul_le_mul_right hS2_le _)) _
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hChi0,
    ← ENNReal.ofReal_mul (mul_nonneg hChi0 (lpUniformConst_nonneg n))]
  rfl

end BotgeAnalysis3Lean.Paradifferential
