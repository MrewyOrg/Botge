/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeTheoremLean.BotgeTheorem

/-!
# Single-Input Normalization: Wavelet Detail Boost and Perceptual `L²` Contrast

Formalizes two complementary single-input normalization operators accompanying the Botge Theorem:

* **Part A (`thm:botge-wavelet-boost`)**: Weighted multi-scale wavelet detail boost
  `waveletBoostOp = kerPerpProj + detailBoostOp` with bounded nonnegative scale weights
  `DetailWeight` (including explicit band-limited two-band witnesses `twoBandWeight`),
  self-adjointness, zero-weight recovery, sharp norm bounds
  `‖P₀^⊥ x‖ ≤ ‖𝒲_{ψ,w} x‖ ≤ (1 + W) ‖x‖`, weak scale-integral representation, and toroidal
  integration with `botgeComposeTorus` (`botgeBoostedComposeTorus`).
* **Part B (`thm:botge-contrast-norm`)**: Shadow-safe perceptual `L²` contrast normalization
  `perceptualNorm ω γ g μ y = contrastCurve ω g μ (darkLift γ y)` combining concave shadow lift
  `y ↦ y ^ γ` (`0 < γ ≤ 1`) with endpoint-anchored contrast expansion
  `y ↦ y + (g - 1) (y - μ) ω(y)` (`g ≥ 1`), including `sqrtSinWindow` and `sinWindow`,
  alpha-weighted `L²` variance expansion bounds `[V, g² V]`, and exact strict-monotonicity /
  unit-interval invariance for `sinWindow` under `(g - 1) π < 1`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
open Filter Topology MeasureTheory Set
open BotgeAnalysis3Lean.Core

namespace BotgeTheoremLean

/-! ### Part A: Weighted multi-scale wavelet detail boost -/

/-- A bounded nonnegative scale-dependent detail-boost weight `w : ℝ → ℝ` on `(0, ∞)`. -/
structure DetailWeight where
  /-- Scale weight function `w : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Strong measurability on `(0, ∞)`. -/
  aestronglyMeasurable : AEStronglyMeasurable toFun (volume.restrict (Ioi 0))
  /-- Nonnegativity on `(0, ∞)`. -/
  nonneg : ∀ t : ℝ, 0 < t → 0 ≤ toFun t
  /-- Uniform upper bound `W ≥ 0`. -/
  bound : ℝ
  /-- Nonnegativity of `bound`. -/
  bound_nonneg : 0 ≤ bound
  /-- Pointwise upper bound `w(t) ≤ W` on `(0, ∞)`. -/
  le_bound : ∀ t : ℝ, 0 < t → toFun t ≤ bound

/-- The identically zero detail weight (`W = 0`). -/
def DetailWeight.zero : DetailWeight where
  toFun _ := 0
  aestronglyMeasurable := aestronglyMeasurable_const
  nonneg _ _ := le_rfl
  bound := 0
  bound_nonneg := le_rfl
  le_bound _ _ := le_rfl

/-- Explicit two-band detail weight
`w(t) = ε₁ · 1_{[a₁, b₁]}(t) + ε₂ · 1_{[a₂, b₂]}(t)` with `ε₁, ε₂ ≥ 0`. -/
def twoBandWeight (ε₁ ε₂ a₁ b₁ a₂ b₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) : DetailWeight where
  toFun t :=
    (Icc a₁ b₁).indicator (fun _ => ε₁) t + (Icc a₂ b₂).indicator (fun _ => ε₂) t
  aestronglyMeasurable :=
    ((measurable_const.indicator measurableSet_Icc).add
      (measurable_const.indicator measurableSet_Icc)).aestronglyMeasurable
  nonneg t _ := add_nonneg
    (indicator_nonneg (fun _ _ => hε₁) t)
    (indicator_nonneg (fun _ _ => hε₂) t)
  bound := ε₁ + ε₂
  bound_nonneg := add_nonneg hε₁ hε₂
  le_bound t _ := add_le_add
    (by
      by_cases h : t ∈ Icc a₁ b₁
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h, hε₁])
    (by
      by_cases h : t ∈ Icc a₂ b₂
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h, hε₂])

/-- Spectral multiplier `m_{ψ,w}(r) = ∫₀^∞ t⁻¹ w(t) ‖ψ(t r)‖² dt` for `r > 0` (`0` otherwise). -/
def detailMultiplier (ψ : AdmissibleWavelet) (w : DetailWeight) (r : ℝ) : ℝ :=
  if 0 < r then ∫ t in Ioi (0 : ℝ), t⁻¹ * w.toFun t * ‖ψ.toFun (t * r)‖ ^ 2 else 0

/-- For `r > 0`, `t ↦ t⁻¹ ‖ψ(t r)‖²` is integrable on `(0, ∞)` with integral `C_ψ`. -/
private theorem integrableOn_scale_norm_sq (ψ : AdmissibleWavelet) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t⁻¹ * ‖ψ.toFun (t * r)‖ ^ 2) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖ψ.toFun (t * r)‖ ^ 2 = calderonConst ψ := by
  have hint_shift : Integrable (fun u : ℝ => ‖ψ.toFun (Real.exp u * r)‖ ^ 2) := by
    have heq : (fun u : ℝ => ‖ψ.toFun (Real.exp u * r)‖ ^ 2) =
        fun u : ℝ => ‖ψ.toFun (Real.exp (u + Real.log r))‖ ^ 2 := by
      funext u; rw [Real.exp_add, Real.exp_log hr]
    rw [heq]
    exact ψ.integrable_norm_sq_log.comp_add_right (Real.log r)
  have hint : IntegrableOn (fun t : ℝ => t⁻¹ * ‖ψ.toFun (t * r)‖ ^ 2) (Ioi 0) := by
    simpa [smul_eq_mul] using
      (integrableOn_Ioi_inv_smul_iff (fun t : ℝ => ‖ψ.toFun (t * r)‖ ^ 2)).mpr hint_shift
  have hval : ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖ψ.toFun (t * r)‖ ^ 2 = calderonConst ψ := by
    rw [integral_Ioi_inv_mul_eq_integral_exp]
    have heq : (fun u : ℝ => ‖ψ.toFun (Real.exp u * r)‖ ^ 2) =
        fun u : ℝ => ‖ψ.toFun (Real.exp (u + Real.log r))‖ ^ 2 := by
      funext u; rw [Real.exp_add, Real.exp_log hr]
    rw [heq, integral_add_right_eq_self (fun u : ℝ => ‖ψ.toFun (Real.exp u)‖ ^ 2),
      ← calderonConst_eq_log]
  exact ⟨hint, hval⟩

/-- Integrability of the weighted single-mode integrand for `r > 0`. -/
private theorem integrableOn_detail_integrand (ψ : AdmissibleWavelet) (w : DetailWeight)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t⁻¹ * w.toFun t * ‖ψ.toFun (t * r)‖ ^ 2) (Ioi 0) := by
  have hbase := (integrableOn_scale_norm_sq ψ hr).1
  have hmeas_psi : AEStronglyMeasurable
      (fun t : ℝ => ‖ψ.toFun (t * r)‖ ^ 2) (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun t : ℝ => ‖ψ.toFun (t * r)‖ ^ 2) (Ioi 0) :=
      ((ψ.continuousOn_pos.comp (continuous_id.mul continuous_const).continuousOn
        (fun t ht => mul_pos ht hr)).norm.pow 2)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => t⁻¹ * w.toFun t * ‖ψ.toFun (t * r)‖ ^ 2) (volume.restrict (Ioi 0)) :=
    (((continuousOn_inv₀.mono fun t ht => (mem_Ioi.mp ht).ne').aestronglyMeasurable
      measurableSet_Ioi).mul w.aestronglyMeasurable).mul hmeas_psi
  refine (hbase.const_mul w.bound).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hw0 : 0 ≤ w.toFun t := w.nonneg t ht0
  have hwle : w.toFun t ≤ w.bound := w.le_bound t ht0
  have hnn : 0 ≤ t⁻¹ * w.toFun t * ‖ψ.toFun (t * r)‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hre : t⁻¹ * w.toFun t * ‖ψ.toFun (t * r)‖ ^ 2 =
      w.toFun t * (t⁻¹ * ‖ψ.toFun (t * r)‖ ^ 2) := by ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right hwle (by positivity)

theorem detailMultiplier_nonneg (ψ : AdmissibleWavelet) (w : DetailWeight) (r : ℝ) :
    0 ≤ detailMultiplier ψ w r := by
  rw [detailMultiplier]
  split_ifs with hr
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht => by
      have ht0 : 0 < t := ht
      have hw0 : 0 ≤ w.toFun t := w.nonneg t ht0
      positivity
  · exact le_rfl

theorem detailMultiplier_le (ψ : AdmissibleWavelet) (w : DetailWeight) (r : ℝ) :
    detailMultiplier ψ w r ≤ w.bound * calderonConst ψ := by
  rw [detailMultiplier]
  split_ifs with hr
  · obtain ⟨hbase, hval⟩ := integrableOn_scale_norm_sq ψ hr
    calc ∫ t in Ioi (0 : ℝ), t⁻¹ * w.toFun t * ‖ψ.toFun (t * r)‖ ^ 2
        ≤ ∫ t in Ioi (0 : ℝ), w.bound * (t⁻¹ * ‖ψ.toFun (t * r)‖ ^ 2) := by
          refine setIntegral_mono_on (integrableOn_detail_integrand ψ w hr)
            (hbase.const_mul w.bound) measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := ht
          have hre : t⁻¹ * w.toFun t * ‖ψ.toFun (t * r)‖ ^ 2 =
              w.toFun t * (t⁻¹ * ‖ψ.toFun (t * r)‖ ^ 2) := by ring
          rw [hre]
          exact mul_le_mul_of_nonneg_right (w.le_bound t ht0) (by positivity)
      _ = w.bound * ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖ψ.toFun (t * r)‖ ^ 2 := integral_const_mul _ _
      _ = w.bound * calderonConst ψ := by rw [hval]
  · exact mul_nonneg w.bound_nonneg (calderonConst_pos ψ).le

theorem detailMultiplier_zero (ψ : AdmissibleWavelet) (r : ℝ) :
    detailMultiplier ψ DetailWeight.zero r = 0 := by
  simp [detailMultiplier, DetailWeight.zero]

section AbstractBoost

variable {ι H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded self-adjoint detail-boost operator `𝒟_{ψ,w}` diagonal in `b`. -/
def detailBoostOp (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (w : DetailWeight) : H →L[ℂ] H :=
  diagOp b (fun j => (detailMultiplier ψ w (lam j) : ℂ))
    (w.bound * calderonConst ψ)
    (mul_nonneg w.bound_nonneg (calderonConst_pos ψ).le)
    (fun j => by
      rw [Complex.norm_real, Real.norm_of_nonneg (detailMultiplier_nonneg ψ w (lam j))]
      exact detailMultiplier_le ψ w (lam j))

/-- Full boosted wavelet operator `𝒲_{ψ,w} = P₀^⊥ + 𝒟_{ψ,w}`. -/
def waveletBoostOp (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (w : DetailWeight) : H →L[ℂ] H :=
  kerPerpProj b lam + detailBoostOp b lam ψ w

theorem detailBoostOp_adjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (w : DetailWeight) :
    (detailBoostOp b lam ψ w).adjoint = detailBoostOp b lam ψ w := by
  rw [detailBoostOp, diagOp_adjoint]
  ext u; apply b.repr.injective; ext j
  simp [diagOp_repr]

theorem waveletBoostOp_adjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (w : DetailWeight) :
    (waveletBoostOp b lam ψ w).adjoint = waveletBoostOp b lam ψ w := by
  rw [waveletBoostOp, map_add, kerPerpProj_adjoint, detailBoostOp_adjoint]

omit [CompleteSpace H] in
theorem detailBoostOp_zero (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet) :
    detailBoostOp b lam ψ DetailWeight.zero = 0 := by
  ext u; apply b.repr.injective; ext j
  simp [detailBoostOp, diagOp_repr, detailMultiplier_zero]

omit [CompleteSpace H] in
theorem waveletBoostOp_zero (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet) :
    waveletBoostOp b lam ψ DetailWeight.zero = kerPerpProj b lam := by
  rw [waveletBoostOp, detailBoostOp_zero, add_zero]

omit [CompleteSpace H] in
/-- Sharp Hilbert-space norm bounds for a unit-energy wavelet:
`‖P₀^⊥ x‖ ≤ ‖𝒲_{ψ,w} x‖ ≤ (1 + W) ‖x‖`. -/
theorem waveletBoostOp_norm_bounds (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : UnitWavelet) (w : DetailWeight) (x : H) :
    ‖kerPerpProj b lam x‖ ≤ ‖waveletBoostOp b lam ψ.toAdmissibleWavelet w x‖ ∧
      ‖waveletBoostOp b lam ψ.toAdmissibleWavelet w x‖ ≤ (1 + w.bound) * ‖x‖ := by
  have hrepr : ∀ j, b.repr (waveletBoostOp b lam ψ.toAdmissibleWavelet w x) j =
      ((if lam j = 0 then (0 : ℝ) else 1 + detailMultiplier ψ.toAdmissibleWavelet w (lam j)) : ℂ) *
        b.repr x j := by
    intro j
    rw [waveletBoostOp, add_apply, map_add, lp.coeFn_add, Pi.add_apply,
      kerPerpProj, detailBoostOp, diagOp_repr, diagOp_repr, ← add_mul]
    congr 1
    by_cases hj : lam j = 0
    · simp [hj, detailMultiplier]
    · simp [hj]
  have hlow_sq : ‖kerPerpProj b lam x‖ ^ 2 ≤
      ‖waveletBoostOp b lam ψ.toAdmissibleWavelet w x‖ ^ 2 := by
    rw [norm_sq_eq_tsum_repr b, norm_sq_eq_tsum_repr b]
    refine Summable.tsum_le_tsum (fun j => ?_)
      (summable_norm_sq_repr b _) (summable_norm_sq_repr b _)
    rw [kerPerpProj, diagOp_repr, hrepr j, norm_mul, norm_mul, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hj : lam j = 0
    · simp [hj]
    · have hm := detailMultiplier_nonneg ψ.toAdmissibleWavelet w (lam j)
      simp only [hj, ite_false, norm_one, one_pow]
      rw [show (1 : ℂ) + (detailMultiplier ψ.toAdmissibleWavelet w (lam j) : ℂ) =
          ((1 + detailMultiplier ψ.toAdmissibleWavelet w (lam j) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real,
        Real.norm_of_nonneg (by
          linarith : 0 ≤ 1 + detailMultiplier ψ.toAdmissibleWavelet w (lam j))]
      nlinarith
  have hhigh_sq : ‖waveletBoostOp b lam ψ.toAdmissibleWavelet w x‖ ^ 2 ≤
      ((1 + w.bound) * ‖x‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_tsum_repr b, norm_sq_eq_tsum_repr b, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j => ?_)
      (summable_norm_sq_repr b _) ((summable_norm_sq_repr b x).mul_left ((1 + w.bound) ^ 2))
    rw [hrepr j, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hj : lam j = 0
    · simp only [hj, ite_true, Complex.ofReal_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity [w.bound_nonneg]
    · have hm0 := detailMultiplier_nonneg ψ.toAdmissibleWavelet w (lam j)
      have hmle := detailMultiplier_le ψ.toAdmissibleWavelet w (lam j)
      rw [ψ.unit_energy, mul_one] at hmle
      simp only [hj, ite_false]
      rw [show (1 : ℂ) + (detailMultiplier ψ.toAdmissibleWavelet w (lam j) : ℂ) =
          ((1 + detailMultiplier ψ.toAdmissibleWavelet w (lam j) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real,
        Real.norm_of_nonneg (by
          linarith : 0 ≤ 1 + detailMultiplier ψ.toAdmissibleWavelet w (lam j))]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have _ := hlam
  exact ⟨le_of_sq_le_sq hlow_sq (norm_nonneg _),
    le_of_sq_le_sq hhigh_sq (mul_nonneg (by linarith [w.bound_nonneg]) (norm_nonneg x))⟩

omit [CompleteSpace H] in
/-- Diagonal weighted energy identity:
`∫₀^∞ t⁻¹ w(t) ‖ψ(tL) x‖² dt = ⟪x, 𝒟_{ψ,w} x⟫_ℂ`. -/
theorem detailBoostOp_energy_identity (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (w : DetailWeight) (x : H) :
    IntegrableOn (fun t : ℝ => t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2 =
        (⟪x, detailBoostOp b lam ψ w x⟫_ℂ).re := by
  have hbase := (calderon_energy_identity b lam hlam ψ x).1
  have hmeas_psi : AEStronglyMeasurable
      (fun t : ℝ => ‖psiOp b lam ψ t x‖ ^ 2) (volume.restrict (Ioi 0)) :=
    ((continuousOn_psiOp_apply b lam ψ x).norm.pow 2).aestronglyMeasurable measurableSet_Ioi
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2) (volume.restrict (Ioi 0)) :=
    (((continuousOn_inv₀.mono fun t ht => (mem_Ioi.mp ht).ne').aestronglyMeasurable
      measurableSet_Ioi).mul w.aestronglyMeasurable).mul hmeas_psi
  have hint : IntegrableOn
      (fun t : ℝ => t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2) (Ioi 0) := by
    refine (hbase.const_mul w.bound).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hw0 : 0 ≤ w.toFun t := w.nonneg t ht0
    have hwle : w.toFun t ≤ w.bound := w.le_bound t ht0
    have hnn : 0 ≤ t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    calc t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2
        = w.toFun t * (t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2) := by ring
      _ ≤ w.bound * (t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hwle (by positivity)
  let S : Set ι := {j : ι | b.repr x j ≠ 0}
  have hS_cnt : S.Countable := (summable_norm_sq_repr b x).countable_support.mono fun j hj => by
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero] at hj ⊢
    exact hj
  have hmeas_j : ∀ j : ι,
      AEMeasurable (fun t : ℝ =>
        ENNReal.ofReal (t⁻¹ * w.toFun t * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2))
        (volume.restrict (Ioi 0)) := by
    intro j
    have h1 : ContinuousOn (fun t : ℝ => b.repr (psiOp b lam ψ t x) j) (Ioi 0) :=
      ((lp.evalCLM ℂ (fun _ : ι => ℂ) 2 j).continuous.comp_continuousOn
        (b.repr.continuous.comp_continuousOn (continuousOn_psiOp_apply b lam ψ x)))
    exact ((((continuousOn_inv₀.mono fun t ht => (mem_Ioi.mp ht).ne').aestronglyMeasurable
      measurableSet_Ioi).mul w.aestronglyMeasurable).mul
      ((h1.norm.pow 2).aestronglyMeasurable measurableSet_Ioi)).aemeasurable.ennreal_ofReal
  have hlint_j : ∀ j : ι,
      ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t⁻¹ * w.toFun t * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) =
        ENNReal.ofReal (detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2) := by
    intro j
    by_cases hj : 0 < lam j
    · have hpt : ∀ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t⁻¹ * w.toFun t * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) =
            ENNReal.ofReal (t⁻¹ * w.toFun t * ‖ψ.toFun (t * lam j)‖ ^ 2) *
              ENNReal.ofReal (‖b.repr x j‖ ^ 2) := fun t ht => by
        have ht0 : 0 < t := ht
        have hw0 : 0 ≤ w.toFun t := w.nonneg t ht0
        simp only [psiOp, diagOp_repr, ht0, hj, and_self, ite_true, norm_mul, mul_pow]
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_mul_const'' _ (by
        have h1 : ContinuousOn (fun t : ℝ => ‖ψ.toFun (t * lam j)‖ ^ 2) (Ioi 0) :=
          ((ψ.continuousOn_pos.comp (continuous_id.mul continuous_const).continuousOn
            (fun t ht => mul_pos ht hj)).norm.pow 2)
        exact ((((continuousOn_inv₀.mono fun t ht => (mem_Ioi.mp ht).ne').aestronglyMeasurable
          measurableSet_Ioi).mul w.aestronglyMeasurable).mul
          (h1.aestronglyMeasurable measurableSet_Ioi)).aemeasurable.ennreal_ofReal)]
      have hdm := (ofReal_integral_eq_lintegral_ofReal (integrableOn_detail_integrand ψ w hj)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := ht
          have hw0 : 0 ≤ w.toFun t := w.nonneg t ht0
          positivity)).symm
      rw [hdm, ← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioi fun t ht => by
        have ht0 : 0 < t := ht
        have hw0 : 0 ≤ w.toFun t := w.nonneg t ht0
        positivity), detailMultiplier, ite_eq_left hj]
    · have hlam0 : lam j = 0 := le_antisymm (not_lt.mp hj) (hlam j)
      have hcongr : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t⁻¹ * w.toFun t * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) =
          ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t _ => by
          simp [psiOp, diagOp_repr, hlam0]
      rw [hcongr, lintegral_zero, detailMultiplier, ite_eq_right hj, zero_mul, ENNReal.ofReal_zero]
  have htsum_eq : ∫ t in Ioi (0 : ℝ), t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2 =
      ∑' j : ι, detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2 := by
    have hsum_rhs : Summable (fun j : ι => detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2) :=
      Summable.of_nonneg_of_le
        (fun j => mul_nonneg (detailMultiplier_nonneg ψ w (lam j)) (sq_nonneg _))
        (fun j => mul_le_mul_of_nonneg_right (detailMultiplier_le ψ w (lam j)) (sq_nonneg _))
        ((summable_norm_sq_repr b x).mul_left (w.bound * calderonConst ψ))
    have hlint : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2) =
        ENNReal.ofReal (∑' j : ι, detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2) := by
      have hpt : ∀ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2) =
            ∑' j : S, ENNReal.ofReal (t⁻¹ * w.toFun t * ‖b.repr (psiOp b lam ψ t x) j.1‖ ^ 2) := by
        intro t ht
        have ht0 : 0 < t := ht
        have hw0 : 0 ≤ w.toFun t := w.nonneg t ht0
        have hs : Summable (fun j : ι => t⁻¹ * w.toFun t * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) :=
          (summable_norm_sq_repr b (psiOp b lam ψ t x)).mul_left (t⁻¹ * w.toFun t)
        have hsupp : Function.support
            (fun j : ι => t⁻¹ * w.toFun t * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) ⊆ S := by
          intro j hj
          by_contra hnot
          have hz : b.repr x j = 0 := by simpa [S] using hnot
          simp [psiOp, diagOp_repr, hz] at hj
        rw [norm_sq_eq_tsum_repr b, ← tsum_mul_left,
          ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
        exact (tsum_subtype_eq_of_support_subset
          (f := fun j : ι => ENNReal.ofReal (t⁻¹ * w.toFun t *
            ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2))
          (by
            intro j hj
            refine hsupp (fun h0 => hj ?_)
            simp [h0])).symm
      have : Countable S := hS_cnt.to_subtype
      rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
        lintegral_tsum (fun j : S => hmeas_j j.1)]
      simp_rw [hlint_j]
      rw [tsum_subtype_eq_of_support_subset
        (f := fun j : ι => ENNReal.ofReal (detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2))
        (by
          intro j hj
          by_contra hnot
          have hz : b.repr x j = 0 := by simpa [S] using hnot
          exact hj (by simp [hz])),
        ← ENNReal.ofReal_tsum_of_nonneg
          (fun j => mul_nonneg (detailMultiplier_nonneg ψ w (lam j)) (sq_nonneg _)) hsum_rhs]
    have hL_nn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hw0 : 0 ≤ w.toFun t := w.nonneg t ht0
      positivity
    have hR_nn : 0 ≤ ∑' j : ι, detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2 :=
      tsum_nonneg fun j => mul_nonneg (detailMultiplier_nonneg ψ w (lam j)) (sq_nonneg _)
    have h1 := ofReal_integral_eq_lintegral_ofReal hint hL_nn
    rw [hlint] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hL_nn) hR_nn).mp h1
  have hinner_eq : (⟪x, detailBoostOp b lam ψ w x⟫_ℂ).re =
      ∑' j : ι, detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2 := by
    have hC : ⟪x, detailBoostOp b lam ψ w x⟫_ℂ =
        ∑' j : ι, ((detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
      congr 1; funext j
      rw [detailBoostOp, diagOp_repr, RCLike.inner_apply]
      calc (detailMultiplier ψ w (lam j) : ℂ) * b.repr x j * conj (b.repr x j)
          = (detailMultiplier ψ w (lam j) : ℂ) * (b.repr x j * conj (b.repr x j)) := by ring
        _ = (detailMultiplier ψ w (lam j) : ℂ) * ((‖b.repr x j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hsum_rhs : Summable (fun j : ι => detailMultiplier ψ w (lam j) * ‖b.repr x j‖ ^ 2) :=
      Summable.of_nonneg_of_le
        (fun j => mul_nonneg (detailMultiplier_nonneg ψ w (lam j)) (sq_nonneg _))
        (fun j => mul_le_mul_of_nonneg_right (detailMultiplier_le ψ w (lam j)) (sq_nonneg _))
        ((summable_norm_sq_repr b x).mul_left (w.bound * calderonConst ψ))
    rw [hC, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact ⟨hint, htsum_eq.trans hinner_eq.symm⟩

omit [CompleteSpace H] in
/-- Integrability of the weighted weak integrand on `(0, ∞)`. -/
private theorem integrableOn_detail_weak (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (w : DetailWeight) (u v : H) :
    IntegrableOn
      (fun t : ℝ => (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t u, psiOp b lam ψ t v⟫_ℂ) (Ioi 0) := by
  have hu := (calderon_energy_identity b lam hlam ψ u).1
  have hv := (calderon_energy_identity b lam hlam ψ v).1
  have hmeas_in : AEStronglyMeasurable
      (fun t : ℝ => ⟪psiOp b lam ψ t u, psiOp b lam ψ t v⟫_ℂ) (volume.restrict (Ioi 0)) :=
    ((continuousOn_psiOp_apply b lam ψ u).inner
      (continuousOn_psiOp_apply b lam ψ v)).aestronglyMeasurable measurableSet_Ioi
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t u, psiOp b lam ψ t v⟫_ℂ)
      (volume.restrict (Ioi 0)) :=
    (((continuousOn_inv₀.mono fun t ht => (mem_Ioi.mp ht).ne').aestronglyMeasurable
      measurableSet_Ioi).mul w.aestronglyMeasurable).smul hmeas_in
  refine (((hu.add hv).const_mul (w.bound / 2))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hw0 : 0 ≤ w.toFun t := w.nonneg t ht0
  have hwle : w.toFun t ≤ w.bound := w.le_bound t ht0
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc t⁻¹ * w.toFun t * ‖⟪psiOp b lam ψ t u, psiOp b lam ψ t v⟫_ℂ‖
      ≤ t⁻¹ * w.toFun t * (‖psiOp b lam ψ t u‖ * ‖psiOp b lam ψ t v‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
    _ ≤ t⁻¹ * w.bound * ((‖psiOp b lam ψ t u‖ ^ 2 + ‖psiOp b lam ψ t v‖ ^ 2) / 2) := by
        have hamgm : ‖psiOp b lam ψ t u‖ * ‖psiOp b lam ψ t v‖ ≤
            (‖psiOp b lam ψ t u‖ ^ 2 + ‖psiOp b lam ψ t v‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖psiOp b lam ψ t u‖ - ‖psiOp b lam ψ t v‖)]
        have h1 : t⁻¹ * w.toFun t ≤ t⁻¹ * w.bound :=
          mul_le_mul_of_nonneg_left hwle (inv_nonneg.mpr ht0.le)
        exact mul_le_mul h1 hamgm (by positivity) (by positivity [w.bound_nonneg])
    _ = w.bound / 2 * (t⁻¹ * ‖psiOp b lam ψ t u‖ ^ 2 + t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2) := by ring

/-- Weak scale-integral identity for the detail-boost operator by complex polarization. -/
theorem detailBoostOp_weak_integral (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (w : DetailWeight) (u v : H) :
    ∫ t in Ioi (0 : ℝ), (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t u, psiOp b lam ψ t v⟫_ℂ =
      ⟪u, detailBoostOp b lam ψ w v⟫_ℂ := by
  let D := detailBoostOp b lam ψ w
  have hdiag : ∀ x : H,
      ∫ t in Ioi (0 : ℝ), (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t x, psiOp b lam ψ t x⟫_ℂ =
        ⟪x, D x⟫_ℂ := by
    intro x
    have ⟨hint, hre⟩ := detailBoostOp_energy_identity b lam hlam ψ w x
    have hL : ∫ t in Ioi (0 : ℝ),
        (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t x, psiOp b lam ψ t x⟫_ℂ =
        ((∫ t in Ioi (0 : ℝ), t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2 : ℝ) : ℂ) := by
      have hpt : ∀ t : ℝ,
          (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t x, psiOp b lam ψ t x⟫_ℂ =
            ((t⁻¹ * w.toFun t * ‖psiOp b lam ψ t x‖ ^ 2 : ℝ) : ℂ) := fun t => by
        rw [inner_self_eq_norm_sq_to_K, Complex.real_smul]
        push_cast; rfl
      simp_rw [hpt]
      exact (Complex.ofRealCLM.integral_comp_comm hint)
    have him : (⟪x, D x⟫_ℂ).im = 0 := by
      have hself : conj ⟪x, D x⟫_ℂ = ⟪x, D x⟫_ℂ := by
        calc conj ⟪x, D x⟫_ℂ = ⟪D x, x⟫_ℂ := inner_conj_symm _ _
          _ = ⟪x, D.adjoint x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right D x x).symm
          _ = ⟪x, D x⟫_ℂ := by rw [detailBoostOp_adjoint]
      exact Complex.conj_eq_iff_im.mp hself
    apply Complex.ext
    · rw [hL, Complex.ofReal_re, hre]
    · rw [hL, Complex.ofReal_im, him]
  have hpol_in : ∀ (x y : H),
      4 * ⟪x, y⟫_ℂ =
        ⟪x + y, x + y⟫_ℂ - ⟪x - y, x - y⟫_ℂ -
        Complex.I * ⟪x + Complex.I • y, x + Complex.I • y⟫_ℂ +
        Complex.I * ⟪x - Complex.I • y, x - Complex.I • y⟫_ℂ := by
    intro x y
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hpol_D : 4 * ⟪u, D v⟫_ℂ =
      ⟪u + v, D (u + v)⟫_ℂ - ⟪u - v, D (u - v)⟫_ℂ -
      Complex.I * ⟪u + Complex.I • v, D (u + Complex.I • v)⟫_ℂ +
      Complex.I * ⟪u - Complex.I • v, D (u - Complex.I • v)⟫_ℂ := by
    have h1 : ⟪v, D u⟫_ℂ = ⟪D v, u⟫_ℂ := by
      calc ⟪v, D u⟫_ℂ = ⟪D.adjoint v, u⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left D u v).symm
        _ = ⟪D v, u⟫_ℂ := by rw [detailBoostOp_adjoint]
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hi1 := integrableOn_detail_weak b lam hlam ψ w (u + v) (u + v)
  have hi2 := integrableOn_detail_weak b lam hlam ψ w (u - v) (u - v)
  have hi3 := integrableOn_detail_weak b lam hlam ψ w (u + Complex.I • v) (u + Complex.I • v)
  have hi4 := integrableOn_detail_weak b lam hlam ψ w (u - Complex.I • v) (u - Complex.I • v)
  have h4 : 4 * ∫ t in Ioi (0 : ℝ),
        (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t u, psiOp b lam ψ t v⟫_ℂ =
      4 * ⟪u, D v⟫_ℂ := by
    let f1 : ℝ → ℂ := fun t =>
      (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t (u + v), psiOp b lam ψ t (u + v)⟫_ℂ
    let f2 : ℝ → ℂ := fun t =>
      (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t (u - v), psiOp b lam ψ t (u - v)⟫_ℂ
    let f3 : ℝ → ℂ := fun t =>
      (t⁻¹ * w.toFun t) •
        ⟪psiOp b lam ψ t (u + Complex.I • v), psiOp b lam ψ t (u + Complex.I • v)⟫_ℂ
    let f4 : ℝ → ℂ := fun t =>
      (t⁻¹ * w.toFun t) •
        ⟪psiOp b lam ψ t (u - Complex.I • v), psiOp b lam ψ t (u - Complex.I • v)⟫_ℂ
    have h12 : (∫ t in Ioi (0 : ℝ), f1 t) - (∫ t in Ioi (0 : ℝ), f2 t) =
        ∫ t in Ioi (0 : ℝ), (f1 t - f2 t) := (integral_sub hi1 hi2).symm
    have h3 : Complex.I * (∫ t in Ioi (0 : ℝ), f3 t) =
        ∫ t in Ioi (0 : ℝ), (Complex.I * f3 t) := (integral_const_mul _ _).symm
    have h4' : Complex.I * (∫ t in Ioi (0 : ℝ), f4 t) =
        ∫ t in Ioi (0 : ℝ), (Complex.I * f4 t) := (integral_const_mul _ _).symm
    have h123 : (∫ t in Ioi (0 : ℝ), (f1 t - f2 t)) -
        (∫ t in Ioi (0 : ℝ), (Complex.I * f3 t)) =
        ∫ t in Ioi (0 : ℝ), ((f1 t - f2 t) - Complex.I * f3 t) :=
      (integral_sub (hi1.sub hi2) (hi3.const_mul Complex.I)).symm
    have h1234 : (∫ t in Ioi (0 : ℝ), ((f1 t - f2 t) - Complex.I * f3 t)) +
        (∫ t in Ioi (0 : ℝ), (Complex.I * f4 t)) =
        ∫ t in Ioi (0 : ℝ), (((f1 t - f2 t) - Complex.I * f3 t) + Complex.I * f4 t) :=
      (integral_add ((hi1.sub hi2).sub (hi3.const_mul Complex.I)) (hi4.const_mul Complex.I)).symm
    rw [← integral_const_mul, hpol_D, ← hdiag (u + v), ← hdiag (u - v),
      ← hdiag (u + Complex.I • v), ← hdiag (u - Complex.I • v)]
    change ∫ t in Ioi (0 : ℝ),
        4 * (t⁻¹ * w.toFun t) • ⟪psiOp b lam ψ t u, psiOp b lam ψ t v⟫_ℂ =
      (((∫ t in Ioi (0 : ℝ), f1 t) - (∫ t in Ioi (0 : ℝ), f2 t)) -
        Complex.I * (∫ t in Ioi (0 : ℝ), f3 t)) +
      Complex.I * (∫ t in Ioi (0 : ℝ), f4 t)
    rw [h12, h3, h4', h123, h1234]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have h := hpol_in (psiOp b lam ψ t u) (psiOp b lam ψ t v)
    dsimp only [f1, f2, f3, f4]
    simp only [map_add, map_sub, map_smul, Complex.real_smul] at h ⊢
    linear_combination ((t⁻¹ * w.toFun t : ℝ) : ℂ) * h
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- Weak scale-integral representation of `𝒲_{ψ,w} = P₀^⊥ + 𝒟_{ψ,w}` for a unit-energy wavelet:
`∫₀^∞ t⁻¹ (1 + w(t)) ⟪ψ(tL) u, ψ(tL) v⟫ dt = ⟪u, 𝒲_{ψ,w} v⟫`. -/
theorem waveletBoostOp_weak_integral (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : UnitWavelet) (w : DetailWeight) (u v : H) :
    ∫ t in Ioi (0 : ℝ),
        (t⁻¹ * (1 + w.toFun t)) •
          ⟪psiOp b lam ψ.toAdmissibleWavelet t u, psiOp b lam ψ.toAdmissibleWavelet t v⟫_ℂ =
      ⟪u, waveletBoostOp b lam ψ.toAdmissibleWavelet w v⟫_ℂ := by
  have h1 := (calderon_scale_integrable_and_bound b lam hlam ψ.toAdmissibleWavelet
    (ContinuousLinearMap.id ℂ H) u v measurableSet_Ioi Subset.rfl).1
  have h2 := integrableOn_detail_weak b lam hlam ψ.toAdmissibleWavelet w u v
  have hpt : (fun t : ℝ => (t⁻¹ * (1 + w.toFun t)) •
      ⟪psiOp b lam ψ.toAdmissibleWavelet t u, psiOp b lam ψ.toAdmissibleWavelet t v⟫_ℂ) =
      fun t : ℝ =>
        t⁻¹ • ⟪psiOp b lam ψ.toAdmissibleWavelet t u,
          (ContinuousLinearMap.id ℂ H) (psiOp b lam ψ.toAdmissibleWavelet t v)⟫_ℂ +
        (t⁻¹ * w.toFun t) •
          ⟪psiOp b lam ψ.toAdmissibleWavelet t u, psiOp b lam ψ.toAdmissibleWavelet t v⟫_ℂ := by
    funext t
    simp only [ContinuousLinearMap.id_apply, Complex.real_smul]
    push_cast; ring
  have hcal : ∫ t in Ioi (0 : ℝ),
      t⁻¹ • ⟪psiOp b lam ψ.toAdmissibleWavelet t u,
        (ContinuousLinearMap.id ℂ H) (psiOp b lam ψ.toAdmissibleWavelet t v)⟫_ℂ =
      ⟪u, kerPerpProj b lam v⟫_ℂ := by
    have h := calderon_weak_duality b lam hlam ψ.toAdmissibleWavelet
      (ContinuousLinearMap.id ℂ H) u v
    simpa [ψ.unit_energy, calderonChannel_id b lam hlam ψ.toAdmissibleWavelet] using h
  rw [hpt, integral_add h1 h2, hcal,
    detailBoostOp_weak_integral b lam hlam ψ.toAdmissibleWavelet w u v,
    waveletBoostOp, add_apply, inner_add_right]

end AbstractBoost

/-! ### Toroidal specialization & boosted Botge compositing -/

/-- Toroidal wavelet detail-boost operator `𝒲_{ψ,w}` on `L²(𝕋ⁿ, ℂ)`. -/
def waveletBoostTorus {n : ℕ} (ψ : AdmissibleWavelet) (w : DetailWeight) :
    TorusL2 n →L[ℂ] TorusL2 n :=
  waveletBoostOp (torusFourierBasis n) torusFreqNorm ψ w

/-- Boosted multi-scale Botge compositing `ℬ_{ψ,w}^{α_o}(b, o) = 𝒲_{ψ,w} (ℬ_ψ^{α_o}(b, o))`. -/
def botgeBoostedComposeTorus {n : ℕ} (ψ : UnitWavelet) (w : DetailWeight)
    (α : OpacityMask n) (b o : TorusL2 n) : TorusL2 n :=
  waveletBoostTorus ψ.toAdmissibleWavelet w (botgeComposeTorus ψ.toAdmissibleWavelet α b o)

theorem botgeBoostedComposeTorus_zero_weight {n : ℕ} (ψ : UnitWavelet)
    (α : OpacityMask n) (b o : TorusL2 n) :
    botgeBoostedComposeTorus ψ DetailWeight.zero α b o =
      botgeComposeTorus ψ.toAdmissibleWavelet α b o := by
  rw [botgeBoostedComposeTorus, waveletBoostTorus, waveletBoostOp_zero]
  change kerPerpProj (torusFourierBasis n) torusFreqNorm
      (botgeCompose (torusFourierBasis n) torusFreqNorm ψ.toAdmissibleWavelet (maskMulOp α) b o) =
    botgeCompose (torusFourierBasis n) torusFreqNorm ψ.toAdmissibleWavelet (maskMulOp α) b o
  rw [botgeCompose_eq_base_add_diff _ _ torusFreqNorm_nonneg, map_add,
    show kerPerpProj (torusFourierBasis n) torusFreqNorm
        (kerPerpProj (torusFourierBasis n) torusFreqNorm b) =
        kerPerpProj (torusFourierBasis n) torusFreqNorm b by
      simpa [ContinuousLinearMap.comp_apply] using
        congrFun (congrArg DFunLike.coe
          (kerPerpProj_idem (torusFourierBasis n) torusFreqNorm)) b]
  congr 1
  have hfix : (kerPerpProj (torusFourierBasis n) torusFreqNorm).comp
      (calderonChannel (torusFourierBasis n) torusFreqNorm ψ.toAdmissibleWavelet (maskMulOp α)) =
      calderonChannel (torusFourierBasis n) torusFreqNorm ψ.toAdmissibleWavelet (maskMulOp α) := by
    refine ContinuousLinearMap.ext fun v => ?_
    apply (torusFourierBasis n).repr.injective; ext k
    simp only [ContinuousLinearMap.comp_apply, kerPerpProj, diagOp_repr]
    by_cases hk : torusFreqNorm k = 0
    · simp only [hk, ite_true, zero_mul]
      have h0 : ⟪torusFourierBasis n k,
          calderonChannel (torusFourierBasis n) torusFreqNorm
            ψ.toAdmissibleWavelet (maskMulOp α) v⟫_ℂ = 0 := by
        rw [calderonChannel_apply]
        have hcomm := ContinuousLinearMap.integral_comp_comm
          (innerSL ℂ (torusFourierBasis n k))
          (integrable_mellin_conjugate (torusFourierBasis n) torusFreqNorm
            ψ.toAdmissibleWavelet (maskMulOp α) v)
        change innerSL ℂ (torusFourierBasis n k) _ = 0
        refine hcomm.symm.trans ?_
        refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
        change ⟪torusFourierBasis n k, mellinDensity _ ω •
          imagPowOp _ _ ω (maskMulOp α (imagPowOp _ _ (-ω) v))⟫_ℂ = 0
        rw [← algebraMap_smul ℂ (mellinDensity ψ.toAdmissibleWavelet ω),
          inner_smul_right,
          ← ContinuousLinearMap.adjoint_inner_left (imagPowOp _ _ ω),
          imagPowOp_adjoint]
        have hz : imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) (torusFourierBasis n k) =
            0 := by
          apply (torusFourierBasis n).repr.injective; ext j
          rw [imagPowOp, diagOp_repr, (torusFourierBasis n).repr_self, map_zero, lp.coeFn_zero,
            Pi.zero_apply]
          by_cases hjk : j = k
          · subst hjk; simp [hk]
          · simp [lp.single_apply, hjk]
        rw [hz, inner_zero_left, mul_zero]
      rw [← repr_eq_inner (torusFourierBasis n)] at h0
      exact h0.symm
    · simp [hk]
  exact congrFun (congrArg DFunLike.coe hfix) (o - b)

theorem botgeBoostedComposeTorus_zero_mask {n : ℕ} (ψ : UnitWavelet) (w : DetailWeight)
    (b o : TorusL2 n) :
    let α0 : OpacityMask n :=
      ⟨fun _ => 0, aestronglyMeasurable_const, Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩⟩
    botgeBoostedComposeTorus ψ w α0 b o = waveletBoostTorus ψ.toAdmissibleWavelet w b := by
  intro α0
  have hM0 : maskMulOp α0 = 0 := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    rw [zero_apply]
    filter_upwards [coeFn_maskMulOp α0 f, Lp.coeFn_zero ℂ 2 volume] with x hm hz
    rw [hm, hz]; simp [α0]
  rw [botgeBoostedComposeTorus, botgeComposeTorus, hM0,
    botgeCompose_zero_mask _ _ torusFreqNorm_nonneg, waveletBoostTorus]
  apply (torusFourierBasis n).repr.injective; ext k
  rw [waveletBoostOp, add_apply, add_apply,
    map_add, map_add, lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply,
    kerPerpProj, detailBoostOp, diagOp_repr, diagOp_repr, diagOp_repr, diagOp_repr]
  by_cases hk : torusFreqNorm k = 0 <;> simp [hk, detailMultiplier]

theorem botgeBoostedComposeTorus_swap {n : ℕ} (ψ : UnitWavelet) (w : DetailWeight)
    (α : OpacityMask n) (b o : TorusL2 n) :
    let αc : OpacityMask n :=
      ⟨fun x => 1 - α.toFun x, aestronglyMeasurable_const.sub α.aestronglyMeasurable,
        by filter_upwards [α.ae_mem_Icc] with x hx; exact ⟨by linarith, by linarith⟩⟩
    botgeBoostedComposeTorus ψ w α o b = botgeBoostedComposeTorus ψ w αc b o := by
  intro αc
  have hMc : maskMulOp αc = ContinuousLinearMap.id ℂ (TorusL2 n) - maskMulOp α := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    rw [sub_apply, ContinuousLinearMap.id_apply]
    filter_upwards [coeFn_maskMulOp αc f,
      Lp.coeFn_sub f (maskMulOp α f), coeFn_maskMulOp α f] with x hmc hsub hm
    rw [hmc, hsub, Pi.sub_apply, hm]
    simp only [αc]; push_cast; ring
  rw [botgeBoostedComposeTorus, botgeBoostedComposeTorus, botgeComposeTorus, botgeComposeTorus,
    hMc, botgeCompose_swap]

/-- Energy stability bound for boosted multi-scale compositing. -/
theorem botgeBoostedComposeTorus_energy_sq_le {n : ℕ} (ψ : UnitWavelet) (w : DetailWeight)
    (α : OpacityMask n) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h₀ : ∀ᵐ x ∂(volume : Measure (Torus n)), 1 - α.toFun x ≤ c₀)
    (h₁ : ∀ᵐ x ∂(volume : Measure (Torus n)), α.toFun x ≤ c₁)
    (b o : TorusL2 n) :
    ‖botgeBoostedComposeTorus ψ w α b o‖ ^ 2 ≤
      (1 + w.bound) ^ 2 * (c₀ * ‖b‖ ^ 2 + c₁ * ‖o‖ ^ 2) := by
  have hbnd := (waveletBoostOp_norm_bounds (torusFourierBasis n) torusFreqNorm
    torusFreqNorm_nonneg ψ w (botgeComposeTorus ψ.toAdmissibleWavelet α b o)).2
  have hsq : ‖botgeBoostedComposeTorus ψ w α b o‖ ^ 2 ≤
      (1 + w.bound) ^ 2 * ‖botgeComposeTorus ψ.toAdmissibleWavelet α b o‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hbnd 2
  exact hsq.trans (mul_le_mul_of_nonneg_left
    (botgeComposeTorus_energy_sq_le ψ.toAdmissibleWavelet α hc₀ hc₁ h₀ h₁ b o)
    (sq_nonneg _))

/-- Capstone theorem (`thm:botge-wavelet-boost`): weighted multi-scale wavelet detail boost. -/
theorem thm_botge_wavelet_boost (n : ℕ) (ψ : UnitWavelet) (w : DetailWeight)
    (α : OpacityMask n) :
    let hB := torusFourierBasis n
    let P := kerPerpProj hB torusFreqNorm
    let W := waveletBoostTorus ψ.toAdmissibleWavelet w
    -- (1) Self-adjointness & zero-weight recovery
    (W.adjoint = W ∧
      waveletBoostTorus ψ.toAdmissibleWavelet DetailWeight.zero = P ∧
      (∀ b o : TorusL2 n,
        botgeBoostedComposeTorus ψ DetailWeight.zero α b o =
          botgeComposeTorus ψ.toAdmissibleWavelet α b o)) ∧
    -- (2) Sharp Hilbert-space norm bounds
    (∀ x : TorusL2 n, ‖P x‖ ≤ ‖W x‖ ∧ ‖W x‖ ≤ (1 + w.bound) * ‖x‖) ∧
    -- (3) Weak scale-integral representation
    (∀ u v : TorusL2 n,
      ∫ t in Ioi (0 : ℝ),
          (t⁻¹ * (1 + w.toFun t)) •
            ⟪psiOp hB torusFreqNorm ψ.toAdmissibleWavelet t u,
              psiOp hB torusFreqNorm ψ.toAdmissibleWavelet t v⟫_ℂ =
        ⟪u, W v⟫_ℂ) ∧
    -- (4) Weighted multi-scale compositing stability & endpoint/swap laws
    ((∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 ≤ c₁ →
        (∀ᵐ x ∂(volume : Measure (Torus n)), 1 - α.toFun x ≤ c₀) →
        (∀ᵐ x ∂(volume : Measure (Torus n)), α.toFun x ≤ c₁) →
        ∀ b o : TorusL2 n,
          ‖botgeBoostedComposeTorus ψ w α b o‖ ^ 2 ≤
            (1 + w.bound) ^ 2 * (c₀ * ‖b‖ ^ 2 + c₁ * ‖o‖ ^ 2)) ∧
      (∀ b o : TorusL2 n,
        ‖botgeBoostedComposeTorus ψ w α b o‖ ^ 2 ≤
          (1 + w.bound) ^ 2 * (‖b‖ ^ 2 + ‖o‖ ^ 2))) ∧
    -- (5) Explicit two-band witness non-vacuity
    (∀ (ε₁ ε₂ a₁ b₁ a₂ b₂ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂),
      (twoBandWeight ε₁ ε₂ a₁ b₁ a₂ b₂ hε₁ hε₂).bound = ε₁ + ε₂) :=
  ⟨⟨waveletBoostOp_adjoint _ _ _ _,
      waveletBoostOp_zero _ _ _,
      fun b o => botgeBoostedComposeTorus_zero_weight ψ α b o⟩,
    fun x => waveletBoostOp_norm_bounds _ _ torusFreqNorm_nonneg ψ w x,
    fun u v => waveletBoostOp_weak_integral _ _ torusFreqNorm_nonneg ψ w u v,
    ⟨fun _ _ hc₀ hc₁ h₀ h₁ b o =>
        botgeBoostedComposeTorus_energy_sq_le ψ w α hc₀ hc₁ h₀ h₁ b o,
      fun b o => by
        simpa using botgeBoostedComposeTorus_energy_sq_le ψ w α zero_le_one zero_le_one
          (by filter_upwards [α.ae_mem_Icc] with x hx; linarith)
          (by filter_upwards [α.ae_mem_Icc] with x hx; exact hx.2) b o⟩,
    fun _ _ _ _ _ _ _ _ => rfl⟩

/-! ### Part B: Shadow-safe perceptual `L²` contrast normalization -/

/-- Concave shadow-lift gamma map `y ↦ y ^ γ` on `[0, 1]`. -/
def darkLift (γ y : ℝ) : ℝ := y ^ γ

theorem darkLift_zero {γ : ℝ} (hγ : 0 < γ) : darkLift γ 0 = 0 :=
  Real.zero_rpow hγ.ne'

theorem darkLift_one (γ : ℝ) : darkLift γ 1 = 1 :=
  Real.one_rpow γ

theorem darkLift_mem_Icc {γ y : ℝ} (hγ : 0 < γ) (hy : y ∈ Icc (0 : ℝ) 1) :
    darkLift γ y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hy.1 γ, Real.rpow_le_one hy.1 hy.2 hγ.le⟩

theorem darkLift_ge_self {γ y : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    y ≤ darkLift γ y := by
  by_cases hy0 : y = 0
  · subst hy0; rw [darkLift_zero hγ0]
  · have hpos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ γ := Real.rpow_le_rpow_of_exponent_ge hpos hy.2 hγ1

theorem darkLift_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (darkLift γ) (Icc (0 : ℝ) 1) :=
  fun _ hx _ _ hxy => Real.rpow_lt_rpow hx.1 hxy hγ

/-- An endpoint-vanishing contrast taper window `ω : [0, 1] → [0, 1]`. -/
structure ContrastWindow where
  /-- Taper function `ω : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Continuity on `[0, 1]`. -/
  continuousOn : ContinuousOn toFun (Icc 0 1)
  /-- Zero endpoint `ω(0) = 0`. -/
  zero_eq : toFun 0 = 0
  /-- One endpoint `ω(1) = 0`. -/
  one_eq : toFun 1 = 0
  /-- Range `0 ≤ ω(y) ≤ 1` for `y ∈ [0, 1]`. -/
  mem_Icc : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ toFun y ∧ toFun y ≤ 1

/-- Canonical square-root-sine taper window `ω(y) = √(sin(π y))` on `[0, 1]`. -/
def sqrtSinWindow : ContrastWindow where
  toFun y := Real.sqrt (Real.sin (Real.pi * y))
  continuousOn :=
    (Real.continuous_sqrt.comp (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).continuousOn
  zero_eq := by simp
  one_eq := by simp
  mem_Icc y hy := by
    have harg : Real.pi * y ∈ Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le hy.1, by nlinarith [Real.pi_pos, hy.2]⟩
    have hsin0 : 0 ≤ Real.sin (Real.pi * y) := Real.sin_nonneg_of_mem_Icc harg
    have hsin1 : Real.sin (Real.pi * y) ≤ 1 := Real.sin_le_one _
    exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hsin1).trans_eq Real.sqrt_one⟩

/-- Smooth sine taper window `ω(y) = sin(π y)` on `[0, 1]`. -/
def sinWindow : ContrastWindow where
  toFun y := Real.sin (Real.pi * y)
  continuousOn :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  zero_eq := by simp
  one_eq := by simp
  mem_Icc y hy := by
    have harg : Real.pi * y ∈ Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le hy.1, by nlinarith [Real.pi_pos, hy.2]⟩
    exact ⟨Real.sin_nonneg_of_mem_Icc harg, Real.sin_le_one _⟩

/-- Endpoint-anchored perceptual contrast curve `y ↦ y + (g - 1) (y - μ) ω(y)`. -/
def contrastCurve (ω : ContrastWindow) (g μ y : ℝ) : ℝ :=
  y + (g - 1) * (y - μ) * ω.toFun y

theorem contrastCurve_zero (ω : ContrastWindow) (g μ : ℝ) :
    contrastCurve ω g μ 0 = 0 := by
  simp [contrastCurve, ω.zero_eq]

theorem contrastCurve_one (ω : ContrastWindow) (g μ : ℝ) :
    contrastCurve ω g μ 1 = 1 := by
  simp [contrastCurve, ω.one_eq]

theorem contrastCurve_fixed_mean (ω : ContrastWindow) (g μ : ℝ) :
    contrastCurve ω g μ μ = μ := by
  simp [contrastCurve]

theorem contrastCurve_sub_mean (ω : ContrastWindow) (g μ y : ℝ) :
    contrastCurve ω g μ y - μ = (1 + (g - 1) * ω.toFun y) * (y - μ) := by
  rw [contrastCurve]; ring

theorem contrastCurve_sq_bounds (ω : ContrastWindow) {g μ y : ℝ}
    (hg : 1 ≤ g) (hy : y ∈ Icc (0 : ℝ) 1) :
    (y - μ) ^ 2 ≤ (contrastCurve ω g μ y - μ) ^ 2 ∧
      (contrastCurve ω g μ y - μ) ^ 2 ≤ g ^ 2 * (y - μ) ^ 2 := by
  obtain ⟨hw0, hw1⟩ := ω.mem_Icc y hy
  have hg0 : 0 ≤ g - 1 := by linarith
  have h1 : 1 ≤ 1 + (g - 1) * ω.toFun y := by nlinarith
  have h2 : 1 + (g - 1) * ω.toFun y ≤ g := by nlinarith
  rw [contrastCurve_sub_mean, mul_pow]
  have hsq1 : 1 ≤ (1 + (g - 1) * ω.toFun y) ^ 2 := by nlinarith
  have hsq2 : (1 + (g - 1) * ω.toFun y) ^ 2 ≤ g ^ 2 := by nlinarith
  exact ⟨by nlinarith [sq_nonneg (y - μ)],
    mul_le_mul_of_nonneg_right hsq2 (sq_nonneg (y - μ))⟩

/-- Alpha-weighted `L²` variance expansion on `𝕋ⁿ`:
`V ≤ V' ≤ g² V` for `g ≥ 1` and any taper window `ω`. -/
theorem torus_l2_contrast_expansion {n : ℕ} (α : OpacityMask n) (ω : ContrastWindow)
    (L : Torus n → ℝ) (hL_meas : AEStronglyMeasurable L volume)
    (hL_mem : ∀ᵐ x ∂(volume : Measure (Torus n)), L x ∈ Icc (0 : ℝ) 1)
    {g : ℝ} (hg : 1 ≤ g) (μ : ℝ) :
    let V := ∫ x : Torus n, α.toFun x * (L x - μ) ^ 2
    let V' := ∫ x : Torus n, α.toFun x * (contrastCurve ω g μ (L x) - μ) ^ 2
    V ≤ V' ∧ V' ≤ g ^ 2 * V := by
  intro V V'
  have hbound_y : ∀ y ∈ Icc (0 : ℝ) 1, |y - μ| ≤ 1 + |μ| := fun y hy => by
    have h1 : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
    exact (abs_sub y μ).trans (by linarith)
  have hV_int : Integrable (fun x : Torus n => α.toFun x * (L x - μ) ^ 2) volume := by
    refine Integrable.of_bound
      (α.aestronglyMeasurable.mul ((hL_meas.sub aestronglyMeasurable_const).pow 2))
      ((1 + |μ|) ^ 2) ?_
    filter_upwards [α.ae_mem_Icc, hL_mem] with x hα hL
    have hnn : 0 ≤ α.toFun x * (L x - μ) ^ 2 := mul_nonneg hα.1 (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hsq : (L x - μ) ^ 2 ≤ (1 + |μ|) ^ 2 := by
      rw [← sq_abs (L x - μ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound_y (L x) hL) 2
    calc α.toFun x * (L x - μ) ^ 2
        ≤ 1 * (1 + |μ|) ^ 2 := mul_le_mul hα.2 hsq (sq_nonneg _) zero_le_one
      _ = (1 + |μ|) ^ 2 := one_mul _
  have hω_meas : AEStronglyMeasurable (fun x : Torus n => ω.toFun (L x)) volume := by
    let cl : ℝ → ℝ := fun y => max 0 (min 1 y)
    have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hcl_mem : ∀ y : ℝ, cl y ∈ Icc (0 : ℝ) 1 := fun y =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hcomp_cont : Continuous (fun y : ℝ => ω.toFun (cl y)) :=
      ω.continuousOn.comp_continuous hcl_cont hcl_mem
    refine (hcomp_cont.comp_aestronglyMeasurable hL_meas).congr ?_
    filter_upwards [hL_mem] with x hx
    have hcl_eq : cl (L x) = L x := by
      simp [cl, min_eq_right hx.2, max_eq_right hx.1]
    rw [hcl_eq]
  have hV'_int : Integrable
      (fun x : Torus n => α.toFun x * (contrastCurve ω g μ (L x) - μ) ^ 2) volume := by
    have hfactor : AEStronglyMeasurable
        (fun x : Torus n => ((1 + (g - 1) * ω.toFun (L x)) * (L x - μ)) ^ 2) volume :=
      (((aestronglyMeasurable_const (b := (1 : ℝ))).add
        ((aestronglyMeasurable_const (b := g - 1)).mul hω_meas)).mul
        (hL_meas.sub (aestronglyMeasurable_const (b := μ)))).pow 2
    refine Integrable.of_bound
      (α.aestronglyMeasurable.mul
        (hfactor.congr (Eventually.of_forall fun x => by dsimp only; rw [contrastCurve_sub_mean])))
      (g ^ 2 * (1 + |μ|) ^ 2) ?_
    filter_upwards [α.ae_mem_Icc, hL_mem] with x hα hL
    have hnn : 0 ≤ α.toFun x * (contrastCurve ω g μ (L x) - μ) ^ 2 :=
      mul_nonneg hα.1 (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hsq : (contrastCurve ω g μ (L x) - μ) ^ 2 ≤ g ^ 2 * (1 + |μ|) ^ 2 :=
      (contrastCurve_sq_bounds ω hg hL).2.trans
        (mul_le_mul_of_nonneg_left
          (by rw [← sq_abs (L x - μ)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hbound_y (L x) hL) 2)
          (sq_nonneg g))
    calc α.toFun x * (contrastCurve ω g μ (L x) - μ) ^ 2
        ≤ 1 * (g ^ 2 * (1 + |μ|) ^ 2) := mul_le_mul hα.2 hsq (sq_nonneg _) zero_le_one
      _ = g ^ 2 * (1 + |μ|) ^ 2 := one_mul _
  refine ⟨?_, ?_⟩
  · refine integral_mono_ae hV_int hV'_int ?_
    filter_upwards [α.ae_mem_Icc, hL_mem] with x hα hL
    exact mul_le_mul_of_nonneg_left (contrastCurve_sq_bounds ω hg hL).1 hα.1
  · calc V' ≤ ∫ x : Torus n, g ^ 2 * (α.toFun x * (L x - μ) ^ 2) := by
          refine integral_mono_ae hV'_int (hV_int.const_mul (g ^ 2)) ?_
          filter_upwards [α.ae_mem_Icc, hL_mem] with x hα hL
          calc α.toFun x * (contrastCurve ω g μ (L x) - μ) ^ 2
              ≤ α.toFun x * (g ^ 2 * (L x - μ) ^ 2) :=
                mul_le_mul_of_nonneg_left (contrastCurve_sq_bounds ω hg hL).2 hα.1
            _ = g ^ 2 * (α.toFun x * (L x - μ) ^ 2) := by ring
      _ = g ^ 2 * V := integral_const_mul _ _

/-- Exact strict monotonicity of `contrastCurve sinWindow g μ` on `[0, 1]` whenever
`1 ≤ g`, `(g - 1) π < 1`, and `μ ∈ [0, 1]`. -/
theorem contrastCurve_sinWindow_strictMonoOn {g μ : ℝ}
    (hg : 1 ≤ g) (hg_pi : (g - 1) * Real.pi < 1) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (contrastCurve sinWindow g μ) (Icc (0 : ℝ) 1) := by
  have hderiv : ∀ y : ℝ, HasDerivAt (contrastCurve sinWindow g μ)
      (1 + (g - 1) * (Real.sin (Real.pi * y) + (y - μ) * (Real.pi * Real.cos (Real.pi * y))))
      y := by
    intro y
    have hs : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
        (Real.cos (Real.pi * y) * Real.pi) y := by
      have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi y := by
        simpa using (hasDerivAt_id y).const_mul Real.pi
      exact (Real.hasDerivAt_sin (Real.pi * y)).comp y hlin
    have hp : HasDerivAt (fun t : ℝ => (g - 1) * (t - μ) * Real.sin (Real.pi * t))
        ((g - 1) * Real.sin (Real.pi * y) +
          (g - 1) * (y - μ) * (Real.cos (Real.pi * y) * Real.pi)) y := by
      have hl : HasDerivAt (fun t : ℝ => (g - 1) * (t - μ)) (g - 1) y := by
        simpa using ((hasDerivAt_id y).sub_const μ).const_mul (g - 1)
      exact hl.mul hs
    have hraw := (hasDerivAt_id y).add hp
    exact (hraw.congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [contrastCurve, sinWindow])).congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun y _ => (hderiv y).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Icc] at hy
  rw [(hderiv y).deriv]
  have harg : Real.pi * y ∈ Icc (0 : ℝ) Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le hy.1.le, by nlinarith [Real.pi_pos, hy.2]⟩
  have hsin0 : 0 ≤ Real.sin (Real.pi * y) := Real.sin_nonneg_of_mem_Icc harg
  have hsub_abs : |y - μ| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hμ.1, hμ.2]
  have hcos_abs : |Real.cos (Real.pi * y)| ≤ 1 := Real.abs_cos_le_one _
  have hprod : -Real.pi ≤ (y - μ) * (Real.pi * Real.cos (Real.pi * y)) := by
    have habs : |(y - μ) * (Real.pi * Real.cos (Real.pi * y))| ≤ Real.pi := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      calc |y - μ| * (Real.pi * |Real.cos (Real.pi * y)|)
          ≤ 1 * (Real.pi * 1) := mul_le_mul hsub_abs
            (mul_le_mul_of_nonneg_left hcos_abs Real.pi_pos.le)
            (by positivity) zero_le_one
        _ = Real.pi := by ring
    exact (abs_le.mp habs).1
  have hterm : -((g - 1) * Real.pi) ≤
      (g - 1) * (Real.sin (Real.pi * y) + (y - μ) * (Real.pi * Real.cos (Real.pi * y))) := by
    have hsum : -Real.pi ≤ Real.sin (Real.pi * y) + (y - μ) * (Real.pi * Real.cos (Real.pi * y)) :=
      by linarith
    have := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ g - 1)
    linarith
  linarith

theorem contrastCurve_sinWindow_mem_Icc {g μ y : ℝ}
    (hg : 1 ≤ g) (hg_pi : (g - 1) * Real.pi < 1) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    contrastCurve sinWindow g μ y ∈ Icc (0 : ℝ) 1 := by
  have hm := (contrastCurve_sinWindow_strictMonoOn hg hg_pi hμ).monotoneOn
  exact ⟨by rw [← contrastCurve_zero sinWindow g μ]; exact hm ⟨le_rfl, zero_le_one⟩ hy hy.1,
    by rw [← contrastCurve_one sinWindow g μ]; exact hm hy ⟨zero_le_one, le_rfl⟩ hy.2⟩

/-- Combined shadow-safe perceptual `L²` contrast normalization `T_{ω,γ,g,μ} = C_{ω,g,μ} ∘ Γ_γ`. -/
def perceptualNorm (ω : ContrastWindow) (γ g μ y : ℝ) : ℝ :=
  contrastCurve ω g μ (darkLift γ y)

theorem perceptualNorm_zero (ω : ContrastWindow) {γ : ℝ} (hγ : 0 < γ) (g μ : ℝ) :
    perceptualNorm ω γ g μ 0 = 0 := by
  rw [perceptualNorm, darkLift_zero hγ, contrastCurve_zero]

theorem perceptualNorm_one (ω : ContrastWindow) (γ g μ : ℝ) :
    perceptualNorm ω γ g μ 1 = 1 := by
  rw [perceptualNorm, darkLift_one, contrastCurve_one]

/-- Capstone theorem (`thm:botge-contrast-norm`): shadow-safe perceptual `L²` contrast
normalization with endpoint preservation, shadow lifting, alpha-weighted `L²` variance expansion,
and smooth-window order preservation. -/
theorem thm_botge_contrast_norm {n : ℕ} (α : OpacityMask n) (ω : ContrastWindow)
    (L : Torus n → ℝ) (hL_meas : AEStronglyMeasurable L volume)
    (hL_mem : ∀ᵐ x ∂(volume : Measure (Torus n)), L x ∈ Icc (0 : ℝ) 1)
    {γ g μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hg : 1 ≤ g) :
    let L₁ : Torus n → ℝ := fun x => darkLift γ (L x)
    let V₁ := ∫ x : Torus n, α.toFun x * (L₁ x - μ) ^ 2
    let V₂ := ∫ x : Torus n, α.toFun x * (perceptualNorm ω γ g μ (L x) - μ) ^ 2
    -- (1) Endpoint preservation
    (perceptualNorm ω γ g μ 0 = 0 ∧ perceptualNorm ω γ g μ 1 = 1) ∧
    -- (2) Monotone shadow lift on `[0, 1]`
    (StrictMonoOn (darkLift γ) (Icc (0 : ℝ) 1) ∧
      ∀ᵐ x ∂(volume : Measure (Torus n)), L x ≤ L₁ x ∧ L₁ x ∈ Icc (0 : ℝ) 1) ∧
    -- (3) Alpha-weighted `L²` variance expansion bounds `[V₁, g² V₁]`
    (V₁ ≤ V₂ ∧ V₂ ≤ g ^ 2 * V₁) ∧
    -- (4) Exact order & range preservation for `sinWindow` when `(g - 1) π < 1` and `μ ∈ [0, 1]`
    ((g - 1) * Real.pi < 1 → μ ∈ Icc (0 : ℝ) 1 →
      StrictMonoOn (perceptualNorm sinWindow γ g μ) (Icc (0 : ℝ) 1) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, perceptualNorm sinWindow γ g μ y ∈ Icc (0 : ℝ) 1) := by
  intro L₁ V₁ V₂
  have hL₁_meas : AEStronglyMeasurable L₁ volume :=
    (Real.continuous_rpow_const hγ0.le).comp_aestronglyMeasurable hL_meas
  have hL₁_mem : ∀ᵐ x ∂(volume : Measure (Torus n)), L₁ x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hL_mem] with x hx
    exact darkLift_mem_Icc hγ0 hx
  refine ⟨⟨perceptualNorm_zero ω hγ0 g μ, perceptualNorm_one ω γ g μ⟩,
    ⟨darkLift_strictMonoOn hγ0, by
      filter_upwards [hL_mem] with x hx
      exact ⟨darkLift_ge_self hγ0 hγ1 hx, darkLift_mem_Icc hγ0 hx⟩⟩,
    torus_l2_contrast_expansion α ω L₁ hL₁_meas hL₁_mem hg μ,
    fun hg_pi hμ => ⟨?_, fun y hy =>
      contrastCurve_sinWindow_mem_Icc hg hg_pi hμ (darkLift_mem_Icc hγ0 hy)⟩⟩
  intro x hx y hy hxy
  exact contrastCurve_sinWindow_strictMonoOn hg hg_pi hμ
    (darkLift_mem_Icc hγ0 hx) (darkLift_mem_Icc hγ0 hy) (darkLift_strictMonoOn hγ0 hx hy hxy)

end BotgeTheoremLean
