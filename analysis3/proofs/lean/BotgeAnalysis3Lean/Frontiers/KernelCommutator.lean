/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.BonyParaproduct
public import BotgeAnalysis3Lean.Besov.HolderZygmund
public import BotgeAnalysis3Lean.TriebelLizorkin.TriebelLizorkinSpace

/-!
# Kernel-MVT Commutators on `𝕋ⁿ`

Reusable inverse-Fourier weighted `L¹` decay and kernel mean-value commutator bounds supporting
**Theorem 5.3** (`thm:book-paracontrolled-anderson`) and **Theorem 5.4**
(`thm:book-parabolic-transport`) of Analysis Book Three:

* `integral_norm_fourierInv_one_add_norm_le`: uniform weighted `L¹(ℝⁿ)` bound on `𝓕⁻ η` for
  compactly supported symbols with bounded derivatives up to order `2n + 2`.
* `eLpNorm_comm_multiplierKernel_le`: kernel-MVT commutator bound
  `‖K_{σ, λ} * (f · v) - f · (K_{σ, λ} * v)‖_{L^p} ≤ C λ^{-α} H ‖v‖_{L^p}` (`0 < α ≤ 1`,
  `1 ≤ p ≤ ∞`).
* `eLpNorm_comm_lpBlock_holder_le`: dyadic block commutator `[Δ_j, f] v` for Hölder `f`.
* `norm_sub_lpLowSmooth_holder_le`: Hölder stability of `lpLowSmooth k`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology FourierTransform SchwartzMap
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin
open BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers


/-- Integrable weight constant `∫_{ℝⁿ} (1 + ‖w‖)^{-(2n + 1)} dw`. -/
def invWeightIntegral (n : ℕ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin n), (1 + ‖w‖ ^ 2) ^ (-((n : ℝ) + 1 / 2))

theorem integrable_invWeight (n : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) => (1 + ‖w‖ ^ 2) ^ (-((n : ℝ) + 1 / 2))) volume :=
  by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 * ((n : ℝ) + 1 / 2) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hrew :=
    integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n)) (μ := volume) hdim
  rwa [show -(2 * ((n : ℝ) + 1 / 2)) / 2 = -((n : ℝ) + 1 / 2) by ring] at hrew

theorem invWeightIntegral_nonneg (n : ℕ) : 0 ≤ invWeightIntegral n :=
  integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _

/-- Uniform weighted `L¹` bound for `𝓕⁻ η`: if `η ∈ 𝓢(ℝⁿ)` vanishes outside `{‖ξ‖ ≤ R}` and has
`‖D^d η‖_∞ ≤ M` for all `d ≤ 2n + 2`, then
`∫ w, ‖(𝓕⁻ η) w‖ * (1 + ‖w‖) ≤ fourierDecayConst n (2n + 2) R * invWeightIntegral n * M`. -/
theorem integral_norm_fourierInv_one_add_norm_le {n : ℕ} {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hsupp : ∀ ξ : EuclideanSpace ℝ (Fin n), R < ‖ξ‖ → η ξ = 0)
    (hderiv : ∀ d ≤ 2 * n + 2, ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ d η ξ‖ ≤ M) :
    (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) w‖ *
        (1 + ‖w‖)) ≤
      fourierDecayConst n (2 * n + 2) R * invWeightIntegral n * M := by
  have hdom := (integrable_invWeight n).const_mul (fourierDecayConst n (2 * n + 2) R * M)
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (by positivity)) hdom
    (Eventually.of_forall fun w => ?_)).trans_eq ?_
  · have hd := norm_fourierInv_schwartz_decay_le hR hM η hsupp hderiv w
    have hbase : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
    have hpow : (1 + ‖w‖) ^ (-((2 * n + 2 : ℕ) : ℝ)) * (1 + ‖w‖) ≤
        (1 + ‖w‖ ^ 2) ^ (-((n : ℝ) + 1 / 2)) := by
      have heq : (1 + ‖w‖) ^ (-((2 * n + 2 : ℕ) : ℝ)) * (1 + ‖w‖) =
          ((1 + ‖w‖) ^ (2 : ℝ)) ^ (-((n : ℝ) + 1 / 2)) := by
        rw [← Real.rpow_mul hbase.le]
        conv_lhs => arg 2; rw [← Real.rpow_one (1 + ‖w‖)]
        rw [← Real.rpow_add hbase]; congr 1; push_cast; ring
      rw [heq]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      rw [Real.rpow_two]; nlinarith [norm_nonneg w]
    calc ‖(𝓕⁻ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) w‖ * (1 + ‖w‖)
        ≤ (fourierDecayConst n (2 * n + 2) R * M * (1 + ‖w‖) ^ (-((2 * n + 2 : ℕ) : ℝ))) *
            (1 + ‖w‖) := mul_le_mul_of_nonneg_right hd hbase.le
      _ = (fourierDecayConst n (2 * n + 2) R * M) *
            ((1 + ‖w‖) ^ (-((2 * n + 2 : ℕ) : ℝ)) * (1 + ‖w‖)) := by ring
      _ ≤ (fourierDecayConst n (2 * n + 2) R * M) *
            (1 + ‖w‖ ^ 2) ^ (-((n : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (fourierDecayConst_pos n (2 * n + 2) R).le hM)
  · rw [integral_const_mul]; unfold invWeightIntegral; ring

theorem integrable_norm_fourierInv_rpow {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) => ‖(𝓕⁻ σ) w‖ * ‖w‖ ^ α) volume := by
  refine (((𝓕⁻ σ).integrable_pow_mul volume 0).add
    ((𝓕⁻ σ).integrable_pow_mul volume 1)).mono'
    ((𝓕⁻ σ).continuous.norm.mul
      (continuous_norm.rpow_const fun _ => Or.inr hα0.le)).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg w) α))]
  have hw : ‖w‖ ^ α ≤ 1 + ‖w‖ := by
    by_cases h1 : ‖w‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg w) h1 hα0.le).trans (by linarith [norm_nonneg w])
    · push Not at h1
      have hle := Real.rpow_le_rpow_of_exponent_le h1.le hα1
      rw [Real.rpow_one] at hle; linarith
  calc ‖(𝓕⁻ σ) w‖ * ‖w‖ ^ α ≤ ‖(𝓕⁻ σ) w‖ * (1 + ‖w‖) :=
        mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = ‖w‖ ^ 0 * ‖(𝓕⁻ σ) w‖ + ‖w‖ ^ 1 * ‖(𝓕⁻ σ) w‖ := by ring

theorem integral_norm_fourierInv_rpow_le_one_add {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ σ) w‖ * ‖w‖ ^ α) ≤
      ∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ σ) w‖ * (1 + ‖w‖) := by
  refine integral_mono (integrable_norm_fourierInv_rpow hα0 hα1 σ)
    (((𝓕⁻ σ).integrable_pow_mul volume 0).add ((𝓕⁻ σ).integrable_pow_mul volume 1) |>.congr
      (Eventually.of_forall fun w => by dsimp only [Pi.add_apply]; ring))
    fun w => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases h1 : ‖w‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg w) h1 hα0.le).trans (by linarith [norm_nonneg w])
  · push Not at h1
    have hle := Real.rpow_le_rpow_of_exponent_le h1.le hα1
    rw [Real.rpow_one] at hle; linarith

/-! ### 2. General kernel-MVT commutator bounds (`[K_{σ, λ}, f]`) -/

/-- **Kernel-MVT commutator estimate** on `𝕋ⁿ`: for `σ ∈ 𝓢(ℝⁿ)`, `λ > 0`, `0 < α ≤ 1`,
`1 ≤ p ≤ ∞`, `f ∈ C(𝕋ⁿ)` satisfying `‖f(x - y) - f(x)‖ ≤ H ‖y‖^α`, and `v ∈ C^∞(𝕋ⁿ)`,
`‖K_{σ, λ} * (f · v) - f · (K_{σ, λ} * v)‖_{L^p} ≤ λ^{-α} (∫ ‖𝓕⁻ σ(w)‖ ‖w‖^α) H ‖v‖_{L^p}`. -/
theorem eLpNorm_comm_multiplierKernel_le {n : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {lam α H : ℝ} (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hH : 0 ≤ H) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : C(Torus n, ℂ))
    (hf_diff : ∀ (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)),
      ‖f (torusMk (x - y.ofLp)) - f (torusMk x)‖ ≤ H * ‖y‖ ^ α)
    (v : C(Torus n, ℂ)) :
    eLpNorm (fun t : Torus n =>
        torusConv (multiplierKernel σ lam hlam).onTorus (f * v : C(Torus n, ℂ)) t -
          f t * torusConv (multiplierKernel σ lam hlam).onTorus (v : C(Torus n, ℂ)) t)
        p (torusMeasure n) ≤
      ENNReal.ofReal (lam ^ (-α) *
          (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ σ) w‖ * ‖w‖ ^ α) * H) *
        eLpNorm (v : Torus n → ℂ) p (torusMeasure n) := by
  let g : Torus n → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun t y =>
    ENNReal.ofReal (lam ^ n * ‖(𝓕⁻ σ) (lam • y)‖ * (H * ‖y‖ ^ α)) *
      ‖v (t - torusMk y.ofLp)‖ₑ
  have hsub_mk : ∀ (x : Fin n → ℝ) (y : Fin n → ℝ),
      torusMk (x - y) = torusMk x - torusMk y := fun x y => by
    ext i; exact QuotientAddGroup.mk_sub _ (x i) (y i)
  have hpt : ∀ t : Torus n,
      ‖torusConv (multiplierKernel σ lam hlam).onTorus (f * v : C(Torus n, ℂ)) t -
          f t * torusConv (multiplierKernel σ lam hlam).onTorus (v : C(Torus n, ℂ)) t‖ₑ ≤
        ∫⁻ y : EuclideanSpace ℝ (Fin n), g t y := fun t => by
    obtain ⟨x, rfl⟩ := torusMk_surjective n t
    rw [torusConv_multiplierKernel_eq_integral_euc σ lam hlam (f * v) x,
      torusConv_multiplierKernel_eq_integral_euc σ lam hlam v x,
      ← integral_const_mul]
    have hsch : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        ((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y)) volume :=
      ((𝓕⁻ σ).integrable.comp_smul hlam.ne').const_mul _
    have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        ((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) * (f * v) (torusMk (x - y.ofLp))) volume :=
      (hsch.bdd_mul (c := ‖f * v‖)
        ((f * v).continuous.comp ((torusMk_continuous n).comp
          (continuous_const.sub (piToEucCLE n).symm.continuous))).aestronglyMeasurable
        (Eventually.of_forall fun _ => ContinuousMap.norm_coe_le_norm _ _)).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        f (torusMk x) * (((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) *
          v (torusMk (x - y.ofLp)))) volume :=
      ((hsch.bdd_mul (c := ‖v‖)
        (v.continuous.comp ((torusMk_continuous n).comp
          (continuous_const.sub (piToEucCLE n).symm.continuous))).aestronglyMeasurable
        (Eventually.of_forall fun _ => ContinuousMap.norm_coe_le_norm _ _)).congr
        (Eventually.of_forall fun _ => mul_comm _ _)).const_mul _
    rw [← integral_sub hint1 hint2]
    calc ‖∫ y : EuclideanSpace ℝ (Fin n),
            (((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) * (f * v) (torusMk (x - y.ofLp)) -
              f (torusMk x) * (((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) *
                v (torusMk (x - y.ofLp))))‖ₑ
        ≤ ∫⁻ y : EuclideanSpace ℝ (Fin n),
            ‖((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) * (f * v) (torusMk (x - y.ofLp)) -
              f (torusMk x) * (((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) *
                v (torusMk (x - y.ofLp)))‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin n), g (torusMk x) y := by
          refine lintegral_mono fun y => ?_
          have hfac : ((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) * (f * v) (torusMk (x - y.ofLp)) -
              f (torusMk x) * (((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) *
                v (torusMk (x - y.ofLp))) =
              (((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) *
                (f (torusMk (x - y.ofLp)) - f (torusMk x))) * v (torusMk (x - y.ofLp)) := by
            rw [ContinuousMap.mul_apply]; ring
          rw [hfac, eNorm_mul, hsub_mk x y.ofLp, ← ofReal_norm]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg hlam.le n)]
          exact mul_le_mul_of_nonneg_left (hf_diff x y) (by positivity)
  have hmeas_g : Measurable (Function.uncurry g) := by
    have h1 : Measurable fun p : Torus n × EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (lam ^ n * ‖(𝓕⁻ σ) (lam • p.2)‖ * (H * ‖p.2‖ ^ α)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_const.mul ((𝓕⁻ σ).continuous.comp
            (continuous_const_smul lam)).norm).mul
          (continuous_const.mul (continuous_norm.rpow_const fun _ =>
            Or.inr hα0.le))).measurable.comp measurable_snd)
    have h2 : Measurable fun p : Torus n × EuclideanSpace ℝ (Fin n) =>
        ‖v (p.1 - torusMk p.2.ofLp)‖ₑ :=
      (v.continuous.comp (continuous_fst.sub
        ((torusMk_continuous n).comp
          ((piToEucCLE n).symm.continuous.comp continuous_snd)))).measurable.eNorm
    exact h1.mul h2
  have hmink := ennreal_minkowski_integral_le (μ := torusMeasure n)
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hp hmeas_g.aemeasurable
  have hstep1 : eLpNorm (fun t : Torus n =>
        torusConv (multiplierKernel σ lam hlam).onTorus (f * v : C(Torus n, ℂ)) t -
          f t * torusConv (multiplierKernel σ lam hlam).onTorus (v : C(Torus n, ℂ)) t)
        p (torusMeasure n) ≤
      ∫⁻ y : EuclideanSpace ℝ (Fin n), ennrealLpNorm (fun t => g t y) p (torusMeasure n) := by
    refine le_trans ?_ hmink
    rw [eLpNorm_eq_ennrealLpNorm]
    · exact ennrealLpNorm_mono_ae (Eventually.of_forall hpt) p
    · have hcont_conv : ∀ w : C(Torus n, ℂ),
          Continuous (torusConv (multiplierKernel σ lam hlam).onTorus (w : Torus n → ℂ)) :=
        fun w => continuous_of_dominated
          (bound := fun _ => ‖(multiplierKernel σ lam hlam).onTorus‖ * ‖w‖)
          (fun _ => (((multiplierKernel σ lam hlam).onTorus.continuous.comp
            (continuous_const.sub continuous_id)).mul w.continuous).aestronglyMeasurable)
          (fun _ => Eventually.of_forall fun y => (norm_mul _ _).le.trans
            (mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
              (norm_nonneg _) (norm_nonneg _)))
          (integrable_const _)
          (Eventually.of_forall fun _ =>
            ((multiplierKernel σ lam hlam).onTorus.continuous.comp
              (continuous_id.sub continuous_const)).mul continuous_const)
      exact ((hcont_conv (f * v)).sub (f.continuous.mul (hcont_conv v))).aestronglyMeasurable
  have htrans : ∀ y : EuclideanSpace ℝ (Fin n),
      ennrealLpNorm (fun t : Torus n => g t y) p (torusMeasure n) =
        ENNReal.ofReal (lam ^ n * ‖(𝓕⁻ σ) (lam • y)‖ * (H * ‖y‖ ^ α)) *
          eLpNorm (v : Torus n → ℂ) p (torusMeasure n) := fun y => by
    set c : ℝ := lam ^ n * ‖(𝓕⁻ σ) (lam • y)‖ * (H * ‖y‖ ^ α)
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    have hcn : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc0]
    have hmeas : AEStronglyMeasurable
        ((c : ℂ) • ((v : Torus n → ℂ) ∘ fun t => t - torusMk y.ofLp)) (torusMeasure n) :=
      ((v.continuous.comp (continuous_sub_right _)).const_smul (c : ℂ)).aestronglyMeasurable
    have hsm : ennrealLpNorm (fun t : Torus n => g t y) p (torusMeasure n) =
        eLpNorm ((c : ℂ) • ((v : Torus n → ℂ) ∘ fun t => t - torusMk y.ofLp))
          p (torusMeasure n) := by
      rw [eLpNorm_eq_ennrealLpNorm hmeas]
      congr 1; ext t; simp only [g, c, Pi.smul_apply, Function.comp_apply, eNorm_smul, hcn]
    rw [hsm, eLpNorm_const_smul, hcn]; congr 1
    exact eLpNorm_comp_measurePreserving v.continuous.aestronglyMeasurable
      (measurePreserving_sub_right (torusMeasure n) (torusMk y.ofLp))
  have hint_fn := integrable_norm_fourierInv_rpow hα0 hα1 σ
  have hlint_eq :
      (∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (lam ^ n * ‖(𝓕⁻ σ) (lam • y)‖ * (H * ‖y‖ ^ α))) =
        ENNReal.ofReal (lam ^ (-α) *
          (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ σ) w‖ * ‖w‖ ^ α) * H) := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin n) =>
          lam ^ n * ‖(𝓕⁻ σ) (lam • y)‖ * (H * ‖y‖ ^ α)) =
        fun y => (lam ^ n * H * lam ^ (-α)) *
          (‖(𝓕⁻ σ) (lam • y)‖ * ‖lam • y‖ ^ α) := by
      ext y
      have hc : lam ^ (-α) * ‖lam • y‖ ^ α = ‖y‖ ^ α := by
        rw [norm_smul, Real.norm_of_nonneg hlam.le, Real.mul_rpow hlam.le (norm_nonneg y),
          ← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [← hc]; ring
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        lam ^ n * ‖(𝓕⁻ σ) (lam • y)‖ * (H * ‖y‖ ^ α)) volume := by
      rw [hrew]; exact (hint_fn.comp_smul hlam.ne').const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hdom (Eventually.of_forall fun _ => by positivity)]
    congr 1; rw [hrew, integral_const_mul]
    have hsmul := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun w : EuclideanSpace ℝ (Fin n) => ‖(𝓕⁻ σ) w‖ * ‖w‖ ^ α) lam (hR := hlam.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
    rw [hsmul]; field_simp [(pow_pos hlam n).ne']
  calc eLpNorm _ p (torusMeasure n)
      ≤ ∫⁻ y, ennrealLpNorm (fun t => g t y) p (torusMeasure n) := hstep1
    _ = (∫⁻ y, ENNReal.ofReal (lam ^ n * ‖(𝓕⁻ σ) (lam • y)‖ * (H * ‖y‖ ^ α))) *
          eLpNorm (v : Torus n → ℂ) p (torusMeasure n) := by
        simp_rw [htrans]
        exact lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
          ((continuous_const.mul ((𝓕⁻ σ).continuous.comp
              (continuous_const_smul lam)).norm).mul
            (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hα0.le))).measurable)
    _ = _ := by rw [hlint_eq]

/-- Pointwise Hölder increment bound extracted from `holderZeroNorm α f`. -/
theorem norm_sub_le_of_holderZeroNorm {n : ℕ} {α : ℝ} (hα0 : 0 < α)
    (f : C(Torus n, ℂ)) (hfin : holderZeroNorm α f ≠ ⊤)
    (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖f (torusMk (x - y.ofLp)) - f (torusMk x)‖ ≤ (holderZeroNorm α f).toReal * ‖y‖ ^ α := by
  have hsub_mk : torusMk (x - y.ofLp) = torusMk x + (-torusMk y.ofLp) := by
    ext i; change ((x i - y.ofLp i : ℝ) : UnitAddCircle) = _
    rw [← sub_eq_add_neg]; exact QuotientAddGroup.mk_sub _ (x i) (y.ofLp i)
  rw [hsub_mk]; change ‖fwdDiff (-torusMk y.ofLp) f (torusMk x)‖ ≤ _
  by_cases hy0 : -torusMk y.ofLp = 0
  · rw [hy0, fwdDiff, add_zero, sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg y) α)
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
    have hpt : ‖fwdDiff (-torusMk y.ofLp) f (torusMk x)‖ₑ ≤
        ENNReal.ofReal ((holderZeroNorm α f).toReal * torusNorm (-torusMk y.ofLp) ^ α) :=
      (le_iSup (fun t => ‖fwdDiff (-torusMk y.ofLp) f t‖ₑ) (torusMk x)).trans
        (hmul.trans_eq (by
          conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]))
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpt
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg htn_pos.le α))] at htr
    exact htr.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (torusNorm_nonneg _)
        (by rw [torusNorm_neg]; exact torusNorm_torusMk_le y.ofLp) hα0.le)
      ENNReal.toReal_nonneg)

/-- `L^p` commutator bound `[Δ_j, f] v` for any `f ∈ C^{0, α}(𝕋ⁿ)` (`0 < α ≤ 1`, `j ≥ 0`). -/
theorem eLpNorm_comm_lpBlock_holder_le {n : ℕ} {α H : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hH : 0 ≤ H) {p : ℝ≥0∞} (hp : 1 ≤ p) {j : ℤ} (hj : 0 ≤ j)
    (f : C(Torus n, ℂ))
    (hf_diff : ∀ (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)),
      ‖f (torusMk (x - y.ofLp)) - f (torusMk x)‖ ≤ H * ‖y‖ ^ α)
    (v : C(Torus n, ℂ)) :
    eLpNorm (fun t : Torus n =>
        lpBlockFun j (continuousToDist n (f * v)) t -
          f t * lpBlockFun j (continuousToDist n v) t) p (torusMeasure n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α) *
          (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) * H) *
        eLpNorm (v : Torus n → ℂ) p (torusMeasure n) := by
  have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  have hconv_eq : ∀ w : C(Torus n, ℂ),
      (lpBlockFun j (continuousToDist n w) : Torus n → ℂ) =
        torusConv (multiplierKernel (phiSchwartz n) ((2 : ℝ) ^ j) hlam).onTorus
          (w : Torus n → ℂ) := fun w => by
    let K := multiplierKernel (phiSchwartz n) ((2 : ℝ) ^ j) hlam
    have hae := ae_eq_torusConv_of_fourierCoeff (lpBlockSmooth j (continuousToDist n w)) K
      (w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun m => by
        rw [fourierCoeff_lpBlockSmooth, fourierCoeff_continuousToDist,
          fourierCoeff_multiplierKernel]
        change ((dyadicBump j (freqToEuc m) : ℝ) : ℂ) * torusFourierCoeff n w m =
          (phi (((2 : ℝ) ^ j)⁻¹ • freqToEuc m) : ℂ) * torusFourierCoeff n w m
        simp [dyadicBump, show ¬j < -1 by omega, show j ≠ -1 by omega, zpow_neg]
    have hcont : Continuous (torusConv K.onTorus (w : Torus n → ℂ)) :=
      continuous_of_dominated (bound := fun _ => ‖K.onTorus‖ * ‖w‖)
        (fun _ => ((K.onTorus.continuous.comp (continuous_const.sub continuous_id)).mul
          w.continuous).aestronglyMeasurable)
        (fun _ => Eventually.of_forall fun _ => (norm_mul _ _).le.trans
          (mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
            (norm_nonneg _) (norm_nonneg _)))
        (integrable_const _)
        (Eventually.of_forall fun _ =>
          (K.onTorus.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const)
    exact (Continuous.ae_eq_iff_eq (torusMeasure n) (lpBlockFun_continuous j _) hcont).mp hae
  rw [hconv_eq (f * v), hconv_eq v]
  have hpow : ((2 : ℝ) ^ j) ^ (-α) = (2 : ℝ) ^ (-(j : ℝ) * α) := by
    rw [← Real.rpow_intCast 2 j, ← Real.rpow_mul two_pos.le, mul_neg, neg_mul]
  simpa only [hpow] using
    eLpNorm_comm_multiplierKernel_le (phiSchwartz n) hlam hα0 hα1 hH hp f hf_diff v

/-- `lpLowSmooth k` preserves pointwise Hölder differences up to `lpUniformConst n`. -/
theorem norm_sub_lpLowSmooth_holder_le {n : ℕ} {α H : ℝ} (_hα0 : 0 < α) (hH : 0 ≤ H)
    (f : C(Torus n, ℂ))
    (hf_diff : ∀ (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)),
      ‖f (torusMk (x - y.ofLp)) - f (torusMk x)‖ ≤ H * ‖y‖ ^ α)
    (k : ℤ) (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖(lpLowSmooth k (continuousToDist n f)).onTorus (torusMk (x - y.ofLp)) -
        (lpLowSmooth k (continuousToDist n f)).onTorus (torusMk x)‖ ≤
      lpUniformConst n * H * ‖y‖ ^ α := by
  by_cases hk : k ≤ -1
  · rw [lpLowSmooth_eq_zero_of_le_neg_one hk, smoothPeriodic_onTorus_zero]
    simp only [Pi.zero_apply, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (lpUniformConst_nonneg n) hH)
      (Real.rpow_nonneg (norm_nonneg y) α)
  · have hk0 : 0 ≤ k := by omega
    have hlam : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
    let K := multiplierKernel (chiSchwartz n) ((2 : ℝ) ^ k) hlam
    have hae := ae_eq_torusConv_of_fourierCoeff (lpLowSmooth k (continuousToDist n f)) K
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun m => by
        rw [fourierCoeff_lpLowSmooth, fourierCoeff_continuousToDist, fourierCoeff_multiplierKernel]
        change ((dyadicLowBump k (freqToEuc m) : ℝ) : ℂ) * torusFourierCoeff n f m =
          (chi (((2 : ℝ) ^ k)⁻¹ • freqToEuc m) : ℂ) * torusFourierCoeff n f m
        simp [dyadicLowBump, hk, zpow_neg]
    have hcont : Continuous (torusConv K.onTorus (f : Torus n → ℂ)) :=
      continuous_of_dominated (bound := fun _ => ‖K.onTorus‖ * ‖f‖)
        (fun _ => ((K.onTorus.continuous.comp (continuous_const.sub continuous_id)).mul
          f.continuous).aestronglyMeasurable)
        (fun _ => Eventually.of_forall fun _ => (norm_mul _ _).le.trans
          (mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
            (norm_nonneg _) (norm_nonneg _)))
        (integrable_const _)
        (Eventually.of_forall fun _ =>
          (K.onTorus.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const)
    have hEq := (Continuous.ae_eq_iff_eq (torusMeasure n)
      (lpLowSmooth k (continuousToDist n f)).onTorus.continuous hcont).mp hae
    rw [congrFun hEq (torusMk (x - y.ofLp)), congrFun hEq (torusMk x),
      torusConv_multiplierKernel_eq_integral_euc (chiSchwartz n) ((2 : ℝ) ^ k) hlam f,
      torusConv_multiplierKernel_eq_integral_euc (chiSchwartz n) ((2 : ℝ) ^ k) hlam f]
    have hsch : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
        ((((2 : ℝ) ^ k) ^ n : ℝ) : ℂ) * (𝓕⁻ (chiSchwartz n)) ((2 : ℝ) ^ k • z)) volume :=
      ((𝓕⁻ (chiSchwartz n)).integrable.comp_smul hlam.ne').const_mul _
    have hint : ∀ x' : Fin n → ℝ, Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
        ((((2 : ℝ) ^ k) ^ n : ℝ) : ℂ) * (𝓕⁻ (chiSchwartz n)) ((2 : ℝ) ^ k • z) *
          f (torusMk (x' - z.ofLp))) volume := fun x' =>
      (hsch.bdd_mul (c := ‖f‖)
        (f.continuous.comp ((torusMk_continuous n).comp
          (continuous_const.sub (piToEucCLE n).symm.continuous))).aestronglyMeasurable
        (Eventually.of_forall fun _ => ContinuousMap.norm_coe_le_norm _ _)).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    rw [← integral_sub (hint (x - y.ofLp)) (hint x)]
    have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
        ((2 : ℝ) ^ k) ^ n * ‖(𝓕⁻ (chiSchwartz n)) ((2 : ℝ) ^ k • z)‖ * (H * ‖y‖ ^ α)) volume :=
      (((𝓕⁻ (chiSchwartz n)).integrable.norm.comp_smul hlam.ne').const_mul _).mul_const _
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) hdom
      (Eventually.of_forall fun z => ?_)).trans ?_)
    · have hfac : ((((2 : ℝ) ^ k) ^ n : ℝ) : ℂ) * (𝓕⁻ (chiSchwartz n)) ((2 : ℝ) ^ k • z) *
            f (torusMk (x - y.ofLp - z.ofLp)) -
          ((((2 : ℝ) ^ k) ^ n : ℝ) : ℂ) * (𝓕⁻ (chiSchwartz n)) ((2 : ℝ) ^ k • z) *
            f (torusMk (x - z.ofLp)) =
          ((((2 : ℝ) ^ k) ^ n : ℝ) : ℂ) * (𝓕⁻ (chiSchwartz n)) ((2 : ℝ) ^ k • z) *
            (f (torusMk ((x - z.ofLp) - y.ofLp)) - f (torusMk (x - z.ofLp))) := by
        rw [show x - y.ofLp - z.ofLp = (x - z.ofLp) - y.ofLp by ext i; simp; ring]; ring
      dsimp only; rw [hfac, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hlam.le n)]
      exact mul_le_mul_of_nonneg_left (hf_diff (x - z.ofLp) y) (by positivity)
    · rw [integral_mul_const, integral_const_mul]
      have hsmul := Measure.integral_comp_smul_of_nonneg
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun w : EuclideanSpace ℝ (Fin n) => ‖(𝓕⁻ (chiSchwartz n)) w‖) ((2 : ℝ) ^ k)
        (hR := hlam.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
      rw [hsmul, mul_inv_cancel_left₀ (pow_pos hlam n).ne', ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hH)
        (Real.rpow_nonneg (norm_nonneg y) α)
      have hI := eLpNorm_one_multiplierKernel_le (chiSchwartz n) 1 zero_lt_one
      unfold lpUniformConst
      have h1 : (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (chiSchwartz n)) w‖) =
          (∫⁻ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (chiSchwartz n)) w‖ₑ).toReal :=
        integral_norm_eq_lintegral_eNorm (𝓕⁻ (chiSchwartz n)).continuous.aestronglyMeasurable
      have hle : ∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (chiSchwartz n)) w‖ ≤
          max (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (chiSchwartz n)) w‖)
            (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖) := le_max_left _ _
      linarith

end BotgeAnalysis3Lean.Frontiers
