/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.BargmannHusimi
public import BotgeQuantum2Lean.Semiclassical.CalderonVaillancourt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Anti-Wick Quantization, Gaussian Smoothing, and the Sharp Gårding Inequality

Establishes positivity of anti-Wick (Toeplitz / Berezin) quantization via the Husimi Q-function,
the exact Gaussian-convolution equivalence `Op_ℏ^{AW}(a) = Op_ℏ^w(G_ℏ * a)`, the `O(ℏ)` symbol
approximation error `‖G_ℏ * a - a‖_{C_b^N} ≤ (n/2) ℏ ‖a‖_{C_b^{N+2}}`, and the semiclassical
sharp Gårding inequality via the Calderón–Vaillancourt bound:

* `antiWick1`, `antiWickH`: bounded anti-Wick quantization on `L²(ℝⁿ)` via Riesz representation.
* `antiWickH_norm_le`, `antiWickH_nonneg`: `L∞` operator-norm bound and exact positivity for
  real nonnegative symbols.
* `gaussSmoothKernel`, `gaussSmooth`: normalized phase-space Gaussian kernel with evenness,
  unit mass, and second moment `≤ n ℏ`.
* `crossHusimi_eq_wigner_gauss_conv`: exact cross-Husimi convolution identity from Moyal
  orthogonality.
* `antiWick1_eq_weylOp1Bounded`, `antiWickH_eq_weylOpHBounded`.
* `symbolOrderNorm_gaussSmooth_sub_le`, `symbolNorm_gaussSmooth_sub_le`.
* `norm_weylOpHBounded_sub_antiWickH_le`, `sharp_garding`, `garding_lower_bound`.
* `thm_sharp_garding`: Lecture 11 capstone (`thm:q2-sharp-garding`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter Complex Real ContinuousLinearMap
open BotgeQuantum2Lean.PhaseSpace

namespace BotgeQuantum2Lean.Semiclassical

local instance instIsAddHaarMeasurePhaseSG (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsAddHaarMeasure := by
  change (Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))).IsAddHaarMeasure
  infer_instance

local instance instIsNegInvariantPhaseSG (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsNegInvariant :=
  ⟨by
    change Measure.map (Prod.map Neg.neg Neg.neg) (Measure.prod volume volume) =
      Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,
      Measure.map_neg_eq_self]⟩

/-! ### Phase-space Gaussian smoothing kernel and moments -/

section GaussianSmoothing

/-- Normalized phase-space Gaussian kernel at scale `ℏ > 0`:
`G_ℏ(q, p) = (π ℏ)^{-n} exp(-(‖q‖² + ‖p‖²) / ℏ)`. -/
def gaussSmoothKernel (n : ℕ) (h : ℝ) (z : Rn n × Rn n) : ℝ :=
  (Real.pi * h)⁻¹ ^ n * Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / h)

theorem gaussSmoothKernel_nonneg (n : ℕ) {h : ℝ} (hh : 0 < h) (z : Rn n × Rn n) :
    0 ≤ gaussSmoothKernel n h z := by
  unfold gaussSmoothKernel; positivity

theorem gaussSmoothKernel_even (n : ℕ) (h : ℝ) (z : Rn n × Rn n) :
    gaussSmoothKernel n h (-z) = gaussSmoothKernel n h z := by
  unfold gaussSmoothKernel; simp

private lemma integral_gauss_1d_rn (n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∫ x : Rn n, Real.exp (-(‖x‖ ^ 2) / h) = (Real.pi * h) ^ ((n : ℝ) / 2) := by
  have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp'
    (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
    (fun x : Rn n => Real.exp (-(‖x‖ ^ 2) / h))
  simp only [MeasurableEquiv.coe_toLp] at hmp
  rw [← hmp]
  have hconv : (fun v : Fin n → ℝ => Real.exp (-(‖WithLp.toLp 2 v‖ ^ 2) / h)) =
      fun v => ∏ j : Fin n, Real.exp (-(v j ^ 2) / h) := by
    ext v; rw [← Real.exp_sum]
    congr 1
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
  rw [hconv, integral_fintype_prod_volume_eq_prod
    (f := fun (_ : Fin n) (t : ℝ) => Real.exp (-(t ^ 2) / h))]
  have h1 : ∫ t : ℝ, Real.exp (-(t ^ 2) / h) = Real.sqrt (Real.pi * h) := by
    have hg := integral_gaussian (h⁻¹)
    simpa [div_eq_mul_inv, mul_comm, Real.div_sqrt] using hg
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

theorem gaussSmoothKernel_integrable_and_integral_eq_one (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Integrable (gaussSmoothKernel n h) volume ∧
    ∫ z : Rn n × Rn n, gaussSmoothKernel n h z = 1 := by
  have h1 : Integrable (fun x : Rn n => Real.exp (-(‖x‖ ^ 2) / h)) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Rn n) (b := ((h⁻¹ : ℝ) : ℂ)) (by exact_mod_cast inv_pos.mpr hh) 0 0).norm.congr
      (Eventually.of_forall fun x => by
        dsimp only; rw [Complex.norm_exp]; congr 1
        have : (-((h⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rn n), x⟫_ℝ : ℂ)) =
            ((-(‖x‖ ^ 2) / h : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re])
  have hprod : Integrable (fun z : Rn n × Rn n =>
      Real.exp (-(‖z.1‖ ^ 2) / h) * Real.exp (-(‖z.2‖ ^ 2) / h)) volume := h1.mul_prod h1
  have heq : gaussSmoothKernel n h = fun z =>
      (Real.pi * h)⁻¹ ^ n * (Real.exp (-(‖z.1‖ ^ 2) / h) * Real.exp (-(‖z.2‖ ^ 2) / h)) := by
    ext z; unfold gaussSmoothKernel; rw [← Real.exp_add]; congr 2; ring
  rw [heq]
  refine ⟨hprod.const_mul _, ?_⟩
  rw [integral_const_mul]
  change (Real.pi * h)⁻¹ ^ n * ∫ z : Rn n × Rn n,
    Real.exp (-(‖z.1‖ ^ 2) / h) * Real.exp (-(‖z.2‖ ^ 2) / h) ∂(volume.prod volume) = 1
  rw [MeasureTheory.integral_prod_mul (f := fun x : Rn n => Real.exp (-(‖x‖ ^ 2) / h))
    (g := fun y : Rn n => Real.exp (-(‖y‖ ^ 2) / h)), integral_gauss_1d_rn n hh,
    ← Real.rpow_add (by positivity), show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
    Real.rpow_natCast, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]

/-- Exact Gaussian second moment bound: `∫ ‖z‖² G_ℏ(z) dz ≤ n ℏ`. -/
theorem gaussSmoothKernel_second_moment_le (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z : Rn n × Rn n => ‖z‖ ^ 2 * gaussSmoothKernel n h z) volume ∧
    ∫ z : Rn n × Rn n, ‖z‖ ^ 2 * gaussSmoothKernel n h z ≤ (n : ℝ) * h := by
  have h1d_base : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / h)) volume := by
    refine (integrable_exp_neg_mul_sq (inv_pos.mpr hh)).congr (Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv, mul_comm]
  have h1d_val : ∫ x : ℝ, Real.exp (-(x ^ 2) / h) = Real.sqrt (Real.pi * h) := by
    have hg := integral_gaussian h⁻¹
    simpa [div_eq_mul_inv, mul_comm, Real.div_sqrt] using hg
  have h1d_sq_int : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2) / h)) volume := by
    have hg := integrable_rpow_mul_exp_neg_mul_sq (inv_pos.mpr hh) (s := 2) (by norm_num)
    refine hg.congr (Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv, mul_comm]
  have h1d_sq_val : ∫ x : ℝ, x ^ 2 * Real.exp (-(x ^ 2) / h) =
      (h / 2) * Real.sqrt (Real.pi * h) := by
    let F : ℝ → ℝ := fun x => -(h / 2) * x * Real.exp (-(x ^ 2) / h)
    let f : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-(x ^ 2) / h) - (h / 2) * Real.exp (-(x ^ 2) / h)
    have hderiv : ∀ x : ℝ, HasDerivAt F (f x) x := fun x => by
      have harg : HasDerivAt (fun u : ℝ => -(u ^ 2) / h) (-(2 * x) / h) x := by
        simpa [mul_comm] using ((hasDerivAt_pow 2 x).neg).div_const h
      have h1 : HasDerivAt (fun u : ℝ => -(h / 2) * u) (-(h / 2)) x := by
        simpa using (hasDerivAt_id x).const_mul (-(h / 2))
      refine (h1.mul harg.exp).congr_deriv ?_
      dsimp only [f]; field_simp [hh.ne']; ring
    have hF_bd : ∀ x : ℝ, ‖F x‖ ≤ (h / 2) * |x| * Real.exp (-(x ^ 2) / h) := fun x => by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < h / 2), abs_of_pos (Real.exp_pos _)]
    have htend : Tendsto F atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => (h / 2) * (h / x)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul (h / 2)
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc ‖F x‖ ≤ (h / 2) * x * Real.exp (-(x ^ 2) / h) := by
            simpa [abs_of_pos hx] using hF_bd x
        _ = (h / 2) * x / Real.exp (x ^ 2 / h) := by
            rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
        _ ≤ (h / 2) * x / (x ^ 2 / h) := by
            gcongr; linarith [Real.add_one_le_exp (x ^ 2 / h)]
        _ = (h / 2) * (h / x) := by field_simp [hx.ne', hh.ne']
    have htend_bot : Tendsto F atBot (𝓝 0) := by
      have hodd : ∀ x, F (-x) = -F x := fun x => by dsimp only [F]; simp
      have : F = fun x => -F (-x) := by ext x; rw [hodd, neg_neg]
      rw [this]
      simpa using (htend.comp tendsto_neg_atBot_atTop).neg
    have hftc := integral_of_hasDerivAt_of_tendsto hderiv
      (h1d_sq_int.sub (h1d_base.const_mul (h / 2))) htend_bot htend
    rw [sub_self] at hftc
    dsimp only [f] at hftc
    rw [integral_sub h1d_sq_int (h1d_base.const_mul _), integral_const_mul, h1d_val] at hftc
    linarith
  have hrn_int : Integrable (fun x : Rn n => Real.exp (-(‖x‖ ^ 2) / h)) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Rn n) (b := ((h⁻¹ : ℝ) : ℂ)) (by exact_mod_cast inv_pos.mpr hh) 0 0).norm.congr
      (Eventually.of_forall fun x => by
        dsimp only; rw [Complex.norm_exp]; congr 1
        have : (-((h⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rn n), x⟫_ℝ : ℂ)) =
            ((-(‖x‖ ^ 2) / h : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re])
  have hrn_sq_int : Integrable (fun x : Rn n => ‖x‖ ^ 2 * Real.exp (-(‖x‖ ^ 2) / h)) volume := by
    have hmp := (PiLp.volume_preserving_toLp (Fin n)).symm (MeasurableEquiv.toLp 2 (Fin n → ℝ))
    have hvec : Integrable (fun v : Fin n → ℝ =>
        (∑ j : Fin n, v j ^ 2) * ∏ i : Fin n, Real.exp (-(v i ^ 2) / h)) volume := by
      simp_rw [Finset.sum_mul]
      refine integrable_finsetSum _ fun j _ => ?_
      have heq : (fun v : Fin n → ℝ => v j ^ 2 * ∏ i : Fin n, Real.exp (-(v i ^ 2) / h)) =
          fun v => ∏ i : Fin n, (if i = j then v i ^ 2 * Real.exp (-(v i ^ 2) / h)
            else Real.exp (-(v i ^ 2) / h)) := by
        ext v
        rw [← Finset.mul_prod_erase Finset.univ
            (fun i => if i = j then v i ^ 2 * Real.exp (-(v i ^ 2) / h)
              else Real.exp (-(v i ^ 2) / h)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i => Real.exp (-(v i ^ 2) / h))
            (Finset.mem_univ j)]
        simp only [↓reduceIte]; rw [← mul_assoc]; congr 1
        exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [heq]
      change Integrable _ (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      exact Integrable.fintype_prod
        (f := fun i t => if i = j then t ^ 2 * Real.exp (-(t ^ 2) / h)
          else Real.exp (-(t ^ 2) / h))
        fun i => by split_ifs <;> assumption
    refine (hmp.integrable_comp_of_integrable hvec).congr (Eventually.of_forall fun x => ?_)
    dsimp only [Function.comp_apply]
    congr 1
    · rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    · rw [← Real.exp_sum]; congr 1
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
  have hrn_sq_val : ∫ x : Rn n, ‖x‖ ^ 2 * Real.exp (-(‖x‖ ^ 2) / h) =
      (n : ℝ) * (h / 2) * (Real.pi * h) ^ ((n : ℝ) / 2) := by
    have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (fun x : Rn n => ‖x‖ ^ 2 * Real.exp (-(‖x‖ ^ 2) / h))
    simp only [MeasurableEquiv.coe_toLp] at hmp
    rw [← hmp]
    have hconv : (fun v : Fin n → ℝ =>
          ‖WithLp.toLp 2 v‖ ^ 2 * Real.exp (-(‖WithLp.toLp 2 v‖ ^ 2) / h)) =
        fun v => ∑ j : Fin n, ∏ i : Fin n,
          (if i = j then v i ^ 2 * Real.exp (-(v i ^ 2) / h) else Real.exp (-(v i ^ 2) / h)) := by
      ext v
      have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin n, v j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
      have h2 : Real.exp (-(‖WithLp.toLp 2 v‖ ^ 2) / h) =
          ∏ i : Fin n, Real.exp (-(v i ^ 2) / h) := by
        rw [h1, ← Real.exp_sum]; congr 1
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
      rw [h2, h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ
          (fun i => if i = j then v i ^ 2 * Real.exp (-(v i ^ 2) / h)
            else Real.exp (-(v i ^ 2) / h)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i => Real.exp (-(v i ^ 2) / h))
          (Finset.mem_univ j)]
      simp only [↓reduceIte]; rw [← mul_assoc]; congr 1
      exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [hconv, integral_finsetSum _ fun j _ => by
      change Integrable _ (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      exact Integrable.fintype_prod
        (f := fun i t => if i = j then t ^ 2 * Real.exp (-(t ^ 2) / h)
          else Real.exp (-(t ^ 2) / h))
        fun i => by split_ifs <;> assumption]
    have hterm : ∀ j : Fin n, ∫ v : Fin n → ℝ, ∏ i : Fin n,
          (if i = j then v i ^ 2 * Real.exp (-(v i ^ 2) / h) else Real.exp (-(v i ^ 2) / h)) =
        (h / 2) * (Real.pi * h) ^ ((n : ℝ) / 2) := fun j => by
      rw [integral_fintype_prod_volume_eq_prod
        (f := fun i t => if i = j then t ^ 2 * Real.exp (-(t ^ 2) / h)
          else Real.exp (-(t ^ 2) / h))]
      have heq_f : ∀ i : Fin n, ∫ t : ℝ,
            (if i = j then t ^ 2 * Real.exp (-(t ^ 2) / h) else Real.exp (-(t ^ 2) / h)) =
          (if i = j then h / 2 else 1) * Real.sqrt (Real.pi * h) := fun i => by
        split_ifs
        · exact h1d_sq_val
        · rw [one_mul]; exact h1d_val
      simp_rw [heq_f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_int : Integrable (fun z : Rn n × Rn n =>
      (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * gaussSmoothKernel n h z) volume := by
    have h1 := hrn_sq_int.mul_prod hrn_int
    have h2 := hrn_int.mul_prod hrn_sq_int
    refine ((h1.add h2).const_mul ((Real.pi * h)⁻¹ ^ n)).congr (Eventually.of_forall fun z => ?_)
    unfold gaussSmoothKernel
    dsimp only [Pi.add_apply]
    rw [show -(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / h = -(‖z.1‖ ^ 2) / h + -(‖z.2‖ ^ 2) / h by ring,
      Real.exp_add]
    ring
  have hdom_sq : ∀ z : Rn n × Rn n, ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := fun z => by
    have hdef : ‖z‖ = max ‖z.1‖ ‖z.2‖ := rfl
    rw [hdef]
    by_cases hle : ‖z.1‖ ≤ ‖z.2‖
    · rw [max_eq_right hle]; linarith [sq_nonneg ‖z.1‖]
    · push Not at hle; rw [max_eq_left hle.le]; linarith [sq_nonneg ‖z.2‖]
  have hnorm_int : Integrable (fun z : Rn n × Rn n => ‖z‖ ^ 2 * gaussSmoothKernel n h z) volume :=
    hsum_int.mono'
      (((continuous_norm.pow 2).mul (continuous_const.mul
        (Real.continuous_exp.comp (((continuous_norm.comp continuous_fst).pow 2 |>.add
          ((continuous_norm.comp continuous_snd).pow 2)).neg.div_const h)))).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussSmoothKernel_nonneg n hh z))]
        exact mul_le_mul_of_nonneg_right (hdom_sq z) (gaussSmoothKernel_nonneg n hh z))
  refine ⟨hnorm_int, ?_⟩
  calc ∫ z : Rn n × Rn n, ‖z‖ ^ 2 * gaussSmoothKernel n h z
      ≤ ∫ z : Rn n × Rn n, (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * gaussSmoothKernel n h z :=
        integral_mono hnorm_int hsum_int fun z =>
          mul_le_mul_of_nonneg_right (hdom_sq z) (gaussSmoothKernel_nonneg n hh z)
    _ = (Real.pi * h)⁻¹ ^ n *
          ((∫ x : Rn n, ‖x‖ ^ 2 * Real.exp (-(‖x‖ ^ 2) / h)) *
           (∫ y : Rn n, Real.exp (-(‖y‖ ^ 2) / h)) +
           (∫ x : Rn n, Real.exp (-(‖x‖ ^ 2) / h)) *
           (∫ y : Rn n, ‖y‖ ^ 2 * Real.exp (-(‖y‖ ^ 2) / h))) := by
        have heq : (fun z : Rn n × Rn n => (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * gaussSmoothKernel n h z) =
            fun z => (Real.pi * h)⁻¹ ^ n *
              ((‖z.1‖ ^ 2 * Real.exp (-(‖z.1‖ ^ 2) / h)) * Real.exp (-(‖z.2‖ ^ 2) / h) +
               Real.exp (-(‖z.1‖ ^ 2) / h) * (‖z.2‖ ^ 2 * Real.exp (-(‖z.2‖ ^ 2) / h))) := by
          ext z; unfold gaussSmoothKernel
          rw [show -(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / h = -(‖z.1‖ ^ 2) / h + -(‖z.2‖ ^ 2) / h by ring,
            Real.exp_add]; ring
        rw [heq, integral_const_mul]
        change (Real.pi * h)⁻¹ ^ n *
          ∫ z, ((‖z.1‖ ^ 2 * Real.exp (-(‖z.1‖ ^ 2) / h)) * Real.exp (-(‖z.2‖ ^ 2) / h) +
            Real.exp (-(‖z.1‖ ^ 2) / h) * (‖z.2‖ ^ 2 * Real.exp (-(‖z.2‖ ^ 2) / h)))
            ∂(volume.prod volume) = _
        rw [integral_add (hrn_sq_int.mul_prod hrn_int) (hrn_int.mul_prod hrn_sq_int),
          MeasureTheory.integral_prod_mul
            (f := fun x : Rn n => ‖x‖ ^ 2 * Real.exp (-(‖x‖ ^ 2) / h))
            (g := fun y : Rn n => Real.exp (-(‖y‖ ^ 2) / h)),
          MeasureTheory.integral_prod_mul
            (f := fun x : Rn n => Real.exp (-(‖x‖ ^ 2) / h))
            (g := fun y : Rn n => ‖y‖ ^ 2 * Real.exp (-(‖y‖ ^ 2) / h))]
    _ = (n : ℝ) * h := by
        rw [hrn_sq_val, integral_gauss_1d_rn n hh]
        have hpow : (Real.pi * h) ^ ((n : ℝ) / 2) * (Real.pi * h) ^ ((n : ℝ) / 2) =
            (Real.pi * h) ^ n := by
          rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
            Real.rpow_natCast]
        calc (Real.pi * h)⁻¹ ^ n *
              ((n : ℝ) * (h / 2) * (Real.pi * h) ^ ((n : ℝ) / 2) *
                (Real.pi * h) ^ ((n : ℝ) / 2) +
               (Real.pi * h) ^ ((n : ℝ) / 2) *
                ((n : ℝ) * (h / 2) * (Real.pi * h) ^ ((n : ℝ) / 2)))
            = (Real.pi * h)⁻¹ ^ n *
              ((n : ℝ) * h * ((Real.pi * h) ^ ((n : ℝ) / 2) *
                (Real.pi * h) ^ ((n : ℝ) / 2))) := by ring
          _ = (Real.pi * h)⁻¹ ^ n * (Real.pi * h) ^ n * ((n : ℝ) * h) := by rw [hpow]; ring
          _ = (n : ℝ) * h := by
              rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]

/-- Gaussian-smoothed symbol `(G_ℏ * a)(z) = ∫ G_ℏ(w) a(z - w) dw`. -/
def gaussSmooth (n : ℕ) (h : ℝ) (a : Rn n × Rn n → ℂ) (z : Rn n × Rn n) : ℂ :=
  ∫ w : Rn n × Rn n, (gaussSmoothKernel n h w : ℂ) * a (z - w)

private lemma contDiff_and_iteratedFDeriv_gaussConv {n : ℕ} {h : ℝ} (hh : 0 < h) :
    ∀ (m : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : Rn n × Rn n → E), ContDiff ℝ m f →
      (∀ k ≤ m, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C) →
      ContDiff ℝ m (fun z => ∫ w, gaussSmoothKernel n h w • f (z - w)) ∧
      ∀ z : Rn n × Rn n,
        iteratedFDeriv ℝ m (fun z => ∫ w, gaussSmoothKernel n h w • f (z - w)) z =
          ∫ w : Rn n × Rn n, gaussSmoothKernel n h w • iteratedFDeriv ℝ m f (z - w) := by
  have hG := gaussSmoothKernel_integrable_and_integral_eq_one n hh
  have hG_nn := gaussSmoothKernel_nonneg n hh
  intro m
  induction m with
  | zero =>
      intro E _ _ _ f hf hbd
      obtain ⟨C, hC⟩ := hbd 0 le_rfl
      have hC0 : ∀ x, ‖f x‖ ≤ C := fun x => by simpa [norm_iteratedFDeriv_zero] using hC x
      have hcont : Continuous (fun z => ∫ w, gaussSmoothKernel n h w • f (z - w)) :=
        continuous_of_dominated (bound := fun w => gaussSmoothKernel n h w * C)
          (fun z => hG.1.aestronglyMeasurable.smul
            (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (fun z => Eventually.of_forall fun w => by
            rw [norm_smul, Real.norm_of_nonneg (hG_nn w)]
            exact mul_le_mul_of_nonneg_left (hC0 _) (hG_nn w))
          (hG.1.mul_const C)
          (Eventually.of_forall fun w =>
            continuous_const.smul (hf.continuous.comp (continuous_id.sub continuous_const)))
      refine ⟨contDiff_zero.mpr hcont, fun z => ?_⟩
      let ev0 := (continuousMultilinearCurryFin0 ℝ (Rn n × Rn n) E).symm
        |>.toLinearIsometry.toContinuousLinearMap
      have hint_f : Integrable (fun w => gaussSmoothKernel n h w • f (z - w)) volume :=
        (hG.1.mul_const C).mono'
          (hG.1.aestronglyMeasurable.smul
            (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            rw [norm_smul, Real.norm_of_nonneg (hG_nn w)]
            exact mul_le_mul_of_nonneg_left (hC0 _) (hG_nn w))
      have heq : iteratedFDeriv ℝ 0 (fun z => ∫ w, gaussSmoothKernel n h w • f (z - w)) z =
          ev0 (∫ w, gaussSmoothKernel n h w • f (z - w)) := by
        ext v; simp [ev0, iteratedFDeriv_zero_apply]
      rw [heq, ← ev0.integral_comp_comm hint_f]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      ext v; simp [ev0, iteratedFDeriv_zero_apply]
  | succ m ih =>
      intro E _ _ _ f hf hbd
      obtain ⟨C0, hC0⟩ := hbd 0 (Nat.zero_le _)
      obtain ⟨C1, hC1⟩ := hbd 1 (Nat.succ_le_succ (Nat.zero_le m))
      have hf0 : ∀ x, ‖f x‖ ≤ C0 := fun x => by simpa [norm_iteratedFDeriv_zero] using hC0 x
      have hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ C1 := fun x => by
        simpa [norm_iteratedFDeriv_one] using hC1 x
      have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
      have hbf_cd : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
      have hbf_bd : ∀ k ≤ m, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ ≤ C :=
        fun k hk => by
          obtain ⟨C, hC⟩ := hbd (k + 1) (Nat.succ_le_succ hk)
          refine ⟨C, fun x => ?_⟩
          rw [norm_iteratedFDeriv_fderiv]
          exact hC x
      have hF_deriv : ∀ z : Rn n × Rn n,
          HasFDerivAt (fun x => ∫ w, gaussSmoothKernel n h w • f (x - w))
            (∫ w, gaussSmoothKernel n h w • fderiv ℝ f (z - w)) z := fun z => by
        have hint0 : Integrable (fun w => gaussSmoothKernel n h w • f (z - w)) volume :=
          (hG.1.mul_const C0).mono'
            (hG.1.aestronglyMeasurable.smul
              (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
            (Eventually.of_forall fun w => by
              rw [norm_smul, Real.norm_of_nonneg (hG_nn w)]
              exact mul_le_mul_of_nonneg_left (hf0 _) (hG_nn w))
        exact hasFDerivAt_integral_of_dominated_of_fderiv_le
          (F := fun x w => gaussSmoothKernel n h w • f (x - w))
          (F' := fun x w => gaussSmoothKernel n h w • fderiv ℝ f (x - w))
          (bound := fun w => gaussSmoothKernel n h w * C1)
          (s := Metric.ball z 1) (Metric.ball_mem_nhds z zero_lt_one)
          (Eventually.of_forall fun x => hG.1.aestronglyMeasurable.smul
            (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          hint0
          (hG.1.aestronglyMeasurable.smul
            (hbf_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun w x _ => by
            rw [norm_smul, Real.norm_of_nonneg (hG_nn w)]
            exact mul_le_mul_of_nonneg_left (hf1 _) (hG_nn w))
          (hG.1.mul_const C1)
          (Eventually.of_forall fun w x _ => by
            have hd : HasFDerivAt (fun u => f (u - w)) (fderiv ℝ f (x - w)) x := by
              have hcomp := (hf_diff (x - w)).hasFDerivAt.comp x
                ((hasFDerivAt_id x).sub_const w)
              rw [ContinuousLinearMap.comp_id] at hcomp
              exact hcomp
            exact hd.const_smul (gaussSmoothKernel n h w))
      have hfd_eq : fderiv ℝ (fun x => ∫ w, gaussSmoothKernel n h w • f (x - w)) =
          fun z => ∫ w, gaussSmoothKernel n h w • fderiv ℝ f (z - w) :=
        funext fun z => (hF_deriv z).fderiv
      obtain ⟨hcd_df, heq_df⟩ := ih (fderiv ℝ f) hbf_cd hbf_bd
      have hcd_succ : ContDiff ℝ (m + 1) (fun z => ∫ w, gaussSmoothKernel n h w • f (z - w)) :=
        contDiff_succ_iff_fderiv.mpr ⟨fun z => (hF_deriv z).differentiableAt, by simp,
          hfd_eq ▸ hcd_df⟩
      refine ⟨hcd_succ, fun z => ?_⟩
      obtain ⟨Cm, hCm⟩ := hbf_bd m le_rfl
      have hint_iter : Integrable (fun w =>
          gaussSmoothKernel n h w • iteratedFDeriv ℝ m (fderiv ℝ f) (z - w)) volume :=
        (hG.1.mul_const Cm).mono'
          (hG.1.aestronglyMeasurable.smul
            ((hbf_cd.continuous_iteratedFDeriv le_rfl).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            rw [norm_smul, Real.norm_of_nonneg (hG_nn w)]
            exact mul_le_mul_of_nonneg_left (hCm _) (hG_nn w))
      let ev := (continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin (m + 1) => Rn n × Rn n) E)
        |>.symm.toLinearIsometry.toContinuousLinearMap
      have hstep : iteratedFDeriv ℝ (m + 1)
            (fun x => ∫ w, gaussSmoothKernel n h w • f (x - w)) z =
          ev (iteratedFDeriv ℝ m
            (fderiv ℝ (fun x => ∫ w, gaussSmoothKernel n h w • f (x - w))) z) := by
        ext v; simp [ev, iteratedFDeriv_succ_apply_right]
      rw [hstep, hfd_eq, heq_df z, ← ev.integral_comp_comm hint_iter]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      ext v; simp [ev, iteratedFDeriv_succ_apply_right]

private lemma contDiff_and_iteratedFDeriv_gaussSmooth {n N : ℕ} {h : ℝ} (hh : 0 < h)
    {a : Rn n × Rn n → ℂ} (ha : IsBoundedSymbol n N a) :
    ∀ m ≤ N, ContDiff ℝ m (gaussSmooth n h a) ∧
      ∀ z : Rn n × Rn n,
        iteratedFDeriv ℝ m (gaussSmooth n h a) z =
          ∫ w : Rn n × Rn n, gaussSmoothKernel n h w • iteratedFDeriv ℝ m a (z - w) := by
  have hgs_eq : gaussSmooth n h a =
      fun z => ∫ w, gaussSmoothKernel n h w • a (z - w) := by
    ext z; unfold gaussSmooth
    exact integral_congr_ae (Eventually.of_forall fun w => (Complex.real_smul).symm)
  intro m hm
  rw [hgs_eq]
  exact contDiff_and_iteratedFDeriv_gaussConv hh m a (ha.1.of_le (by exact_mod_cast hm))
    fun k hk => ha.2 k (hk.trans hm)

theorem gaussSmooth_isBoundedSymbol {n N : ℕ} {h : ℝ} (hh : 0 < h)
    {a : Rn n × Rn n → ℂ} (ha : IsBoundedSymbol n N a) :
    IsBoundedSymbol n N (gaussSmooth n h a) := by
  have hall := contDiff_and_iteratedFDeriv_gaussSmooth hh ha
  have hG := gaussSmoothKernel_integrable_and_integral_eq_one n hh
  have hG_nn := gaussSmoothKernel_nonneg n hh
  refine ⟨(hall N le_rfl).1, fun m hm => ⟨symbolOrderNorm m a, fun z => ?_⟩⟩
  rw [(hall m hm).2 z]
  calc ‖∫ w, gaussSmoothKernel n h w • iteratedFDeriv ℝ m a (z - w)‖
      ≤ ∫ w, ‖gaussSmoothKernel n h w • iteratedFDeriv ℝ m a (z - w)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w, gaussSmoothKernel n h w * symbolOrderNorm m a := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hG.1.mul_const _) (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (hG_nn w)]
        exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_symbolOrderNorm ha hm (z - w))
          (hG_nn w)
    _ = symbolOrderNorm m a := by rw [integral_mul_const, hG.2, one_mul]

/-- `O(ℏ)` Gaussian smoothing error in the `C^m` seminorm:
`‖G_ℏ * a - a‖_{C^m} ≤ (n / 2) ℏ ‖a‖_{C^{m+2}}`. -/
theorem symbolOrderNorm_gaussSmooth_sub_le {n N m : ℕ} {h : ℝ} (hh : 0 < h)
    {a : Rn n × Rn n → ℂ} (ha : IsBoundedSymbol n N a) (hm : m + 2 ≤ N) :
    symbolOrderNorm m (gaussSmooth n h a - a) ≤
      ((n : ℝ) / 2) * h * symbolOrderNorm (m + 2) a := by
  have hall := contDiff_and_iteratedFDeriv_gaussSmooth hh ha
  have hG := gaussSmoothKernel_integrable_and_integral_eq_one n hh
  have hG_nn := gaussSmoothKernel_nonneg n hh
  have hG2 := gaussSmoothKernel_second_moment_le n hh
  have hcd_m_a : ContDiff ℝ m a := ha.1.of_le (by exact_mod_cast (by omega : m ≤ N))
  have hcd_m_gs : ContDiff ℝ m (gaussSmooth n h a) := (hall m (by omega)).1
  have hcd_iter : ContDiff ℝ 2 (iteratedFDeriv ℝ m a) :=
    ha.1.iteratedFDeriv_right (m := 2) (i := m) (by exact_mod_cast (by omega : 2 + m ≤ N))
  have hiter_bd : ∀ u, ‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m a)) u‖ ≤
      symbolOrderNorm (m + 2) a := fun u => by
    have hstep1 : ‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m a)) u‖ =
        ‖fderiv ℝ (iteratedFDeriv ℝ (m + 1) a) u‖ := by
      have hcomp : iteratedFDeriv ℝ (m + 1) a =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Rn n × Rn n) ℂ).symm ∘
            fderiv ℝ (iteratedFDeriv ℝ m a) := by
        ext x v; simp [iteratedFDeriv_succ_eq_comp_left]
      have hl := ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => Rn n × Rn n) ℂ).symm).norm_iteratedFDeriv_comp_left
        (f := fderiv ℝ (iteratedFDeriv ℝ m a)) (x := u) 1
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), ← norm_iteratedFDeriv_one (𝕜 := ℝ),
        hcomp, hl]
    have hstep2 : ‖fderiv ℝ (iteratedFDeriv ℝ (m + 1) a) u‖ =
        ‖iteratedFDeriv ℝ (m + 2) a u‖ := by
      have hcomp : iteratedFDeriv ℝ (m + 2) a u =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 2) => Rn n × Rn n) ℂ).symm
            (fderiv ℝ (iteratedFDeriv ℝ (m + 1) a) u) := by
        ext v; simp [iteratedFDeriv_succ_eq_comp_left]
      rw [hcomp, LinearIsometryEquiv.norm_map]
    rw [hstep1, hstep2]
    exact norm_iteratedFDeriv_le_symbolOrderNorm ha hm u
  refine ciSup_le fun z => ?_
  set F := iteratedFDeriv ℝ m a
  have hF_bd : ∀ x, ‖F x‖ ≤ symbolOrderNorm m a :=
    norm_iteratedFDeriv_le_symbolOrderNorm ha (by omega)
  have hdiff_eq : iteratedFDeriv ℝ m (gaussSmooth n h a - a) z =
      (1 / 2 : ℝ) • ∫ w, gaussSmoothKernel n h w • (F (z + w) + F (z - w) - (2 : ℝ) • F z) := by
    rw [iteratedFDeriv_sub_apply (hcd_m_gs.contDiffAt) (hcd_m_a.contDiffAt),
      (hall m (by omega)).2 z]
    have h1_int : Integrable (fun w => gaussSmoothKernel n h w • F (z - w)) volume :=
      (hG.1.mul_const (symbolOrderNorm m a)).mono'
        (hG.1.aestronglyMeasurable.smul
          (hcd_iter.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun w => by
          rw [norm_smul, Real.norm_of_nonneg (hG_nn w)]
          exact mul_le_mul_of_nonneg_left (hF_bd _) (hG_nn w))
    have h2_int : Integrable (fun w => gaussSmoothKernel n h w • F (z + w)) volume :=
      (hG.1.mul_const (symbolOrderNorm m a)).mono'
        (hG.1.aestronglyMeasurable.smul
          (hcd_iter.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun w => by
          rw [norm_smul, Real.norm_of_nonneg (hG_nn w)]
          exact mul_le_mul_of_nonneg_left (hF_bd _) (hG_nn w))
    have h0_int : Integrable (fun w => gaussSmoothKernel n h w • F z) volume := hG.1.smul_const _
    have heven : ∫ w, gaussSmoothKernel n h w • F (z + w) =
        ∫ w, gaussSmoothKernel n h w • F (z - w) := by
      have hneg := integral_neg_eq_self (μ := volume) (fun w => gaussSmoothKernel n h w • F (z + w))
      rw [← hneg]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [gaussSmoothKernel_even, sub_eq_add_neg]
    have hFz : F z = ∫ w, gaussSmoothKernel n h w • F z := by
      rw [integral_smul_const, hG.2, one_smul]
    change (∫ w, gaussSmoothKernel n h w • F (z - w)) - F z = _
    calc (∫ w, gaussSmoothKernel n h w • F (z - w)) - F z
        = (1 / 2 : ℝ) • ((∫ w, gaussSmoothKernel n h w • F (z + w)) +
            (∫ w, gaussSmoothKernel n h w • F (z - w)) - (2 : ℝ) • F z) := by
          rw [heven, hFz]; module
      _ = (1 / 2 : ℝ) • ∫ w, gaussSmoothKernel n h w • (F (z + w) + F (z - w) - (2 : ℝ) • F z) := by
          congr 1
          conv_lhs => rw [hFz]
          have hadd_i : (∫ w, gaussSmoothKernel n h w • F (z + w)) +
              (∫ w, gaussSmoothKernel n h w • F (z - w)) =
              ∫ w, (gaussSmoothKernel n h w • F (z + w) +
                gaussSmoothKernel n h w • F (z - w)) := (integral_add h2_int h1_int).symm
          have hsm_i : (2 : ℝ) • ∫ w, gaussSmoothKernel n h w • F z =
              ∫ w, (2 : ℝ) • (gaussSmoothKernel n h w • F z) :=
            (integral_smul (2 : ℝ) _).symm
          rw [hadd_i, hsm_i]
          have hsub_i := (integral_sub (h2_int.add h1_int) (h0_int.smul (2 : ℝ))).symm
          rw [show (∫ w, gaussSmoothKernel n h w • F (z + w) +
                gaussSmoothKernel n h w • F (z - w)) -
              ∫ w, (2 : ℝ) • (gaussSmoothKernel n h w • F z) =
              ∫ w, ((gaussSmoothKernel n h w • F (z + w) +
                gaussSmoothKernel n h w • F (z - w)) -
                (2 : ℝ) • (gaussSmoothKernel n h w • F z)) from hsub_i]
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          simp only [smul_sub, smul_add, smul_comm (2 : ℝ)]
  have htaylor : ∀ w : Rn n × Rn n,
      ‖F (z + w) + F (z - w) - (2 : ℝ) • F z‖ ≤ symbolOrderNorm (m + 2) a * ‖w‖ ^ 2 := fun w => by
    let φ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => Rn n × Rn n) ℂ :=
      fun t => F (z + t • w) + F (z - t • w) - (2 : ℝ) • F z
    let φ' : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => Rn n × Rn n) ℂ :=
      fun t => fderiv ℝ F (z + t • w) w - fderiv ℝ F (z - t • w) w
    have hF_diff : Differentiable ℝ F := hcd_iter.differentiable (by norm_num)
    have hDF_diff : Differentiable ℝ (fderiv ℝ F) :=
      (hcd_iter.fderiv_right (by norm_num)).differentiable one_ne_zero
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => by
      have hp : HasDerivAt (fun s : ℝ => F (z + s • w)) (fderiv ℝ F (z + t • w) w) t := by
        have hlin : HasDerivAt (fun s : ℝ => z + s • w) w t := by
          have := ((hasDerivAt_id t).smul_const w).const_add z
          rw [one_smul] at this; exact this
        exact (hF_diff (z + t • w)).hasFDerivAt.comp_hasDerivAt t hlin
      have hm_d : HasDerivAt (fun s : ℝ => F (z - s • w)) (-(fderiv ℝ F (z - t • w) w)) t := by
        have hlin : HasDerivAt (fun s : ℝ => z - s • w) (-w) t := by
          have := (hasDerivAt_const t z).sub ((hasDerivAt_id t).smul_const w)
          rw [one_smul, zero_sub] at this; exact this
        have hcomp := (hF_diff (z - t • w)).hasFDerivAt.comp_hasDerivAt t hlin
        rw [map_neg] at hcomp; exact hcomp
      have hsub := (hp.add hm_d).sub_const ((2 : ℝ) • F z)
      rw [← sub_eq_add_neg] at hsub
      exact hsub
    have hφ'_cont : Continuous φ' := by
      have hc : Continuous (fderiv ℝ F) := hcd_iter.continuous_fderiv (by norm_num)
      exact ((hc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).sub
        ((hc.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
          continuous_const)
    have hφ'_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖φ' t‖ ≤ 2 * symbolOrderNorm (m + 2) a * ‖w‖ ^ 2 * t := fun t ht => by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (f := fderiv ℝ F)
        (fun u _ => hDF_diff u) (fun u _ => hiter_bd u) convex_univ
        (Set.mem_univ (z - t • w)) (Set.mem_univ (z + t • w))
      have hdist : ‖(z + t • w) - (z - t • w)‖ = 2 * t * ‖w‖ := by
        rw [show (z + t • w) - (z - t • w) = (2 * t) • w by module,
          norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      rw [hdist] at hmv
      calc ‖fderiv ℝ F (z + t • w) w - fderiv ℝ F (z - t • w) w‖
          = ‖(fderiv ℝ F (z + t • w) - fderiv ℝ F (z - t • w)) w‖ := rfl
        _ ≤ ‖fderiv ℝ F (z + t • w) - fderiv ℝ F (z - t • w)‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (symbolOrderNorm (m + 2) a * (2 * t * ‖w‖)) * ‖w‖ :=
            mul_le_mul_of_nonneg_right hmv (norm_nonneg w)
        _ = 2 * symbolOrderNorm (m + 2) a * ‖w‖ ^ 2 * t := by ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ => hφ_deriv t) (hφ'_cont.intervalIntegrable 0 1)
    have hφ0 : φ 0 = 0 := by simp [φ, two_smul]
    rw [hφ0, sub_zero] at hftc
    have hφ1 : φ 1 = F (z + w) + F (z - w) - (2 : ℝ) • F z := by simp [φ]
    rw [← hφ1, ← hftc]
    calc ‖∫ t in (0 : ℝ)..1, φ' t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖φ' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, 2 * symbolOrderNorm (m + 2) a * ‖w‖ ^ 2 * t :=
          intervalIntegral.integral_mono_on zero_le_one (hφ'_cont.norm.intervalIntegrable 0 1)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hφ'_bd
      _ = symbolOrderNorm (m + 2) a * ‖w‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖∫ w, gaussSmoothKernel n h w • (F (z + w) + F (z - w) - (2 : ℝ) • F z)‖
      ≤ (1 / 2 : ℝ) * ∫ w, ‖gaussSmoothKernel n h w • (F (z + w) + F (z - w) - (2 : ℝ) • F z)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * ∫ w, symbolOrderNorm (m + 2) a * (‖w‖ ^ 2 * gaussSmoothKernel n h w) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hG2.1.const_mul _) (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (hG_nn w)]
        calc gaussSmoothKernel n h w * ‖F (z + w) + F (z - w) - (2 : ℝ) • F z‖
            ≤ gaussSmoothKernel n h w * (symbolOrderNorm (m + 2) a * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (htaylor w) (hG_nn w)
          _ = symbolOrderNorm (m + 2) a * (‖w‖ ^ 2 * gaussSmoothKernel n h w) := by ring
    _ = (1 / 2 : ℝ) * symbolOrderNorm (m + 2) a *
          ∫ w, ‖w‖ ^ 2 * gaussSmoothKernel n h w := by rw [integral_const_mul]; ring
    _ ≤ (1 / 2 : ℝ) * symbolOrderNorm (m + 2) a * ((n : ℝ) * h) :=
        mul_le_mul_of_nonneg_left hG2.2 (mul_nonneg (by positivity) (symbolOrderNorm_nonneg _ _))
    _ = ((n : ℝ) / 2) * h * symbolOrderNorm (m + 2) a := by ring

theorem symbolNorm_gaussSmooth_sub_le {n N : ℕ} {h : ℝ} (hh : 0 < h)
    {a : Rn n × Rn n → ℂ} (ha : IsBoundedSymbol n (N + 2) a) :
    symbolNorm N (gaussSmooth n h a - a) ≤
      ((n : ℝ) / 2) * h * symbolNorm (N + 2) a := by
  unfold symbolNorm
  calc ∑ m ∈ Finset.range (N + 1), symbolOrderNorm m (gaussSmooth n h a - a)
      ≤ ∑ m ∈ Finset.range (N + 1), ((n : ℝ) / 2) * h * symbolOrderNorm (m + 2) a :=
        Finset.sum_le_sum fun m hm =>
          symbolOrderNorm_gaussSmooth_sub_le hh ha
            (by have := Finset.mem_range.mp hm; omega)
    _ = ((n : ℝ) / 2) * h * ∑ m ∈ Finset.range (N + 1), symbolOrderNorm (m + 2) a := by
        rw [← Finset.mul_sum]
    _ ≤ ((n : ℝ) / 2) * h * ∑ k ∈ Finset.range (N + 3), symbolOrderNorm k a := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : (Finset.range (N + 1)).image (· + 2) ⊆ Finset.range (N + 3) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
        calc ∑ m ∈ Finset.range (N + 1), symbolOrderNorm (m + 2) a
            = ∑ k ∈ (Finset.range (N + 1)).image (· + 2), symbolOrderNorm k a := by
              rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
          _ ≤ ∑ k ∈ Finset.range (N + 3), symbolOrderNorm k a :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => symbolOrderNorm_nonneg _ _

end GaussianSmoothing

/-! ### Anti-Wick quantization, Weyl equivalence, and the sharp Gårding inequality -/

section AntiWickAndGarding

/-- Exact cross-Husimi convolution identity (generalizing `husimi_eq_wigner_gaussian_conv`):
`(2π)^{-n} ⟪φ, W(z) g₀⟫ ⟪W(z) g₀, ψ⟫ = ∫ W(ψ, φ)(w) G_1(z - w) dw`. -/
theorem crossHusimi_eq_wigner_gauss_conv (n : ℕ) (ψ φ : L2 (Rn n)) (z : Rn n × Rn n) :
    (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
      ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
      ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ =
      ∫ w : Rn n × Rn n, wignerTransform ψ φ w * (gaussSmoothKernel n 1 (z - w) : ℂ) := by
  have hm := (wignerTransform_moyal (schrodingerOp z (gaussGround (Rn n)))
    (schrodingerOp z (gaussGround (Rn n))) ψ φ).2
  rw [finrank_euclideanSpace_fin] at hm
  rw [show (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
      ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
      ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ =
    (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
      ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ *
      ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ by ring, ← hm]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [← wignerTransform_star,
    show schrodingerOp z (gaussGround (Rn n)) =
      (schrodingerWeyl (Rn n)).op z (gaussGround (Rn n)) from
      (congrFun (congrArg DFunLike.coe (schrodingerWeyl_op z)) (gaussGround (Rn n))).symm,
    wignerTransform_schrodingerOp, wignerTransform_gaussGround, finrank_euclideanSpace_fin,
    mul_comm]
  congr 1; unfold gaussSmoothKernel
  simp only [mul_one, div_one, Prod.fst_sub, Prod.snd_sub, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.star_def, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_neg]
  congr 2; congr 1
  rw [norm_sub_rev w.1 z.1, norm_sub_rev w.2 z.2]

private lemma antiWick1_integrable_and_bound (n : ℕ) (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a)
    {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M) (ψ φ : L2 (Rn n)) :
    Integrable (fun z : Rn n × Rn n =>
      a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
        ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ) volume ∧
    ‖∫ z : Rn n × Rn n, a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
        ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ‖ ≤ M * ‖ψ‖ * ‖φ‖ := by
  have hsq_h : ∀ (u : L2 (Rn n)) z,
      Real.sqrt (husimi u z) =
        Real.sqrt ((2 * Real.pi)⁻¹ ^ n) *
          ‖⟪schrodingerOp z (gaussGround (Rn n)), u⟫_ℂ‖ := fun u z => by
    unfold husimi
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), schrodingerWeyl_op]
  have hpt_norm : ∀ z,
      ‖a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
        ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ‖ ≤
      M * (Real.sqrt (husimi φ z) * Real.sqrt (husimi ψ z)) := fun z => by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hsq_h φ z, hsq_h ψ z,
      ← inner_conj_symm φ (schrodingerOp z (gaussGround (Rn n))), norm_conj]
    have hsq_c : Real.sqrt ((2 * Real.pi)⁻¹ ^ n) * Real.sqrt ((2 * Real.pi)⁻¹ ^ n) =
        (2 * Real.pi)⁻¹ ^ n := Real.mul_self_sqrt (by positivity)
    have h := mul_le_mul_of_nonneg_right (ha_bd z)
      (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ n *
        ‖⟪schrodingerOp z (gaussGround (Rn n)), φ⟫_ℂ‖ *
        ‖⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ‖)
    have hrhs : M * (Real.sqrt ((2 * Real.pi)⁻¹ ^ n) *
          ‖⟪schrodingerOp z (gaussGround (Rn n)), φ⟫_ℂ‖ *
        (Real.sqrt ((2 * Real.pi)⁻¹ ^ n) *
          ‖⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ‖)) =
      M * ((2 * Real.pi)⁻¹ ^ n *
        ‖⟪schrodingerOp z (gaussGround (Rn n)), φ⟫_ℂ‖ *
        ‖⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ‖) := by
      have : Real.sqrt ((2 * Real.pi)⁻¹ ^ n) *
            ‖⟪schrodingerOp z (gaussGround (Rn n)), φ⟫_ℂ‖ *
          (Real.sqrt ((2 * Real.pi)⁻¹ ^ n) *
            ‖⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ‖) =
        (Real.sqrt ((2 * Real.pi)⁻¹ ^ n) * Real.sqrt ((2 * Real.pi)⁻¹ ^ n)) *
          ‖⟪schrodingerOp z (gaussGround (Rn n)), φ⟫_ℂ‖ *
          ‖⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ‖ := by ring
      rw [this, hsq_c]
    rw [hrhs]; linarith
  have hmeas_int : AEStronglyMeasurable (fun z : Rn n × Rn n =>
      a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
        ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ) volume :=
    (((ha_cont.mul continuous_const).mul
      (continuous_const.inner (schrodingerOp_strongCont _))).mul
      ((schrodingerOp_strongCont _).inner continuous_const)).aestronglyMeasurable
  have hdom_pair : ∀ (t : ℝ), 0 < t →
      ∀ z, Real.sqrt (husimi φ z) * Real.sqrt (husimi ψ z) ≤
        (t * husimi φ z + t⁻¹ * husimi ψ z) / 2 := fun t ht z => by
    have hsq := sq_nonneg (Real.sqrt t * Real.sqrt (husimi φ z) -
      Real.sqrt t⁻¹ * Real.sqrt (husimi ψ z))
    have hcancel : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
      rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
    have hexp : (Real.sqrt t * Real.sqrt (husimi φ z) -
          Real.sqrt t⁻¹ * Real.sqrt (husimi ψ z)) ^ 2 =
        t * husimi φ z + t⁻¹ * husimi ψ z -
          2 * (Real.sqrt (husimi φ z) * Real.sqrt (husimi ψ z)) := by
      calc (Real.sqrt t * Real.sqrt (husimi φ z) -
              Real.sqrt t⁻¹ * Real.sqrt (husimi ψ z)) ^ 2
          = (Real.sqrt t ^ 2) * (Real.sqrt (husimi φ z) ^ 2) +
              (Real.sqrt t⁻¹ ^ 2) * (Real.sqrt (husimi ψ z) ^ 2) -
              2 * ((Real.sqrt t * Real.sqrt t⁻¹) *
                (Real.sqrt (husimi φ z) * Real.sqrt (husimi ψ z))) := by ring
        _ = t * husimi φ z + t⁻¹ * husimi ψ z -
              2 * (Real.sqrt (husimi φ z) * Real.sqrt (husimi ψ z)) := by
            rw [Real.sq_sqrt ht.le, Real.sq_sqrt (inv_pos.mpr ht).le,
              Real.sq_sqrt (husimi_nonneg φ z), Real.sq_sqrt (husimi_nonneg ψ z),
              hcancel, one_mul]
    linarith [hsq, hexp]
  have hint_t : ∀ (t : ℝ), 0 < t →
      Integrable (fun z => M * ((t * husimi φ z + t⁻¹ * husimi ψ z) / 2)) volume :=
    fun t _ => (((((integral_husimi φ).1.const_mul t).add
      ((integral_husimi ψ).1.const_mul t⁻¹)).div_const 2).const_mul M)
  have hint : Integrable (fun z : Rn n × Rn n =>
      a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
        ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ) volume :=
    (hint_t 1 zero_lt_one).mono' hmeas_int (Eventually.of_forall fun z =>
      (hpt_norm z).trans (mul_le_mul_of_nonneg_left (hdom_pair 1 zero_lt_one z) hM))
  refine ⟨hint, ?_⟩
  by_cases hφ0 : φ = 0
  · subst hφ0; simp
  by_cases hψ0 : ψ = 0
  · subst hψ0; simp
  have hφp : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  have hψp : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
  set t : ℝ := ‖ψ‖ / ‖φ‖
  have ht : 0 < t := div_pos hψp hφp
  calc ‖∫ z, _‖ ≤ ∫ z, ‖a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
          ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
          ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * ((t * husimi φ z + t⁻¹ * husimi ψ z) / 2) :=
        integral_mono hint.norm (hint_t t ht) fun z =>
          (hpt_norm z).trans (mul_le_mul_of_nonneg_left (hdom_pair t ht z) hM)
    _ = M * ((t * ‖φ‖ ^ 2 + t⁻¹ * ‖ψ‖ ^ 2) / 2) := by
        rw [integral_const_mul, integral_div,
          integral_add ((integral_husimi φ).1.const_mul t) ((integral_husimi ψ).1.const_mul t⁻¹),
          integral_const_mul, integral_const_mul, (integral_husimi φ).2, (integral_husimi ψ).2]
    _ = M * ‖ψ‖ * ‖φ‖ := by dsimp only [t]; field_simp [hφp.ne', hψp.ne']; ring

/-- Bounded anti-Wick quantization `Op_1^{AW}(a)` on `L²(ℝⁿ)` defined via Riesz representation
of the coherent-state quadratic form `∫ a(z) (2π)^{-n} ⟪φ, W(z) g₀⟫ ⟪W(z) g₀, ψ⟫ dz`. -/
def antiWick1 (n : ℕ) (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a)
    {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let form : L2 (Rn n) →ₛₗ[starRingEnd ℂ] (L2 (Rn n) →L[ℂ] ℂ) :=
    { toFun := fun ψ =>
        let L : L2 (Rn n) →ₗ[ℂ] ℂ :=
          { toFun := fun φ => starRingEnd ℂ (∫ z, a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
                ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
                ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ)
            map_add' := fun φ₁ φ₂ => by
              simp_rw [inner_add_left, mul_add, add_mul]
              rw [integral_add (antiWick1_integrable_and_bound n a ha_cont hM ha_bd ψ φ₁).1
                (antiWick1_integrable_and_bound n a ha_cont hM ha_bd ψ φ₂).1, map_add]
            map_smul' := fun r φ => by
              simp only [RingHom.id_apply, smul_eq_mul]
              simp_rw [inner_smul_left]
              rw [show (fun z => a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
                    (starRingEnd ℂ r * ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ) *
                    ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ) =
                  fun z => starRingEnd ℂ r * (a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
                    ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
                    ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ) by ext z; ring,
                integral_const_mul, map_mul, Complex.conj_conj] }
        L.mkContinuous (M * ‖ψ‖) fun φ => by
          dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          rw [RCLike.norm_conj]
          exact (antiWick1_integrable_and_bound n a ha_cont hM ha_bd ψ φ).2
      map_add' := fun ψ₁ ψ₂ => by
        ext φ; simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, inner_add_right, mul_add]
        rw [integral_add (antiWick1_integrable_and_bound n a ha_cont hM ha_bd ψ₁ φ).1
          (antiWick1_integrable_and_bound n a ha_cont hM ha_bd ψ₂ φ).1, map_add]
      map_smul' := fun r ψ => by
        ext φ; simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, inner_smul_right, smul_eq_mul]
        rw [show (fun z => a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
              ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
              (r * ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ)) =
            fun z => r * (a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
              ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
              ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ) by ext z; ring,
          integral_const_mul, map_mul] }
  let L : L2 (Rn n) →ₗ[ℂ] L2 (Rn n) :=
    { toFun := fun ψ => (InnerProductSpace.toDual ℂ (L2 (Rn n))).symm (form ψ)
      map_add' := fun ψ₁ ψ₂ => by rw [map_add, map_add]
      map_smul' := fun r ψ => by
        simp only [RingHom.id_apply, map_smulₛₗ, Complex.conj_conj] }
  L.mkContinuous M fun ψ => by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [(InnerProductSpace.toDual ℂ (L2 (Rn n))).symm.norm_map]
    dsimp only [form, LinearMap.coe_mk, AddHom.coe_mk]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hM (norm_nonneg ψ)) _

theorem inner_antiWick1 (n : ℕ) (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a)
    {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M) (ψ φ : L2 (Rn n)) :
    ⟪φ, antiWick1 n a ha_cont hM ha_bd ψ⟫_ℂ =
      ∫ z : Rn n × Rn n, a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
        ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ := by
  unfold antiWick1
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  change starRingEnd ℂ (starRingEnd ℂ _) = _
  rw [Complex.conj_conj]

theorem antiWick1_norm_le (n : ℕ) (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a)
    {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M) :
    ‖antiWick1 n a ha_cont hM ha_bd‖ ≤ M := by
  unfold antiWick1
  exact LinearMap.mkContinuous_norm_le _ hM _

theorem antiWick1_nonneg (n : ℕ) (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a)
    {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M)
    (hreal : ∀ z, (a z).im = 0) (hnn : ∀ z, 0 ≤ (a z).re) (ψ : L2 (Rn n)) :
    0 ≤ (⟪ψ, antiWick1 n a ha_cont hM ha_bd ψ⟫_ℂ).re := by
  rw [inner_antiWick1]
  have heq : (fun z : Rn n × Rn n =>
      a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ⟪ψ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
        ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ) =
      fun z => (((a z).re * husimi ψ z : ℝ) : ℂ) := by
    ext z
    have ha_eq : a z = ((a z).re : ℂ) := Complex.ext rfl (hreal z)
    rw [ha_eq, mul_assoc, mul_assoc,
      ← inner_conj_symm (schrodingerOp z (gaussGround (Rn n))) ψ,
      Complex.mul_conj']
    unfold husimi
    simp only [schrodingerWeyl_op, Complex.ofReal_re]
    rw [← inner_conj_symm ψ (schrodingerOp z (gaussGround (Rn n))), norm_conj]
    push_cast; ring
  rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun z => mul_nonneg (hnn z) (husimi_nonneg ψ z)

/-- Exact equivalence between anti-Wick quantization and Weyl quantization of the Gaussian-smoothed
symbol: `Op_1^{AW}(a) = Op_1^w(G_1 * a)`. -/
theorem antiWick1_eq_weylOp1Bounded (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M) :
    antiWick1 n a ha.1.continuous hM ha_bd =
      weylOp1Bounded n (gaussSmooth n 1 a) (gaussSmooth_isBoundedSymbol zero_lt_one ha) := by
  refine ext_of_inner_coherent _ _ fun b₁ b₂ => ?_
  rw [inner_antiWick1, inner_weylOp1Bounded_coherent]
  have hrew : ∀ z : Rn n × Rn n,
      a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ⟪schrodingerOp b₂ (gaussGround (Rn n)), schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
        ⟪schrodingerOp z (gaussGround (Rn n)), schrodingerOp b₁ (gaussGround (Rn n))⟫_ℂ =
      a z * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ⟪schrodingerOp b₂ (gaussGround (Rn n)), schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
        ⟪schrodingerOp z (gaussGround (Rn n)), schrodingerOp b₁ (gaussGround (Rn n))⟫_ℂ) :=
    fun z => by ring
  simp_rw [hrew, crossHusimi_eq_wigner_gauss_conv]
  have hprod_int : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      a p.1 * (wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
        (schrodingerOp b₂ (gaussGround (Rn n))) p.2 *
        (gaussSmoothKernel n 1 (p.1 - p.2) : ℂ))) (volume.prod volume) := by
    have hW_int := wignerTransform_coherent_integrable n b₁ b₂
    have hG_int := (gaussSmoothKernel_integrable_and_integral_eq_one n zero_lt_one).1
    have hG_nn := gaussSmoothKernel_nonneg n zero_lt_one
    have hdom : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        M * (‖wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
          (schrodingerOp b₂ (gaussGround (Rn n))) p.2‖ * gaussSmoothKernel n 1 (p.1 - p.2)))
        (volume.prod volume) := by
      have hswap : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          ‖wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
            (schrodingerOp b₂ (gaussGround (Rn n))) p.1‖ * gaussSmoothKernel n 1 (p.2 - p.1))
          (volume.prod volume) := by
        refine (integrable_prod_iff ?_).mpr ⟨?_, ?_⟩
        · exact (hW_int.norm.aestronglyMeasurable.comp_fst).mul
            ((continuous_const.mul (Real.continuous_exp.comp
              (((continuous_norm.comp (continuous_fst.comp (continuous_snd.sub continuous_fst))).pow
                2 |>.add ((continuous_norm.comp (continuous_snd.comp
                  (continuous_snd.sub continuous_fst))).pow 2)).neg.div_const 1)))
              |>.aestronglyMeasurable)
        · exact Eventually.of_forall fun w => by
            change Integrable (fun y =>
              ‖wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
                (schrodingerOp b₂ (gaussGround (Rn n))) w‖ *
                gaussSmoothKernel n 1 (y - w)) volume
            exact (hG_int.comp_sub_right w).const_mul _
        · have hc : ∀ w, ∫ z, ‖‖wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
              (schrodingerOp b₂ (gaussGround (Rn n))) w‖ * gaussSmoothKernel n 1 (z - w)‖ =
              ‖wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
                (schrodingerOp b₂ (gaussGround (Rn n))) w‖ *
                ∫ u, gaussSmoothKernel n 1 u := fun w => by
            simp_rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hG_nn _))]
            rw [integral_const_mul,
              integral_sub_right_eq_self (μ := volume) (gaussSmoothKernel n 1) w]
          simp_rw [hc]; exact hW_int.norm.mul_const _
      exact (Measure.measurePreserving_swap.integrable_comp_of_integrable hswap).const_mul M
    refine hdom.mono' ?_ (Eventually.of_forall fun p => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG_nn _)]
      exact mul_le_mul_of_nonneg_right (ha_bd p.1) (by positivity [hG_nn (p.1 - p.2)]))
    have hG_cont : Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        (gaussSmoothKernel n 1 (p.1 - p.2) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
        (((continuous_norm.comp (continuous_fst.comp (continuous_fst.sub continuous_snd))).pow
          2 |>.add ((continuous_norm.comp (continuous_snd.comp
            (continuous_fst.sub continuous_snd))).pow 2)).neg.div_const 1)))
    exact (ha.1.continuous.comp continuous_fst).aestronglyMeasurable.mul
      ((hW_int.aestronglyMeasurable.comp_snd).mul hG_cont.aestronglyMeasurable)
  calc ∫ z, a z * ∫ w, wignerTransform _ _ w * (gaussSmoothKernel n 1 (z - w) : ℂ)
      = ∫ z, ∫ w, a z * (wignerTransform _ _ w * (gaussSmoothKernel n 1 (z - w) : ℂ)) := by
        congr 1 with z; exact (integral_const_mul _ _).symm
    _ = ∫ w, ∫ z, a z * (wignerTransform _ _ w * (gaussSmoothKernel n 1 (z - w) : ℂ)) :=
        integral_integral_swap hprod_int
    _ = ∫ w, gaussSmooth n 1 a w * wignerTransform _ _ w := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only
        unfold gaussSmooth
        have htr := integral_sub_left_eq_self (μ := (volume : Measure (Rn n × Rn n)))
          (fun u => (gaussSmoothKernel n 1 u : ℂ) * a (w - u)) w
        rw [← htr, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [show w - (w - z) = z by abel, show gaussSmoothKernel n 1 (w - z) =
            gaussSmoothKernel n 1 (z - w) by rw [← neg_sub z w, gaussSmoothKernel_even]]
        ring

/-- Semiclassical bounded anti-Wick quantization `Op_ℏ^{AW}(a)` on `L²(ℝⁿ)`. -/
def antiWickH (n : ℕ) (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a)
    {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let U := semiclassicalScale n h hh
  U.toLinearIsometry.toContinuousLinearMap ∘L
    antiWick1 n (fun z => a (Real.sqrt h • z))
      (ha_cont.comp (continuous_const_smul _)) hM (fun _ => ha_bd _) ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap

theorem antiWickH_norm_le (n : ℕ) (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ)
    (ha_cont : Continuous a) {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M) :
    ‖antiWickH n h hh a ha_cont hM ha_bd‖ ≤ M := by
  refine opNorm_le_bound _ hM fun ψ => ?_
  change ‖semiclassicalScale n h hh
    (antiWick1 n (fun z => a (Real.sqrt h • z))
      (ha_cont.comp (continuous_const_smul _)) hM (fun z => ha_bd _)
      ((semiclassicalScale n h hh).symm ψ))‖ ≤ _
  rw [(semiclassicalScale n h hh).norm_map]
  calc _ ≤ M * ‖(semiclassicalScale n h hh).symm ψ‖ :=
        (le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (antiWick1_norm_le n _ _ hM _) (norm_nonneg _))
    _ = M * ‖ψ‖ := by rw [(semiclassicalScale n h hh).symm.norm_map]

theorem antiWickH_nonneg (n : ℕ) (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ)
    (ha_cont : Continuous a) {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M)
    (hreal : ∀ z, (a z).im = 0) (hnn : ∀ z, 0 ≤ (a z).re) (ψ : L2 (Rn n)) :
    0 ≤ (⟪ψ, antiWickH n h hh a ha_cont hM ha_bd ψ⟫_ℂ).re := by
  change 0 ≤ (⟪ψ, semiclassicalScale n h hh
    (antiWick1 n (fun z => a (Real.sqrt h • z))
      (ha_cont.comp (continuous_const_smul _)) hM (fun z => ha_bd _)
      ((semiclassicalScale n h hh).symm ψ))⟫_ℂ).re
  rw [← (semiclassicalScale n h hh).symm.inner_map_map ψ,
    (semiclassicalScale n h hh).symm_apply_apply]
  exact antiWick1_nonneg n _ _ hM _ (fun z => hreal _) (fun z => hnn _) _

theorem antiWickH_eq_weylOpHBounded (n : ℕ) (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ)
    (ha : IsBoundedSymbol n (cvOrder n) a) {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M) :
    antiWickH n h hh a ha.1.continuous hM ha_bd =
      weylOpHBounded n h hh (gaussSmooth n h a) (gaussSmooth_isBoundedSymbol hh ha) := by
  unfold antiWickH weylOpHBounded
  rw [antiWick1_eq_weylOp1Bounded n _ (ha.scale (Real.sqrt h)) hM (fun z => ha_bd _)]
  have hcomm : gaussSmooth n 1 (fun z => a (Real.sqrt h • z)) =
      fun z => gaussSmooth n h a (Real.sqrt h • z) := by
    have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    ext z; unfold gaussSmooth gaussSmoothKernel
    have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
      (fun u : Rn n × Rn n =>
        (((Real.pi * h)⁻¹ ^ n * Real.exp (-(‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / h) : ℝ) : ℂ) *
          a (Real.sqrt h • z - u))
      (Real.sqrt h) (hR := hsh.le)
    have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
    rw [hfr, pow_mul, Real.sq_sqrt hh.le, Complex.real_smul, ← inv_pow] at hsc
    rw [← integral_const_mul] at hsc
    simp only [mul_one, div_one]
    rw [show ∫ w, ((Real.pi⁻¹ ^ n * Real.exp (-(‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) : ℝ) : ℂ) *
          a (Real.sqrt h • (z - w)) =
        ∫ w, ((h ^ n : ℝ) : ℂ) *
          (((Real.pi * h)⁻¹ ^ n * Real.exp (-(‖(Real.sqrt h • w).1‖ ^ 2 +
            ‖(Real.sqrt h • w).2‖ ^ 2) / h) : ℝ) : ℂ) *
          a (Real.sqrt h • z - Real.sqrt h • w) by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [smul_sub]; congr 1
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hsh.le, mul_pow,
        Real.sq_sqrt hh.le]
      rw [← Complex.ofReal_mul]; congr 1
      rw [show h * ‖w.1‖ ^ 2 + h * ‖w.2‖ ^ 2 = (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * h by ring,
        ← neg_mul, mul_div_cancel_right₀ _ hh.ne', mul_inv, mul_pow]
      field_simp [hh.ne']
      simp [one_div, hh.ne']]
    simp_rw [mul_assoc]
    rw [integral_const_mul, hsc, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul,
      ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, Complex.ofReal_one, one_mul]
  ext φ : 1
  change semiclassicalScale n h hh
    (weylOp1Bounded n (gaussSmooth n 1 fun z => a (Real.sqrt h • z)) _
      ((semiclassicalScale n h hh).symm φ)) =
    semiclassicalScale n h hh
      (weylOp1Bounded n (fun z => gaussSmooth n h a (Real.sqrt h • z)) _
        ((semiclassicalScale n h hh).symm φ))
  congr 1; congr 1; simp only [hcomm]

/-- Explicit universal sharp Gårding constant `C_{SG}(n) = (n / 2) C_{CV}(n)`. -/
def sharpGardingConst (n : ℕ) : ℝ := ((n : ℝ) / 2) * cvConst n

theorem sharpGardingConst_nonneg (n : ℕ) : 0 ≤ sharpGardingConst n :=
  mul_nonneg (by positivity) (cvConst_nonneg n)

/-- Operator-norm difference between Weyl and anti-Wick quantization is `O(ℏ)`. -/
theorem norm_weylOpHBounded_sub_antiWickH_le (n : ℕ) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n + 2) a) :
    let ha0 := ha.mono (Nat.le_add_right _ 2)
    let M := symbolOrderNorm 0 a
    let hM : 0 ≤ M := symbolOrderNorm_nonneg 0 a
    let hbd : ∀ z, ‖a z‖ ≤ M := fun z => by
      simpa [norm_iteratedFDeriv_zero] using
        norm_iteratedFDeriv_le_symbolOrderNorm ha (Nat.zero_le _) z
    ‖weylOpHBounded n h hh a ha0 - antiWickH n h hh a ha0.1.continuous hM hbd‖ ≤
      sharpGardingConst n * h * symbolNorm (cvOrder n + 2) a := by
  intro ha0 M hM hbd
  rw [antiWickH_eq_weylOpHBounded n h hh a ha0 hM hbd, ← weylOpHBounded_sub]
  have h1 := norm_weylOpHBounded_le_uniform n hh hh1
    (a - gaussSmooth n h a) (ha0.sub (gaussSmooth_isBoundedSymbol hh ha0))
  have hsym : symbolNorm (cvOrder n) (a - gaussSmooth n h a) =
      symbolNorm (cvOrder n) (gaussSmooth n h a - a) := by
    unfold symbolNorm
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold symbolOrderNorm
    refine congrArg iSup (funext fun z => ?_)
    rw [show a - gaussSmooth n h a = -(gaussSmooth n h a - a) by abel,
      iteratedFDeriv_neg_apply, norm_neg]
  rw [hsym] at h1
  calc _ ≤ cvConst n * symbolNorm (cvOrder n) (gaussSmooth n h a - a) := h1
    _ ≤ cvConst n * (((n : ℝ) / 2) * h * symbolNorm (cvOrder n + 2) a) :=
        mul_le_mul_of_nonneg_left (symbolNorm_gaussSmooth_sub_le hh ha) (cvConst_nonneg n)
    _ = sharpGardingConst n * h * symbolNorm (cvOrder n + 2) a := by
        unfold sharpGardingConst; ring

/-- **Sharp Gårding Inequality**: for real nonnegative `a ∈ C_b^{4n+4}(ℝⁿ × ℝⁿ)` and `0 < ℏ ≤ 1`,
`Re ⟪ψ, Op_ℏ^w(a) ψ⟫ ≥ -C_{SG}(n) ℏ ‖a‖_{C_b^{4n+4}} ‖ψ‖²`. -/
theorem sharp_garding (n : ℕ) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n + 2) a)
    (hreal : ∀ z, (a z).im = 0) (hnn : ∀ z, 0 ≤ (a z).re) (ψ : L2 (Rn n)) :
    -(sharpGardingConst n * h * symbolNorm (cvOrder n + 2) a) * ‖ψ‖ ^ 2 ≤
      (⟪ψ, weylOpHBounded n h hh a (ha.mono (Nat.le_add_right _ 2)) ψ⟫_ℂ).re := by
  set ha0 := ha.mono (Nat.le_add_right _ 2)
  set M := symbolOrderNorm 0 a
  have hM : 0 ≤ M := symbolOrderNorm_nonneg 0 a
  have hbd : ∀ z, ‖a z‖ ≤ M := fun z => by
    simpa [norm_iteratedFDeriv_zero] using
      norm_iteratedFDeriv_le_symbolOrderNorm ha (Nat.zero_le _) z
  set A := antiWickH n h hh a ha0.1.continuous hM hbd
  have hA_nn : 0 ≤ (⟪ψ, A ψ⟫_ℂ).re := antiWickH_nonneg n h hh a ha0.1.continuous hM hbd hreal hnn ψ
  have hdiff : |(⟪ψ, (weylOpHBounded n h hh a ha0 - A) ψ⟫_ℂ).re| ≤
      sharpGardingConst n * h * symbolNorm (cvOrder n + 2) a * ‖ψ‖ ^ 2 := by
    calc |(⟪ψ, (weylOpHBounded n h hh a ha0 - A) ψ⟫_ℂ).re|
        ≤ ‖⟪ψ, (weylOpHBounded n h hh a ha0 - A) ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖ψ‖ * ‖(weylOpHBounded n h hh a ha0 - A) ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (‖weylOpHBounded n h hh a ha0 - A‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg ψ)
      _ = ‖weylOpHBounded n h hh a ha0 - A‖ * ‖ψ‖ ^ 2 := by ring
      _ ≤ sharpGardingConst n * h * symbolNorm (cvOrder n + 2) a * ‖ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (norm_weylOpHBounded_sub_antiWickH_le n hh hh1 a ha) (sq_nonneg _)
  have hsplit : (⟪ψ, weylOpHBounded n h hh a ha0 ψ⟫_ℂ).re =
      (⟪ψ, A ψ⟫_ℂ).re + (⟪ψ, (weylOpHBounded n h hh a ha0 - A) ψ⟫_ℂ).re := by
    rw [sub_apply, inner_sub_right, Complex.sub_re]; ring
  linarith [(abs_le.mp hdiff).1]

/-- **Gårding lower bound** for real symbols bounded below by `c₀`:
`Re ⟪ψ, Op_ℏ^w(a) ψ⟫ ≥ (c₀ - C_{SG}(n) ℏ ‖a - c₀‖_{C_b^{4n+4}}) ‖ψ‖²`. -/
theorem garding_lower_bound (n : ℕ) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n + 2) a)
    (c₀ : ℝ) (hreal : ∀ z, (a z).im = 0) (hlb : ∀ z, c₀ ≤ (a z).re) (ψ : L2 (Rn n)) :
    (c₀ - sharpGardingConst n * h * symbolNorm (cvOrder n + 2) (a - fun _ => (c₀ : ℂ))) *
        ‖ψ‖ ^ 2 ≤
      (⟪ψ, weylOpHBounded n h hh a (ha.mono (Nat.le_add_right _ 2)) ψ⟫_ℂ).re := by
  have hc_bd := IsBoundedSymbol.const n (cvOrder n + 2) (c₀ : ℂ)
  have hsg := sharp_garding n hh hh1 (a - fun _ => (c₀ : ℂ)) (ha.sub hc_bd)
    (fun z => by simp [hreal z]) (fun z => by simp [hlb z]) ψ
  have hsub : weylOpHBounded n h hh (a - fun _ => (c₀ : ℂ))
      ((ha.sub hc_bd).mono (Nat.le_add_right _ 2)) =
      weylOpHBounded n h hh a (ha.mono (Nat.le_add_right _ 2)) - (c₀ : ℂ) • 1 := by
    have heq := weylOpHBounded_sub n h hh a (fun _ => (c₀ : ℂ))
      (ha.mono (Nat.le_add_right _ 2)) (hc_bd.mono (Nat.le_add_right _ 2))
    rw [heq]; congr 1
    have hsm : weylOpHBounded n h hh (fun _ => (c₀ : ℂ)) (hc_bd.mono (Nat.le_add_right _ 2)) =
        (c₀ : ℂ) • weylOpHBounded n h hh (fun _ => 1) (IsBoundedSymbol.const n (cvOrder n) 1) := by
      have hc1 : ∀ (b : Rn n × Rn n → ℂ) (hb : IsBoundedSymbol n (cvOrder n) b),
          weylOpHBounded n h hh (fun z => (c₀ : ℂ) * b z)
            ((IsBoundedSymbol.const n (cvOrder n) (c₀ : ℂ)).mul hb) =
          (c₀ : ℂ) • weylOpHBounded n h hh b hb := by
        intro b hb; unfold weylOpHBounded
        have h1 : weylOp1Bounded n (fun z => (c₀ : ℂ) * b (Real.sqrt h • z))
              ((IsBoundedSymbol.const n (cvOrder n) (c₀ : ℂ)).mul (hb.scale _)) =
            (c₀ : ℂ) • weylOp1Bounded n (fun z => b (Real.sqrt h • z)) (hb.scale _) := by
          refine ext_of_inner_coherent _ _ fun b₁ b₂ => ?_
          rw [inner_weylOp1Bounded_coherent, smul_apply, inner_smul_right,
            inner_weylOp1Bounded_coherent, ← integral_const_mul]
          congr 1; congr 1 with z; ring
        ext φ : 1; change semiclassicalScale n h hh (weylOp1Bounded n _ _ _) =
          (c₀ : ℂ) • semiclassicalScale n h hh (weylOp1Bounded n _ _ _)
        rw [h1, smul_apply, map_smul]
      simpa [mul_one] using hc1 (fun _ => 1) (IsBoundedSymbol.const n (cvOrder n) 1)
    rw [hsm, weylOpHBounded_one]
  have hinner_eq : (⟪ψ, weylOpHBounded n h hh (a - fun _ => (c₀ : ℂ))
        ((ha.sub hc_bd).mono (Nat.le_add_right _ 2)) ψ⟫_ℂ).re =
      (⟪ψ, weylOpHBounded n h hh a (ha.mono (Nat.le_add_right _ 2)) ψ⟫_ℂ).re - c₀ * ‖ψ‖ ^ 2 := by
    rw [hsub, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Complex.sub_re]
    congr 1
    simp [← Complex.ofReal_pow, Complex.mul_re]
  linarith

/-- **Theorem 3.4 (`thm:q2-sharp-garding`)**:
Anti-Wick positivity, `O(ℏ)` Weyl-to-anti-Wick approximation via Gaussian smoothing, the
semiclassical sharp Gårding inequality, and the shifted Gårding lower bound. -/
theorem thm_sharp_garding (n : ℕ) :
    0 ≤ sharpGardingConst n ∧
    (∀ (h : ℝ) (hh : 0 < h), h ≤ 1 →
      ∀ (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n + 2) a),
        (∀ z, (a z).im = 0) → (∀ z, 0 ≤ (a z).re) →
        ∀ ψ : L2 (Rn n),
          -(sharpGardingConst n * h * symbolNorm (cvOrder n + 2) a) * ‖ψ‖ ^ 2 ≤
            (⟪ψ, weylOpHBounded n h hh a (ha.mono (Nat.le_add_right _ 2)) ψ⟫_ℂ).re) ∧
    (∀ (h : ℝ) (hh : 0 < h), h ≤ 1 →
      ∀ (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n + 2) a) (c₀ : ℝ),
        (∀ z, (a z).im = 0) → (∀ z, c₀ ≤ (a z).re) →
        ∀ ψ : L2 (Rn n),
          (c₀ - sharpGardingConst n * h *
              symbolNorm (cvOrder n + 2) (a - fun _ => (c₀ : ℂ))) * ‖ψ‖ ^ 2 ≤
            (⟪ψ, weylOpHBounded n h hh a (ha.mono (Nat.le_add_right _ 2)) ψ⟫_ℂ).re) :=
  ⟨sharpGardingConst_nonneg n,
   fun _ hh hh1 a ha hr hnn ψ => sharp_garding n hh hh1 a ha hr hnn ψ,
   fun _ hh hh1 a ha c₀ hr hlb ψ => garding_lower_bound n hh hh1 a ha c₀ hr hlb ψ⟩

end AntiWickAndGarding

end BotgeQuantum2Lean.Semiclassical
