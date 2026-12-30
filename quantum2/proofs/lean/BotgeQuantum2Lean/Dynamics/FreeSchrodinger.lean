/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.FourierL2
public import BotgeQuantum2Lean.Core.StoneTheorem
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Free Schrödinger propagator, free Laplacian, and Fresnel kernel

Constructs the free Schrödinger unitary group on `L²(ℝⁿ)` as the Fourier multiplier
`e^{-i t ‖ξ‖²}`, identifies its self-adjoint Stone generator `-Δ` on the exact Sobolev domain
`H²(ℝⁿ)`, derives the oscillatory Fresnel convolution kernel via Gaussian regularization
`b_ε = ε + i t`, and establishes the sharp `L¹ → L^∞` dispersive decay bound:

* `freeSchrodinger n t` and `freeSchrodingerGroup n : Core.UnitaryGroup (L2 (Rn n))`.
* `freeLaplacian n := Core.generator (freeSchrodingerGroup n)`, with `freeLaplacian_isSelfAdjoint`,
  exact Fourier-domain characterization `mem_freeLaplacian_domain_iff`, `physFourier_freeLaplacian`,
  kinetic energy identity, and Schwartz inclusion.
* `fresnelKernel n t x` and `freeSchrodinger_fresnel_kernel` for `t ≠ 0` and Schwartz/integrable
  data.
* `freeSchrodinger_disp_L1_Linf`: sharp `(4 π |t|)^{-n/2} ‖f‖_{L¹}` decay for `t ≠ 0`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace FourierTransform Topology ENNReal BigOperators SchwartzMap
open MeasureTheory Filter Complex Real

namespace BotgeQuantum2Lean.Dynamics

open BotgeQuantum2Lean.PhaseSpace

/-! ### Free Schrödinger unitary group -/

section Propagator

/-- Free Schrödinger phase multiplier `ξ ↦ e^{-i t ‖ξ‖²}`. -/
def freePhase (n : ℕ) (t : ℝ) (ξ : Rn n) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))

theorem continuous_freePhase (n : ℕ) (t : ℝ) : Continuous (freePhase n t) := by
  unfold freePhase
  fun_prop

theorem norm_freePhase (n : ℕ) (t : ℝ) (ξ : Rn n) : ‖freePhase n t ξ‖ = 1 := by
  unfold freePhase
  rw [Complex.norm_exp,
    show -Complex.I * (t : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) = (-(t * ‖ξ‖ ^ 2) : ℝ) * Complex.I by
      push_cast; ring,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

theorem freePhase_zero (n : ℕ) (ξ : Rn n) : freePhase n 0 ξ = 1 := by
  simp [freePhase]

theorem freePhase_add (n : ℕ) (s t : ℝ) (ξ : Rn n) :
    freePhase n (s + t) ξ = freePhase n s ξ * freePhase n t ξ := by
  unfold freePhase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem freePhase_conj (n : ℕ) (t : ℝ) (ξ : Rn n) :
    starRingEnd ℂ (freePhase n t ξ) = freePhase n (-t) ξ := by
  unfold freePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Unitary free Schrödinger propagator `U(t) = e^{-i t (-Δ)}` on `L²(ℝⁿ)`. -/
def freeSchrodinger (n : ℕ) (t : ℝ) : L2 (Rn n) ≃ₗᵢ[ℂ] L2 (Rn n) :=
  (physFourier (Rn n)).trans
    ((mulPhaseL2 (freePhase n t) (continuous_freePhase n t) (norm_freePhase n t)).trans
      (physFourier (Rn n)).symm)

theorem physFourier_freeSchrodinger (n : ℕ) (t : ℝ) (ψ : L2 (Rn n)) :
    physFourier (Rn n) (freeSchrodinger n t ψ) =
      mulPhaseL2 (freePhase n t) (continuous_freePhase n t) (norm_freePhase n t)
        (physFourier (Rn n) ψ) := by
  simp [freeSchrodinger]

theorem physFourier_freeSchrodinger_coeFn (n : ℕ) (t : ℝ) (ψ : L2 (Rn n)) :
    (physFourier (Rn n) (freeSchrodinger n t ψ) : Rn n → ℂ) =ᵐ[volume]
      fun ξ => freePhase n t ξ * physFourier (Rn n) ψ ξ := by
  rw [physFourier_freeSchrodinger]
  exact mulPhaseL2_coeFn _ _ _ _

theorem freeSchrodinger_zero (n : ℕ) (ψ : L2 (Rn n)) : freeSchrodinger n 0 ψ = ψ := by
  apply (physFourier (Rn n)).injective
  apply L2_ext_ae
  filter_upwards [physFourier_freeSchrodinger_coeFn n 0 ψ] with ξ hξ
  rw [hξ, freePhase_zero, one_mul]

theorem freeSchrodinger_add (n : ℕ) (s t : ℝ) (ψ : L2 (Rn n)) :
    freeSchrodinger n (s + t) ψ = freeSchrodinger n s (freeSchrodinger n t ψ) := by
  apply (physFourier (Rn n)).injective
  apply L2_ext_ae
  filter_upwards [physFourier_freeSchrodinger_coeFn n (s + t) ψ,
    physFourier_freeSchrodinger_coeFn n s (freeSchrodinger n t ψ),
    physFourier_freeSchrodinger_coeFn n t ψ] with ξ h1 h2 h3
  rw [h1, h2, h3, freePhase_add, mul_assoc]

theorem freeSchrodinger_symm (n : ℕ) (t : ℝ) :
    (freeSchrodinger n t).symm = freeSchrodinger n (-t) := by
  ext ψ : 1
  apply (freeSchrodinger n t).injective
  rw [(freeSchrodinger n t).apply_symm_apply, ← freeSchrodinger_add, add_neg_cancel,
    freeSchrodinger_zero]

theorem freeSchrodinger_adjoint (n : ℕ) (t : ℝ) :
    ContinuousLinearMap.adjoint (freeSchrodinger n t).toLinearIsometry.toContinuousLinearMap =
      (freeSchrodinger n (-t)).toLinearIsometry.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro φ
  apply ext_inner_right ℂ; intro ψ
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪φ, (freeSchrodinger n t) ψ⟫_ℂ = ⟪(freeSchrodinger n (-t)) φ, ψ⟫_ℂ
  rw [← (freeSchrodinger n (-t)).inner_map_map φ (freeSchrodinger n t ψ),
    ← freeSchrodinger_add, neg_add_cancel, freeSchrodinger_zero]

theorem freeSchrodinger_continuous (n : ℕ) (ψ : L2 (Rn n)) :
    Continuous (fun t : ℝ => freeSchrodinger n t ψ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  set g : L2 (Rn n) := physFourier (Rn n) ψ
  have hnorm_sq : ∀ t : ℝ,
      ‖freeSchrodinger n t ψ - freeSchrodinger n t₀ ψ‖ ^ 2 =
        ∫ ξ : Rn n, ‖freePhase n t ξ - freePhase n t₀ ξ‖ ^ 2 * ‖g ξ‖ ^ 2 := by
    intro t
    have hmap : ‖freeSchrodinger n t ψ - freeSchrodinger n t₀ ψ‖ =
        ‖physFourier (Rn n) (freeSchrodinger n t ψ) -
          physFourier (Rn n) (freeSchrodinger n t₀ ψ)‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [hmap, L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (physFourier (Rn n) (freeSchrodinger n t ψ))
        (physFourier (Rn n) (freeSchrodinger n t₀ ψ)),
      physFourier_freeSchrodinger_coeFn n t ψ,
      physFourier_freeSchrodinger_coeFn n t₀ ψ] with ξ hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2, ← sub_mul, norm_mul, mul_pow]
  have hdom : Integrable (fun ξ : Rn n => (4 : ℝ) * ‖g ξ‖ ^ 2) volume :=
    ((Lp.memLp g).integrable_norm_pow (by norm_num)).const_mul 4
  have hlim : Tendsto
      (fun t : ℝ => ∫ ξ : Rn n, ‖freePhase n t ξ - freePhase n t₀ ξ‖ ^ 2 * ‖g ξ‖ ^ 2)
      (𝓝 t₀) (𝓝 (∫ _ : Rn n, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => (4 : ℝ) * ‖g ξ‖ ^ 2) ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun t =>
        ((((continuous_freePhase n t).sub
          (continuous_freePhase n t₀)).norm.pow 2).aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable g).norm.pow 2)
    · exact Eventually.of_forall fun t => Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (by positivity)]
        have hb : ‖freePhase n t ξ - freePhase n t₀ ξ‖ ≤ 2 := by
          calc ‖freePhase n t ξ - freePhase n t₀ ξ‖
              ≤ ‖freePhase n t ξ‖ + ‖freePhase n t₀ ξ‖ := norm_sub_le _ _
            _ = 1 + 1 := by rw [norm_freePhase, norm_freePhase]
            _ = 2 := by norm_num
        have hsq : ‖freePhase n t ξ - freePhase n t₀ ξ‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg (freePhase n t ξ - freePhase n t₀ ξ)]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · exact Eventually.of_forall fun ξ => by
        have hc : Continuous (fun t : ℝ =>
            ‖freePhase n t ξ - freePhase n t₀ ξ‖ ^ 2 * ‖g ξ‖ ^ 2) := by
          unfold freePhase; fun_prop
        simpa using hc.tendsto t₀
  simp only [integral_zero] at hlim
  have hev : ∀ᶠ t in 𝓝 t₀,
      ‖freeSchrodinger n t ψ - freeSchrodinger n t₀ ψ‖ ^ 2 < ε ^ 2 := by
    have := hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))
    exact this.mono fun t ht => by rwa [← hnorm_sq t] at ht
  exact hev.mono fun t ht => by
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (freeSchrodinger n t ψ - freeSchrodinger n t₀ ψ)]

/-- Strongly continuous one-parameter unitary group `t ↦ e^{-i t (-Δ)}` on `L²(ℝⁿ)`. -/
def freeSchrodingerGroup (n : ℕ) : Core.UnitaryGroup (L2 (Rn n)) where
  toFun t := (freeSchrodinger n t).toLinearIsometry.toContinuousLinearMap
  map_zero' := by
    apply ContinuousLinearMap.ext; intro ψ
    exact freeSchrodinger_zero n ψ
  map_add' s t := by
    apply ContinuousLinearMap.ext; intro ψ
    exact freeSchrodinger_add n s t ψ
  adjoint_eq' t := freeSchrodinger_adjoint n t
  strong_cont' ψ := freeSchrodinger_continuous n ψ

end Propagator

/-! ### Free Laplacian Hamiltonian and exact Fourier domain -/

section FreeLaplacian

/-- The free Laplacian `-Δ` on `L²(ℝⁿ)`, defined as the Stone generator of `freeSchrodingerGroup`.
-/
def freeLaplacian (n : ℕ) : L2 (Rn n) →ₗ.[ℂ] L2 (Rn n) :=
  Core.UnitaryGroup.generator (freeSchrodingerGroup n)

theorem freeLaplacian_isSelfAdjoint (n : ℕ) : IsSelfAdjoint (freeLaplacian n) :=
  Core.UnitaryGroup.generator_isSelfAdjoint (freeSchrodingerGroup n)

/-- Elementary difference-quotient bound `‖(e^{-i t s} - 1) / t + i s‖ ≤ |t| s² / 2`. -/
private lemma norm_exp_diff_bound (t s : ℝ) (ht : t ≠ 0) :
    ‖((t : ℂ)⁻¹) * (Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1) - (-Complex.I * (s : ℂ))‖ ≤
      |t| * s ^ 2 / 2 := by
  have h1 : ∀ u : ℝ,
      ‖Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1‖ ≤ |u| * |s| := by
    intro u
    have := norm_exp_I_mul_ofReal_sub_one_le (x := -(u * s))
    have heq : Complex.I * ((-(u * s) : ℝ) : ℂ) = -Complex.I * (u : ℂ) * (s : ℂ) := by
      push_cast; ring
    rw [heq, Real.norm_eq_abs, abs_neg, abs_mul] at this
    exact this
  have hftc : Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1 =
      ∫ u in (0 : ℝ)..t, (-Complex.I * (s : ℂ)) * Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) :=
    by
    have hderiv : ∀ u ∈ Set.uIcc 0 t,
        HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (r : ℂ) * (s : ℂ)))
          ((-Complex.I * (s : ℂ)) * Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ))) u := by
      intro u _
      have hd : HasDerivAt (fun r : ℝ => -Complex.I * (r : ℂ) * (s : ℂ))
          (-Complex.I * (s : ℂ)) u := by
        simpa [mul_comm, mul_assoc] using
          ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-Complex.I)).mul_const (s : ℂ)
      simpa [mul_comm] using hd.cexp
    have hint : IntervalIntegrable
        (fun u : ℝ => (-Complex.I * (s : ℂ)) * Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)))
        volume 0 t :=
      (by fun_prop : Continuous _).intervalIntegrable 0 t
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hsub : Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1 - (-Complex.I * (s : ℂ)) * (t : ℂ) =
      ∫ u in (0 : ℝ)..t,
        (-Complex.I * (s : ℂ)) * (Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1) := by
    rw [hftc, show (-Complex.I * (s : ℂ)) * (t : ℂ) = ∫ _ in (0 : ℝ)..t, (-Complex.I * (s : ℂ)) by
      simp [intervalIntegral.integral_const, Complex.real_smul]; ring]
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 t) intervalIntegrable_const]
    congr 1 with u; ring
  have hbound : ‖Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1 -
      (-Complex.I * (s : ℂ)) * (t : ℂ)‖ ≤ |t| ^ 2 * s ^ 2 / 2 := by
    rw [hsub]
    have hle : ‖∫ u in (0 : ℝ)..t,
        (-Complex.I * (s : ℂ)) * (Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1)‖ ≤
        |∫ u in (0 : ℝ)..t, s ^ 2 * (abs u)| := by
      have h1_le := intervalIntegral.norm_integral_le_abs_integral_norm
        (a := (0 : ℝ)) (b := t) (μ := volume)
        (f := fun u : ℝ =>
          (-Complex.I * (s : ℂ)) * (Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1))
      refine h1_le.trans ?_
      have hpos : ∀ u : ℝ,
          ‖(-Complex.I * (s : ℂ)) * (Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1)‖ ≤
            s ^ 2 * (abs u) := by
        intro u
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        calc |s| * ‖Complex.exp (-Complex.I * (u : ℂ) * (s : ℂ)) - 1‖
            ≤ |s| * (|u| * |s|) := mul_le_mul_of_nonneg_left (h1 u) (abs_nonneg s)
          _ = |s| ^ 2 * |u| := by ring
          _ = s ^ 2 * |u| := by rw [sq_abs]
      by_cases ht0 : 0 ≤ t
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht0 (fun u _ => norm_nonneg _)),
          abs_of_nonneg (intervalIntegral.integral_nonneg ht0 (fun u _ => by positivity))]
        exact intervalIntegral.integral_mono_on ht0
          ((by fun_prop : Continuous _).intervalIntegrable 0 t)
          ((by fun_prop : Continuous _).intervalIntegrable 0 t) (fun u _ => hpos u)
      · push Not at ht0
        rw [intervalIntegral.integral_symm t 0, abs_neg,
          intervalIntegral.integral_symm t 0, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg ht0.le (fun u _ => norm_nonneg _)),
          abs_of_nonneg (intervalIntegral.integral_nonneg ht0.le (fun u _ => by positivity))]
        exact intervalIntegral.integral_mono_on ht0.le
          ((by fun_prop : Continuous _).intervalIntegrable t 0)
          ((by fun_prop : Continuous _).intervalIntegrable t 0) (fun u _ => hpos u)
    have hint_val : |∫ u in (0 : ℝ)..t, s ^ 2 * (abs u)| = |t| ^ 2 * s ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
      by_cases ht0 : 0 ≤ t
      · have heq : ∫ u in (0 : ℝ)..t, |u| = ∫ u in (0 : ℝ)..t, u :=
          intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le ht0] at hu; exact abs_of_nonneg hu.1
        rw [heq, integral_id, show (t ^ 2 - 0 ^ 2) / 2 = t ^ 2 / 2 by ring,
          abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2), abs_of_nonneg ht0]
        ring
      · push Not at ht0
        have heq : ∫ u in (0 : ℝ)..t, |u| = ∫ u in (0 : ℝ)..t, (-u) :=
          intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_ge ht0.le] at hu; exact abs_of_nonpos hu.2
        rw [heq, intervalIntegral.integral_neg, integral_id,
          show -((t ^ 2 - 0 ^ 2) / 2) = -(t ^ 2 / 2) by ring,
          abs_neg, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2), abs_of_neg ht0]
        ring
    exact hle.trans_eq hint_val
  have hfac : ((t : ℂ)⁻¹) * (Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1) -
      (-Complex.I * (s : ℂ)) =
      ((t : ℂ)⁻¹) * (Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1 -
        (-Complex.I * (s : ℂ)) * (t : ℂ)) := by
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    field_simp [htc]
  rw [hfac, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  calc |t|⁻¹ * ‖Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1 -
        (-Complex.I * (s : ℂ)) * (t : ℂ)‖
      ≤ |t|⁻¹ * (|t| ^ 2 * s ^ 2 / 2) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = |t| * s ^ 2 / 2 := by
        have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
        field_simp [habs]

/-- Elementary uniform bound `‖(e^{-i t s} - 1) / t‖ ≤ |s|`. -/
private lemma norm_exp_diff_le (t s : ℝ) (ht : t ≠ 0) :
    ‖((t : ℂ)⁻¹) * (Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1)‖ ≤ |s| := by
  have := norm_exp_I_mul_ofReal_sub_one_le (x := -(t * s))
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1‖ ≤ |t| * |s| := by
    have heq : Complex.I * ((-(t * s) : ℝ) : ℂ) = -Complex.I * (t : ℂ) * (s : ℂ) := by
      push_cast; ring
    rw [heq, Real.norm_eq_abs, abs_neg, abs_mul] at this
    exact this
  calc |t|⁻¹ * ‖Complex.exp (-Complex.I * (t : ℂ) * (s : ℂ)) - 1‖
      ≤ |t|⁻¹ * (|t| * |s|) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |s| := by
        have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
        field_simp [habs]

/-- Extract an a.e.-convergent subsequence from an `L²(ℝⁿ)`-convergent sequence. -/
theorem exists_seq_tendsto_ae_of_tendsto_L2 {n : ℕ} {u : ℕ → L2 (Rn n)} {v : L2 (Rn n)}
    (h : Tendsto u atTop (𝓝 v)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ᵐ x ∂volume, Tendsto (fun k => u (sub k) x) atTop (𝓝 (v x)) := by
  have hm : TendstoInMeasure volume (fun k => (u k : Rn n → ℂ)) atTop (v : Rn n → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
    have h0 : Tendsto (fun k => ‖u k - v‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h
    have h1 : Tendsto (fun k => ENNReal.ofReal ‖u k - v‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    refine h1.congr fun k => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      ← eLpNorm_congr_ae (Lp.coeFn_sub (u k) v)]
  exact hm.exists_seq_tendsto_ae

/-- Helper: difference-quotient convergence for `freeSchrodingerGroup` whenever
`ξ ↦ ‖ξ‖² (ℱψ)(ξ) ∈ L²(ℝⁿ)`. -/
private lemma freeLaplacian_tendsto_of_memLp (n : ℕ) (ψ : L2 (Rn n))
    (hmem : MemLp (fun ξ : Rn n => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) ψ ξ) 2 volume) :
    Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (freeSchrodingerGroup n t ψ - ψ))
      (𝓝[≠] 0) (𝓝 (-Complex.I • (physFourier (Rn n)).symm (hmem.toLp _))) := by
  set g : L2 (Rn n) := physFourier (Rn n) ψ
  let h : L2 (Rn n) := hmem.toLp _
  let φ : L2 (Rn n) := (physFourier (Rn n)).symm h
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hdom : Integrable (fun ξ : Rn n => (4 : ℝ) * (‖ξ‖ ^ 2) ^ 2 * ‖g ξ‖ ^ 2) volume := by
    have hi : Integrable (fun ξ : Rn n => ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ‖ ^ 2) volume :=
      hmem.integrable_norm_pow (by norm_num)
    refine (hi.const_mul 4).congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]; ring
  have hlim : Tendsto (fun t : ℝ =>
      ∫ ξ : Rn n,
        ‖((t : ℂ)⁻¹) * (freePhase n t ξ - 1) - (-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 *
          ‖g ξ‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Rn n, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => (4 : ℝ) * (‖ξ‖ ^ 2) ^ 2 * ‖g ξ‖ ^ 2) ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun t =>
        (((((continuous_freePhase n t).sub continuous_const).const_mul _).sub
          (continuous_const.mul (continuous_ofReal.comp (continuous_norm.pow 2)))).norm.pow 2
          |>.aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable g).norm.pow 2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall fun ξ => by
        have ht_ne : t ≠ 0 := by simpa using ht
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 := norm_exp_diff_le t (‖ξ‖ ^ 2) ht_ne
        rw [abs_of_nonneg (sq_nonneg _)] at h1
        have h2 : ‖-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ)‖ = ‖ξ‖ ^ 2 := by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _)]
        have hb : ‖((t : ℂ)⁻¹) * (freePhase n t ξ - 1) -
            (-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ))‖ ≤ 2 * ‖ξ‖ ^ 2 := by
          calc _ ≤ ‖((t : ℂ)⁻¹) * (freePhase n t ξ - 1)‖ +
                  ‖-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖ξ‖ ^ 2 + ‖ξ‖ ^ 2 := add_le_add h1 h2.le
            _ = 2 * ‖ξ‖ ^ 2 := by ring
        have hsq : ‖((t : ℂ)⁻¹) * (freePhase n t ξ - 1) -
            (-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 ≤ 4 * (‖ξ‖ ^ 2) ^ 2 := by
          nlinarith [norm_nonneg (((t : ℂ)⁻¹) * (freePhase n t ξ - 1) -
            (-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ))), sq_nonneg ‖ξ‖]
        calc _ ≤ (4 * (‖ξ‖ ^ 2) ^ 2) * ‖g ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = 4 * (‖ξ‖ ^ 2) ^ 2 * ‖g ξ‖ ^ 2 := by ring
    · exact Eventually.of_forall fun ξ => by
        refine squeeze_zero_norm' (a := fun t : ℝ => (|t| * (‖ξ‖ ^ 2) ^ 2 / 2) ^ 2 * ‖g ξ‖ ^ 2)
          ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : t ≠ 0 := by simpa using ht
          rw [Real.norm_of_nonneg (by positivity)]
          have hb := norm_exp_diff_bound t (‖ξ‖ ^ 2) ht_ne
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _)
        · have : Continuous (fun t : ℝ => (|t| * (‖ξ‖ ^ 2) ^ 2 / 2) ^ 2 * ‖g ξ‖ ^ 2) := by
            fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ‖((t : ℂ)⁻¹) • (freeSchrodinger n t ψ - ψ) - (-Complex.I • φ)‖ ^ 2 < ε ^ 2 := by
    filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with t ht
    have hsq_eq : ‖((t : ℂ)⁻¹) • (freeSchrodinger n t ψ - ψ) - (-Complex.I • φ)‖ ^ 2 =
        ∫ ξ : Rn n,
          ‖((t : ℂ)⁻¹) * (freePhase n t ξ - 1) - (-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 *
            ‖g ξ‖ ^ 2 := by
      rw [← (physFourier (Rn n)).norm_map, map_sub, map_smul, map_sub, map_smul,
        (physFourier (Rn n)).apply_symm_apply, L2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub
          (((t : ℂ)⁻¹) • (physFourier (Rn n) (freeSchrodinger n t ψ) - g)) (-Complex.I • h),
        Lp.coeFn_smul ((t : ℂ)⁻¹) (physFourier (Rn n) (freeSchrodinger n t ψ) - g),
        Lp.coeFn_sub (physFourier (Rn n) (freeSchrodinger n t ψ)) g,
        physFourier_freeSchrodinger_coeFn n t ψ,
        Lp.coeFn_smul (-Complex.I) h,
        hmem.coeFn_toLp] with ξ h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4,
        h5, Pi.smul_apply, smul_eq_mul, h6,
        show ((t : ℂ)⁻¹) * (freePhase n t ξ * g ξ - g ξ) -
          (-Complex.I * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ)) =
          (((t : ℂ)⁻¹) * (freePhase n t ξ - 1) - (-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) * g ξ by
          ring,
        norm_mul, mul_pow]
    rwa [hsq_eq]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hd⟩ := hev
  refine ⟨δ, hδ, fun t ht_ne ht_d => ?_⟩
  rw [dist_eq_norm]
  have hlt : ‖((t : ℂ)⁻¹) • (freeSchrodinger n t ψ - ψ) - (-Complex.I • φ)‖ ^ 2 < ε ^ 2 :=
    hd ht_d ht_ne
  change ‖((t : ℂ)⁻¹) • (freeSchrodinger n t ψ - ψ) - (-Complex.I • φ)‖ < ε
  nlinarith [norm_nonneg (((t : ℂ)⁻¹) • (freeSchrodinger n t ψ - ψ) - (-Complex.I • φ))]

/-- Exact Fourier-domain characterization of `(freeLaplacian n).domain = H²(ℝⁿ)`. -/
theorem mem_freeLaplacian_domain_iff (n : ℕ) (ψ : L2 (Rn n)) :
    ψ ∈ (freeLaplacian n).domain ↔
      MemLp (fun ξ : Rn n => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) ψ ξ) 2 volume := by
  rw [freeLaplacian, Core.UnitaryGroup.mem_generator_domain_iff]
  set g : L2 (Rn n) := physFourier (Rn n) ψ
  constructor
  · rintro ⟨φ, hφ⟩
    set h : L2 (Rn n) := physFourier (Rn n) φ
    have htend : Tendsto (fun t : ℝ =>
        ((t : ℂ)⁻¹) • (physFourier (Rn n) (freeSchrodinger n t ψ) - g))
        (𝓝[≠] 0) (𝓝 (-Complex.I • h)) := by
      have hc : Continuous (physFourier (Rn n)) := (physFourier (Rn n)).continuous
      have := (hc.tendsto (-Complex.I • φ)).comp hφ
      rw [map_smul] at this
      refine this.congr fun t => ?_
      change physFourier (Rn n) (((t : ℂ)⁻¹) • (freeSchrodinger n t ψ - ψ)) = _
      rw [map_smul, map_sub]
    let tk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have htk_ne : ∀ k, tk k ≠ 0 := fun k => one_div_ne_zero (by positivity)
    have htk_lim : Tendsto tk atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall htk_ne⟩
    have hseq : Tendsto (fun k =>
        ((tk k : ℂ)⁻¹) • (physFourier (Rn n) (freeSchrodinger n (tk k) ψ) - g))
        atTop (𝓝 (-Complex.I • h)) := htend.comp htk_lim
    obtain ⟨sub, hsub_mono, hsub_ae⟩ := exists_seq_tendsto_ae_of_tendsto_L2 hseq
    have heq_ae : (fun ξ : Rn n => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) =ᵐ[volume]
        fun ξ => h ξ := by
      have hall : ∀ᵐ ξ ∂volume, ∀ k : ℕ,
          ⇑(((tk (sub k) : ℂ)⁻¹) • (physFourier (Rn n) (freeSchrodinger n (tk (sub k)) ψ) - g)) ξ =
            ((tk (sub k) : ℂ)⁻¹) * (freePhase n (tk (sub k)) ξ - 1) * g ξ := by
        rw [ae_all_iff]
        intro k
        filter_upwards [Lp.coeFn_smul ((tk (sub k) : ℂ)⁻¹)
            (physFourier (Rn n) (freeSchrodinger n (tk (sub k)) ψ) - g),
          Lp.coeFn_sub (physFourier (Rn n) (freeSchrodinger n (tk (sub k)) ψ)) g,
          physFourier_freeSchrodinger_coeFn n (tk (sub k)) ψ] with ξ h1 h2 h3
        have h1' : ⇑(((tk (sub k) : ℂ)⁻¹) •
            (physFourier (Rn n) (freeSchrodinger n (tk (sub k)) ψ) - g)) ξ =
            ((tk (sub k) : ℂ)⁻¹) *
              ⇑(physFourier (Rn n) (freeSchrodinger n (tk (sub k)) ψ) - g) ξ := by
          rw [h1]; rfl
        have h2' : ⇑(physFourier (Rn n) (freeSchrodinger n (tk (sub k)) ψ) - g) ξ =
            ⇑(physFourier (Rn n) (freeSchrodinger n (tk (sub k)) ψ)) ξ - ⇑g ξ := by
          rw [h2]; rfl
        rw [h1', h2', h3]; ring
      filter_upwards [hsub_ae, hall, Lp.coeFn_smul (-Complex.I) h] with ξ hlim hval hsm
      have hpw : Tendsto (fun k : ℕ =>
          ((tk (sub k) : ℂ)⁻¹) * (freePhase n (tk (sub k)) ξ - 1) * g ξ)
          atTop (𝓝 (-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ)) := by
        have hdiff : Tendsto (fun k : ℕ =>
            ((tk (sub k) : ℂ)⁻¹) * (freePhase n (tk (sub k)) ξ - 1))
            atTop (𝓝 (-Complex.I * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have htk0 : Tendsto (fun k => |tk (sub k)| * (‖ξ‖ ^ 2) ^ 2 / 2) atTop (𝓝 0) := by
            have := ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_mono.tendsto_atTop).abs
              |>.mul_const ((‖ξ‖ ^ 2) ^ 2)).div_const 2
            simpa [tk] using this
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htk0 ε hε
          refine ⟨N, fun k hk => ?_⟩
          rw [dist_eq_norm]
          have hb := norm_exp_diff_bound (tk (sub k)) (‖ξ‖ ^ 2) (htk_ne (sub k))
          have hd := hN k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
          exact lt_of_le_of_lt hb hd
        simpa [mul_assoc] using hdiff.mul_const (g ξ)
      have hlim' : Tendsto (fun k : ℕ =>
          ((tk (sub k) : ℂ)⁻¹) * (freePhase n (tk (sub k)) ξ - 1) * g ξ)
          atTop (𝓝 (-Complex.I * h ξ)) := by
        rw [hsm, Pi.smul_apply, smul_eq_mul] at hlim
        exact hlim.congr fun k => by rw [hval k]
      have heq := tendsto_nhds_unique hpw hlim'
      exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) (by simpa [mul_assoc] using heq)
    exact (Lp.memLp h).ae_eq heq_ae.symm
  · intro hmem
    exact ⟨(physFourier (Rn n)).symm (hmem.toLp _), freeLaplacian_tendsto_of_memLp n ψ hmem⟩

/-- On `(freeLaplacian n).domain`, `ℱ(-Δ ψ)(ξ) = ‖ξ‖² (ℱψ)(ξ)` a.e. -/
theorem physFourier_freeLaplacian (n : ℕ) (ψ : (freeLaplacian n).domain) :
    (physFourier (Rn n) (freeLaplacian n ψ) : Rn n → ℂ) =ᵐ[volume]
      fun ξ => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ := by
  have hmem : MemLp (fun ξ : Rn n => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ) 2 volume :=
    (mem_freeLaplacian_domain_iff n ψ.1).mp ψ.2
  have htend := freeLaplacian_tendsto_of_memLp n ψ.1 hmem
  obtain ⟨_, heq⟩ :=
    Core.UnitaryGroup.generator_eq_of_tendsto (freeSchrodingerGroup n) htend
  have heq' : freeLaplacian n ψ = (physFourier (Rn n)).symm (hmem.toLp _) := heq
  rw [heq', (physFourier (Rn n)).apply_symm_apply]
  exact hmem.coeFn_toLp

/-- Exact kinetic energy expectation value `⟨ψ, -Δ ψ⟩ = ∫ ‖ξ‖² ‖(ℱψ)(ξ)‖² dξ`. -/
theorem freeLaplacian_inner_eq (n : ℕ) (ψ : (freeLaplacian n).domain) :
    ⟪ψ.1, freeLaplacian n ψ⟫_ℂ =
      ∫ ξ : Rn n, ((‖ξ‖ ^ 2 * ‖physFourier (Rn n) ψ.1 ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← (physFourier (Rn n)).inner_map_map ψ.1 (freeLaplacian n ψ), L2_inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [physFourier_freeLaplacian n ψ] with ξ hξ
  rw [hξ, ← mul_assoc, mul_comm (star (physFourier (Rn n) ψ.1 ξ)) (((‖ξ‖ ^ 2 : ℝ) : ℂ)),
    mul_assoc, Complex.star_def, Complex.conj_mul']
  push_cast; ring

theorem freeLaplacian_inner_re_nonneg (n : ℕ) (ψ : (freeLaplacian n).domain) :
    0 ≤ (⟪ψ.1, freeLaplacian n ψ⟫_ℂ).re := by
  rw [freeLaplacian_inner_eq]
  have hint_c : Integrable (fun ξ : Rn n =>
      ((‖ξ‖ ^ 2 * ‖physFourier (Rn n) ψ.1 ξ‖ ^ 2 : ℝ) : ℂ)) volume := by
    have hmem := (mem_freeLaplacian_domain_iff n ψ.1).mp ψ.2
    have hmul : Integrable (fun ξ : Rn n =>
        star (physFourier (Rn n) ψ.1 ξ) *
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ)) volume :=
      (Lp.memLp (physFourier (Rn n) ψ.1)).star.integrable_mul hmem
    refine hmul.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← mul_assoc, mul_comm (star (physFourier (Rn n) ψ.1 ξ)), mul_assoc,
      Complex.star_def, Complex.conj_mul']
    push_cast; ring
  have hre_eq : (∫ ξ : Rn n, ((‖ξ‖ ^ 2 * ‖physFourier (Rn n) ψ.1 ξ‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ ξ : Rn n, ‖ξ‖ ^ 2 * ‖physFourier (Rn n) ψ.1 ξ‖ ^ 2 := by
    have hcomm := (Complex.reCLM.integral_comp_comm hint_c).symm
    change (∫ ξ : Rn n, ((‖ξ‖ ^ 2 * ‖physFourier (Rn n) ψ.1 ξ‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ ξ : Rn n, ((‖ξ‖ ^ 2 * ‖physFourier (Rn n) ψ.1 ξ‖ ^ 2 : ℝ) : ℂ).re at hcomm
    simpa [Complex.ofReal_re, ← Complex.ofReal_pow] using hcomm
  rw [hre_eq]
  exact integral_nonneg fun ξ => by positivity

/-- Every Schwartz function belongs to `(freeLaplacian n).domain`. -/
theorem schwartz_mem_freeLaplacian_domain (n : ℕ) (f : 𝓢(Rn n, ℂ)) :
    f.toLp 2 volume ∈ (freeLaplacian n).domain := by
  rw [mem_freeLaplacian_domain_iff]
  have hF : ∃ g : 𝓢(Rn n, ℂ),
      (physFourier (Rn n) (f.toLp 2 volume) : Rn n → ℂ) =ᵐ[volume] g := by
    let g0 : 𝓢(Rn n, ℂ) := 𝓕 f
    let g : 𝓢(Rn n, ℂ) :=
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (LinearEquiv.smulOfNeZero ℝ (Rn n) (2 * Real.pi)⁻¹
            (inv_ne_zero (by positivity))).toContinuousLinearEquiv g0
    refine ⟨g, ?_⟩
    filter_upwards [physFourier_schwartz_coeFn f] with ξ hξ
    rw [hξ]
    change physFourierFun f ξ = _
    rw [physFourierFun_eq_fourier, finrank_euclideanSpace_fin]
    rfl
  obtain ⟨g, hg⟩ := hF
  have htemp : Function.HasTemperateGrowth (fun ξ : Rn n => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq (Rn n))
  let h : 𝓢(Rn n, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun ξ : Rn n => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) g
  have hh_mem : MemLp (h : Rn n → ℂ) 2 volume := h.memLp 2 volume
  refine hh_mem.ae_eq (hg.mono fun ξ hξ => ?_)
  dsimp only [h]
  rw [SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul, hξ]

end FreeLaplacian

/-! ### Oscillatory Fresnel kernel and `L¹ → L^∞` dispersive decay -/

section Fresnel

/-- Exact oscillatory Fresnel convolution kernel of `e^{-i t (-Δ)}` for `t ≠ 0`. -/
def fresnelKernel (n : ℕ) (t : ℝ) (x : Rn n) : ℂ :=
  (((4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((n : ℂ) * Real.pi / 4 * (if 0 < t then 1 else -1))) *
    Complex.exp (Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ) / (4 * (t : ℂ)))

theorem norm_fresnelKernel (n : ℕ) (t : ℝ) (x : Rn n) :
    ‖fresnelKernel n t x‖ = (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) := by
  unfold fresnelKernel
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp, Complex.norm_exp]
  have h1 : (-Complex.I * ((n : ℂ) * Real.pi / 4 * (if 0 < t then (1 : ℂ) else -1))).re = 0 := by
    split_ifs <;> simp
  have h2 : (Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ) / (4 * (t : ℂ))).re = 0 := by
    rw [show Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ) / (4 * (t : ℂ)) =
        (((‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [h1, h2, Real.exp_zero, mul_one, mul_one]

/-- Exact regularized Gaussian integral identity for `b = ε + i t` (`ε > 0`). -/
theorem gaussian_propagator_integral (n : ℕ) {ε t : ℝ} (hε : 0 < ε) (x y : Rn n) :
    (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) *
      ∫ ξ : Rn n, Complex.exp (-(ε + Complex.I * (t : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ)) =
      (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((ε + Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2)) *
        Complex.exp (-((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * (ε + Complex.I * (t : ℂ)))) := by
  set b : ℂ := ε + Complex.I * (t : ℂ)
  have hb_re : 0 < b.re := by simp [b, hε]
  have hg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb_re Complex.I (x - y)
  rw [finrank_euclideanSpace_fin] at hg
  have heq : (∫ ξ : Rn n, Complex.exp (-b * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ))) =
      (Real.pi / b) ^ ((n : ℂ) / 2) *
        Complex.exp (-((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * b)) := by
    have h1 : (fun ξ : Rn n => Complex.exp (-b * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ))) =
        fun v : Rn n => Complex.exp (-b * (‖v‖ : ℂ) ^ 2 + Complex.I * ((⟪x - y, v⟫_ℝ : ℝ) : ℂ)) :=
      by ext ξ; push_cast; rfl
    rw [h1, hg, Complex.I_sq]; push_cast; ring_nf
  rw [heq]
  have hpref : (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * (Real.pi / b) ^ ((n : ℂ) / 2) =
      (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (b ^ (-(n : ℂ) / 2)) := by
    have hdiv : (Real.pi / b) ^ ((n : ℂ) / 2) =
        ((Real.pi : ℂ) ^ ((n : ℂ) / 2)) * (b ^ (-(n : ℂ) / 2)) := by
      have harg_ne : b.arg ≠ Real.pi := fun harg => by
        linarith [Complex.arg_eq_pi_iff.mp harg]
      have hb_ne : b ≠ 0 := fun h => by simp [h] at hb_re
      rw [Complex.cpow_def_of_ne_zero (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hb_ne),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero),
        Complex.cpow_def_of_ne_zero hb_ne, ← Complex.exp_add]
      congr 1
      have hlog : Complex.log ((Real.pi : ℂ) / b) = Complex.log (Real.pi : ℂ) - Complex.log b := by
        rw [div_eq_mul_inv, Complex.log_ofReal_mul Real.pi_pos (inv_ne_zero hb_ne),
          Complex.log_inv b harg_ne, sub_eq_add_neg, Complex.ofReal_log Real.pi_pos.le]
      rw [hlog]; ring
    rw [hdiv, ← mul_assoc]
    congr 1
    rw [show (Real.pi : ℂ) ^ ((n : ℂ) / 2) = ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) by
      rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow Real.pi_pos.le]]
    exact_mod_cast (by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le,
        show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring,
        mul_assoc, ← Real.rpow_add Real.pi_pos,
        show -(n : ℝ) + (n : ℝ) / 2 = -(n : ℝ) / 2 by ring] :
      (2 * Real.pi) ^ (-(n : ℝ)) * Real.pi ^ ((n : ℝ) / 2) =
        (4 * Real.pi) ^ (-(n : ℝ) / 2))
  rw [← mul_assoc, hpref]

/-- Pointwise limit of `(ε + i t)^{-n/2} e^{-‖z‖² / (4(ε + i t))}` as `ε ↓ 0` for `t ≠ 0`. -/
theorem tendsto_fresnel_regularized (n : ℕ) {t : ℝ} (ht : t ≠ 0) (z : Rn n) :
    Tendsto (fun ε : ℝ =>
      (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((ε + Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2)) *
        Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * (ε + Complex.I * (t : ℂ)))))
      (𝓝[>] 0) (𝓝 (fresnelKernel n t z)) := by
  have hmem_slit : (Complex.I * (t : ℂ)) ∈ Complex.slitPlane := by
    right; simp [ht]
  have hlim_b : Tendsto (fun ε : ℝ => (ε : ℂ) + Complex.I * (t : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I * (t : ℂ))) := by
    have : Continuous (fun ε : ℝ => (ε : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun ε : ℝ => ((ε : ℂ) + Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2))
      (𝓝[>] 0) (𝓝 ((Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2))) :=
    (continuousAt_cpow_const hmem_slit).tendsto.comp hlim_b
  have hexp : Tendsto (fun ε : ℝ =>
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * ((ε : ℂ) + Complex.I * (t : ℂ)))))
      (𝓝[>] 0) (𝓝 (Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * (Complex.I * (t : ℂ)))))) := by
    have hne : 4 * (Complex.I * (t : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht))
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds.div (hlim_b.const_mul 4) hne))
  have htarget : (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      ((Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2)) *
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * (Complex.I * (t : ℂ)))) =
      fresnelKernel n t z := by
    unfold fresnelKernel
    have hexp_eq : -((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * (Complex.I * (t : ℂ))) =
        Complex.I * ((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * (t : ℂ)) := by
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      field_simp [htc, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hexp_eq]
    congr 1
    have hpolar : (Complex.I * (t : ℂ)) =
        ((|t| : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2) *
          (if 0 < t then (1 : ℂ) else -1))) := by
      by_cases hp : 0 < t
      · rw [ite_eq_left hp, mul_one, abs_of_pos hp,
          show Complex.I * (Real.pi / 2 : ℂ) = (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        simp [mul_comm]
      · have hn : t < 0 := lt_of_le_of_ne (not_lt.mp hp) ht
        rw [ite_eq_right hp, abs_of_neg hn,
          show Complex.I * ((Real.pi / 2 : ℂ) * (-1)) = (-(Real.pi / 2 : ℝ)) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I]
        simp [mul_comm]
    have hcpow_it : (Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2) =
        ((|t| ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((n : ℂ) * Real.pi / 4 *
            (if 0 < t then (1 : ℂ) else -1))) := by
      rw [Complex.cpow_def_of_ne_zero
          (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht))]
      rw [hpolar, Complex.log_ofReal_mul (abs_pos.mpr ht) (Complex.exp_ne_zero _)]
      have harg_im : (Complex.I * ((Real.pi / 2 : ℂ) *
          (if 0 < t then (1 : ℂ) else -1))).im ∈ Set.Ioc (-Real.pi) Real.pi := by
        split_ifs <;> constructor <;> simp <;> linarith [Real.pi_pos]
      rw [Complex.log_exp harg_im.1 harg_im.2, add_mul, Complex.exp_add]
      congr 1
      · rw [show (Real.log |t| : ℂ) * (-(n : ℂ) / 2) =
            ((Real.log |t| * (-(n : ℝ) / 2) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (abs_pos.mpr ht)]
      · congr 1; split_ifs <;> ring
    rw [hcpow_it, ← mul_assoc]
    congr 1
    exact_mod_cast (by
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (abs_nonneg t)] :
      (4 * Real.pi) ^ (-(n : ℝ) / 2) * |t| ^ (-(n : ℝ) / 2) =
        (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2))
  rw [← htarget]
  exact ((tendsto_const_nhds.mul hpow).mul hexp)

/-- Exact oscillatory Fresnel kernel representation of `freeSchrodinger n t` on Schwartz states
for every `t ≠ 0`. -/
theorem freeSchrodinger_fresnel_kernel (n : ℕ) {t : ℝ} (ht : t ≠ 0) (f : 𝓢(Rn n, ℂ)) :
    (freeSchrodinger n t (f.toLp 2 volume) : Rn n → ℂ) =ᵐ[volume]
      fun x => ∫ y : Rn n, fresnelKernel n t (x - y) * f y := by
  -- Use `physFourierInv` on the integrable Schwartz multiplier `e^{-i t ‖ξ‖²} (ℱf)(ξ)`.
  set fhat : L2 (Rn n) := physFourier (Rn n) (f.toLp 2 volume)
  have hfhat_int : Integrable (fhat : Rn n → ℂ) volume := by
    have h1 := physFourier_schwartz_coeFn f
    refine Integrable.congr ?_ h1.symm
    have hFeq : physFourierFun f =
        fun ξ => (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (𝓕 (f : Rn n → ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
      ext ξ; rw [physFourierFun_eq_fourier, finrank_euclideanSpace_fin]
    rw [hFeq]
    have hF_sch : (𝓕 (f : Rn n → ℂ)) = ((𝓕 f : 𝓢(Rn n, ℂ)) : Rn n → ℂ) := rfl
    rw [hF_sch]
    exact (((𝓕 f).integrable.comp_smul
      (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0))).const_mul _)
  have hmult_int : Integrable (fun ξ : Rn n => freePhase n t ξ * fhat ξ) volume := by
    refine hfhat_int.norm.mono'
      ((continuous_freePhase n t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable fhat)) ?_
    exact Eventually.of_forall fun ξ => by
      rw [norm_mul, norm_freePhase, one_mul]
  have hU_ae : (freeSchrodinger n t (f.toLp 2 volume) : Rn n → ℂ) =ᵐ[volume]
      fun x => physFourierInvFun (fun ξ => freePhase n t ξ * fhat ξ) x := by
    have h1 : (freeSchrodinger n t (f.toLp 2 volume) : Rn n → ℂ) =ᵐ[volume]
        (physFourierInv (Rn n) (physFourier (Rn n) (freeSchrodinger n t (f.toLp 2 volume))) :
          Rn n → ℂ) := by
      rw [physFourierInv, (physFourier (Rn n)).symm_apply_apply]
    have h2 : Integrable
        (physFourier (Rn n) (freeSchrodinger n t (f.toLp 2 volume)) : Rn n → ℂ) volume :=
      hmult_int.congr (physFourier_freeSchrodinger_coeFn n t (f.toLp 2 volume)).symm
    filter_upwards [h1, physFourierInv_coeFn_of_integrable _ h2] with x hx1 hx2
    rw [hx1, hx2]
    unfold physFourierInvFun
    congr 1
    apply integral_congr_ae
    filter_upwards [physFourier_freeSchrodinger_coeFn n t (f.toLp 2 volume)] with ξ hξ
    rw [hξ]
  filter_upwards [hU_ae] with x hx
  rw [hx]
  -- Regularize in frequency space by `e^{-ε ‖ξ‖²}` and take `ε ↓ 0`.
  have hlim_freq : Tendsto (fun ε : ℝ =>
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : Rn n, Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
          (freePhase n t ξ * fhat ξ))
      (𝓝[>] 0) (𝓝 (physFourierInvFun (fun ξ => freePhase n t ξ * fhat ξ) x)) := by
    unfold physFourierInvFun
    rw [finrank_euclideanSpace_fin]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => ‖fhat ξ‖) ?_ ?_ hfhat_int.norm ?_
    · exact Eventually.of_forall fun ε =>
        (((Complex.continuous_exp.comp (continuous_const.mul
          (continuous_ofReal.comp (continuous_norm.pow 2)))).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (continuous_ofReal.comp (continuous_const.inner continuous_id))))).aestronglyMeasurable
          |>.mul ((continuous_freePhase n t).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable fhat)))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun ξ => by
        rw [norm_mul, norm_mul, norm_mul, norm_freePhase, one_mul, Complex.norm_exp,
          Complex.norm_exp]
        have hre1 : (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -ε * ‖ξ‖ ^ 2 := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hre2 : (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)).re = 0 := by simp
        rw [hre1, hre2, Real.exp_zero, mul_one]
        have hle : Real.exp (-ε * ‖ξ‖ ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [hε.out, sq_nonneg ‖ξ‖]
        exact mul_le_of_le_one_left (norm_nonneg _) hle
    · exact Eventually.of_forall fun ξ => by
        have hc : Continuous (fun ε : ℝ =>
            Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
              (freePhase n t ξ * fhat ξ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfreq_eq_space : ∀ ε : ℝ, 0 < ε →
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : Rn n, Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
          (freePhase n t ξ * fhat ξ) =
      ∫ y : Rn n, ((((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((ε + Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2)) *
        Complex.exp (-((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * (ε + Complex.I * (t : ℂ))))) * f y := by
    intro ε hε
    have hfhat_ae := physFourier_schwartz_coeFn f
    have hstep1 : (∫ ξ : Rn n, Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * (freePhase n t ξ * fhat ξ)) =
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ∫ ξ : Rn n, ∫ y : Rn n,
            Complex.exp (-((ε : ℂ) + Complex.I * (t : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ)) * f y := by
      have hae : (fun ξ : Rn n => Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * (freePhase n t ξ * fhat ξ)) =ᵐ[volume]
          fun ξ => (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            ∫ y : Rn n, Complex.exp (-((ε : ℂ) + Complex.I * (t : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ)) * f y := by
        filter_upwards [hfhat_ae] with ξ hξ
        rw [hξ]
        unfold physFourierFun
        rw [finrank_euclideanSpace_fin,
          show Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
              (freePhase n t ξ * ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
                ∫ y : Rn n, Complex.exp (-Complex.I * ((⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * f y)) =
            (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
              ((Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * freePhase n t ξ) *
                ∫ y : Rn n, Complex.exp (-Complex.I * ((⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * f y) by ring]
        congr 1
        rw [← integral_const_mul]
        congr 1 with y
        rw [← mul_assoc]
        congr 1
        unfold freePhase
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [inner_sub_left]; push_cast; ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hstep1, ← mul_assoc]
    have hpow : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi),
        show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring]
    rw [hpow, integral_integral_swap]
    · rw [← integral_const_mul]
      congr 1 with y
      rw [integral_mul_const, ← mul_assoc, gaussian_propagator_integral n hε x y]
    · have hg_int : Integrable (fun ξ : Rn n => Real.exp (-ε * ‖ξ‖ ^ 2)) volume := by
        have hgc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (show (0 : ℝ) < (ε : ℂ).re by simp [hε]) (0 : ℂ) (0 : Rn n)
        refine hgc.norm.congr (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [Complex.norm_exp]
        simp [← Complex.ofReal_pow, ← Complex.ofReal_neg]
      have hdom : Integrable (fun p : Rn n × Rn n => Real.exp (-ε * ‖p.1‖ ^ 2) * ‖f p.2‖)
          (volume.prod volume) := hg_int.mul_prod f.integrable.norm
      have hmeas : AEStronglyMeasurable (fun p : Rn n × Rn n =>
          Complex.exp (-((ε : ℂ) + Complex.I * (t : ℂ)) * ((‖p.1‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((⟪x - p.2, p.1⟫_ℝ : ℝ) : ℂ)) * f p.2) (volume.prod volume) := by
        refine Continuous.aestronglyMeasurable ?_
        have h1 : Continuous (fun p : Rn n × Rn n =>
            -((ε : ℂ) + Complex.I * (t : ℂ)) * ((‖p.1‖ ^ 2 : ℝ) : ℂ)) :=
          continuous_const.mul (continuous_ofReal.comp
            ((continuous_norm.comp continuous_fst).pow 2))
        have h2 : Continuous (fun p : Rn n × Rn n =>
            Complex.I * ((⟪x - p.2, p.1⟫_ℝ : ℝ) : ℂ)) :=
          continuous_const.mul (continuous_ofReal.comp
            ((continuous_const.sub continuous_snd).inner continuous_fst))
        exact (Complex.continuous_exp.comp (h1.add h2)).mul (f.continuous.comp continuous_snd)
      refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-((ε : ℂ) + Complex.I * (t : ℂ)) * ((‖p.1‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((⟪x - p.2, p.1⟫_ℝ : ℝ) : ℂ)).re = -ε * ‖p.1‖ ^ 2 := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simp
      rw [hre]
  have hlim_space : Tendsto (fun ε : ℝ =>
      ∫ y : Rn n, ((((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((ε + Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2)) *
        Complex.exp (-((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * (ε + Complex.I * (t : ℂ))))) * f y)
      (𝓝[>] 0) (𝓝 (∫ y : Rn n, fresnelKernel n t (x - y) * f y)) := by
    let C : ℝ := (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => C * ‖f y‖) ?_ ?_ (f.integrable.norm.const_mul C) ?_
    · exact Eventually.of_forall fun ε =>
        ((continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_ofReal.comp ((continuous_const.sub continuous_id).norm.pow 2)).neg.div_const
            _))).mul f.continuous).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun y => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp]
        have hb_norm : |t| ≤ ‖(ε : ℂ) + Complex.I * (t : ℂ)‖ := by
          have := Complex.abs_im_le_norm ((ε : ℂ) + Complex.I * (t : ℂ))
          simpa using this
        have hcpow_norm : ‖((ε : ℂ) + Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2)‖ ≤
            |t| ^ (-(n : ℝ) / 2) := by
          have hb_pos : 0 < ‖(ε : ℂ) + Complex.I * (t : ℂ)‖ :=
            lt_of_lt_of_le (abs_pos.mpr ht) hb_norm
          have hb_ne : (ε : ℂ) + Complex.I * (t : ℂ) ≠ 0 := norm_pos_iff.mp hb_pos
          rw [Complex.cpow_def_of_ne_zero hb_ne, Complex.norm_exp]
          have hre_val : (Complex.log ((ε : ℂ) + Complex.I * (t : ℂ)) * (-(n : ℂ) / 2)).re =
              Real.log ‖(ε : ℂ) + Complex.I * (t : ℂ)‖ * (-(n : ℝ) / 2) := by
            rw [Complex.mul_re, show (-(n : ℂ) / 2).re = -(n : ℝ) / 2 by simp,
              show (-(n : ℂ) / 2).im = 0 by simp, mul_zero, sub_zero, Complex.log_re]
          rw [hre_val, ← Real.rpow_def_of_pos hb_pos]
          exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht) hb_norm
            (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
        have hexp_re : (-((‖x - y‖ ^ 2 : ℝ) : ℂ) /
            (4 * ((ε : ℂ) + Complex.I * (t : ℂ)))).re ≤ 0 := by
          have hden : (0 : ℝ) < 4 * (ε ^ 2 + t ^ 2) := by positivity
          rw [show -((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * ((ε : ℂ) + Complex.I * (t : ℂ))) =
              (-((‖x - y‖ ^ 2 : ℝ) : ℂ) * (4 * ((ε : ℂ) - Complex.I * (t : ℂ)))) /
              ((16 * (ε ^ 2 + t ^ 2) : ℝ) : ℂ) by
            have hd0 : (ε : ℂ) + Complex.I * (t : ℂ) ≠ 0 := fun h => by
              have := congrArg Complex.re h; simp at this; linarith [hε.out]
            have hd2 : ((16 * (ε ^ 2 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity)
            have hconj : ((ε : ℂ) + Complex.I * (t : ℂ)) * ((ε : ℂ) - Complex.I * (t : ℂ)) =
                ((ε ^ 2 + t ^ 2 : ℝ) : ℂ) := by
              push_cast
              linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
            rw [div_eq_div_iff (mul_ne_zero (by norm_num) hd0) hd2]
            calc -((‖x - y‖ ^ 2 : ℝ) : ℂ) * ((16 * (ε ^ 2 + t ^ 2) : ℝ) : ℂ)
                = -((‖x - y‖ ^ 2 : ℝ) : ℂ) * (16 * (((ε : ℂ) + Complex.I * (t : ℂ)) *
                    ((ε : ℂ) - Complex.I * (t : ℂ)))) := by
                      rw [hconj]; push_cast; ring
              _ = -((‖x - y‖ ^ 2 : ℝ) : ℂ) * (4 * ((ε : ℂ) - Complex.I * (t : ℂ))) *
                    (4 * ((ε : ℂ) + Complex.I * (t : ℂ))) := by ring]
          rw [Complex.div_ofReal_re]
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
            Complex.ofReal_im, neg_zero, mul_zero, sub_zero, Complex.sub_re, Complex.I_re,
            Complex.I_im, zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat]
          nlinarith [hε.out, sq_nonneg ‖x - y‖]
        have hexp_le : Real.exp ((-((‖x - y‖ ^ 2 : ℝ) : ℂ) /
            (4 * ((ε : ℂ) + Complex.I * (t : ℂ)))).re) ≤ 1 :=
          Real.exp_le_one_iff.mpr hexp_re
        have hC_eq : (4 * Real.pi) ^ (-(n : ℝ) / 2) * |t| ^ (-(n : ℝ) / 2) = C := by
          dsimp only [C]
          rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (abs_nonneg t)]
        calc (4 * Real.pi) ^ (-(n : ℝ) / 2) *
              ‖((ε : ℂ) + Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2)‖ *
              Real.exp ((-((‖x - y‖ ^ 2 : ℝ) : ℂ) /
                (4 * ((ε : ℂ) + Complex.I * (t : ℂ)))).re) * ‖f y‖
            ≤ (4 * Real.pi) ^ (-(n : ℝ) / 2) * |t| ^ (-(n : ℝ) / 2) * 1 * ‖f y‖ := by
                gcongr
          _ = C * ‖f y‖ := by rw [mul_one, hC_eq]
    · exact Eventually.of_forall fun y =>
        (tendsto_fresnel_regularized n ht (x - y)).mul_const (f y)
  have hlim_space' : Tendsto (fun ε : ℝ =>
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : Rn n, Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
          (freePhase n t ξ * fhat ξ))
      (𝓝[>] 0) (𝓝 (∫ y : Rn n, fresnelKernel n t (x - y) * f y)) :=
    hlim_space.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hfreq_eq_space ε hε).symm)
  exact tendsto_nhds_unique hlim_freq hlim_space'

/-- Sharp dispersive `L¹ → L^∞` decay bound on Schwartz states for `t ≠ 0`. -/
theorem freeSchrodinger_disp_L1_Linf_schwartz (n : ℕ) {t : ℝ} (ht : t ≠ 0) (f : 𝓢(Rn n, ℂ)) :
    ∀ᵐ x ∂volume, ‖freeSchrodinger n t (f.toLp 2 volume) x‖ ≤
      (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖ := by
  filter_upwards [freeSchrodinger_fresnel_kernel n ht f] with x hx
  rw [hx]
  calc ‖∫ y : Rn n, fresnelKernel n t (x - y) * f y‖
      ≤ ∫ y : Rn n, ‖fresnelKernel n t (x - y) * f y‖ := norm_integral_le_integral_norm _
    _ = ∫ y : Rn n, (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ‖f y‖ := by
        congr 1 with y; rw [norm_mul, norm_fresnelKernel]
    _ = (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖ := integral_const_mul _ _

/-- Fresnel convolution kernel representation for all `f ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)` and `t ≠ 0`,
proved directly by frequency Gaussian regularization `b_ε = ε + i t` (`ε ↓ 0`) and `L²`
subsequence extraction. -/
theorem freeSchrodinger_fresnel_kernel_L1 (n : ℕ) {t : ℝ} (ht : t ≠ 0) (f : L2 (Rn n))
    (hf : Integrable (f : Rn n → ℂ) volume) :
    (freeSchrodinger n t f : Rn n → ℂ) =ᵐ[volume]
      fun x => ∫ y : Rn n, fresnelKernel n t (x - y) * f y := by
  let C : ℝ := (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2)
  set fhat : L2 (Rn n) := physFourier (Rn n) f
  have hfhat_ae : (fhat : Rn n → ℂ) =ᵐ[volume] physFourierFun f :=
    physFourier_coeFn_of_integrable f hf
  let damp : ℝ → Rn n → ℂ := fun ε ξ =>
    Complex.exp (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * freePhase n t ξ
  have hmem_damp : ∀ ε : ℝ, 0 < ε →
      MemLp (fun ξ : Rn n => damp ε ξ * fhat ξ) 2 volume := fun ε hε => by
    refine MemLp.mono' (Lp.memLp fhat).norm
      (((Complex.continuous_exp.comp (continuous_const.mul
        (continuous_ofReal.comp (continuous_norm.pow 2)))).mul
        (continuous_freePhase n t)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable fhat)) ?_
    exact Eventually.of_forall fun ξ => by
      rw [norm_mul, norm_mul, norm_freePhase, mul_one, Complex.norm_exp,
        show (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -ε * ‖ξ‖ ^ 2 by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hε, sq_nonneg ‖ξ‖]))
  have hint_damp : ∀ ε : ℝ, 0 < ε →
      Integrable (fun ξ : Rn n => damp ε ξ * fhat ξ) volume := fun ε hε => by
    have hg : Integrable (fun ξ : Rn n => Real.exp (-ε * ‖ξ‖ ^ 2)) volume := by
      have hgc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (show (0 : ℝ) < (ε : ℂ).re by simp [hε]) (0 : ℂ) (0 : Rn n)
      refine hgc.norm.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      simp [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
    have hfh_bd : ∀ ξ : Rn n,
        ‖physFourierFun f ξ‖ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖ := by
      intro ξ
      unfold physFourierFun
      rw [finrank_euclideanSpace_fin, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∫ y : Rn n, Complex.exp (-Complex.I * ((⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * f y‖
          ≤ ∫ y : Rn n, ‖Complex.exp (-Complex.I * ((⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * f y‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ y : Rn n, ‖f y‖ := by
            congr 1 with y; rw [norm_mul, Complex.norm_exp]; simp
    refine (hg.mul_const ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖)).mono'
      (((Complex.continuous_exp.comp (continuous_const.mul
        (continuous_ofReal.comp (continuous_norm.pow 2)))).mul
        (continuous_freePhase n t)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable fhat)) ?_
    filter_upwards [hfhat_ae] with ξ hξ
    rw [hξ, norm_mul, norm_mul, norm_freePhase, mul_one, Complex.norm_exp,
      show (-(ε : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -ε * ‖ξ‖ ^ 2 by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]]
    exact mul_le_mul_of_nonneg_left (hfh_bd ξ) (Real.exp_pos _).le
  -- Exact Gaussian convolution formula for every `ε > 0`.
  let G (ε : ℝ) (z : Rn n) : ℂ :=
    (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      (((ε : ℂ) + Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2)) *
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * ((ε : ℂ) + Complex.I * (t : ℂ))))
  have hconv : ∀ (ε : ℝ) (hε : 0 < ε),
      (physFourierInv (Rn n) ((hmem_damp ε hε).toLp _) : Rn n → ℂ) =ᵐ[volume]
        fun x => ∫ y : Rn n, G ε (x - y) * f y := by
    intro ε hε
    have hinv := physFourierInv_coeFn_of_integrable ((hmem_damp ε hε).toLp _)
      ((hint_damp ε hε).congr (hmem_damp ε hε).coeFn_toLp.symm)
    filter_upwards [hinv] with x hx
    rw [hx]
    unfold physFourierInvFun
    rw [finrank_euclideanSpace_fin]
    have h1 : (∫ ξ : Rn n, Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
        ((hmem_damp ε hε).toLp _) ξ) =
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ∫ ξ : Rn n, ∫ y : Rn n,
            Complex.exp (-((ε : ℂ) + Complex.I * (t : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ)) * f y := by
      have hae : (fun ξ : Rn n => Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
          ((hmem_damp ε hε).toLp _) ξ) =ᵐ[volume]
          fun ξ => (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            ∫ y : Rn n, Complex.exp (-((ε : ℂ) + Complex.I * (t : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ)) * f y := by
        filter_upwards [(hmem_damp ε hε).coeFn_toLp, hfhat_ae] with ξ h1 h2
        rw [h1, h2]
        unfold physFourierFun
        rw [finrank_euclideanSpace_fin,
          show Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
              (damp ε ξ * ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
                ∫ y : Rn n, Complex.exp (-Complex.I * ((⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * f y)) =
            (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
              ((Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * damp ε ξ) *
                ∫ y : Rn n, Complex.exp (-Complex.I * ((⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * f y) by ring]
        congr 1
        rw [← integral_const_mul]
        congr 1 with y
        rw [← mul_assoc]; congr 1
        unfold damp freePhase
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; rw [inner_sub_left]; push_cast; ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [h1, ← mul_assoc]
    have hpow : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi),
        show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring]
    rw [hpow, integral_integral_swap]
    · rw [← integral_const_mul]
      congr 1 with y
      rw [integral_mul_const, ← mul_assoc, gaussian_propagator_integral n hε x y]
    · have hg : Integrable (fun ξ : Rn n => Real.exp (-ε * ‖ξ‖ ^ 2)) volume := by
        have hgc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (show (0 : ℝ) < (ε : ℂ).re by simp [hε]) (0 : ℂ) (0 : Rn n)
        refine hgc.norm.congr (Eventually.of_forall fun ξ => ?_)
        dsimp only
        simp [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
      refine (hg.mul_prod hf.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
      · have h1c : Continuous (fun p : Rn n × Rn n =>
            -((ε : ℂ) + Complex.I * (t : ℂ)) * ((‖p.1‖ ^ 2 : ℝ) : ℂ)) :=
          continuous_const.mul (continuous_ofReal.comp
            ((continuous_norm.comp continuous_fst).pow 2))
        have h2c : Continuous (fun p : Rn n × Rn n =>
            Complex.I * ((⟪x - p.2, p.1⟫_ℝ : ℝ) : ℂ)) :=
          continuous_const.mul (continuous_ofReal.comp
            ((continuous_const.sub continuous_snd).inner continuous_fst))
        exact (Complex.continuous_exp.comp (h1c.add h2c)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f).comp_snd
      · dsimp only [Function.uncurry]
        rw [norm_mul, Complex.norm_exp]
        have hre : (-((ε : ℂ) + Complex.I * (t : ℂ)) * ((‖p.1‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((⟪x - p.2, p.1⟫_ℝ : ℝ) : ℂ)).re = -ε * ‖p.1‖ ^ 2 := by
          rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp
        rw [hre]
  have hG_bd : ∀ (ε : ℝ), 0 < ε → ∀ z : Rn n, ‖G ε z‖ ≤ C := fun ε hε z => by
    dsimp only [G]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp]
    have hb_norm : |t| ≤ ‖(ε : ℂ) + Complex.I * (t : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm ((ε : ℂ) + Complex.I * (t : ℂ))
    have hcpow_norm : ‖((ε : ℂ) + Complex.I * (t : ℂ)) ^ (-(n : ℂ) / 2)‖ ≤
        |t| ^ (-(n : ℝ) / 2) := by
      have hb_pos : 0 < ‖(ε : ℂ) + Complex.I * (t : ℂ)‖ :=
        lt_of_lt_of_le (abs_pos.mpr ht) hb_norm
      have hb_ne : (ε : ℂ) + Complex.I * (t : ℂ) ≠ 0 := norm_pos_iff.mp hb_pos
      rw [Complex.cpow_def_of_ne_zero hb_ne, Complex.norm_exp]
      have hre_val : (Complex.log ((ε : ℂ) + Complex.I * (t : ℂ)) * (-(n : ℂ) / 2)).re =
          Real.log ‖(ε : ℂ) + Complex.I * (t : ℂ)‖ * (-(n : ℝ) / 2) := by
        rw [Complex.mul_re, show (-(n : ℂ) / 2).re = -(n : ℝ) / 2 by simp,
          show (-(n : ℂ) / 2).im = 0 by simp, mul_zero, sub_zero, Complex.log_re]
      rw [hre_val, ← Real.rpow_def_of_pos hb_pos]
      exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht) hb_norm
        (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    have hexp_re : (-((‖z‖ ^ 2 : ℝ) : ℂ) /
        (4 * ((ε : ℂ) + Complex.I * (t : ℂ)))).re ≤ 0 := by
      rw [show -((‖z‖ ^ 2 : ℝ) : ℂ) / (4 * ((ε : ℂ) + Complex.I * (t : ℂ))) =
          (-((‖z‖ ^ 2 : ℝ) : ℂ) * (4 * ((ε : ℂ) - Complex.I * (t : ℂ)))) /
          ((16 * (ε ^ 2 + t ^ 2) : ℝ) : ℂ) by
        have hd0 : (ε : ℂ) + Complex.I * (t : ℂ) ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have hd2 : ((16 * (ε ^ 2 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity)
        have hconj : ((ε : ℂ) + Complex.I * (t : ℂ)) * ((ε : ℂ) - Complex.I * (t : ℂ)) =
            ((ε ^ 2 + t ^ 2 : ℝ) : ℂ) := by
          push_cast; linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
        rw [div_eq_div_iff (mul_ne_zero (by norm_num) hd0) hd2]
        calc -((‖z‖ ^ 2 : ℝ) : ℂ) * ((16 * (ε ^ 2 + t ^ 2) : ℝ) : ℂ)
            = -((‖z‖ ^ 2 : ℝ) : ℂ) * (16 * (((ε : ℂ) + Complex.I * (t : ℂ)) *
                ((ε : ℂ) - Complex.I * (t : ℂ)))) := by rw [hconj]; push_cast; ring
          _ = -((‖z‖ ^ 2 : ℝ) : ℂ) * (4 * ((ε : ℂ) - Complex.I * (t : ℂ))) *
                (4 * ((ε : ℂ) + Complex.I * (t : ℂ))) := by ring]
      rw [Complex.div_ofReal_re]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, mul_zero, sub_zero, Complex.sub_re, Complex.I_re,
        Complex.I_im, zero_mul, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith [sq_nonneg ‖z‖]
    have hC_eq : (4 * Real.pi) ^ (-(n : ℝ) / 2) * |t| ^ (-(n : ℝ) / 2) = C :=
      (Real.mul_rpow (by positivity) (abs_nonneg t)).symm
    calc _ ≤ (4 * Real.pi) ^ (-(n : ℝ) / 2) * |t| ^ (-(n : ℝ) / 2) * 1 := by
          gcongr; exact Real.exp_le_one_iff.mpr hexp_re
      _ = C := by rw [mul_one, hC_eq]
  -- Show `seq k = ℱ⁻¹(e^{-(ε_k + it)‖ξ‖²} ℱf) → U(t) f` in `L²`.
  let ek : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hek_pos : ∀ k, 0 < ek k := fun k => one_div_pos.mpr (by positivity)
  let seq : ℕ → L2 (Rn n) := fun k =>
    physFourierInv (Rn n) ((hmem_damp (ek k) (hek_pos k)).toLp _)
  have hek0 : Tendsto ek atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hL2 : Tendsto seq atTop (𝓝 (freeSchrodinger n t f)) := by
    have hsq_lim : Tendsto (fun k => ‖seq k - freeSchrodinger n t f‖ ^ 2) atTop (𝓝 0) := by
      have hsq : ∀ k, ‖seq k - freeSchrodinger n t f‖ ^ 2 =
          ∫ ξ : Rn n, (1 - Real.exp (-ek k * ‖ξ‖ ^ 2)) ^ 2 * ‖fhat ξ‖ ^ 2 := by
        intro k
        rw [← (physFourier (Rn n)).norm_map, map_sub,
          show physFourier (Rn n) (seq k) = (hmem_damp (ek k) (hek_pos k)).toLp _ by
            simp [seq, physFourierInv],
          L2_norm_sq_eq_integral]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub ((hmem_damp (ek k) (hek_pos k)).toLp _)
            (physFourier (Rn n) (freeSchrodinger n t f)),
          (hmem_damp (ek k) (hek_pos k)).coeFn_toLp,
          physFourier_freeSchrodinger_coeFn n t f] with ξ hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2]
        dsimp only [damp]
        rw [show Complex.exp (-(ek k : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * freePhase n t ξ * fhat ξ -
            freePhase n t ξ * fhat ξ =
            (Complex.exp (-(ek k : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) - 1) *
              (freePhase n t ξ * fhat ξ) by ring,
          norm_mul, norm_mul, norm_freePhase, one_mul, mul_pow,
          show Complex.exp (-(ek k : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) - 1 =
            ((Real.exp (-ek k * ‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) by
              rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]; push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hsq]
      rw [show (0 : ℝ) = ∫ _ : Rn n, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun ξ => ‖fhat ξ‖ ^ 2) ?_
        ((Lp.memLp fhat).integrable_norm_pow (by norm_num)) ?_ ?_
      · exact fun k =>
          (((continuous_const.sub (Real.continuous_exp.comp
            (continuous_const.mul (continuous_norm.pow 2)))).pow 2).aestronglyMeasurable).mul
            ((Lp.aestronglyMeasurable fhat).norm.pow 2)
      · exact fun k => Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : 0 < Real.exp (-ek k * ‖ξ‖ ^ 2) := Real.exp_pos _
          have h2 : Real.exp (-ek k * ‖ξ‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hek_pos k, sq_nonneg ‖ξ‖])
          have h3 : (1 - Real.exp (-ek k * ‖ξ‖ ^ 2)) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ‖fhat ξ‖]
      · exact Eventually.of_forall fun ξ => by
          have : Tendsto (fun k => (1 - Real.exp (-ek k * ‖ξ‖ ^ 2)) ^ 2 * ‖fhat ξ‖ ^ 2)
              atTop (𝓝 ((1 - Real.exp (-0 * ‖ξ‖ ^ 2)) ^ 2 * ‖fhat ξ‖ ^ 2)) :=
            (((tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp
              ((hek0.neg).mul_const (‖ξ‖ ^ 2)))).pow 2).mul_const (‖fhat ξ‖ ^ 2))
          simpa using this
    rw [Metric.tendsto_atTop] at hsq_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hd := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hd
    nlinarith [norm_nonneg (seq k - freeSchrodinger n t f)]
  obtain ⟨sub, hsub_mono, hsub_ae⟩ := exists_seq_tendsto_ae_of_tendsto_L2 hL2
  have hall_eq : ∀ᵐ x ∂volume, ∀ k : ℕ,
      seq (sub k) x = ∫ y : Rn n, G (ek (sub k)) (x - y) * f y :=
    ae_all_iff.mpr fun k => hconv (ek (sub k)) (hek_pos (sub k))
  have hG_tend : ∀ z : Rn n,
      Tendsto (fun k : ℕ => G (ek (sub k)) z) atTop (𝓝 (fresnelKernel n t z)) := fun z =>
    (tendsto_fresnel_regularized n ht z).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hek0.comp hsub_mono.tendsto_atTop) (Eventually.of_forall fun k => hek_pos (sub k)))
  filter_upwards [hsub_ae, hall_eq] with x hx heq_x
  have hconv_tend : Tendsto (fun k : ℕ => ∫ y : Rn n, G (ek (sub k)) (x - y) * f y)
      atTop (𝓝 (∫ y : Rn n, fresnelKernel n t (x - y) * f y)) :=
    tendsto_integral_of_dominated_convergence (fun y => C * ‖f y‖)
      (fun k => (Continuous.aestronglyMeasurable (by dsimp only [G]; fun_prop)).mul
        (Lp.aestronglyMeasurable f))
      (hf.norm.const_mul C)
      (fun k => Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hG_bd (ek (sub k)) (hek_pos (sub k)) (x - y))
          (norm_nonneg _))
      (Eventually.of_forall fun y => (hG_tend (x - y)).mul_const (f y))
  exact tendsto_nhds_unique hx (hconv_tend.congr fun k => (heq_x k).symm)

/-- Sharp dispersive `L¹ → L^∞` decay bound for all `f ∈ L¹ ∩ L²`, deduced from
`freeSchrodinger_fresnel_kernel_L1`. -/
theorem freeSchrodinger_disp_L1_Linf (n : ℕ) {t : ℝ} (ht : t ≠ 0) (f : L2 (Rn n))
    (hf : Integrable (f : Rn n → ℂ) volume) :
    ∀ᵐ x ∂volume, ‖freeSchrodinger n t f x‖ ≤
      (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖ := by
  filter_upwards [freeSchrodinger_fresnel_kernel_L1 n ht f hf] with x hx
  rw [hx]
  calc ‖∫ y : Rn n, fresnelKernel n t (x - y) * f y‖
      ≤ ∫ y : Rn n, ‖fresnelKernel n t (x - y) * f y‖ := norm_integral_le_integral_norm _
    _ = ∫ y : Rn n, (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ‖f y‖ := by
        congr 1 with y; rw [norm_mul, norm_fresnelKernel]
    _ = (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖ := integral_const_mul _ _

end Fresnel

end BotgeQuantum2Lean.Dynamics
