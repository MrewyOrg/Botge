/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Scattering.CookMethod
public import BotgeQuantum2Lean.SpectralAsymptotics.SchattenIdeals

/-!
# Kato smoothness, Hilbert–Schmidt bounds, and unitary scattering

Formalizes the `L²`-in-time Kato smoothness framework, Hilbert–Schmidt smoothness on
bounded-spectral-density vectors, Plancherel–Laplace resolvent bounds, Kato's smooth wave operator
existence theorem, unitarity and `U₀`-commutation of the scattering matrix `S = Ω_+* ∘L Ω_-`, and
exact 1D delta-barrier scattering unitarity:

* `HasBoundedSpectralDensity A hA ψ M`: `spectralMeasure A hA ψ ≤ ENNReal.ofReal M • volume`.
* `IsHSmooth U A C`: `∀ ψ, Integrable (fun t => ‖A (U t ψ)‖ ^ 2) volume ∧ ∫ t, ‖A (U t ψ)‖ ^ 2 ≤
  C * ‖ψ‖ ^ 2`.
* `matrix_element_L2_le_of_boundedDensity`: `L²` matrix-element bound for bounded-density vectors
  via polarization, `StoneFormula`, `funcCalc`, and 1D Plancherel.
* `hs_time_integral_le_of_boundedDensity`: for `B ∈ 𝔖₂` and bounded-density `ψ`,
  `∫⁻ t, ‖B (U t ψ)‖ₑ ^ 2 ≤ ENNReal.ofReal (2π M ‖B‖₂²)`.
* `resolvent_L2_le_of_hsSmooth`: uniform `L²` resolvent integral bound from `IsHSmooth` via
  1D Plancherel on `laplacePos`.
* `kato_smooth_wave_pos`: global existence of `Ω_+(H, H₀)` for factorized perturbations
  `H = H₀ + A* B` with `A` `H`-smooth and `B` `H₀`-smooth.
* `scattering_matrix_unitary`: unitarity and `U₀`-commutation of `S = Ω_+* ∘L Ω_-` whenever
  `Ω_±(U, U₀)` and `Ω_±(U₀, U)` exist globally.
* `deltaBarrier_unitary`: exact 1D delta-barrier reflection/transmission amplitudes with
  `‖R(k)‖² + ‖T(k)‖² = 1` and unitary `2×2` scattering matrix `S(k)`.
* `thm_kato_rosenblum_pearson`: Lecture 2 capstone (`thm:q3-kato-rosenblum-pearson`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal SchwartzMap ZeroAtInfty
  FourierTransform
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum3Lean.Scattering

open BotgeQuantum2Lean.Core BotgeQuantum2Lean.PhaseSpace
  BotgeQuantum2Lean.SpectralAsymptotics

universe u

section Smoothness

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A vector `ψ` has spectral density bounded by `M` if `μ_ψ ≤ M · Lebesgue`. -/
def HasBoundedSpectralDensity (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) (M : ℝ) : Prop :=
  0 ≤ M ∧ spectralMeasure A hA ψ ≤ ENNReal.ofReal M • (volume : Measure ℝ)

/-- Kato `H`-smoothness: `∫_{-∞}^{∞} ‖A U(t) ψ‖² dt ≤ C ‖ψ‖²` for every `ψ ∈ H`. -/
def IsHSmooth (U : UnitaryGroup H) (A : H →L[ℂ] K) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ψ : H,
    Integrable (fun t : ℝ => ‖A (U t ψ)‖ ^ 2) volume ∧
      ∫ t : ℝ, ‖A (U t ψ)‖ ^ 2 ≤ C * ‖ψ‖ ^ 2

/-- Complex polarization of the unitary matrix element via `StoneFormula`. -/
private lemma inner_unitaryGroup_polarized (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (φ ψ : H) (t : ℝ) :
    4 * ⟪φ, unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ =
      (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
          ∂(spectralMeasure A hA (φ + ψ))) -
      (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
          ∂(spectralMeasure A hA (φ - ψ))) -
      Complex.I * (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
          ∂(spectralMeasure A hA (φ + Complex.I • ψ))) +
      Complex.I * (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
          ∂(spectralMeasure A hA (φ - Complex.I • ψ))) := by
  rw [← inner_unitaryGroup_eq_integral A hA (φ + ψ) t,
    ← inner_unitaryGroup_eq_integral A hA (φ - ψ) t,
    ← inner_unitaryGroup_eq_integral A hA (φ + Complex.I • ψ) t,
    ← inner_unitaryGroup_eq_integral A hA (φ - Complex.I • ψ) t]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Complex polarization of `⟪φ, funcCalc A hA f ψ⟫`. -/
private lemma inner_funcCalc_polarized (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (φ ψ : H) (f : C₀(ℝ, ℂ)) :
    4 * ⟪φ, funcCalc A hA f ψ⟫_ℂ =
      (∫ lam : ℝ, f lam ∂(spectralMeasure A hA (φ + ψ))) -
      (∫ lam : ℝ, f lam ∂(spectralMeasure A hA (φ - ψ))) -
      Complex.I * (∫ lam : ℝ, f lam ∂(spectralMeasure A hA (φ + Complex.I • ψ))) +
      Complex.I * (∫ lam : ℝ, f lam ∂(spectralMeasure A hA (φ - Complex.I • ψ))) := by
  rw [← inner_funcCalc_eq_integral A hA (φ + ψ) f,
    ← inner_funcCalc_eq_integral A hA (φ - ψ) f,
    ← inner_funcCalc_eq_integral A hA (φ + Complex.I • ψ) f,
    ← inner_funcCalc_eq_integral A hA (φ - Complex.I • ψ) f]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- `L²` norm of `⟪φ, U(·) ψ⟫` is bounded by `2π M ‖φ‖²` when `μ_ψ ≤ M · Lebesgue`,
via `funcCalc`, `StoneFormula`, and 1D Plancherel. -/
theorem matrix_element_L2_le_of_boundedDensity (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {ψ : H} {M : ℝ} (hbd : HasBoundedSpectralDensity A hA ψ M) (φ : H) :
    ∫⁻ t : ℝ, ‖⟪φ, unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi * M * ‖φ‖ ^ 2) := by
  set U := unitaryGroupOfSelfAdjoint A hA
  set μ := spectralMeasure A hA ψ
  have hM : 0 ≤ M := hbd.1
  have hle_meas : μ ≤ ENNReal.ofReal M • (volume : Measure ℝ) := hbd.2
  have hfunc_bd : ∀ f : C₀(ℝ, ℂ), Integrable (fun lam : ℝ => ‖f lam‖ ^ 2) volume →
      ‖funcCalc A hA f ψ‖ ^ 2 ≤ M * ∫ lam : ℝ, ‖f lam‖ ^ 2 := by
    intro f hf_int
    have hnorm_sq : ‖funcCalc A hA f ψ‖ ^ 2 = ∫ lam : ℝ, ‖f lam‖ ^ 2 ∂μ := by
      have h1 := inner_funcCalc_eq_integral A hA ψ (star f * f)
      have hlhs : ⟪ψ, funcCalc A hA (star f * f) ψ⟫_ℂ = ((‖funcCalc A hA f ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [funcCalc_mul, funcCalc_star]
        change ⟪ψ, (funcCalc A hA f).adjoint (funcCalc A hA f ψ)⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      rw [hlhs] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at hre
      have hf_eq : (fun lam : ℝ => (star f * f) lam) = fun lam => ((‖f lam‖ ^ 2 : ℝ) : ℂ) := by
        funext lam
        change star (f lam) * f lam = _
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [hf_eq] at hre
      have hint_f : Integrable (fun lam : ℝ => ‖f lam‖ ^ 2) μ :=
        (hf_int.smul_measure ENNReal.ofReal_ne_top).mono_measure hle_meas
      have hcomm : (∫ lam : ℝ, ((‖f lam‖ ^ 2 : ℝ) : ℂ) ∂μ).re =
          ∫ lam : ℝ, ‖f lam‖ ^ 2 ∂μ := by
        have hc := Complex.ofRealCLM.integral_comp_comm hint_f
        have hc' := congrArg Complex.re hc
        simpa [Complex.ofReal_re] using hc'
      rw [hcomm] at hre
      exact hre
    rw [hnorm_sq]
    have hmono : ∫⁻ lam : ℝ, ‖f lam‖ₑ ^ 2 ∂μ ≤
        ∫⁻ lam : ℝ, ‖f lam‖ₑ ^ 2 ∂(ENNReal.ofReal M • (volume : Measure ℝ)) :=
      lintegral_mono' hle_meas le_rfl
    rw [lintegral_smul_measure, smul_eq_mul] at hmono
    have hint_mu : Integrable (fun lam : ℝ => ‖f lam‖ ^ 2) μ :=
      (hf_int.smul_measure ENNReal.ofReal_ne_top).mono_measure hle_meas
    have hl : ∫⁻ lam : ℝ, ‖f lam‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ lam : ℝ, ‖f lam‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_mu (Eventually.of_forall fun _ =>
        sq_nonneg _)]
      congr 1; funext lam; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hr : ENNReal.ofReal M * ∫⁻ lam : ℝ, ‖f lam‖ₑ ^ 2 =
        ENNReal.ofReal (M * ∫ lam : ℝ, ‖f lam‖ ^ 2) := by
      rw [ENNReal.ofReal_mul hM, ofReal_integral_eq_lintegral_ofReal hf_int
        (Eventually.of_forall fun _ => sq_nonneg _)]
      congr 2; funext lam; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hl, hr] at hmono
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg fun _ =>
      sq_nonneg _))).mp hmono
  -- Duality bound against any 1D Schwartz test function `g ∈ 𝓢(ℝ, ℂ)`.
  have h1d : ∀ g : 𝓢(ℝ, ℂ),
      ‖∫ t : ℝ, ⟪φ, U t ψ⟫_ℂ * g t‖ ≤
        Real.sqrt (2 * Real.pi * M) * ‖φ‖ * ‖g.toLp 2 volume‖ := by
    intro g
    set c : ℝ := Real.sqrt (2 * Real.pi)
    have hc_pos : 0 < c := by positivity
    let Fsch : 𝓢(ℝ, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearEquiv.smulOfNeZero ℝ ℝ (2 * Real.pi)⁻¹
          (inv_ne_zero (by positivity))).toContinuousLinearEquiv (𝓕 g)
    have hF_eq : ∀ lam : ℝ, Fsch lam =
        ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) * g t := by
      intro lam
      have hfs := physFourierFun_eq_fourier (V := ℝ) (g : ℝ → ℂ) lam
      simp only [physFourierFun, Module.finrank_self, Nat.cast_one] at hfs
      have hne : (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne'
      have hf_eq := mul_left_cancel₀ hne hfs
      have hFsch : Fsch lam = (𝓕 (g : ℝ → ℂ)) ((2 * Real.pi)⁻¹ • lam) := by
        change (𝓕 g) ((2 * Real.pi)⁻¹ • lam) = _
        exact SchwartzMap.fourier_coe g ▸ rfl
      rw [hFsch, ← hf_eq]
      congr 1; funext t
      congr 2; change -Complex.I * ((lam * t : ℝ) : ℂ) = _; push_cast; ring
    have hF_l2 : ∫ lam : ℝ, ‖Fsch lam‖ ^ 2 = (2 * Real.pi) * ‖g.toLp 2 volume‖ ^ 2 := by
      have h1 : (physFourier ℝ (g.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
          fun lam => (c⁻¹ : ℂ) * Fsch lam := by
        filter_upwards [physFourier_schwartz_coeFn g] with lam hlam
        rw [hlam, physFourierFun_eq_fourier]
        simp only [Module.finrank_self, Nat.cast_one]
        have hFsch : Fsch lam = (𝓕 (g : ℝ → ℂ)) ((2 * Real.pi)⁻¹ • lam) := by
          change (𝓕 g) ((2 * Real.pi)⁻¹ • lam) = _
          exact SchwartzMap.fourier_coe g ▸ rfl
        rw [hFsch, ← Complex.ofReal_inv]
        congr 2
        dsimp only [c]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; norm_num
      have hiso : ‖g.toLp 2 volume‖ ^ 2 = ‖physFourier ℝ (g.toLp 2 volume)‖ ^ 2 := by
        rw [(physFourier ℝ).norm_map]
      rw [hiso, L2_norm_sq_eq_integral]
      calc ∫ lam : ℝ, ‖Fsch lam‖ ^ 2
          = (2 * Real.pi) * ∫ lam : ℝ, ‖(c⁻¹ : ℂ) * Fsch lam‖ ^ 2 := by
            rw [← integral_const_mul]; congr 1; funext lam
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
              mul_pow, inv_pow, show c ^ 2 = 2 * Real.pi from Real.sq_sqrt (by positivity)]
            field_simp [show (2 * Real.pi : ℝ) ≠ 0 by positivity]
        _ = (2 * Real.pi) * ∫ lam : ℝ, ‖physFourier ℝ (g.toLp 2 volume) lam‖ ^ 2 := by
            congr 1
            exact integral_congr_ae (h1.symm.mono fun lam hl =>
              congrArg (fun z : ℂ => ‖z‖ ^ 2) hl)
    -- Swap `∫ dt` and `∫ dμ` using complex polarization.
    have hfub : ∀ χ : H,
        ∫ t : ℝ, (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
            ∂(spectralMeasure A hA χ)) * g t =
          ∫ lam : ℝ, Fsch lam ∂(spectralMeasure A hA χ) := by
      intro χ
      set ν := spectralMeasure A hA χ
      have hint_prod : Integrable (Function.uncurry fun t lam : ℝ =>
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) * g t) (volume.prod ν) := by
        refine (g.integrable.norm.mul_prod (integrable_const (1 : ℝ) (μ := ν))).mono' ?_ ?_
        · exact ((Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
              (Complex.continuous_ofReal.comp continuous_snd))).mul
            (g.continuous.comp continuous_fst)).aestronglyMeasurable
        · exact Eventually.of_forall fun p => by
            change ‖Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) * g p.1‖ ≤ ‖g p.1‖ * 1
            rw [norm_mul, Complex.norm_exp]
            have hre : (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)).re = 0 := by
              simp [Complex.mul_re, Complex.mul_im]
            rw [hre, Real.exp_zero, one_mul, mul_one]
      have hswap := MeasureTheory.integral_integral_swap hint_prod
      calc ∫ t : ℝ, (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂ν) * g t
          = ∫ t : ℝ, ∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) * g t ∂ν := by
            congr 1; funext t; rw [integral_mul_const]
        _ = ∫ lam : ℝ, (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) * g t) ∂ν := hswap
        _ = ∫ lam : ℝ, Fsch lam ∂ν := by congr 1; funext lam; exact (hF_eq lam).symm
    let FC0 : C₀(ℝ, ℂ) := ⟨Fsch.toContinuousMap, Fsch.tendsto_cocompact⟩
    have hpol_int : ∫ t : ℝ, ⟪φ, U t ψ⟫_ℂ * g t = ⟪φ, funcCalc A hA FC0 ψ⟫_ℂ := by
      have hi : ∀ χ : H, Integrable (fun t : ℝ =>
          (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
            ∂(spectralMeasure A hA χ)) * g t) volume := fun χ => by
        refine (g.integrable.norm.const_mul
          (spectralMeasure A hA χ Set.univ).toReal).mono' ?_ ?_
        · have hc_e : Continuous (fun t : ℝ => ⟪χ, U t χ⟫_ℂ) :=
            continuous_const.inner (U.continuous_apply χ)
          have h := (hc_e.aestronglyMeasurable (μ := volume)).mul
            (g.continuous.aestronglyMeasurable (μ := volume))
          exact h.congr (Eventually.of_forall fun t => by
            dsimp only [Pi.mul_apply]
            rw [inner_unitaryGroup_eq_integral A hA χ t])
        · refine Eventually.of_forall fun t => ?_
          rw [norm_mul, ← inner_unitaryGroup_eq_integral A hA χ t]
          have hb : ‖⟪χ, U t χ⟫_ℂ‖ ≤ (spectralMeasure A hA χ Set.univ).toReal := by
            rw [inner_unitaryGroup_eq_integral A hA χ t]
            calc ‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
                    ∂(spectralMeasure A hA χ)‖
                ≤ ∫ lam : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))‖
                    ∂(spectralMeasure A hA χ) := norm_integral_le_integral_norm _
              _ = ∫ _ : ℝ, (1 : ℝ) ∂(spectralMeasure A hA χ) := by
                  congr 1; funext lam; rw [Complex.norm_exp]
                  simp [Complex.mul_re, Complex.mul_im]
              _ = (spectralMeasure A hA χ Set.univ).toReal := by simp [Measure.real]
          exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      have h4 : 4 * ∫ t : ℝ, ⟪φ, U t ψ⟫_ℂ * g t = 4 * ⟪φ, funcCalc A hA FC0 ψ⟫_ℂ := by
        rw [← integral_const_mul]
        let q : H → ℝ → ℂ := fun χ t =>
          (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
            ∂(spectralMeasure A hA χ)) * g t
        have hstep : (fun t : ℝ => (4 : ℂ) * (⟪φ, U t ψ⟫_ℂ * g t)) = fun t : ℝ =>
            q (φ + ψ) t - q (φ - ψ) t - Complex.I * q (φ + Complex.I • ψ) t +
              Complex.I * q (φ - Complex.I • ψ) t := by
          funext t
          dsimp only [q]
          rw [← mul_assoc, inner_unitaryGroup_polarized A hA φ ψ t]; ring
        have hq : ∀ χ, Integrable (q χ) volume := hi
        rw [hstep,
          integral_add (f := fun t => q (φ + ψ) t - q (φ - ψ) t -
              Complex.I * q (φ + Complex.I • ψ) t)
            (g := fun t => Complex.I * q (φ - Complex.I • ψ) t)
            (((hq (φ + ψ)).sub (hq (φ - ψ))).sub ((hq (φ + Complex.I • ψ)).const_mul _))
            ((hq (φ - Complex.I • ψ)).const_mul _),
          integral_sub (f := fun t => q (φ + ψ) t - q (φ - ψ) t)
            (g := fun t => Complex.I * q (φ + Complex.I • ψ) t)
            ((hq (φ + ψ)).sub (hq (φ - ψ))) ((hq (φ + Complex.I • ψ)).const_mul _),
          integral_sub (f := q (φ + ψ)) (g := q (φ - ψ)) (hq (φ + ψ)) (hq (φ - ψ)),
          integral_const_mul, integral_const_mul,
          hfub (φ + ψ), hfub (φ - ψ), hfub (φ + Complex.I • ψ), hfub (φ - Complex.I • ψ)]
        exact (inner_funcCalc_polarized A hA φ ψ FC0).symm
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
    rw [hpol_int]
    have hF_sq_int : Integrable (fun lam : ℝ => ‖FC0 lam‖ ^ 2) volume :=
      ((Fsch.memLp 2 volume).integrable_norm_pow (by norm_num))
    calc ‖⟪φ, funcCalc A hA FC0 ψ⟫_ℂ‖
        ≤ ‖φ‖ * ‖funcCalc A hA FC0 ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖φ‖ * Real.sqrt (M * ∫ lam : ℝ, ‖Fsch lam‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hb := hfunc_bd FC0 hF_sq_int
          exact Real.le_sqrt_of_sq_le hb
      _ = Real.sqrt (2 * Real.pi * M) * ‖φ‖ * ‖g.toLp 2 volume‖ := by
          rw [hF_l2, show M * (2 * Real.pi * ‖g.toLp 2 volume‖ ^ 2) =
              (2 * Real.pi * M) * ‖g.toLp 2 volume‖ ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
          ring
  -- Extend from Schwartz test functions to `1_{[-R, R]} · conj(⟪φ, U(·) ψ⟫)` and let `R → ∞`.
  set C : ℝ := Real.sqrt (2 * Real.pi * M) * ‖φ‖
  have hC_nn : 0 ≤ C := by positivity
  have hR_bd : ∀ R : ℕ,
      ∫⁻ t : ℝ, (Icc (-(R : ℝ)) (R : ℝ)).indicator
        (fun t => ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2) t ≤ ENNReal.ofReal (C ^ 2) := by
    intro R
    set s : Set ℝ := Icc (-(R : ℝ)) (R : ℝ)
    set w : ℝ → ℂ := s.indicator (fun t => starRingEnd ℂ ⟪φ, U t ψ⟫_ℂ)
    have hw_meas : AEStronglyMeasurable w volume :=
      ((Complex.continuous_conj.comp
        (continuous_const.inner (U.continuous_apply ψ))).aestronglyMeasurable
        ).indicator measurableSet_Icc
    have hw_bd : ∀ t, ‖w t‖ ≤ ‖φ‖ * ‖ψ‖ := fun t => by
      dsimp only [w]; by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht, Complex.norm_conj]
        exact (norm_inner_le_norm _ _).trans_eq (by rw [U.norm_map])
      · rw [Set.indicator_of_notMem ht, norm_zero]; positivity
    have hw_l2 : MemLp w 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm hw_meas).mpr ?_
      have hdom : Integrable (s.indicator (fun _ => (‖φ‖ * ‖ψ‖) ^ 2)) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
      refine hdom.mono' (hw_meas.norm.pow 2) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [w]; by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        exact pow_le_pow_left₀ (norm_nonneg _) (by
          rw [Complex.norm_conj]
          exact (norm_inner_le_norm _ _).trans_eq (by rw [U.norm_map])) 2
      · simp [ht]
    set wLp : L2 ℝ := hw_l2.toLp w
    have hnorm_w_sq : ‖wLp‖ ^ 2 = ∫ t : ℝ, s.indicator (fun t => ‖⟪φ, U t ψ⟫_ℂ‖ ^ 2) t := by
      rw [L2_norm_sq_eq_integral]
      refine integral_congr_ae (hw_l2.coeFn_toLp.mono fun t ht => ?_)
      dsimp only
      rw [ht]; dsimp only [w]; by_cases hts : t ∈ s
      · simp [hts, norm_inner_symm]
      · simp [hts]
    have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    have hbd_w : ‖wLp‖ ^ 2 ≤ C * ‖wLp‖ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set δ : ℝ := min 1 (ε / (2 * (C + ‖wLp‖ + 1)))
      have hδ : 0 < δ := lt_min one_pos (by positivity)
      set r : ℝ := min 1 ((ε / (4 * (‖φ‖ * ‖ψ‖ + 1) * (‖wLp‖ + 1))) ^ 2)
      have hr : 0 < r := lt_min one_pos (sq_pos_of_pos (by positivity))
      obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hdense wLp δ hδ
      have hg_dist : ‖g.toLp 2 volume - wLp‖ < δ := by
        rw [dist_comm, dist_eq_norm] at hg; exact hg
      -- Smooth compactly supported cutoff `χ` with `χ = 1` on `[-R, R]`, `supp χ ⊆ [-(R+r), R+r]`.
      let χ : ContDiffBump (0 : ℝ) :=
        ⟨(R : ℝ) + r / 2, (R : ℝ) + r, by positivity, by linarith⟩
      let gcut_fn : ℝ → ℂ := fun t => (χ t : ℂ) * g t
      have hcd : ContDiff ℝ (⊤ : ℕ∞) gcut_fn :=
        (Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞)))).mul (g.smooth ⊤)
      have hcs : HasCompactSupport gcut_fn :=
        (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
      let gcut : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hcd
      have hgcut_apply : ∀ t : ℝ, gcut t = (χ t : ℂ) * g t := fun _ => rfl
      have hχ_one : ∀ t ∈ s, χ t = 1 := fun t ht =>
        χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
          change -((R : ℝ) + r / 2) ≤ t ∧ t ≤ (R : ℝ) + r / 2
          exact ⟨by linarith [ht.1, hr], by linarith [ht.2, hr]⟩)
      have hχ_zero : ∀ t : ℝ, (R : ℝ) + r ≤ |t| → χ t = 0 := fun t ht =>
        χ.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
      have hgcut_dist : ‖gcut.toLp 2 volume - wLp‖ ≤ ‖g.toLp 2 volume - wLp‖ := by
        have hsq_le : ‖gcut.toLp 2 volume - wLp‖ ^ 2 ≤ ‖g.toLp 2 volume - wLp‖ ^ 2 := by
          rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
          refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
            ((Lp.memLp _).integrable_norm_pow (by norm_num)) ?_
          filter_upwards [Lp.coeFn_sub (gcut.toLp 2 volume) wLp,
            Lp.coeFn_sub (g.toLp 2 volume) wLp,
            SchwartzMap.coeFn_toLp gcut 2 volume,
            SchwartzMap.coeFn_toLp g 2 volume,
            hw_l2.coeFn_toLp] with t h1 h2 h3 h4 h5
          rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, hgcut_apply]
          have hfac : (χ t : ℂ) * g t - w t = (χ t : ℂ) * (g t - w t) := by
            dsimp only [w]; by_cases hts : t ∈ s
            · rw [hχ_one t hts]; simp
            · rw [Set.indicator_of_notMem hts]; ring
          rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
          refine pow_le_pow_left₀ (mul_nonneg χ.nonneg (norm_nonneg _)) ?_ 2
          exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
        nlinarith [norm_nonneg (gcut.toLp 2 volume - wLp), norm_nonneg (g.toLp 2 volume - wLp)]
      have hgcut_dist_lt : ‖gcut.toLp 2 volume - wLp‖ < δ := hgcut_dist.trans_lt hg_dist
      have hgn : ‖gcut.toLp 2 volume‖ ≤ ‖wLp‖ + δ := by
        have := norm_add_le (gcut.toLp 2 volume - wLp) wLp
        rw [sub_add_cancel] at this; linarith
      set Aout : Set ℝ := Ioo (-(R : ℝ) - r) (-R) ∪ Ioo (R : ℝ) ((R : ℝ) + r)
      have hAout_meas : MeasurableSet Aout := measurableSet_Ioo.union measurableSet_Ioo
      have hAout_lt_top : volume Aout < ⊤ :=
        lt_of_le_of_lt (measure_union_le _ _)
          (ENNReal.add_lt_top.mpr ⟨measure_Ioo_lt_top, measure_Ioo_lt_top⟩)
      have hAout_vol : volume.real Aout ≤ 2 * r := by
        calc volume.real Aout
            ≤ volume.real (Ioo (-(R : ℝ) - r) (-R)) +
                volume.real (Ioo (R : ℝ) ((R : ℝ) + r)) := measureReal_union_le _ _
          _ = r + r := by
              rw [Real.volume_real_Ioo_of_le (by linarith),
                Real.volume_real_Ioo_of_le (by linarith)]
              ring
          _ = 2 * r := by ring
      have htail_eq : (∫ t : ℝ, ⟪φ, U t ψ⟫_ℂ * gcut t) - ⟪wLp, gcut.toLp 2 volume⟫_ℂ =
          ∫ t in Aout, ⟪φ, U t ψ⟫_ℂ * gcut t := by
        rw [L2_inner_eq_integral_mul wLp (gcut.toLp 2 volume)]
        have hi1 : Integrable (fun t : ℝ => ⟪φ, U t ψ⟫_ℂ * gcut t) volume :=
          (gcut.integrable.norm.const_mul (‖φ‖ * ‖ψ‖)).mono'
            ((continuous_const.inner (U.continuous_apply ψ)).mul
              gcut.continuous).aestronglyMeasurable
            (Eventually.of_forall fun t => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right
                ((norm_inner_le_norm _ _).trans_eq (by rw [U.norm_map])) (norm_nonneg _))
        have hi2 : Integrable (fun t : ℝ => star (wLp t) * (gcut.toLp 2 volume t)) volume :=
          (Lp.memLp wLp).star.integrable_mul (Lp.memLp (gcut.toLp 2 volume))
        rw [← integral_sub hi1 hi2, ← integral_indicator hAout_meas]
        refine integral_congr_ae ?_
        filter_upwards [hw_l2.coeFn_toLp, SchwartzMap.coeFn_toLp gcut 2 volume] with t ht1 ht2
        rw [ht1, ht2]
        dsimp only [w]; by_cases hts : t ∈ s
        · rw [Set.indicator_of_mem hts]
          have ha : t ∉ Aout := by
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · linarith [hts.1]
            · linarith [hts.2]
          rw [Set.indicator_of_notMem ha]; simp
        · rw [Set.indicator_of_notMem hts, star_zero, zero_mul, sub_zero]
          by_cases hbig : (R : ℝ) + r ≤ |t|
          · have hg0 : gcut t = 0 := by rw [hgcut_apply, hχ_zero t hbig]; simp
            have ha : t ∉ Aout := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact absurd hbig (not_le.mpr (by rw [abs_lt]; constructor <;> linarith))
              · exact absurd hbig (not_le.mpr (by rw [abs_lt]; constructor <;> linarith))
            rw [Set.indicator_of_notMem ha, hg0, mul_zero]
          · push Not at hbig
            have ha : t ∈ Aout := by
              rw [abs_lt] at hbig
              by_cases hlt : t < -(R : ℝ)
              · exact Or.inl ⟨by linarith, hlt⟩
              · have hgt : (R : ℝ) < t := by
                  by_contra hle; exact hts ⟨le_of_not_gt hlt, le_of_not_gt hle⟩
                exact Or.inr ⟨hgt, by linarith⟩
            rw [Set.indicator_of_mem ha]
      have htail_bd : ‖(∫ t : ℝ, ⟪φ, U t ψ⟫_ℂ * gcut t) - ⟪wLp, gcut.toLp 2 volume⟫_ℂ‖ ≤
          ‖φ‖ * ‖ψ‖ * Real.sqrt (2 * r) * ‖gcut.toLp 2 volume‖ := by
        rw [htail_eq]
        have hg_sq_int : Integrable (fun t : ℝ => ‖gcut t‖ ^ 2) volume :=
          (gcut.memLp 2 volume).integrable_norm_pow (by norm_num)
        have hcs_aout : ∫ t in Aout, ‖gcut t‖ ≤
            Real.sqrt (2 * r) * ‖gcut.toLp 2 volume‖ := by
          have hg_i : IntegrableOn (fun t : ℝ => ‖gcut t‖) Aout volume :=
            gcut.integrable.norm.integrableOn
          have hg2_i : IntegrableOn (fun t : ℝ => ‖gcut t‖ ^ 2) Aout volume :=
            hg_sq_int.integrableOn
          set a : ℝ := Real.sqrt (volume.real Aout)
          set b : ℝ := Real.sqrt (∫ t in Aout, ‖gcut t‖ ^ 2)
          have hstep : ∫ t in Aout, ‖gcut t‖ ≤ a * b := by
            by_cases ha0 : a = 0
            · have hv0 : volume.real Aout = 0 := by
                have := Real.sq_sqrt (measureReal_nonneg (μ := volume) (s := Aout))
                rw [show Real.sqrt _ = a from rfl, ha0] at this; linarith
              have hmu0 : volume Aout = 0 :=
                (measureReal_eq_zero_iff hAout_lt_top.ne).mp hv0
              rw [Measure.restrict_eq_zero.mpr hmu0, integral_zero_measure, ha0, zero_mul]
            · by_cases hb0 : b = 0
              · have hi0 : ∫ t in Aout, ‖gcut t‖ ^ 2 = 0 := by
                  have := Real.sq_sqrt (integral_nonneg (μ := volume.restrict Aout)
                    fun t => sq_nonneg ‖gcut t‖)
                  rw [show Real.sqrt _ = b from rfl, hb0] at this; linarith
                have hzero_ae : ∀ᵐ t ∂(volume.restrict Aout), ‖gcut t‖ = 0 := by
                  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
                    hg2_i).mp hi0] with t ht
                  exact eq_zero_of_pow_eq_zero ht
                rw [integral_eq_zero_of_ae hzero_ae, hb0, mul_zero]
              · have hap : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
                have hbp : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
                set u : ℝ := b / a
                have hu : 0 < u := div_pos hbp hap
                calc ∫ t in Aout, ‖gcut t‖
                    ≤ ∫ t in Aout, (u + u⁻¹ * ‖gcut t‖ ^ 2) / 2 :=
                      integral_mono hg_i (((integrableOn_const (hs := hAout_lt_top.ne)).add
                        (hg2_i.const_mul u⁻¹)).div_const 2) fun t => by
                        have hsq := sq_nonneg (Real.sqrt u - Real.sqrt u⁻¹ * ‖gcut t‖)
                        have hcan : Real.sqrt u * Real.sqrt u⁻¹ = 1 := by
                          rw [← Real.sqrt_mul hu.le, mul_inv_cancel₀ hu.ne', Real.sqrt_one]
                        have : (Real.sqrt u - Real.sqrt u⁻¹ * ‖gcut t‖) ^ 2 =
                            u + u⁻¹ * ‖gcut t‖ ^ 2 - 2 * ‖gcut t‖ := by
                          calc _ = Real.sqrt u ^ 2 + Real.sqrt u⁻¹ ^ 2 * ‖gcut t‖ ^ 2 -
                                2 * ((Real.sqrt u * Real.sqrt u⁻¹) * ‖gcut t‖) := by ring
                            _ = _ := by
                                rw [Real.sq_sqrt hu.le, Real.sq_sqrt (inv_pos.mpr hu).le,
                                  hcan, one_mul]
                        linarith
                  _ = (u * volume.real Aout + u⁻¹ * ∫ t in Aout, ‖gcut t‖ ^ 2) / 2 := by
                      rw [integral_div, integral_add (integrableOn_const (hs := hAout_lt_top.ne))
                        (hg2_i.const_mul u⁻¹),
                        setIntegral_const, smul_eq_mul, integral_const_mul]
                      ring
                  _ = (u * a ^ 2 + u⁻¹ * b ^ 2) / 2 := by
                      rw [Real.sq_sqrt measureReal_nonneg,
                        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
                  _ = a * b := by dsimp only [u]; field_simp [hap.ne', hbp.ne']; ring
          have hb_le : b ≤ ‖gcut.toLp 2 volume‖ := by
            have hnorm_eq : ‖gcut.toLp 2 volume‖ ^ 2 = ∫ t : ℝ, ‖gcut t‖ ^ 2 := by
              rw [L2_norm_sq_eq_integral]
              exact integral_congr_ae ((SchwartzMap.coeFn_toLp gcut 2 volume).mono
                fun t ht => by dsimp only; rw [ht])
            exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hnorm_eq.symm ▸
              setIntegral_le_integral hg_sq_int (Eventually.of_forall fun _ => sq_nonneg _)⟩
          exact hstep.trans (mul_le_mul (Real.sqrt_le_sqrt hAout_vol) hb_le
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        calc ‖∫ t in Aout, ⟪φ, U t ψ⟫_ℂ * gcut t‖
            ≤ ∫ t in Aout, ‖⟪φ, U t ψ⟫_ℂ * gcut t‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Aout, (‖φ‖ * ‖ψ‖) * ‖gcut t‖ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (gcut.integrable.norm.const_mul _).integrableOn
                (Eventually.of_forall fun t => by
                  dsimp only
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right
                    ((norm_inner_le_norm _ _).trans_eq (by rw [U.norm_map])) (norm_nonneg _))
          _ = (‖φ‖ * ‖ψ‖) * ∫ t in Aout, ‖gcut t‖ := integral_const_mul _ _
          _ ≤ (‖φ‖ * ‖ψ‖) * (Real.sqrt (2 * r) * ‖gcut.toLp 2 volume‖) :=
              mul_le_mul_of_nonneg_left hcs_aout (by positivity)
          _ = ‖φ‖ * ‖ψ‖ * Real.sqrt (2 * r) * ‖gcut.toLp 2 volume‖ := by ring
      have hself_eq : ‖wLp‖ ^ 2 = ‖⟪wLp, wLp⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg wLp)]
      have hδ_mul : (C + ‖wLp‖) * δ ≤ ε / 2 := by
        have hδ_le : δ ≤ ε / (2 * (C + ‖wLp‖ + 1)) := min_le_right _ _
        calc (C + ‖wLp‖) * δ
            ≤ (C + ‖wLp‖) * (ε / (2 * (C + ‖wLp‖ + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le (by positivity)
          _ ≤ ε / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [norm_nonneg wLp, hC_nn]
      have hr_mul : ‖φ‖ * ‖ψ‖ * Real.sqrt (2 * r) * (‖wLp‖ + δ) ≤ ε / 2 := by
        have hsqrt_le : Real.sqrt (2 * r) ≤
            2 * (ε / (4 * (‖φ‖ * ‖ψ‖ + 1) * (‖wLp‖ + 1))) := by
          have hr_le : r ≤ (ε / (4 * (‖φ‖ * ‖ψ‖ + 1) * (‖wLp‖ + 1))) ^ 2 := min_le_right _ _
          calc Real.sqrt (2 * r)
              ≤ Real.sqrt (4 * (ε / (4 * (‖φ‖ * ‖ψ‖ + 1) * (‖wLp‖ + 1))) ^ 2) :=
                Real.sqrt_le_sqrt (by linarith)
            _ = 2 * (ε / (4 * (‖φ‖ * ‖ψ‖ + 1) * (‖wLp‖ + 1))) := by
                rw [show (4 : ℝ) * (ε / (4 * (‖φ‖ * ‖ψ‖ + 1) * (‖wLp‖ + 1))) ^ 2 =
                    (2 * (ε / (4 * (‖φ‖ * ‖ψ‖ + 1) * (‖wLp‖ + 1)))) ^ 2 by ring,
                  Real.sqrt_sq (by positivity)]
        have hδ1 : δ ≤ 1 := min_le_left 1 (ε / (2 * (C + ‖wLp‖ + 1)))
        have hwd : ‖wLp‖ + δ ≤ ‖wLp‖ + 1 := by linarith
        calc ‖φ‖ * ‖ψ‖ * Real.sqrt (2 * r) * (‖wLp‖ + δ)
            ≤ (‖φ‖ * ‖ψ‖ + 1) * (2 * (ε / (4 * (‖φ‖ * ‖ψ‖ + 1) * (‖wLp‖ + 1)))) * (‖wLp‖ + 1) := by
              refine mul_le_mul ?_ hwd (by positivity) (by positivity)
              exact mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ = ε / 2 := by
              field_simp [show ‖φ‖ * ‖ψ‖ + 1 ≠ 0 by positivity,
                show ‖wLp‖ + 1 ≠ 0 by positivity]
              ring
      rw [hself_eq]
      calc ‖⟪wLp, wLp⟫_ℂ‖
          = ‖(∫ t : ℝ, ⟪φ, U t ψ⟫_ℂ * gcut t) -
              ((∫ t : ℝ, ⟪φ, U t ψ⟫_ℂ * gcut t) - ⟪wLp, gcut.toLp 2 volume⟫_ℂ) +
              ⟪wLp, wLp - gcut.toLp 2 volume⟫_ℂ‖ := by
            congr 1; rw [sub_sub_cancel, ← inner_add_right, add_sub_cancel]
        _ ≤ ‖∫ t : ℝ, ⟪φ, U t ψ⟫_ℂ * gcut t‖ +
              ‖(∫ t : ℝ, ⟪φ, U t ψ⟫_ℂ * gcut t) - ⟪wLp, gcut.toLp 2 volume⟫_ℂ‖ +
              ‖⟪wLp, wLp - gcut.toLp 2 volume⟫_ℂ‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ ≤ C * ‖gcut.toLp 2 volume‖ +
              ‖φ‖ * ‖ψ‖ * Real.sqrt (2 * r) * ‖gcut.toLp 2 volume‖ +
              ‖wLp‖ * ‖wLp - gcut.toLp 2 volume‖ :=
            add_le_add (add_le_add (h1d gcut) htail_bd) (norm_inner_le_norm _ _)
        _ ≤ C * (‖wLp‖ + δ) + ‖φ‖ * ‖ψ‖ * Real.sqrt (2 * r) * (‖wLp‖ + δ) + ‖wLp‖ * δ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgn hC_nn)
              (mul_le_mul_of_nonneg_left hgn (by positivity)))
              (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hgcut_dist_lt.le)
                (norm_nonneg _))
        _ = C * ‖wLp‖ + (C + ‖wLp‖) * δ +
              ‖φ‖ * ‖ψ‖ * Real.sqrt (2 * r) * (‖wLp‖ + δ) := by ring
        _ ≤ C * ‖wLp‖ + ε := by linarith
    have hsq_le : ‖wLp‖ ^ 2 ≤ C ^ 2 := by
      by_cases hw0 : ‖wLp‖ = 0
      · rw [hw0]; norm_num; exact sq_nonneg C
      · have hpos : 0 < ‖wLp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
        have hle : ‖wLp‖ ≤ C := by nlinarith
        nlinarith
    have hint_r : Integrable (s.indicator (fun t => ‖⟪φ, U t ψ⟫_ℂ‖ ^ 2)) volume := by
      have := hw_l2.integrable_norm_pow (by norm_num)
      refine this.congr (Eventually.of_forall fun t => ?_)
      dsimp only [w]; by_cases hts : t ∈ s
      · rw [Set.indicator_of_mem hts, Set.indicator_of_mem hts, Complex.norm_conj]
      · simp [hts]
    have heq_l : ∫⁻ t : ℝ, s.indicator (fun t => ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2) t =
        ENNReal.ofReal (‖wLp‖ ^ 2) := by
      rw [hnorm_w_sq, ofReal_integral_eq_lintegral_ofReal hint_r
        (Eventually.of_forall fun t => by by_cases hts : t ∈ s <;> simp [hts])]
      congr 1; funext t; by_cases hts : t ∈ s
      · simp [hts, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · simp [hts]
    rw [heq_l]
    exact ENNReal.ofReal_le_ofReal hsq_le
  have hsup_eq : ∀ t : ℝ,
      ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2 = ⨆ R : ℕ, (Icc (-(R : ℝ)) (R : ℝ)).indicator
        (fun t => ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2) t := fun t => by
    refine le_antisymm ?_ (iSup_le fun R => by
      by_cases ht : t ∈ Icc (-(R : ℝ)) (R : ℝ) <;> simp [ht])
    obtain ⟨R, hR⟩ := exists_nat_ge |t|
    have ht : t ∈ Icc (-(R : ℝ)) (R : ℝ) := abs_le.mp hR
    exact le_iSup_of_le R (by simp [ht])
  have hmono : Monotone fun R : ℕ => (Icc (-(R : ℝ)) (R : ℝ)).indicator
      (fun t => ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2) := fun R₁ R₂ hle t => by
    by_cases h1 : t ∈ Icc (-(R₁ : ℝ)) (R₁ : ℝ)
    · have h2 : t ∈ Icc (-(R₂ : ℝ)) (R₂ : ℝ) :=
        ⟨by linarith [h1.1, show (R₁ : ℝ) ≤ (R₂ : ℝ) by exact_mod_cast hle],
         by linarith [h1.2, show (R₁ : ℝ) ≤ (R₂ : ℝ) by exact_mod_cast hle]⟩
      simp [h1, h2]
    · simp [h1]
  have hC_sq : C ^ 2 = 2 * Real.pi * M * ‖φ‖ ^ 2 := by
    dsimp only [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hmeas_elem : Measurable (fun t : ℝ => ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2) := by
    have heq : (fun t : ℝ => ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2) =
        fun t : ℝ => ENNReal.ofReal (‖⟪φ, U t ψ⟫_ℂ‖ ^ 2) := by
      funext t; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq]
    exact (ENNReal.continuous_ofReal.comp
      ((continuous_const.inner (U.continuous_apply ψ)).norm.pow 2)).measurable
  calc ∫⁻ t : ℝ, ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2
      = ∫⁻ t : ℝ, ⨆ R : ℕ, (Icc (-(R : ℝ)) (R : ℝ)).indicator
          (fun t => ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2) t := lintegral_congr fun t => hsup_eq t
    _ = ⨆ R : ℕ, ∫⁻ t : ℝ, (Icc (-(R : ℝ)) (R : ℝ)).indicator
          (fun t => ‖⟪φ, U t ψ⟫_ℂ‖ₑ ^ 2) t :=
        lintegral_iSup (fun R => hmeas_elem.indicator measurableSet_Icc) hmono
    _ ≤ ENNReal.ofReal (C ^ 2) := iSup_le hR_bd
    _ = ENNReal.ofReal (2 * Real.pi * M * ‖φ‖ ^ 2) := by rw [hC_sq]

/-- For any Hilbert–Schmidt operator `B : H →L[ℂ] K` and bounded-density vector `ψ`,
`∫_{-∞}^∞ ‖B U(t) ψ‖² dt ≤ 2π M ‖B‖₂²` (via Tonelli + `matrix_element_L2_le_of_boundedDensity`).
-/
theorem hs_time_integral_le_of_boundedDensity (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {ψ : H} {M : ℝ} (hbd : HasBoundedSpectralDensity A hA ψ M)
    (B : H →L[ℂ] K) (hB : IsHilbertSchmidt B)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ K) :
    ∫⁻ t : ℝ, ‖B (unitaryGroupOfSelfAdjoint A hA t ψ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi * M * hsNorm B ^ 2) := by
  have hrew : ∀ t : ℝ, ‖B (unitaryGroupOfSelfAdjoint A hA t ψ)‖ₑ ^ 2 =
      ∑' j, ‖⟪B.adjoint (b j), unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ‖ₑ ^ 2 := by
    intro t
    rw [← hilbertBasis_tsum_ennreal_norm_sq b (B (unitaryGroupOfSelfAdjoint A hA t ψ))]
    refine tsum_congr fun j => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left]
  simp_rw [hrew]
  rw [lintegral_tsum fun j => by
    have heq : (fun t : ℝ => ‖⟪B.adjoint (b j), unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ‖ₑ ^ 2) =
        fun t : ℝ => ENNReal.ofReal (‖⟪B.adjoint (b j),
          unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ‖ ^ 2) := by
      funext t; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq]
    exact (ENNReal.continuous_ofReal.comp ((continuous_const.inner
      ((unitaryGroupOfSelfAdjoint A hA).continuous_apply ψ)).norm.pow 2)).aemeasurable]
  calc ∑' j, ∫⁻ t : ℝ, ‖⟪B.adjoint (b j), unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ‖ₑ ^ 2
      ≤ ∑' j, ENNReal.ofReal (2 * Real.pi * M * ‖B.adjoint (b j)‖ ^ 2) :=
        tsum_le_tsum fun j =>
          matrix_element_L2_le_of_boundedDensity A hA hbd (B.adjoint (b j))
    _ = ENNReal.ofReal (2 * Real.pi * M * ∑' j, ‖B.adjoint (b j)‖ ^ 2) := by
        have hM : 0 ≤ M := hbd.1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) (sq_nonneg _))
          ((hB.adjoint.summable_basis b).mul_left (2 * Real.pi * M)), tsum_mul_left]
    _ = ENNReal.ofReal (2 * Real.pi * M * hsNorm B ^ 2) := by
        rw [← hsNorm_sq_eq_tsum hB.adjoint b, hsNorm_adjoint hB]

omit [CompleteSpace K] in
/-- **Plancherel–Laplace smoothness resolvent bound**: if `A` is `H`-smooth with constant `C`,
then for every `ε > 0` and `ψ ∈ H`,
`∫_ℝ ‖A R_H(λ + i ε) ψ‖² dλ ≤ 2π C ‖ψ‖²`. -/
theorem resolvent_L2_le_of_hsSmooth (U : UnitaryGroup H) (A : H →L[ℂ] K) {C : ℝ}
    (hsm : IsHSmooth U A C) (ψ : H) {ε : ℝ} (hε : 0 < ε)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ K) :
    ∫⁻ lam : ℝ,
      ‖A (resolvent (UnitaryGroup.generator U) (UnitaryGroup.generator_isSelfAdjoint U)
        ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi * C * ‖ψ‖ ^ 2) := by
  have h1d : ∀ k : K,
      ∫⁻ lam : ℝ,
        ‖⟪k, A (resolvent (UnitaryGroup.generator U) (UnitaryGroup.generator_isSelfAdjoint U)
          ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)⟫_ℂ‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ t : ℝ, ‖⟪k, A (U t ψ)⟫_ℂ‖ₑ ^ 2 := by
    intro k
    let f : ℝ → ℂ := (Ioi 0).indicator fun t =>
      Complex.exp (-(ε : ℂ) * (t : ℂ)) * ⟪k, A (U t ψ)⟫_ℂ
    have hf_meas : AEStronglyMeasurable f volume :=
      (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_const.inner (A.continuous.comp (U.continuous_apply ψ)))).aestronglyMeasurable
        ).indicator measurableSet_Ioi
    have hf_l1 : Integrable f volume := by
      have hdom : IntegrableOn
          (fun t : ℝ => Real.exp (-ε * t) * (‖k‖ * ‖A‖ * ‖ψ‖)) (Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).mul_const (‖k‖ * ‖A‖ * ‖ψ‖)
      refine ((integrable_indicator_iff measurableSet_Ioi).mpr hdom).mono' hf_meas
        (Eventually.of_forall fun t => ?_)
      dsimp only [f]; by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, norm_mul, Complex.norm_exp]
        have hre : (-(ε : ℂ) * (t : ℂ)).re = -ε * t := by simp
        rw [hre]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact (norm_inner_le_norm (𝕜 := ℂ) k (A (U t ψ))).trans ((mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm A (U t ψ)).trans_eq (by rw [U.norm_map]))
          (norm_nonneg k)).trans_eq (by ring))
      · simp [ht]
    have hf_l2 : MemLp f 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm hf_meas).mpr ?_
      have hdom : Integrable ((Ioi (0 : ℝ)).indicator
          (fun t => Real.exp (-2 * ε * t) * (‖k‖ * ‖A‖ * ‖ψ‖) ^ 2)) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr
          ((integrableOn_exp_mul_Ioi (by linarith : -2 * ε < 0) 0).mul_const
            ((‖k‖ * ‖A‖ * ‖ψ‖) ^ 2))
      refine hdom.mono' (hf_meas.norm.pow 2) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [f]; by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
          norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_nat_mul]
        have hre : (-(ε : ℂ) * (t : ℂ)).re = -ε * t := by simp
        rw [hre, show ((2 : ℕ) : ℝ) * (-ε * t) = -2 * ε * t by ring]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_inner_le_norm (𝕜 := ℂ) k (A (U t ψ))).trans ((mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm A (U t ψ)).trans_eq (by rw [U.norm_map]))
            (norm_nonneg k)).trans_eq (by ring))) 2
      · simp [ht]
    set fLp : L2 ℝ := hf_l2.toLp f
    have hlap : ∀ lam : ℝ,
        ⟪k, A (resolvent (UnitaryGroup.generator U) (UnitaryGroup.generator_isSelfAdjoint U)
          ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)⟫_ℂ =
          Complex.I * (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            physFourierInvFun f lam := by
      intro lam
      rw [UnitaryGroup.resolvent_generator_eq_laplacePos U _ (by simp [hε])]
      unfold UnitaryGroup.laplacePos
      rw [map_smul, inner_smul_right]
      have hscale : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
        norm_num
      have hint_u : IntegrableOn (fun t : ℝ =>
          Complex.exp (Complex.I * ((lam : ℂ) + Complex.I * (ε : ℂ)) * (t : ℂ)) • U t ψ)
          (Ioi 0) volume := by
        have hc : Continuous (fun t : ℝ =>
            Complex.exp (Complex.I * ((lam : ℂ) + Complex.I * (ε : ℂ)) * (t : ℂ)) • U t ψ) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
            (U.continuous_apply ψ)
        refine ((integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).mul_const ‖ψ‖).mono'
          hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
        rw [norm_smul, Complex.norm_exp, U.norm_map]
        have hre : (Complex.I * ((lam : ℂ) + Complex.I * (ε : ℂ)) * (t : ℂ)).re = -ε * t := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre]
      have hcomm := ((innerSL ℂ k).comp A).integral_comp_comm hint_u
      change Complex.I * ((innerSL ℂ k).comp A) (∫ t in Ioi 0, _) = _
      rw [← hcomm]
      unfold physFourierInvFun
      simp only [Module.finrank_self, Nat.cast_one]
      rw [mul_assoc, ← mul_assoc (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ), hscale, one_mul]
      congr 1
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; funext t
      dsimp only [f]; by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        change ⟪k, A (Complex.exp _ • U t ψ)⟫_ℂ = _
        rw [map_smul, inner_smul_right, ← mul_assoc, ← Complex.exp_add]
        congr 2
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        change Complex.I * ((lam : ℂ) + Complex.I * (ε : ℂ)) * (t : ℂ) =
          Complex.I * ((t * lam : ℝ) : ℂ) + -(ε : ℂ) * (t : ℂ)
        push_cast
        linear_combination (ε : ℂ) * (t : ℂ) * hI
      · simp [ht]
    have hf_ae : (physFourierInv ℝ fLp : ℝ → ℂ) =ᵐ[volume] physFourierInvFun f := by
      have hi := physFourierInv_coeFn_of_integrable fLp
        (hf_l1.congr hf_l2.coeFn_toLp.symm)
      refine hi.trans (Eventually.of_forall fun lam => ?_)
      unfold physFourierInvFun
      congr 1
      exact integral_congr_ae (hf_l2.coeFn_toLp.mono fun t ht => by dsimp only; rw [ht])
    have heq_int : ∫⁻ lam : ℝ,
        ‖⟪k, A (resolvent (UnitaryGroup.generator U) (UnitaryGroup.generator_isSelfAdjoint U)
          ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)⟫_ℂ‖ₑ ^ 2 =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ t : ℝ, ‖f t‖ₑ ^ 2 := by
      have h1 : (fun lam : ℝ => ‖⟪k, A (resolvent (UnitaryGroup.generator U)
            (UnitaryGroup.generator_isSelfAdjoint U)
            ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)⟫_ℂ‖ₑ ^ 2) =ᵐ[volume]
          fun lam => ENNReal.ofReal (2 * Real.pi) * ‖physFourierInv ℝ fLp lam‖ₑ ^ 2 := by
        filter_upwards [hf_ae] with lam hlam
        rw [hlap lam, ← hlam, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [lintegral_congr_ae h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hiso : ‖physFourierInv ℝ fLp‖ ^ 2 = ‖fLp‖ ^ 2 := by
        rw [(physFourierInv ℝ).norm_map]
      have hL : ∫⁻ lam : ℝ, ‖physFourierInv ℝ fLp lam‖ₑ ^ 2 =
          ENNReal.ofReal (‖physFourierInv ℝ fLp‖ ^ 2) := by
        rw [L2_norm_sq_eq_integral,
          ofReal_integral_eq_lintegral_ofReal ((Lp.memLp _).integrable_norm_pow (by norm_num))
            (Eventually.of_forall fun _ => sq_nonneg _)]
        congr 1; funext lam; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have hR : ∫⁻ t : ℝ, ‖f t‖ₑ ^ 2 = ENNReal.ofReal (‖fLp‖ ^ 2) := by
        rw [L2_norm_sq_eq_integral,
          ofReal_integral_eq_lintegral_ofReal ((Lp.memLp _).integrable_norm_pow (by norm_num))
            (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr_ae (hf_l2.coeFn_toLp.symm.mono fun t ht => ?_)
        dsimp only
        rw [ht, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hL, hR, hiso]
    rw [heq_int]
    refine mul_le_mul_right (lintegral_mono fun t => ?_) _
    dsimp only [f]; by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, Complex.norm_exp, mul_pow]
      have hre : (-(ε : ℂ) * (t : ℂ)).re = -ε * t := by simp
      rw [hre]
      have he1 : Real.exp (-ε * t) ^ 2 ≤ 1 := by
        have : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.out])
        nlinarith [Real.exp_pos (-ε * t)]
      nlinarith [sq_nonneg ‖⟪k, A (U t ψ)⟫_ℂ‖]
    · simp [ht]
  have hrew_l : ∀ lam : ℝ,
      ‖A (resolvent (UnitaryGroup.generator U) (UnitaryGroup.generator_isSelfAdjoint U)
        ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)‖ₑ ^ 2 =
      ∑' j, ‖⟪b j, A (resolvent (UnitaryGroup.generator U)
        (UnitaryGroup.generator_isSelfAdjoint U)
        ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)⟫_ℂ‖ₑ ^ 2 := fun lam =>
    (hilbertBasis_tsum_ennreal_norm_sq b _).symm
  have hrew_r : ∀ t : ℝ, ‖A (U t ψ)‖ₑ ^ 2 = ∑' j, ‖⟪b j, A (U t ψ)⟫_ℂ‖ₑ ^ 2 := fun t =>
    (hilbertBasis_tsum_ennreal_norm_sq b _).symm
  simp_rw [hrew_l]
  rw [lintegral_tsum fun j => by
    have hc : Continuous (fun lam : ℝ =>
        ⟪b j, A (resolvent (UnitaryGroup.generator U) (UnitaryGroup.generator_isSelfAdjoint U)
          ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)⟫_ℂ) := by
      refine continuous_const.inner (A.continuous.comp ?_)
      have hres : (fun lam : ℝ => resolvent (UnitaryGroup.generator U)
          (UnitaryGroup.generator_isSelfAdjoint U)
          ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ) =
          fun lam : ℝ => UnitaryGroup.laplacePos U ((lam : ℂ) + Complex.I * (ε : ℂ)) ψ :=
        funext fun lam => UnitaryGroup.resolvent_generator_eq_laplacePos U _ (by simp [hε]) ψ
      rw [hres]
      refine continuous_const.smul (MeasureTheory.continuous_of_dominated
        (bound := fun t : ℝ => Real.exp (-ε * t) * ‖ψ‖) ?_ ?_ ?_ ?_)
      · exact fun lam => ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).smul
          (U.continuous_apply ψ)).aestronglyMeasurable
      · exact fun lam => Eventually.of_forall fun t => by
          rw [norm_smul, Complex.norm_exp, U.norm_map]
          have hre : (Complex.I * ((lam : ℂ) + Complex.I * (ε : ℂ)) * (t : ℂ)).re = -ε * t := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [hre]
      · exact (integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).mul_const ‖ψ‖
      · exact Eventually.of_forall fun t => by fun_prop
    have heq_m : (fun lam : ℝ => ‖⟪b j, A (resolvent (UnitaryGroup.generator U)
          (UnitaryGroup.generator_isSelfAdjoint U)
          ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)⟫_ℂ‖ₑ ^ 2) =
        fun lam : ℝ => ENNReal.ofReal (‖⟪b j, A (resolvent (UnitaryGroup.generator U)
          (UnitaryGroup.generator_isSelfAdjoint U)
          ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)⟫_ℂ‖ ^ 2) := by
      funext lam; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq_m]
    exact (ENNReal.continuous_ofReal.comp (hc.norm.pow 2)).aemeasurable]
  calc ∑' j, ∫⁻ lam : ℝ, ‖⟪b j, A (resolvent (UnitaryGroup.generator U)
          (UnitaryGroup.generator_isSelfAdjoint U)
          ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)⟫_ℂ‖ₑ ^ 2
      ≤ ∑' j, ENNReal.ofReal (2 * Real.pi) * ∫⁻ t : ℝ, ‖⟪b j, A (U t ψ)⟫_ℂ‖ₑ ^ 2 :=
        tsum_le_tsum fun j => h1d (b j)
    _ = ENNReal.ofReal (2 * Real.pi) * ∑' j, ∫⁻ t : ℝ, ‖⟪b j, A (U t ψ)⟫_ℂ‖ₑ ^ 2 :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ t : ℝ, ‖A (U t ψ)‖ₑ ^ 2 := by
        congr 1
        rw [← lintegral_tsum fun j => by
          have heq_m : (fun t : ℝ => ‖⟪b j, A (U t ψ)⟫_ℂ‖ₑ ^ 2) =
              fun t : ℝ => ENNReal.ofReal (‖⟪b j, A (U t ψ)⟫_ℂ‖ ^ 2) := by
            funext t; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          rw [heq_m]
          exact (ENNReal.continuous_ofReal.comp
            ((continuous_const.inner (A.continuous.comp (U.continuous_apply ψ))).norm.pow
              2)).aemeasurable]
        simp_rw [← hrew_r]
    _ ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (C * ‖ψ‖ ^ 2) := by
        refine mul_le_mul_right ?_ _
        have hi := (hsm.2 ψ).1
        have heq : ∫⁻ t : ℝ, ‖A (U t ψ)‖ₑ ^ 2 = ENNReal.ofReal (∫ t : ℝ, ‖A (U t ψ)‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
          congr 1; funext t; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [heq]; exact ENNReal.ofReal_le_ofReal (hsm.2 ψ).2
    _ = ENNReal.ofReal (2 * Real.pi * C * ‖ψ‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

end Smoothness

/-! ### Kato smooth scattering, asymptotic completeness, and scattering matrix -/

section KatoSmoothScattering

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Kato's Smooth Scattering Theorem (positive time)**: if `H = H₀ + A* B` with `A` `H`-smooth
(`C₁`) and `B` `H₀`-smooth (`C₂`), then `Ω_+(H, H₀)` exists globally on all of `H`. -/
theorem kato_smooth_wave_pos {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
    (A B : H →L[ℂ] K) (hsa : (A.adjoint ∘L B).adjoint = A.adjoint ∘L B)
    {C₁ C₂ : ℝ}
    (hA_sm : IsHSmooth (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hsa)) A C₁)
    (hB_sm : IsHSmooth (unitaryGroupOfSelfAdjoint H₀ hH₀) B C₂) (ψ : H) :
    HasWaveLimitPos (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hsa))
      (unitaryGroupOfSelfAdjoint H₀ hH₀) (1 : H →L[ℂ] H) ψ := by
  set hH := isSelfAdjoint_addBounded hH₀ hsa
  set U := unitaryGroupOfSelfAdjoint _ hH
  set U₀ := unitaryGroupOfSelfAdjoint H₀ hH₀
  have hpair : ∀ (x : H₀.domain) {t₁ t₂ : ℝ}, t₁ ≤ t₂ →
      ‖waveOpFamily U U₀ (1 : H →L[ℂ] H) t₂ x.1 - waveOpFamily U U₀ (1 : H →L[ℂ] H) t₁ x.1‖ ≤
        Real.sqrt C₁ * Real.sqrt (∫ s in Ioc t₁ t₂, ‖B (U₀ s x.1)‖ ^ 2) := by
    intro x t₁ t₂ hle
    have hdual : ∀ φ : H,
        ‖⟪φ, waveOpFamily U U₀ (1 : H →L[ℂ] H) t₂ x.1 -
            waveOpFamily U U₀ (1 : H →L[ℂ] H) t₁ x.1⟫_ℂ‖ ≤
          Real.sqrt C₁ * ‖φ‖ * Real.sqrt (∫ s in Ioc t₁ t₂, ‖B (U₀ s x.1)‖ ^ 2) := by
      intro φ
      rw [duhamel_wave_diff hH₀ hsa x t₁ t₂, inner_smul_right, norm_mul, Complex.norm_I, one_mul]
      have hcont : Continuous (fun s : ℝ => U (-s) ((A.adjoint ∘L B) (U₀ s x.1))) :=
        (continuous_iff_continuousAt.mpr fun s => by
          rw [Metric.continuousAt_iff]; intro ε hε
          have hc1 := (U.continuous_apply ((A.adjoint ∘L B) (U₀ s x.1))).comp continuous_neg
          have hc2 := (A.adjoint ∘L B).continuous.comp (U₀.continuous_apply x.1)
          obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp hc1.continuousAt (ε / 2) (half_pos hε)
          obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousAt_iff.mp hc2.continuousAt (ε / 2) (half_pos hε)
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr => ?_⟩
          rw [dist_eq_norm]
          have hsp : U (-r) ((A.adjoint ∘L B) (U₀ r x.1)) -
              U (-s) ((A.adjoint ∘L B) (U₀ s x.1)) =
              U (-r) ((A.adjoint ∘L B) (U₀ r x.1) - (A.adjoint ∘L B) (U₀ s x.1)) +
              (U (-r) ((A.adjoint ∘L B) (U₀ s x.1)) - U (-s) ((A.adjoint ∘L B) (U₀ s x.1))) := by
            rw [map_sub]; abel
          rw [hsp]
          refine (norm_add_le _ _).trans_lt ?_
          rw [U.norm_map]
          have h1 := hd₂ (lt_of_lt_of_le hr (min_le_right _ _))
          have h2 := hd₁ (lt_of_lt_of_le hr (min_le_left _ _))
          rw [dist_eq_norm] at h1 h2
          dsimp only [Function.comp_apply] at h1 h2; linarith)
      have hcomm := (innerSL ℂ φ).intervalIntegral_comp_comm
        (hcont.intervalIntegrable (μ := volume) t₁ t₂)
      simp only [innerSL_apply_apply] at hcomm
      rw [← hcomm, intervalIntegral.integral_of_le hle]
      calc ‖∫ s in Ioc t₁ t₂, ⟪φ, U (-s) ((A.adjoint ∘L B) (U₀ s x.1))⟫_ℂ‖
          ≤ ∫ s in Ioc t₁ t₂, ‖⟪φ, U (-s) ((A.adjoint ∘L B) (U₀ s x.1))⟫_ℂ‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ s in Ioc t₁ t₂, ‖⟪A (U s φ), B (U₀ s x.1)⟫_ℂ‖ := by
            congr 1; funext s
            rw [← ContinuousLinearMap.adjoint_inner_left, U.adjoint_eq, neg_neg]
            change ‖⟪U s φ, A.adjoint (B (U₀ s x.1))⟫_ℂ‖ = _
            rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint]
        _ ≤ ∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ * ‖B (U₀ s x.1)‖ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (((((A.continuous.comp (U.continuous_apply φ)).norm).mul
                ((B.continuous.comp (U₀.continuous_apply x.1)).norm)).integrableOn_Ioc))
              (Eventually.of_forall fun s => norm_inner_le_norm _ _)
        _ ≤ Real.sqrt (∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ ^ 2) *
              Real.sqrt (∫ s in Ioc t₁ t₂, ‖B (U₀ s x.1)‖ ^ 2) := by
            have hA_i : IntegrableOn (fun s => ‖A (U s φ)‖ ^ 2) (Ioc t₁ t₂) volume :=
              ((hA_sm.2 φ).1).integrableOn
            have hB_i : IntegrableOn (fun s => ‖B (U₀ s x.1)‖ ^ 2) (Ioc t₁ t₂) volume :=
              ((hB_sm.2 x.1).1).integrableOn
            have hAB_i : IntegrableOn (fun s => ‖A (U s φ)‖ * ‖B (U₀ s x.1)‖) (Ioc t₁ t₂) volume :=
              (((A.continuous.comp (U.continuous_apply φ)).norm).mul
                ((B.continuous.comp (U₀.continuous_apply x.1)).norm)).integrableOn_Ioc
            set a : ℝ := Real.sqrt (∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ ^ 2)
            set b : ℝ := Real.sqrt (∫ s in Ioc t₁ t₂, ‖B (U₀ s x.1)‖ ^ 2)
            by_cases ha0 : a = 0
            · have ha_int : ∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ ^ 2 = 0 := by
                have := Real.sq_sqrt (integral_nonneg (μ := volume.restrict (Ioc t₁ t₂))
                  fun s => sq_nonneg ‖A (U s φ)‖)
                rw [show Real.sqrt _ = a from rfl, ha0] at this; linarith
              have hA0 : ∀ᵐ s ∂(volume.restrict (Ioc t₁ t₂)), ‖A (U s φ)‖ = 0 := by
                have h := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hA_i).mp ha_int
                filter_upwards [h] with s hs; exact eq_zero_of_pow_eq_zero hs
              have hzero : ∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ * ‖B (U₀ s x.1)‖ = 0 :=
                integral_eq_zero_of_ae (by filter_upwards [hA0] with s hs; simp [hs])
              rw [hzero, ha0, zero_mul]
            · by_cases hb0 : b = 0
              · have hb_int : ∫ s in Ioc t₁ t₂, ‖B (U₀ s x.1)‖ ^ 2 = 0 := by
                  have := Real.sq_sqrt (integral_nonneg (μ := volume.restrict (Ioc t₁ t₂))
                    fun s => sq_nonneg ‖B (U₀ s x.1)‖)
                  rw [show Real.sqrt _ = b from rfl, hb0] at this; linarith
                have hB0 : ∀ᵐ s ∂(volume.restrict (Ioc t₁ t₂)), ‖B (U₀ s x.1)‖ = 0 := by
                  have h := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hB_i).mp hb_int
                  filter_upwards [h] with s hs; exact eq_zero_of_pow_eq_zero hs
                have hzero : ∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ * ‖B (U₀ s x.1)‖ = 0 :=
                  integral_eq_zero_of_ae (by filter_upwards [hB0] with s hs; simp [hs])
                rw [hzero, hb0, mul_zero]
              · have hap : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
                have hbp : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
                set t : ℝ := b / a
                have ht : 0 < t := div_pos hbp hap
                have hpw : ∀ s, ‖A (U s φ)‖ * ‖B (U₀ s x.1)‖ ≤
                    (t * ‖A (U s φ)‖ ^ 2 + t⁻¹ * ‖B (U₀ s x.1)‖ ^ 2) / 2 := fun s => by
                  have hsq := sq_nonneg (Real.sqrt t * ‖A (U s φ)‖ -
                    Real.sqrt t⁻¹ * ‖B (U₀ s x.1)‖)
                  have hcan : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
                    rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
                  have hexp : (Real.sqrt t * ‖A (U s φ)‖ - Real.sqrt t⁻¹ * ‖B (U₀ s x.1)‖) ^ 2 =
                      t * ‖A (U s φ)‖ ^ 2 + t⁻¹ * ‖B (U₀ s x.1)‖ ^ 2 -
                        2 * (‖A (U s φ)‖ * ‖B (U₀ s x.1)‖) := by
                    calc _ = (Real.sqrt t ^ 2) * ‖A (U s φ)‖ ^ 2 +
                          (Real.sqrt t⁻¹ ^ 2) * ‖B (U₀ s x.1)‖ ^ 2 -
                          2 * ((Real.sqrt t * Real.sqrt t⁻¹) *
                            (‖A (U s φ)‖ * ‖B (U₀ s x.1)‖)) := by ring
                      _ = _ := by
                          rw [Real.sq_sqrt ht.le, Real.sq_sqrt (inv_pos.mpr ht).le, hcan, one_mul]
                  linarith
                calc ∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ * ‖B (U₀ s x.1)‖
                    ≤ ∫ s in Ioc t₁ t₂, (t * ‖A (U s φ)‖ ^ 2 + t⁻¹ * ‖B (U₀ s x.1)‖ ^ 2) / 2 :=
                      integral_mono hAB_i
                        (((hA_i.const_mul t).add (hB_i.const_mul t⁻¹)).div_const 2) hpw
                  _ = (t * (∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ ^ 2) +
                        t⁻¹ * (∫ s in Ioc t₁ t₂, ‖B (U₀ s x.1)‖ ^ 2)) / 2 := by
                      rw [integral_div, integral_add (hA_i.const_mul t) (hB_i.const_mul t⁻¹),
                        integral_const_mul, integral_const_mul]
                  _ = (t * a ^ 2 + t⁻¹ * b ^ 2) / 2 := by
                      rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
                        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
                  _ = a * b := by dsimp only [t]; field_simp [hap.ne', hbp.ne']; ring
        _ ≤ (Real.sqrt C₁ * ‖φ‖) * Real.sqrt (∫ s in Ioc t₁ t₂, ‖B (U₀ s x.1)‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have hle_A : ∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ ^ 2 ≤ C₁ * ‖φ‖ ^ 2 :=
              (setIntegral_le_integral (hA_sm.2 φ).1 (Eventually.of_forall fun _ =>
                sq_nonneg _)).trans (hA_sm.2 φ).2
            calc Real.sqrt (∫ s in Ioc t₁ t₂, ‖A (U s φ)‖ ^ 2)
                ≤ Real.sqrt (C₁ * ‖φ‖ ^ 2) := Real.sqrt_le_sqrt hle_A
              _ = Real.sqrt C₁ * ‖φ‖ := by
                  rw [Real.sqrt_mul hA_sm.1, Real.sqrt_sq (norm_nonneg _)]
    set d := waveOpFamily U U₀ (1 : H →L[ℂ] H) t₂ x.1 - waveOpFamily U U₀ (1 : H →L[ℂ] H) t₁ x.1
    by_cases hd0 : d = 0
    · rw [hd0, norm_zero]; positivity
    · have h := hdual d
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg d)] at h
      have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      nlinarith
  have hdom : ∀ x : H₀.domain, HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) x.1 := fun x => by
    have hint : Integrable (fun s : ℝ => ‖B (U₀ s x.1)‖ ^ 2) volume := (hB_sm.2 x.1).1
    have htail : Tendsto (fun t : ℝ => ∫ s in Ici t, ‖B (U₀ s x.1)‖ ^ 2) atTop (𝓝 0) := by
      have := tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (F := fun t s => (Ici t).indicator (fun r => ‖B (U₀ r x.1)‖ ^ 2) s)
        (f := fun _ => (0 : ℝ))
        (bound := fun s => ‖B (U₀ s x.1)‖ ^ 2)
        (Eventually.of_forall fun t => hint.aestronglyMeasurable.indicator measurableSet_Ici)
        (Eventually.of_forall fun t => Eventually.of_forall fun s => by
          by_cases hs : s ∈ Ici t <;> simp [hs])
        hint
        (Eventually.of_forall fun s =>
          tendsto_const_nhds.congr' (by
            filter_upwards [Filter.Ioi_mem_atTop s] with t ht
            simp [Set.indicator_of_notMem (show s ∉ Ici t from not_le.mpr ht)]))
      simpa using this.congr fun t => integral_indicator measurableSet_Ici
    have hrt : Tendsto (fun t : ℝ =>
        Real.sqrt C₁ * Real.sqrt (∫ s in Ici t, ‖B (U₀ s x.1)‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp htail).const_mul (Real.sqrt C₁)
    have hcauchy : Cauchy (Filter.map (fun t : ℝ => waveOpFamily U U₀ 1 t x.1) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hrt) (ε / 2) (half_pos hε)
      refine ⟨(fun t : ℝ => waveOpFamily U U₀ 1 t x.1) '' Ici T,
        Filter.image_mem_map (Filter.Ici_mem_atTop T), ?_⟩
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [dist_eq_norm]
      have hst : ‖waveOpFamily U U₀ 1 s x.1 - waveOpFamily U U₀ 1 t x.1‖ ≤
          Real.sqrt C₁ * Real.sqrt (∫ r in Ici T, ‖B (U₀ r x.1)‖ ^ 2) := by
        rcases le_total s t with hle | hle
        · rw [norm_sub_rev]
          refine (hpair x hle).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
            (Real.sqrt_nonneg _))
          exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall fun _ hr => hs.trans hr.1.le)
        · refine (hpair x hle).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
            (Real.sqrt_nonneg _))
          exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall fun _ hr => ht.trans hr.1.le)
      have hT' := hT T le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hT'
      linarith
    exact CompleteSpace.complete hcauchy
  exact hasWaveLimitPos_all_of_dense hH₀.dense_domain (fun x hx => hdom ⟨x, hx⟩) ψ

/-- **Scattering matrix `S = Ω_+* ∘L Ω_-`**: unitary and commutes with `U₀(t)` whenever
`Ω_±(U, U₀)` exist everywhere and are asymptotically complete (`Ω_±(U, U₀)* = Ω_±(U₀, U)`). -/
theorem scattering_matrix_unitary (U U₀ : UnitaryGroup H)
    (hpos : ∀ ψ, HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) ψ)
    (hneg : ∀ ψ, HasWaveLimitNeg U U₀ (1 : H →L[ℂ] H) ψ)
    (hpos_inv : ∀ ψ, HasWaveLimitPos U₀ U (1 : H →L[ℂ] H) ψ)
    (hneg_inv : ∀ ψ, HasWaveLimitNeg U₀ U (1 : H →L[ℂ] H) ψ) :
    let Ωpos := waveOpPosCLM U U₀ 1 hpos
    let Ωneg := waveOpNegCLM U U₀ 1 hneg
    let S := Ωpos.adjoint ∘L Ωneg
    S.adjoint ∘L S = 1 ∧ S ∘L S.adjoint = 1 ∧
      ∀ t : ℝ, S ∘L U₀ t = U₀ t ∘L S := by
  intro Ωpos Ωneg S
  have hpos_adj : Ωpos.adjoint = waveOpPosCLM U₀ U 1 hpos_inv := by
    ext ψ : 1; refine ext_inner_left ℂ fun φ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, waveOpPosCLM_apply, waveOpPosCLM_apply]
    exact tendsto_nhds_unique
      ((tendsto_waveLimitPos (hpos φ)).inner tendsto_const_nhds)
      ((tendsto_const_nhds.inner (tendsto_waveLimitPos (hpos_inv ψ))).congr fun t => by
        rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_waveOpFamily_id])
  have hneg_adj : Ωneg.adjoint = waveOpNegCLM U₀ U 1 hneg_inv := by
    ext ψ : 1; refine ext_inner_left ℂ fun φ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, waveOpNegCLM_apply, waveOpNegCLM_apply]
    exact tendsto_nhds_unique
      ((tendsto_waveLimitNeg (hneg φ)).inner tendsto_const_nhds)
      ((tendsto_const_nhds.inner (tendsto_waveLimitNeg (hneg_inv ψ))).congr fun t => by
        rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_waveOpFamily_id])
  have hpos_comp1 : Ωpos.adjoint ∘L Ωpos = 1 := by
    ext ψ; rw [hpos_adj, ContinuousLinearMap.comp_apply, waveOpPosCLM_apply, waveOpPosCLM_apply,
      waveLimitPos_inverse_cancel (hpos ψ) (hpos_inv _)]; rfl
  have hpos_comp2 : Ωpos ∘L Ωpos.adjoint = 1 := by
    ext ψ; rw [hpos_adj, ContinuousLinearMap.comp_apply, waveOpPosCLM_apply, waveOpPosCLM_apply,
      waveLimitPos_inverse_cancel (hpos_inv ψ) (hpos _)]; rfl
  have hneg_eq : ∀ (V₁ V₂ : UnitaryGroup H) (χ : H),
      waveLimitNeg V₁ V₂ (1 : H →L[ℂ] H) χ =
        waveLimitPos
          ⟨fun t => V₁ (-t), by simp, fun s t => by simp [V₁.map_add, add_comm],
            fun t => by simp [V₁.adjoint_eq], fun x => (V₁.continuous_apply x).comp continuous_neg⟩
          ⟨fun t => V₂ (-t), by simp, fun s t => by simp [V₂.map_add, add_comm],
            fun t => by simp [V₂.adjoint_eq], fun x => (V₂.continuous_apply x).comp continuous_neg⟩
          (1 : H →L[ℂ] H) χ := by
    intro V₁ V₂ χ
    by_cases h : HasWaveLimitNeg V₁ V₂ (1 : H →L[ℂ] H) χ
    · exact (waveLimitPos_eq_of_tendsto (((tendsto_waveLimitNeg h).comp
        tendsto_neg_atTop_atBot).congr fun t => by simp [waveOpFamily_apply])).symm
    · have h' := mt (hasWaveLimitNeg_iff_rev V₁ V₂ 1 χ).mpr h
      simp [waveLimitNeg, waveLimitPos, h, h']
  have hneg_comp1 : Ωneg.adjoint ∘L Ωneg = 1 := by
    ext ψ; rw [hneg_adj, ContinuousLinearMap.comp_apply, waveOpNegCLM_apply, waveOpNegCLM_apply,
      hneg_eq U U₀ ψ, hneg_eq U₀ U _]
    exact waveLimitPos_inverse_cancel ((hasWaveLimitNeg_iff_rev U U₀ 1 ψ).mp (hneg ψ))
      ((hasWaveLimitNeg_iff_rev U₀ U 1 _).mp (hneg_inv _))
  have hneg_comp2 : Ωneg ∘L Ωneg.adjoint = 1 := by
    ext ψ; rw [hneg_adj, ContinuousLinearMap.comp_apply, waveOpNegCLM_apply, waveOpNegCLM_apply,
      hneg_eq U₀ U ψ, hneg_eq U U₀ _]
    exact waveLimitPos_inverse_cancel ((hasWaveLimitNeg_iff_rev U₀ U 1 ψ).mp (hneg_inv ψ))
      ((hasWaveLimitNeg_iff_rev U U₀ 1 _).mp (hneg _))
  refine ⟨?_, ?_, ?_⟩
  · change (Ωpos.adjoint ∘L Ωneg).adjoint ∘L (Ωpos.adjoint ∘L Ωneg) = 1
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    calc Ωneg.adjoint ∘L Ωpos ∘L Ωpos.adjoint ∘L Ωneg
        = Ωneg.adjoint ∘L (Ωpos ∘L Ωpos.adjoint) ∘L Ωneg := rfl
      _ = Ωneg.adjoint ∘L 1 ∘L Ωneg := by rw [hpos_comp2]
      _ = Ωneg.adjoint ∘L Ωneg := rfl
      _ = 1 := hneg_comp1
  · change (Ωpos.adjoint ∘L Ωneg) ∘L (Ωpos.adjoint ∘L Ωneg).adjoint = 1
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    calc Ωpos.adjoint ∘L Ωneg ∘L Ωneg.adjoint ∘L Ωpos
        = Ωpos.adjoint ∘L (Ωneg ∘L Ωneg.adjoint) ∘L Ωpos := rfl
      _ = Ωpos.adjoint ∘L 1 ∘L Ωpos := by rw [hneg_comp2]
      _ = Ωpos.adjoint ∘L Ωpos := rfl
      _ = 1 := hpos_comp1
  · intro t; ext ψ
    change Ωpos.adjoint (Ωneg (U₀ t ψ)) = U₀ t (Ωpos.adjoint (Ωneg ψ))
    rw [waveOpNegCLM_apply, (intertwining_waveLimitNeg t (hneg ψ)).2,
      hpos_adj, waveOpPosCLM_apply, waveOpPosCLM_apply,
      (intertwining_waveLimitPos t (hpos_inv _)).2]
    rfl

/-- **1D delta-barrier scattering unitarity**: for any `k > 0` and real coupling `g ∈ ℝ`,
the exact reflection and transmission amplitudes `R(k) = -i g / (2k + i g)` and
`T(k) = 2k / (2k + i g)` satisfy `‖R(k)‖² + ‖T(k)‖² = 1` and yield a unitary `2×2` scattering
matrix `S(k) = [[T, R], [R, T]]`. -/
theorem deltaBarrier_unitary {k g : ℝ} (hk : 0 < k) :
    let d : ℂ := ((2 * k : ℝ) : ℂ) + Complex.I * (g : ℂ)
    let R : ℂ := -(Complex.I * (g : ℂ)) / d
    let T : ℂ := ((2 * k : ℝ) : ℂ) / d
    ‖R‖ ^ 2 + ‖T‖ ^ 2 = 1 ∧
      starRingEnd ℂ T * R + starRingEnd ℂ R * T = 0 := by
  intro d R T
  have hd_nsq : Complex.normSq d = (2 * k) ^ 2 + g ^ 2 := by
    simp [d, Complex.normSq_apply, sq]
  have hd_pos : 0 < (2 * k) ^ 2 + g ^ 2 := by positivity
  have hd_ne : d ≠ 0 := by
    intro h; rw [h, map_zero] at hd_nsq; linarith
  refine ⟨?_, ?_⟩
  · dsimp only [R, T]
    rw [norm_div, norm_div, div_pow, div_pow, ← add_div,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      hd_nsq]
    have hR_nsq : Complex.normSq (-(Complex.I * (g : ℂ))) = g ^ 2 := by
      simp [Complex.normSq_apply, sq]
    have hT_nsq : Complex.normSq ((2 * k : ℝ) : ℂ) = (2 * k) ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hR_nsq, hT_nsq, add_comm]
    exact div_self hd_pos.ne'
  · dsimp only [R, T]
    have hdc_ne : starRingEnd ℂ d ≠ 0 := by
      intro h; exact hd_ne (star_eq_zero.mp h)
    simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    field_simp [hd_ne, hdc_ne]
    ring

/-- **Theorem 1.2 (`thm:q3-kato-rosenblum-pearson`)**: bundles Hilbert–Schmidt smoothness on
bounded-spectral-density vectors, Plancherel–Laplace resolvent `L²` bounds, Kato smooth wave
operator existence, unitary commuting scattering matrix `S = Ω_+* ∘L Ω_-`, and exact 1D
delta-barrier scattering unitarity. -/
theorem thm_kato_rosenblum_pearson :
    (∀ (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) {M : ℝ},
      HasBoundedSpectralDensity A hA ψ M →
      ∀ (B : H →L[ℂ] K), IsHilbertSchmidt B →
        ∀ {ι : Type*} [Countable ι] (_ : HilbertBasis ι ℂ K),
          ∫⁻ t : ℝ, ‖B (unitaryGroupOfSelfAdjoint A hA t ψ)‖ₑ ^ 2 ≤
            ENNReal.ofReal (2 * Real.pi * M * hsNorm B ^ 2)) ∧
    (∀ (U : UnitaryGroup H) (A : H →L[ℂ] K) {C : ℝ},
      IsHSmooth U A C → ∀ (ψ : H) {ε : ℝ} (hε : 0 < ε)
        {ι : Type*} [Countable ι] (_ : HilbertBasis ι ℂ K),
        ∫⁻ lam : ℝ,
          ‖A (resolvent (UnitaryGroup.generator U) (UnitaryGroup.generator_isSelfAdjoint U)
            ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ)‖ₑ ^ 2 ≤
          ENNReal.ofReal (2 * Real.pi * C * ‖ψ‖ ^ 2)) ∧
    (∀ {H₀ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀)
      (A B : H →L[ℂ] K) (hsa : (A.adjoint ∘L B).adjoint = A.adjoint ∘L B) {C₁ C₂ : ℝ},
      IsHSmooth (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hsa)) A C₁ →
      IsHSmooth (unitaryGroupOfSelfAdjoint H₀ hH₀) B C₂ →
      ∀ ψ : H,
        HasWaveLimitPos (unitaryGroupOfSelfAdjoint _ (isSelfAdjoint_addBounded hH₀ hsa))
          (unitaryGroupOfSelfAdjoint H₀ hH₀) (1 : H →L[ℂ] H) ψ) ∧
    (∀ (U U₀ : UnitaryGroup H)
      (hpos : ∀ ψ, HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) ψ)
      (hneg : ∀ ψ, HasWaveLimitNeg U U₀ (1 : H →L[ℂ] H) ψ)
      (_hpos_inv : ∀ ψ, HasWaveLimitPos U₀ U (1 : H →L[ℂ] H) ψ)
      (_hneg_inv : ∀ ψ, HasWaveLimitNeg U₀ U (1 : H →L[ℂ] H) ψ),
      let S := (waveOpPosCLM U U₀ 1 hpos).adjoint ∘L waveOpNegCLM U U₀ 1 hneg
      S.adjoint ∘L S = 1 ∧ S ∘L S.adjoint = 1 ∧ ∀ t : ℝ, S ∘L U₀ t = U₀ t ∘L S) ∧
    (∀ {k g : ℝ}, 0 < k →
      let d : ℂ := ((2 * k : ℝ) : ℂ) + Complex.I * (g : ℂ)
      let R : ℂ := -(Complex.I * (g : ℂ)) / d
      let T : ℂ := ((2 * k : ℝ) : ℂ) / d
      ‖R‖ ^ 2 + ‖T‖ ^ 2 = 1 ∧ starRingEnd ℂ T * R + starRingEnd ℂ R * T = 0) :=
  ⟨fun A hA _ _ hbd B hB {_} _ b => hs_time_integral_le_of_boundedDensity A hA hbd B hB b,
   fun U A _ hsm ψ _ hε {_} _ b => resolvent_L2_le_of_hsSmooth U A hsm ψ hε b,
   fun hH₀ A B hsa _ _ hA_sm hB_sm ψ => kato_smooth_wave_pos hH₀ A B hsa hA_sm hB_sm ψ,
   fun U U₀ hpos hneg hpos_inv hneg_inv =>
     scattering_matrix_unitary U U₀ hpos hneg hpos_inv hneg_inv,
   fun hk => deltaBarrier_unitary hk⟩

end KatoSmoothScattering

end BotgeQuantum3Lean.Scattering
