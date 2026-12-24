/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Flat.SobolevAnalysis
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Periodic Sobolev multipliers (`L^∞`, `W^{1,∞}`, `C^∞`) and Theorem 2.2

Completes **Theorem 2.2** atop `BotgeAnalysis2Lean.Flat.SobolevAnalysis`:

* `mulL2FunCLM`, `mulL2LpCLM`, `mulL2PeriodicCLM`: symmetric bounded multiplication operators on
  `H^0(𝕋ⁿ)` for `L^∞(𝕋ⁿ)` and bounded measurable `ℤⁿ`-periodic functions, with `‖M_a‖ ≤ M`.
* `lipWeakDeriv`: everywhere-bounded measurable `ℤⁿ`-periodic weak directional derivative of a
  periodic Lipschitz function (`W^{1,∞}`), built via `EReal` `Filter.limsup`.
* `mulLipH1CLM`: bounded multiplication on `H^1(𝕋ⁿ)` for periodic Lipschitz `a : W^{1,∞}(𝕋ⁿ)`
  with `‖M_a‖_{H¹→H¹} ≤ √(2 M² + 2 n K²)` and exact weak Leibniz rule
  `∂_j (a · u) = (∂_j a) · u + a · (∂_j u)` (proved via
  `LipschitzOnWith.absolutelyContinuousOnInterval` and
  `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`).
* `norm_succ_sq_eq`: exact `H^{s+1}` norm identity:
  `‖u‖_{H^{s+1}}² = ‖u‖_{H^s}² + ∑_j ‖∂_j u‖_{H^s}²`.
* `mulSmoothCLM`: bounded multiplication on `H^k(𝕋ⁿ)` for every `k : ℕ` and
  `a : SmoothPeriodic n`, obeying compatibility under `sobolevEmbed` and the exact Leibniz rule.
* `thm_sobolev_embedding_rellich_multiplier`: capstone bundle for Theorem 2.2.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace ComplexConjugate ENNReal BigOperators
open Filter Topology MeasureTheory
namespace BotgeAnalysis2Lean.Flat

/-! ### `L^∞` multiplication operators on `H^0(𝕋ⁿ)` -/

theorem mulLp2_norm_bound {n : ℕ} (a : UnitAddTorus (Fin n) → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ᵐ t ∂(torusMeasure n), |a t| ≤ M)
    (f : Lp ℝ 2 (torusMeasure n))
    (hf : MemLp (fun t => a t * f t) 2 (torusMeasure n)) :
    ‖hf.toLp (fun t => a t * f t)‖ ≤ M * ‖f‖ := by
  have hbd : ∀ᵐ t ∂(torusMeasure n),
      ‖(hf.toLp (fun t => a t * f t) : UnitAddTorus (Fin n) → ℝ) t‖ ≤
        ‖M * (f : UnitAddTorus (Fin n) → ℝ) t‖ := by
    filter_upwards [hf.coeFn_toLp, ha_bd] with t ht hta
    rw [ht, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hta (abs_nonneg _)
  have he := eLpNorm_mono_ae (p := 2) (μ := torusMeasure n)
    (f := (hf.toLp (fun t => a t * f t) : UnitAddTorus (Fin n) → ℝ))
    (g := fun t => M * (f : UnitAddTorus (Fin n) → ℝ) t)
    (Lp.aestronglyMeasurable _) hbd
  have hsm : eLpNorm (fun t => M * (f : UnitAddTorus (Fin n) → ℝ) t) 2 (torusMeasure n) =
      ENNReal.ofReal M * eLpNorm (f : UnitAddTorus (Fin n) → ℝ) 2 (torusMeasure n) := by
    have h := eLpNorm_const_smul M (f : UnitAddTorus (Fin n) → ℝ) (μ := torusMeasure n) (p := 2)
    have hf_eq : (M • (f : UnitAddTorus (Fin n) → ℝ)) =
        fun t => M * (f : UnitAddTorus (Fin n) → ℝ) t := rfl
    rw [hf_eq, ← ofReal_norm, Real.norm_of_nonneg hM] at h; exact h
  rw [hsm] at he; rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (hf.toLp (fun t => a t * f t) : UnitAddTorus (Fin n) → ℝ)
          2 (torusMeasure n)).toReal
      ≤ (ENNReal.ofReal M * eLpNorm (f : UnitAddTorus (Fin n) → ℝ) 2 (torusMeasure n)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) he
    _ = M * (eLpNorm (f : UnitAddTorus (Fin n) → ℝ) 2 (torusMeasure n)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

/-- Pointwise multiplication by an essentially bounded measurable function on `L²(𝕋ⁿ; ℝ)`. -/
def mulLp2CLM {n : ℕ} (a : UnitAddTorus (Fin n) → ℝ)
    (ha_m : AEStronglyMeasurable a (torusMeasure n))
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ᵐ t ∂(torusMeasure n), |a t| ≤ M) :
    Lp ℝ 2 (torusMeasure n) →L[ℝ] Lp ℝ 2 (torusMeasure n) :=
  let hmem : ∀ f : Lp ℝ 2 (torusMeasure n),
      MemLp (fun t => a t * f t) 2 (torusMeasure n) := fun f =>
    ((Lp.memLp f).const_mul M).mono (ha_m.mul (Lp.aestronglyMeasurable f)) (by
      filter_upwards [ha_bd] with t ht
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  LinearMap.mkContinuous
    { toFun := fun f => (hmem f).toLp (fun t => a t * f t)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with t h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, mul_add]
      map_smul' := fun r f => by
        apply Lp.ext
        filter_upwards [(hmem (r • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul r f, Lp.coeFn_smul r ((hmem f).toLp _)] with t h1 h2 h3 h4
        rw [h1, h3, RingHom.id_apply, h4, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    M (fun f => mulLp2_norm_bound a M hM ha_bd f (hmem f))

theorem opNorm_mulLp2CLM_le {n : ℕ} (a : UnitAddTorus (Fin n) → ℝ)
    (ha_m : AEStronglyMeasurable a (torusMeasure n))
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ᵐ t ∂(torusMeasure n), |a t| ≤ M) :
    ‖mulLp2CLM a ha_m M hM ha_bd‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun f =>
    mulLp2_norm_bound a M hM ha_bd f
      (((Lp.memLp f).const_mul M).mono (ha_m.mul (Lp.aestronglyMeasurable f)) (by
        filter_upwards [ha_bd] with t ht
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)))

theorem coeFn_mulLp2CLM {n : ℕ} (a : UnitAddTorus (Fin n) → ℝ)
    (ha_m : AEStronglyMeasurable a (torusMeasure n))
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ᵐ t ∂(torusMeasure n), |a t| ≤ M)
    (f : Lp ℝ 2 (torusMeasure n)) :
    (mulLp2CLM a ha_m M hM ha_bd f : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
      fun t => a t * f t := by
  have hmem : MemLp (fun t => a t * f t) 2 (torusMeasure n) :=
    ((Lp.memLp f).const_mul M).mono (ha_m.mul (Lp.aestronglyMeasurable f)) (by
      filter_upwards [ha_bd] with t ht
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  exact hmem.coeFn_toLp

/-- Symmetric bounded multiplication operator `M_a : H^0(𝕋ⁿ) →L[ℝ] H^0(𝕋ⁿ)` for `a ∈ L^∞(𝕋ⁿ)`. -/
def mulL2FunCLM {n : ℕ} (a : UnitAddTorus (Fin n) → ℝ)
    (ha_m : AEStronglyMeasurable a (torusMeasure n))
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ᵐ t ∂(torusMeasure n), |a t| ≤ M) :
    SobolevScalar n 0 →L[ℝ] SobolevScalar n 0 :=
  (torusL2Equiv n).toLinearIsometry.toContinuousLinearMap.comp
    ((mulLp2CLM a ha_m M hM ha_bd).comp
      (torusL2Equiv n).symm.toLinearIsometry.toContinuousLinearMap)

theorem opNorm_mulL2FunCLM_le {n : ℕ} (a : UnitAddTorus (Fin n) → ℝ)
    (ha_m : AEStronglyMeasurable a (torusMeasure n))
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ᵐ t ∂(torusMeasure n), |a t| ≤ M) :
    ‖mulL2FunCLM a ha_m M hM ha_bd‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
  change ‖torusL2Equiv n (mulLp2CLM a ha_m M hM ha_bd ((torusL2Equiv n).symm u))‖ ≤ M * ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((mulLp2CLM a ha_m M hM ha_bd).le_opNorm _).trans <| by
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (opNorm_mulLp2CLM_le a ha_m M hM ha_bd) (norm_nonneg u)

theorem mulL2FunCLM_isSymmetric {n : ℕ} (a : UnitAddTorus (Fin n) → ℝ)
    (ha_m : AEStronglyMeasurable a (torusMeasure n))
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ᵐ t ∂(torusMeasure n), |a t| ≤ M) :
    (mulL2FunCLM a ha_m M hM ha_bd).IsSymmetric := fun u v => by
  let f := (torusL2Equiv n).symm u
  let g := (torusL2Equiv n).symm v
  have h1 : mulL2FunCLM a ha_m M hM ha_bd u =
      torusL2Equiv n (mulLp2CLM a ha_m M hM ha_bd f) := rfl
  have h2 : mulL2FunCLM a ha_m M hM ha_bd v =
      torusL2Equiv n (mulLp2CLM a ha_m M hM ha_bd g) := rfl
  change ⟪mulL2FunCLM a ha_m M hM ha_bd u, v⟫ = ⟪u, mulL2FunCLM a ha_m M hM ha_bd v⟫
  rw [h1, h2, show u = torusL2Equiv n f from ((torusL2Equiv n).apply_symm_apply u).symm,
    show v = torusL2Equiv n g from ((torusL2Equiv n).apply_symm_apply v).symm,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulLp2CLM a ha_m M hM ha_bd f,
    coeFn_mulLp2CLM a ha_m M hM ha_bd g] with t hf hg
  simp only [RCLike.inner_apply, conj_trivial]; rw [hf, hg]; ring

/-- Canonical `L^∞(𝕋ⁿ)` multiplier operator on `H^0(𝕋ⁿ)` with `‖M_a‖ ≤ ‖a‖_∞`. -/
def mulL2LpCLM {n : ℕ} (a : Lp ℝ ∞ (torusMeasure n)) :
    SobolevScalar n 0 →L[ℝ] SobolevScalar n 0 :=
  mulL2FunCLM (a : UnitAddTorus (Fin n) → ℝ) (Lp.aestronglyMeasurable a)
    ‖a‖ (norm_nonneg a) (by
      have hdef : ‖a‖ =
          (eLpNormEssSup (a : UnitAddTorus (Fin n) → ℝ) (torusMeasure n)).toReal := by
        rw [Lp.norm_def, eLpNorm_exponent_top]
        exact Lp.aestronglyMeasurable a
      have hlt : eLpNormEssSup (a : UnitAddTorus (Fin n) → ℝ) (torusMeasure n) ≠ ∞ := by
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]; exact Lp.eLpNorm_ne_top a
      filter_upwards [ae_le_eLpNormEssSup (f := (a : UnitAddTorus (Fin n) → ℝ))
        (μ := torusMeasure n)] with t ht
      rw [hdef, ← Real.norm_eq_abs]
      calc ‖(a : UnitAddTorus (Fin n) → ℝ) t‖
          = (‖(a : UnitAddTorus (Fin n) → ℝ) t‖ₑ).toReal := by
            rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
        _ ≤ (eLpNormEssSup (a : UnitAddTorus (Fin n) → ℝ) (torusMeasure n)).toReal :=
            ENNReal.toReal_mono hlt ht)

theorem opNorm_mulL2LpCLM_le {n : ℕ} (a : Lp ℝ ∞ (torusMeasure n)) :
    ‖mulL2LpCLM a‖ ≤ ‖a‖ := opNorm_mulL2FunCLM_le _ _ _ _ _
/-- Canonical measurable fundamental-domain representative of a `ℤⁿ`-periodic function on `𝕋ⁿ`. -/
def periodicToTorusFun {n : ℕ} (a : (Fin n → ℝ) → ℝ) (t : UnitAddTorus (Fin n)) : ℝ :=
  a (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1)

theorem periodicToTorusFun_apply {n : ℕ} {a : (Fin n → ℝ) → ℝ} (ha_per : IsPeriodicZ a)
    (x : Fin n → ℝ) :
    periodicToTorusFun a (torusProj n x) = a x := by
  dsimp only [periodicToTorusFun]
  have hmem : ∀ i : Fin n, ∃ k : ℤ,
      x i = (AddCircle.equivIoc (1 : ℝ) 0 ((x i : UnitAddCircle))).1 + (k : ℝ) := fun i => by
    have heq : (((AddCircle.equivIoc (1 : ℝ) 0 (x i : UnitAddCircle)).1 : ℝ) : UnitAddCircle) =
        (x i : UnitAddCircle) := by
      simp
    have hsub := QuotientAddGroup.eq_iff_sub_mem.mp heq.symm
    rw [AddSubgroup.mem_zmultiples_iff] at hsub
    rcases hsub with ⟨k, hk⟩
    exact ⟨k, by simp only [zsmul_eq_mul, mul_one] at hk; linarith⟩
  choose k hk using hmem
  have hx : x = (fun i => (AddCircle.equivIoc (1 : ℝ) 0 ((x i : UnitAddCircle))).1) +
      fun i => (k i : ℝ) := funext fun i => by simp only [Pi.add_apply]; linarith [hk i]
  conv_rhs => rw [hx]
  exact (ha_per _ k).symm

theorem measurable_periodicToTorusFun {n : ℕ} {a : (Fin n → ℝ) → ℝ} (ha_m : Measurable a) :
    Measurable (periodicToTorusFun a) := by
  refine ha_m.comp (measurable_pi_iff.mpr fun i => ?_)
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))

/-- Bounded multiplication operator on `H^0(𝕋ⁿ)` induced by a bounded measurable `ℤⁿ`-periodic
function `a : ℝⁿ → ℝ`. -/
def mulL2PeriodicCLM {n : ℕ} (a : (Fin n → ℝ) → ℝ) (ha_m : Measurable a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M) :
    SobolevScalar n 0 →L[ℝ] SobolevScalar n 0 :=
  mulL2FunCLM (periodicToTorusFun a) (measurable_periodicToTorusFun ha_m).aestronglyMeasurable
    M hM (Filter.Eventually.of_forall fun _ => ha_bd _)

theorem opNorm_mulL2PeriodicCLM_le {n : ℕ} (a : (Fin n → ℝ) → ℝ) (ha_m : Measurable a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M) :
    ‖mulL2PeriodicCLM a ha_m M hM ha_bd‖ ≤ M := opNorm_mulL2FunCLM_le _ _ _ _ _
/-- Action of `mulL2PeriodicCLM` on Fourier coefficients of a continuous periodic function
`u ∈ H^s` (`s > n / 2`). -/
theorem mulL2PeriodicCLM_coeff_of_sobolev {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s)
    (a : (Fin n → ℝ) → ℝ) (ha_m : Measurable a) (ha_per : IsPeriodicZ a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M)
    (u : SobolevScalar n s) (m : Freq n) :
    (mulL2PeriodicCLM a ha_m M hM ha_bd
        (sobolevEmbed (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) ≤ s) u)).coeff m =
      ∫ x in unitCube n, ((a x * sobolevEval n s u x : ℝ) : ℂ) * torusChar n (-m) x := by
  let u0 := sobolevEmbed (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) ≤ s) u
  let uT : C(UnitAddTorus (Fin n), ℝ) := periodicToTorusCMap (sobolevEval n s u)
    (sobolevEval_contDiff_and_bound (r := 0) (by simpa using hs) u).1.continuous
    (sobolevEval_periodic n s u)
  let uLp : Lp ℝ 2 (torusMeasure n) := ContinuousMap.toLp (E := ℝ) 2 (torusMeasure n) ℝ uT
  have huLp_eq : torusL2Equiv n uLp = u0 := by
    ext k
    rw [torusL2Equiv_coeff, torusFourierCoeff]
    have hcongr : ∫ t, UnitAddTorus.mFourier (-k) t •
        (Complex.ofRealCLM.compLp uLp : UnitAddTorus (Fin n) → ℂ) t ∂(torusMeasure n) =
        ∫ t, UnitAddTorus.mFourier (-k) t • (uT t : ℂ) ∂(torusMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp uLp,
        ContinuousMap.coeFn_toLp (p := 2) (E := ℝ) (𝕜 := ℝ) (torusMeasure n) uT] with t h1 h2
      rw [h1, h2]; rfl
    rw [hcongr]
    change torusFourierCoeff n (fun t => (uT t : ℂ)) k = u0.coeff k
    rw [torusFourierCoeff_periodicToTorus _ _ _ k, periodicFourierCoeff,
      sobolevEval_fourier_coeff hs u k, sobolevEmbed_coeff]
  have hsymm : (torusL2Equiv n).symm u0 = uLp := by
    rw [← huLp_eq, LinearIsometryEquiv.symm_apply_apply]
  have ha_tm : AEStronglyMeasurable (periodicToTorusFun a) (torusMeasure n) :=
    (measurable_periodicToTorusFun ha_m).aestronglyMeasurable
  have ha_tbd : ∀ᵐ t ∂(torusMeasure n), |periodicToTorusFun a t| ≤ M :=
    Filter.Eventually.of_forall fun _ => ha_bd _
  change (torusL2Equiv n
    (mulLp2CLM (periodicToTorusFun a) ha_tm M hM ha_tbd ((torusL2Equiv n).symm u0))).coeff m = _
  rw [hsymm, torusL2Equiv_coeff, torusFourierCoeff]
  have hcongr : ∫ t, UnitAddTorus.mFourier (-m) t •
      (Complex.ofRealCLM.compLp (mulLp2CLM (periodicToTorusFun a) ha_tm M hM ha_tbd uLp) :
        UnitAddTorus (Fin n) → ℂ) t ∂(torusMeasure n) =
      ∫ t, UnitAddTorus.mFourier (-m) t •
        ((periodicToTorusFun a t * uT t : ℝ) : ℂ) ∂(torusMeasure n) := by
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp _,
      coeFn_mulLp2CLM (periodicToTorusFun a) ha_tm M hM ha_tbd uLp,
      ContinuousMap.coeFn_toLp (p := 2) (E := ℝ) (𝕜 := ℝ) (torusMeasure n) uT] with t h1 h2 h3
    rw [h1, h2, h3]; rfl
  rw [hcongr]
  have hmeas_int : Measure.map (torusProj n)
      ((volume : Measure (Fin n → ℝ)).restrict (unitCube n)) = torusMeasure n := by
    have h1d : Measure.map (fun x : ℝ => (x : UnitAddCircle))
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) = (volume : Measure UnitAddCircle) := by
      have h := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
      rw [zero_add] at h; exact h.map_eq
    have h := Measure.pi_map_pi (μ := fun _ : Fin n =>
        (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun _ (x : ℝ) => (x : UnitAddCircle))
      (fun _ => QuotientAddGroup.continuous_mk.aemeasurable)
    rw [unitCube, volume_pi]
    change Measure.map (fun x i => (x i : UnitAddCircle))
        ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
          (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1)) =
      Measure.pi fun _ => volume
    have hpi : (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
          (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1) =
        Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1) := by
      exact Measure.restrict_pi_pi (μ := fun _ : Fin n => (volume : Measure ℝ))
        (s := fun _ : Fin n => Set.Ioc (0 : ℝ) 1)
    rw [hpi, h]; congr 1; funext _; exact h1d
  have hsm_meas : AEStronglyMeasurable
      (fun t => UnitAddTorus.mFourier (-m) t • ((periodicToTorusFun a t * uT t : ℝ) : ℂ))
      (torusMeasure n) :=
    ((UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable).smul
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_periodicToTorusFun ha_m).mul uT.continuous.measurable)).aestronglyMeasurable)
  rw [← hmeas_int] at hsm_meas ⊢
  rw [MeasureTheory.integral_map (torusProj_continuous n).aemeasurable hsm_meas]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x _ => ?_
  rw [mFourier_torusProj, periodicToTorusFun_apply ha_per x, periodicToTorusCMap_apply,
    smul_eq_mul, mul_comm]

/-! ### Exact `H^{s+1}` norm identity -/

/-- Exact `H^{s+1}` norm decomposition: `‖u‖_{H^{s+1}}² = ‖u‖_{H^s}² + ∑_j ‖∂_j u‖_{H^s}²`. -/
theorem norm_succ_sq_eq (n : ℕ) (s : ℝ) (u : SobolevScalar n (s + 1)) :
    ‖u‖ ^ 2 =
      ‖sobolevEmbed (by linarith : s ≤ s + 1) u‖ ^ 2 +
      ∑ j : Fin n, ‖partialDeriv n j s (s + 1) (by linarith) u‖ ^ 2 := by
  rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
  have hterm : ∀ m : Freq n,
      ∑ j : Fin n, (sobolevWeight s m) ^ 2 *
        ‖(partialDeriv n j s (s + 1) (by linarith) u).coeff m‖ ^ 2 =
      (sobolevWeight s m) ^ 2 * ((2 * Real.pi) ^ 2 * freqNormSq m) * ‖u.coeff m‖ ^ 2 := fun m => by
    rw [freqNormSq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_coeff, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsum_j : ∑ j : Fin n, ‖partialDeriv n j s (s + 1) (by linarith) u‖ ^ 2 =
      ∑' m : Freq n,
        (sobolevWeight s m) ^ 2 * ((2 * Real.pi) ^ 2 * freqNormSq m) * ‖u.coeff m‖ ^ 2 := by
    simp_rw [SobolevScalar.norm_sq_eq_tsum]
    rw [← Summable.tsum_finsetSum (fun j _ => SobolevScalar.summable_weighted_norm_sq _)]
    congr 1; ext m; exact hterm m
  have hsumm_j : Summable (fun m : Freq n =>
      (sobolevWeight s m) ^ 2 * ((2 * Real.pi) ^ 2 * freqNormSq m) * ‖u.coeff m‖ ^ 2) :=
    (summable_sum fun j _ => SobolevScalar.summable_weighted_norm_sq
      (partialDeriv n j s (s + 1) (by linarith) u)).congr hterm
  rw [hsum_j, ← Summable.tsum_add (SobolevScalar.summable_weighted_norm_sq _) hsumm_j]
  congr 1; ext m
  rw [sobolevEmbed_coeff, sobolevWeight_sq, sobolevWeight_sq]
  have hsplit : (freqBracketSq m) ^ (s + 1) = (freqBracketSq m) ^ s * freqBracketSq m := by
    rw [Real.rpow_add (freqBracketSq_pos m), Real.rpow_one]
  rw [hsplit, freqBracketSq]; ring

/-! ### Periodic Lipschitz (`W^{1,∞}`) multipliers on `H^1(𝕋ⁿ)` -/

/-- Everywhere-bounded measurable weak directional derivative of a periodic Lipschitz function,
defined via `EReal` `Filter.limsup` of forward difference quotients. -/
def lipWeakDeriv {n : ℕ} (a : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  (Filter.limsup
    (fun k : ℕ =>
      ((((k + 1 : ℝ) * (a (x + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ)) - a x)) : ℝ) : EReal))
    atTop).toReal

theorem measurable_lipWeakDeriv {n : ℕ} {a : (Fin n → ℝ) → ℝ} (ha : Measurable a) (j : Fin n) :
    Measurable (lipWeakDeriv a j) := by
  refine Measurable.ereal_toReal ?_
  have hterm : ∀ k : ℕ, Measurable (fun x : Fin n → ℝ =>
      ((((k + 1 : ℝ) * (a (x + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ)) - a x)) : ℝ) : EReal)) :=
    fun k => continuous_coe_real_ereal.measurable.comp
      (measurable_const.mul ((ha.comp (measurable_id.add measurable_const)).sub ha))
  exact Measurable.limsup hterm

theorem isPeriodicZ_lipWeakDeriv {n : ℕ} {a : (Fin n → ℝ) → ℝ} (ha_per : IsPeriodicZ a)
    (j : Fin n) : IsPeriodicZ (lipWeakDeriv a j) := by
  intro x m
  dsimp only [lipWeakDeriv]
  congr 2; ext k
  have h1 : x + (fun i => (m i : ℝ)) + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ) =
      (x + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ)) + fun i => (m i : ℝ) := by abel
  rw [h1, ha_per, ha_per]

theorem abs_lipWeakDeriv_le {n : ℕ} {a : (Fin n → ℝ) → ℝ} {K : NNReal}
    (ha_lip : LipschitzWith K a) (j : Fin n) (x : Fin n → ℝ) :
    |lipWeakDeriv a j x| ≤ (K : ℝ) := by
  let q : ℕ → ℝ := fun k => (k + 1 : ℝ) * (a (x + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ)) - a x)
  have hq_bd : ∀ k : ℕ, |q k| ≤ (K : ℝ) := fun k => by
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hd := ha_lip.dist_le_mul (x + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ)) x
    have hnorm : dist (x + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ)) x = (k + 1 : ℝ)⁻¹ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      have hs : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
        refine le_antisymm
          ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by by_cases hi : i = j <;> simp [hi])
          (by simpa using norm_le_pi_norm (Pi.single j (1 : ℝ) : Fin n → ℝ) j)
      rw [hs, mul_one]
    rw [Real.dist_eq, hnorm] at hd
    calc |q k| = (k + 1 : ℝ) * |a (x + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ)) - a x| := by
          dsimp only [q]; rw [abs_mul, abs_of_pos hk_pos]
      _ ≤ (k + 1 : ℝ) * ((K : ℝ) * (k + 1 : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hd hk_pos.le
      _ = (K : ℝ) := by field_simp [hk_pos.ne']
  have hle_top : Filter.limsup (fun k : ℕ => (q k : EReal)) atTop ≤ ((K : ℝ) : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun k =>
      EReal.coe_le_coe_iff.mpr (le_abs_self _ |>.trans (hq_bd k)))
  have hge_bot : ((-(K : ℝ) : ℝ) : EReal) ≤ Filter.limsup (fun k : ℕ => (q k : EReal)) atTop :=
    Filter.le_limsup_of_frequently_le
      ((Filter.Eventually.of_forall fun k =>
        EReal.coe_le_coe_iff.mpr (by linarith [neg_abs_le (q k), hq_bd k])).frequently)
      (by isBoundedDefault)
  have hfin : (Filter.limsup (fun k : ℕ => (q k : EReal)) atTop) =
      ((Filter.limsup (fun k : ℕ => (q k : EReal)) atTop).toReal : EReal) :=
    (EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hle_top (EReal.coe_lt_top _)))
      (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hge_bot))).symm
  rw [hfin, EReal.coe_le_coe_iff] at hle_top hge_bot
  exact abs_le.mpr ⟨hge_bot, hle_top⟩

theorem lipWeakDeriv_eq_deriv_of_differentiableAt {n : ℕ} {a : (Fin n → ℝ) → ℝ}
    (j : Fin n) (x : Fin n → ℝ)
    (hd : DifferentiableAt ℝ (fun t : ℝ => a (x + t • Pi.single j (1 : ℝ))) 0) :
    lipWeakDeriv a j x = deriv (fun t : ℝ => a (x + t • Pi.single j (1 : ℝ))) 0 := by
  let g : ℝ → ℝ := fun t => a (x + t • Pi.single j (1 : ℝ))
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
    have h := hd.hasDerivAt.tendsto_slope_zero_right
    simpa [smul_eq_mul, g] using h
  have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Filter.Eventually.of_forall fun k => inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))
  have hseq : Tendsto (fun k : ℕ =>
      (k + 1 : ℝ) * (a (x + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ)) - a x))
      atTop (𝓝 (deriv g 0)) := by
    have h := hslope.comp hinv
    refine h.congr fun k => ?_
    simp [g]
  have hE : Tendsto (fun k : ℕ =>
      ((((k + 1 : ℝ) * (a (x + ((k + 1 : ℝ)⁻¹) • Pi.single j (1 : ℝ)) - a x)) : ℝ) : EReal))
      atTop (𝓝 ((deriv g 0 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hseq
  dsimp only [lipWeakDeriv]
  rw [hE.limsup_eq, EReal.toReal_coe]

/-- Weak 1D integration by parts for a periodic Lipschitz function times a periodic `C^1` function
against `exp(-2π i k t)`. -/
theorem interval_ibp_lip_periodic_char (g h : ℝ → ℝ) {K : NNReal}
    (hg_lip : LipschitzWith K g) (hg_per : g 1 = g 0)
    (hh_cd : ContDiff ℝ (1 : ℕ) h) (hh_per : h 1 = h 0) (k : ℤ) :
    ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I *
      (∫ t in (0 : ℝ)..1, ((g t * h t : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))) =
    ∫ t in (0 : ℝ)..1, ((deriv g t * h t + g t * deriv h t : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) := by
  let f : ℝ → ℝ := fun t => g t * h t
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    (hg_lip.lipschitzOnWith (s := Set.uIcc 0 1)).absolutelyContinuousOnInterval
  have hh_lip : ∃ L : NNReal, LipschitzOnWith L h (Set.uIcc 0 1) := by
    obtain ⟨L, hL⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hh_cd.continuous_deriv le_rfl).continuousOn
    refine ⟨Real.toNNReal (max L 0), ?_⟩
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun t _ => hh_cd.differentiable (by simp) t)
      (fun t ht => ?_) (convex_uIcc 0 1)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right L 0)]
    exact (hL t ht).trans (le_max_left _ _)
  obtain ⟨Lh, hh_l⟩ := hh_lip
  have hh_ac : AbsolutelyContinuousOnInterval h 0 1 := hh_l.absolutelyContinuousOnInterval
  have hf_ac : AbsolutelyContinuousOnInterval f 0 1 := hg_ac.mul hh_ac
  have hcos_ac : AbsolutelyContinuousOnInterval
      (fun t => Real.cos (2 * Real.pi * (k : ℝ) * t)) 0 1 := by
    have hlin : LipschitzWith (Real.toNNReal |2 * Real.pi * (k : ℝ)|)
        (fun t : ℝ => 2 * Real.pi * (k : ℝ) * t) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_toNNReal _ (abs_nonneg _)]
    have hlip := Real.lipschitzWith_cos.comp hlin
    exact (hlip.lipschitzOnWith (s := Set.uIcc 0 1)).absolutelyContinuousOnInterval
  have hsin_ac : AbsolutelyContinuousOnInterval
      (fun t => -Real.sin (2 * Real.pi * (k : ℝ) * t)) 0 1 := by
    have hlin : LipschitzWith (Real.toNNReal |2 * Real.pi * (k : ℝ)|)
        (fun t : ℝ => 2 * Real.pi * (k : ℝ) * t) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_toNNReal _ (abs_nonneg _)]
    have hlip := (Real.lipschitzWith_sin.comp hlin).neg
    exact (hlip.lipschitzOnWith (s := Set.uIcc 0 1)).absolutelyContinuousOnInterval
  have hderiv_cos : ∀ t : ℝ, deriv (fun s => Real.cos (2 * Real.pi * (k : ℝ) * s)) t =
      -(2 * Real.pi * (k : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * t) := fun t => by
    have h : HasDerivAt (fun s => Real.cos (2 * Real.pi * (k : ℝ) * s))
        (-Real.sin (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ) * 1)) t :=
      (Real.hasDerivAt_cos (2 * Real.pi * (k : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ)))
    rw [h.deriv]; ring
  have hderiv_sin : ∀ t : ℝ, deriv (fun s => -Real.sin (2 * Real.pi * (k : ℝ) * s)) t =
      -(2 * Real.pi * (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * t) := fun t => by
    have h : HasDerivAt (fun s => -Real.sin (2 * Real.pi * (k : ℝ) * s))
        (-(Real.cos (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ) * 1))) t :=
      ((Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ)))).neg
    rw [h.deriv]; ring
  have hre_ibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hf_ac hcos_ac
  have him_ibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hf_ac hsin_ac
  have hcos1 : Real.cos (2 * Real.pi * (k : ℝ) * 1) = Real.cos (2 * Real.pi * (k : ℝ) * 0) := by
    rw [mul_one, mul_zero, Real.cos_zero]
    have h := Real.cos_int_mul_two_pi k
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hsin1 : Real.sin (2 * Real.pi * (k : ℝ) * 1) = Real.sin (2 * Real.pi * (k : ℝ) * 0) := by
    rw [mul_one, mul_zero, Real.sin_zero]
    have h := Real.sin_int_mul_pi (2 * k)
    simpa [Int.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h
  have hf_per : f 1 = f 0 := by simp [f, hg_per, hh_per]
  rw [hf_per, hcos1, sub_self, zero_sub] at hre_ibp
  rw [hf_per, hsin1, sub_self, zero_sub] at him_ibp
  simp_rw [hderiv_cos] at hre_ibp
  simp_rw [hderiv_sin] at him_ibp
  have hf_deriv : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 →
      deriv f t = deriv g t * h t + g t * deriv h t := by
    filter_upwards [hg_ac.ae_differentiableAt] with t hgt ht
    have h1 := (hgt (Set.uIoc_subset_uIcc ht)).hasDerivAt
    have h2 := (hh_cd.differentiable (by simp) t).hasDerivAt
    exact (h1.mul h2).deriv
  have h_re_eq :
      -(2 * Real.pi * (k : ℝ)) * ∫ t in (0 : ℝ)..1, f t * (-Real.sin (2 * Real.pi * (k : ℝ) * t)) =
      ∫ t in (0 : ℝ)..1, (deriv g t * h t + g t * deriv h t) *
        Real.cos (2 * Real.pi * (k : ℝ) * t) := by
    have h_l : ∫ t in (0 : ℝ)..1, f t * (-(2 * Real.pi * (k : ℝ)) *
        Real.sin (2 * Real.pi * (k : ℝ) * t)) =
        (2 * Real.pi * (k : ℝ)) * ∫ t in (0 : ℝ)..1,
          f t * (-Real.sin (2 * Real.pi * (k : ℝ) * t)) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    have h_r : ∫ t in (0 : ℝ)..1, deriv f t * Real.cos (2 * Real.pi * (k : ℝ) * t) =
        ∫ t in (0 : ℝ)..1, (deriv g t * h t + g t * deriv h t) *
          Real.cos (2 * Real.pi * (k : ℝ) * t) :=
      intervalIntegral.integral_congr_ae (hf_deriv.mono fun t ht htm => by rw [ht htm])
    linarith
  have h_im_eq :
      (2 * Real.pi * (k : ℝ)) * ∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * (k : ℝ) * t) =
      ∫ t in (0 : ℝ)..1, (deriv g t * h t + g t * deriv h t) *
        (-Real.sin (2 * Real.pi * (k : ℝ) * t)) := by
    have h_l : ∫ t in (0 : ℝ)..1, f t * (-(2 * Real.pi * (k : ℝ)) *
        Real.cos (2 * Real.pi * (k : ℝ) * t)) =
        -(2 * Real.pi * (k : ℝ)) * ∫ t in (0 : ℝ)..1,
          f t * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    have h_r : ∫ t in (0 : ℝ)..1, deriv f t * (-Real.sin (2 * Real.pi * (k : ℝ) * t)) =
        ∫ t in (0 : ℝ)..1, (deriv g t * h t + g t * deriv h t) *
          (-Real.sin (2 * Real.pi * (k : ℝ) * t)) :=
      intervalIntegral.integral_congr_ae (hf_deriv.mono fun t ht htm => by rw [ht htm])
    linarith
  have hexp : ∀ t : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      ((Real.cos (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) +
        ((-Real.sin (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I := fun t => by
    rw [show -(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I from by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
  simp_rw [hexp]
  have hcos_c : Continuous (fun t => Real.cos (2 * Real.pi * (k : ℝ) * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_c : Continuous (fun t => -Real.sin (2 * Real.pi * (k : ℝ) * t)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg
  have hf_int : IntervalIntegrable f volume 0 1 := hf_ac.continuousOn.intervalIntegrable
  have hdf_int : IntervalIntegrable (fun t => deriv g t * h t + g t * deriv h t) volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine (intervalIntegrable_iff.mp hf_ac.intervalIntegrable_deriv).congr ?_
    change ∀ᵐ t ∂(volume.restrict (Set.uIoc 0 1)), deriv f t = deriv g t * h t + g t * deriv h t
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact hf_deriv
  have hsplit_int : ∀ (φ : ℝ → ℝ), IntervalIntegrable φ volume 0 1 →
      ∫ t in (0 : ℝ)..1, (φ t : ℂ) *
        (((Real.cos (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) +
          ((-Real.sin (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
      ((∫ t in (0 : ℝ)..1, φ t * Real.cos (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) +
        ((∫ t in (0 : ℝ)..1, φ t * (-Real.sin (2 * Real.pi * (k : ℝ) * t)) : ℝ) : ℂ) *
          Complex.I := fun φ hφ => by
    have heq : (fun t => (φ t : ℂ) *
        (((Real.cos (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) +
          ((-Real.sin (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I)) =
      fun t => ((φ t * Real.cos (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) +
        ((φ t * (-Real.sin (2 * Real.pi * (k : ℝ) * t)) : ℝ) : ℂ) * Complex.I := by
      ext t; push_cast; ring
    have hc_r := hφ.mul_continuousOn hcos_c.continuousOn
    have hs_r := hφ.mul_continuousOn hsin_c.continuousOn
    have hc_int : IntervalIntegrable
        (fun t => ((φ t * Real.cos (2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ)) volume 0 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hc_r.1, Complex.ofRealCLM.integrable_comp hc_r.2⟩
    have hs_int : IntervalIntegrable
        (fun t => ((φ t * (-Real.sin (2 * Real.pi * (k : ℝ) * t)) : ℝ) : ℂ)) volume 0 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hs_r.1, Complex.ofRealCLM.integrable_comp hs_r.2⟩
    rw [heq, intervalIntegral.integral_add hc_int (hs_int.mul_const _),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  rw [hsplit_int f hf_int, hsplit_int _ hdf_int]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero,
      add_zero, zero_sub, zero_add]
    linarith [h_re_eq]
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero,
      add_zero, zero_add]
    exact h_im_eq

/-- Weak Leibniz rule on Fourier coefficients for a periodic `K`-Lipschitz multiplier `a`
and any `u ∈ H¹(𝕋ⁿ)`. -/
theorem lip_leibniz_coeff {n : ℕ} (a : (Fin n → ℝ) → ℝ) {K : NNReal}
    (ha_lip : LipschitzWith K a) (ha_per : IsPeriodicZ a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M)
    (u : SobolevScalar n 1) (j : Fin n) (m : Freq n) :
    ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I *
      (mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff m =
    (mulL2PeriodicCLM (lipWeakDeriv a j)
        (measurable_lipWeakDeriv ha_lip.continuous.measurable j)
        (K : ℝ) K.coe_nonneg (abs_lipWeakDeriv_le ha_lip j)
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) +
      mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
        (partialDeriv n j 0 1 (by norm_num) u)).coeff m := by
  let Ma := mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
  let Mda := mulL2PeriodicCLM (lipWeakDeriv a j)
    (measurable_lipWeakDeriv ha_lip.continuous.measurable j)
    (K : ℝ) K.coe_nonneg (abs_lipWeakDeriv_le ha_lip j)
  -- Prove on finite Fourier truncations (which are smooth periodic), then pass to limit
  have hsmooth_rule : ∀ (h : SmoothPeriodic n),
      ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I *
        (Ma (smoothToSobolev n 0 h)).coeff m =
      (Mda (smoothToSobolev n 0 h) +
        Ma (smoothToSobolev n 0 (SmoothPeriodic.partialDeriv n j h))).coeff m := by
    intro h
    cases n with
    | zero => exact j.elim0
    | succ k =>
      have hlift : ∀ (b : (Fin (k + 1) → ℝ) → ℝ) (hb_m : Measurable b) (hb_p : IsPeriodicZ b)
          (Mb : ℝ) (hMb : 0 ≤ Mb) (hbbd : ∀ x, |b x| ≤ Mb) (g : SmoothPeriodic (k + 1)),
          (mulL2PeriodicCLM b hb_m Mb hMb hbbd (smoothToSobolev (k + 1) 0 g)).coeff m =
            ∫ x in unitCube (k + 1), ((b x * g x : ℝ) : ℂ) * torusChar (k + 1) (-m) x := by
        intro b hb_m hb_p Mb hMb hbbd g
        have h1 := mulL2PeriodicCLM_coeff_of_sobolev (s := ((k + 1 : ℕ) : ℝ) / 2 + 1)
          (by linarith) b hb_m hb_p Mb hMb hbbd (smoothToSobolev (k + 1) _ g) m
        have heq_e : sobolevEmbed (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 + 1)
            (smoothToSobolev (k + 1) _ g) = smoothToSobolev (k + 1) 0 g := by
          ext r; simp [sobolevEmbed_coeff]
        rw [heq_e] at h1
        rw [h1]
        refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
          fun x _ => ?_
        rw [sobolevEval_smoothToSobolev (by linarith) g x]
      rw [hlift a ha_lip.continuous.measurable ha_per M hM ha_bd h,
        SobolevScalar.add_coeff,
        hlift (lipWeakDeriv a j) _ (isPeriodicZ_lipWeakDeriv ha_per j) (K : ℝ) K.coe_nonneg
          (abs_lipWeakDeriv_le ha_lip j) h,
        hlift a ha_lip.continuous.measurable ha_per M hM ha_bd
          (SmoothPeriodic.partialDeriv (k + 1) j h)]
      have hins_cont : Continuous (fun p : ℝ × (Fin k → ℝ) =>
          j.insertNth (α := fun _ => ℝ) p.1 p.2) := by
        refine continuous_pi fun i => ?_
        by_cases hi : i = j
        · subst i; simp_rw [Fin.insertNth_apply_same]; exact continuous_fst
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          simp_rw [Fin.insertNth_apply_succAbove]
          exact (continuous_apply r).comp continuous_snd
      have hfub : ∀ (φ : (Fin (k + 1) → ℝ) → ℝ) (hφ_m : Measurable φ) (B : ℝ)
          (hB : ∀ x, |φ x| ≤ B),
          ∫ x in unitCube (k + 1), (φ x : ℂ) * torusChar (k + 1) (-m) x =
            ∫ y in Set.pi Set.univ (fun _ : Fin k => Set.Ioc (0 : ℝ) 1),
              ∫ t in (0 : ℝ)..1,
                (φ (j.insertNth (α := fun _ => ℝ) t y) : ℂ) *
                  torusChar (k + 1) (-m) (j.insertNth (α := fun _ => ℝ) t y) := by
        intro φ hφ_m B hB
        let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j).symm
        have hmp : MeasurePreserving e
            ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ)))
            (volume : Measure (Fin (k + 1) → ℝ)) :=
          (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j).symm
        have he_eq : ∀ p : ℝ × (Fin k → ℝ), e p = j.insertNth (α := fun _ => ℝ) p.1 p.2 :=
          fun _ => rfl
        have hpre : e ⁻¹' unitCube (k + 1) =
            Set.Ioc (0 : ℝ) 1 ×ˢ Set.pi Set.univ (fun _ : Fin k => Set.Ioc (0 : ℝ) 1) := by
          ext ⟨t, y⟩
          simp only [Set.mem_preimage, unitCube, Set.mem_pi, Set.mem_univ, forall_true_left,
            Set.mem_prod, he_eq]
          refine ⟨fun h => ⟨by simpa using h j, fun r => by simpa using h (j.succAbove r)⟩, ?_⟩
          rintro ⟨ht, hy⟩ i
          by_cases hi : i = j
          · subst i; simpa [Fin.insertNth_apply_same] using ht
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
            simpa [Fin.insertNth_apply_succAbove] using hy r
        rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
        have hint : Integrable
            (fun p : ℝ × (Fin k → ℝ) => (φ (e p) : ℂ) * torusChar (k + 1) (-m) (e p))
            (((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)).prod
              ((volume : Measure (Fin k → ℝ)).restrict
                (Set.pi Set.univ fun _ : Fin k => Set.Ioc (0 : ℝ) 1))) := by
          have : IsFiniteMeasure (((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)).prod
              ((volume : Measure (Fin k → ℝ)).restrict
                (Set.pi Set.univ fun _ : Fin k => Set.Ioc (0 : ℝ) 1))) := by
            constructor
            rw [← Set.univ_prod_univ, Measure.prod_prod]
            simp [Real.volume_pi_Ioc]
          refine Integrable.mono' (integrable_const (max B 0)) ?_
            (Filter.Eventually.of_forall fun p => ?_)
          · exact (Complex.continuous_ofReal.measurable.comp (hφ_m.comp e.measurable) |>.mul
              ((contDiff_torusChar (k + 1) (-m)).continuous.measurable.comp e.measurable))
              |>.aestronglyMeasurable
          · rw [norm_mul, norm_torusChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact (hB (e p)).trans (le_max_left _ _)
        rw [← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint]
        refine setIntegral_congr_fun
          (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun y _ => ?_
        rw [intervalIntegral.integral_of_le zero_le_one]; rfl
      obtain ⟨Mh, hMh_nn, hMh⟩ := h.exists_bound
      obtain ⟨Mdh, hMdh_nn, hMdh⟩ := (SmoothPeriodic.partialDeriv (k + 1) j h).exists_bound
      have h_add :
          (∫ x in unitCube (k + 1),
              ((lipWeakDeriv a j x * h x : ℝ) : ℂ) * torusChar (k + 1) (-m) x) +
            (∫ x in unitCube (k + 1),
              ((a x * SmoothPeriodic.partialDeriv (k + 1) j h x : ℝ) : ℂ) *
                torusChar (k + 1) (-m) x) =
          ∫ x in unitCube (k + 1),
            ((lipWeakDeriv a j x * h x +
              a x * SmoothPeriodic.partialDeriv (k + 1) j h x : ℝ) : ℂ) *
              torusChar (k + 1) (-m) x := by
        have : IsFiniteMeasure ((volume : Measure (Fin (k + 1) → ℝ)).restrict
            (unitCube (k + 1))) :=
          ⟨by rw [Measure.restrict_apply_univ, unitCube, Real.volume_pi_Ioc]; simp⟩
        refine (integral_add ?_ ?_).symm.trans (by congr 1; ext x; push_cast; ring)
        · refine Integrable.mono' (integrable_const ((K : ℝ) * Mh)) ?_
            (Filter.Eventually.of_forall fun x => ?_)
          · exact (Complex.continuous_ofReal.measurable.comp
              ((measurable_lipWeakDeriv ha_lip.continuous.measurable j).mul
                h.continuous.measurable) |>.mul
              (contDiff_torusChar (k + 1) (-m)).continuous.measurable).aestronglyMeasurable
          · rw [norm_mul, norm_torusChar, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (abs_lipWeakDeriv_le ha_lip j x) (hMh x) (abs_nonneg _) K.coe_nonneg
        · refine Integrable.mono' (integrable_const (M * Mdh)) ?_
            (Filter.Eventually.of_forall fun x => ?_)
          · exact (Complex.continuous_ofReal.measurable.comp
              (ha_lip.continuous.measurable.mul
                (SmoothPeriodic.partialDeriv (k + 1) j h).continuous.measurable) |>.mul
              (contDiff_torusChar (k + 1) (-m)).continuous.measurable).aestronglyMeasurable
          · rw [norm_mul, norm_torusChar, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (ha_bd x) (hMdh x) (abs_nonneg _) hM
      rw [h_add,
        hfub (fun x => a x * h x) (ha_lip.continuous.measurable.mul h.continuous.measurable)
          (M * Mh) (fun x => by
            rw [abs_mul]; exact mul_le_mul (ha_bd x) (hMh x) (abs_nonneg _) hM),
        hfub (fun x => lipWeakDeriv a j x * h x +
            a x * SmoothPeriodic.partialDeriv (k + 1) j h x)
          (((measurable_lipWeakDeriv ha_lip.continuous.measurable j).mul
              h.continuous.measurable).add
            (ha_lip.continuous.measurable.mul
              (SmoothPeriodic.partialDeriv (k + 1) j h).continuous.measurable))
          ((K : ℝ) * Mh + M * Mdh) (fun x => by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul (abs_lipWeakDeriv_le ha_lip j x) (hMh x)
                (abs_nonneg _) K.coe_nonneg
            · rw [abs_mul]; exact mul_le_mul (ha_bd x) (hMdh x) (abs_nonneg _) hM),
        ← integral_const_mul]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
        fun y _ => ?_
      let g : ℝ → ℝ := fun t => a (j.insertNth (α := fun _ => ℝ) t y)
      let h1 : ℝ → ℝ := fun t => h (j.insertNth (α := fun _ => ℝ) t y)
      have hvec_shift : ∀ (t s : ℝ),
          j.insertNth (α := fun _ => ℝ) t y + s • Pi.single j (1 : ℝ) =
            j.insertNth (α := fun _ => ℝ) (t + s) y := fun t s => by
        ext i
        by_cases hi : i = j
        · subst i; simp [Fin.insertNth_apply_same]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
      have hg_lip : LipschitzWith K g := by
        have hins_lip : LipschitzWith 1 (fun t : ℝ => j.insertNth (α := fun _ => ℝ) t y) :=
          LipschitzWith.of_dist_le_mul fun t₁ t₂ => by
            rw [dist_eq_norm, NNReal.coe_one, one_mul, Real.dist_eq]
            have hle : ∀ i : Fin (k + 1),
                ‖j.insertNth (α := fun _ => ℝ) t₁ y i -
                  j.insertNth (α := fun _ => ℝ) t₂ y i‖ ≤ |t₁ - t₂| := fun i => by
              by_cases hi : i = j
              · subst i; simp [Fin.insertNth_apply_same]
              · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
                simp [Fin.insertNth_apply_succAbove]
            exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr hle
        have hcomp : LipschitzWith K (a ∘ fun t : ℝ => j.insertNth (α := fun _ => ℝ) t y) := by
          simpa only [mul_one] using ha_lip.comp hins_lip
        exact hcomp
      have hg_per : g 1 = g 0 := by
        dsimp only [g]
        have hvec : j.insertNth (α := fun _ => ℝ) (1 : ℝ) y =
            j.insertNth (α := fun _ => ℝ) (0 : ℝ) y +
              fun i => ((Pi.single j (1 : ℤ) : Freq (k + 1)) i : ℝ) := by
          ext i
          by_cases hi : i = j
          · subst i; simp [Fin.insertNth_apply_same]
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
            simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
        rw [hvec, ha_per]
      have hh1_cd : ContDiff ℝ (1 : ℕ) h1 := by
        have hins : ContDiff ℝ (1 : ℕ) (fun t : ℝ => j.insertNth (α := fun _ => ℝ) t y) := by
          refine contDiff_pi.mpr fun i => ?_
          by_cases hi : i = j
          · subst i; simp_rw [Fin.insertNth_apply_same]; exact contDiff_id
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
            simp_rw [Fin.insertNth_apply_succAbove]; exact contDiff_const
        exact (h.smooth.of_le (by simp)).comp hins
      have hh1_per : h1 1 = h1 0 := by
        dsimp only [h1]
        have hvec : j.insertNth (α := fun _ => ℝ) (1 : ℝ) y =
            j.insertNth (α := fun _ => ℝ) (0 : ℝ) y +
              fun i => ((Pi.single j (1 : ℤ) : Freq (k + 1)) i : ℝ) := by
          ext i
          by_cases hi : i = j
          · subst i; simp [Fin.insertNth_apply_same]
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
            simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
        rw [hvec, h.periodic]
      have hh1_deriv : ∀ t : ℝ,
          deriv h1 t =
            SmoothPeriodic.partialDeriv (k + 1) j h (j.insertNth (α := fun _ => ℝ) t y) := by
        intro t
        have hins_d : HasDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y)
            (Pi.single j (1 : ℝ)) t := by
          let L : ℝ →L[ℝ] (Fin (k + 1) → ℝ) :=
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single j (1 : ℝ))
          have hf : HasFDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y)
              (ContinuousLinearMap.pi fun i => if i = j then (1 : ℝ →L[ℝ] ℝ) else 0) t :=
            hasFDerivAt_pi.mpr fun i => by
              by_cases hi : i = j
              · subst i; rw [ite_eq_left rfl]; simp_rw [Fin.insertNth_apply_same]
                exact hasFDerivAt_id t
              · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
                rw [ite_eq_right (Fin.succAbove_ne j r)]
                simp_rw [Fin.insertNth_apply_succAbove]; exact hasFDerivAt_const (y r) t
          have hf' : HasFDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y) L t :=
            hf.congr_fderiv (ContinuousLinearMap.ext fun r => funext fun i => by
              simp only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Pi.smul_apply,
                Pi.single_apply, smul_eq_mul, ContinuousLinearMap.pi_apply]
              split_ifs <;> simp)
          simpa [L, ContinuousLinearMap.smulRight_apply] using hf'.hasDerivAt
        exact ((h.smooth.differentiable (by simp)
          (j.insertNth (α := fun _ => ℝ) t y)).hasFDerivAt.comp_hasDerivAt t hins_d).deriv
      have hsplit : ∀ t : ℝ, torusChar (k + 1) (-m) (j.insertNth (α := fun _ => ℝ) t y) =
          Complex.exp (-(2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ))) *
          ∏ r : Fin k,
            Complex.exp (-(2 * Real.pi * Complex.I * (m (j.succAbove r) : ℂ) * (y r : ℂ))) := by
        intro t; rw [torusChar_eq_prod, Fin.prod_univ_succAbove _ j]
        congr 1
        · simp [Fin.insertNth_apply_same]
        · refine Finset.prod_congr rfl fun r _ => by simp [Fin.insertNth_apply_succAbove]
      have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
        (hg_lip.lipschitzOnWith (s := Set.uIcc 0 1)).absolutelyContinuousOnInterval
      have hda_ae : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 →
          lipWeakDeriv a j (j.insertNth (α := fun _ => ℝ) t y) = deriv g t := by
        filter_upwards [hg_ac.ae_differentiableAt] with t hgt htm
        have htd := hgt (Set.uIoc_subset_uIcc htm)
        have heq_f : (fun s : ℝ => a (j.insertNth (α := fun _ => ℝ) t y +
            s • Pi.single j (1 : ℝ))) = fun s => g (t + s) := by
          ext s; dsimp only [g]; rw [hvec_shift]
        have hd0 : DifferentiableAt ℝ (fun s => g (t + s)) 0 :=
          (show DifferentiableAt ℝ g (t + 0) by simpa using htd).comp 0
            (differentiableAt_const t |>.add differentiableAt_id)
        rw [lipWeakDeriv_eq_deriv_of_differentiableAt j _ (heq_f ▸ hd0)]
        simp_rw [heq_f]
        have h1 : HasDerivAt (fun s => g (t + s)) (deriv g t) 0 := by
          have hg0 : HasDerivAt g (deriv g t) (t + 0) := by simpa using htd.hasDerivAt
          have ht0 : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
          change HasDerivAt (g ∘ fun s => t + s) (deriv g t) 0
          simpa [mul_one] using hg0.comp 0 ht0
        simpa [Function.comp_def] using h1.deriv
      simp_rw [hsplit, ← mul_assoc]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, ← mul_assoc]
      congr 1
      have h1d := interval_ibp_lip_periodic_char g h1 hg_lip hg_per hh1_cd hh1_per (m j)
      rw [h1d]
      refine intervalIntegral.integral_congr_ae (hda_ae.mono fun t ht htm => ?_)
      rw [← ht htm, hh1_deriv t]
  -- Extend from finite Fourier truncations to all `u ∈ H¹`
  let trunc : ℕ → SmoothPeriodic n := fun N =>
    { toFun := sobolevEval n ((n : ℝ) / 2 + 1) (fourierTrunc ((n : ℝ) / 2 + 1) 1 N u)
      smooth := by
        rw [contDiff_infty]
        intro r
        have heq_t : sobolevEval n ((n : ℝ) / 2 + 1)
            (fourierTrunc ((n : ℝ) / 2 + 1) 1 N u) =
          sobolevEval n ((r : ℝ) + (n : ℝ) / 2 + 1)
            (fourierTrunc ((r : ℝ) + (n : ℝ) / 2 + 1) 1 N u) := by
          ext x; simp [sobolevEval, fourierTrunc_coeff]
        rw [heq_t]
        exact (sobolevEval_contDiff_and_bound (r := r) (by linarith) _).1
      periodic := sobolevEval_periodic n _ _ }
  have htrunc_eq : ∀ N : ℕ,
      smoothToSobolev n 0 (trunc N) =
        sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (fourierTrunc 1 1 N u) := fun N => by
    ext r
    rw [smoothToSobolev_coeff, periodicFourierCoeff, sobolevEval_fourier_coeff (by linarith),
      fourierTrunc_coeff, sobolevEmbed_coeff, fourierTrunc_coeff]
  have htrunc_d : ∀ N : ℕ,
      smoothToSobolev n 0 (SmoothPeriodic.partialDeriv n j (trunc N)) =
        partialDeriv n j 0 1 (by norm_num) (fourierTrunc 1 1 N u) := fun N => by
    ext r
    rw [smoothToSobolev_coeff, ← periodicFourierCoeff_partialDeriv,
      ← smoothToSobolev_coeff n 0 (trunc N) r, htrunc_eq N, partialDeriv_coeff,
      sobolevEmbed_coeff]
  have hsmooth_eval : ∀ {w : ℕ → SobolevScalar n 0} {w0 : SobolevScalar n 0},
      Tendsto w atTop (𝓝 w0) → Tendsto (fun N => (w N).coeff m) atTop (𝓝 (w0.coeff m)) := by
    intro w w0 hw
    rw [Metric.tendsto_atTop] at hw ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hw ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hlt := hN k hk
    have hle : ‖(w k - w0).coeff m‖ ≤ ‖w k - w0‖ := by
      have hsq : ‖(w k - w0).coeff m‖ ^ 2 ≤ ‖w k - w0‖ ^ 2 := by
        rw [SobolevScalar.norm_sq_eq_tsum]
        have hs := (SobolevScalar.summable_weighted_norm_sq (w k - w0)).le_tsum m
          (fun _ _ => by positivity)
        simpa [sobolevWeight_zero] using hs
      nlinarith [norm_nonneg ((w k - w0).coeff m), norm_nonneg (w k - w0)]
    rw [dist_eq_norm] at hlt ⊢
    exact lt_of_le_of_lt hle hlt
  have hlhs_tend : Tendsto (fun N =>
      ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I *
        (Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (fourierTrunc 1 1 N u))).coeff m)
      atTop (𝓝 (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I *
        (Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff m)) :=
    (hsmooth_eval (((Ma.comp (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1))).continuous.tendsto u).comp
      (fourierTrunc_tendsto_self 1 u))).const_mul _
  have hrhs_tend : Tendsto (fun N =>
      (Mda (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (fourierTrunc 1 1 N u)) +
        Ma (partialDeriv n j 0 1 (by norm_num) (fourierTrunc 1 1 N u))).coeff m)
      atTop (𝓝 ((Mda (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) +
        Ma (partialDeriv n j 0 1 (by norm_num) u)).coeff m)) := by
    let L : SobolevScalar n 1 →L[ℝ] SobolevScalar n 0 :=
      Mda.comp (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)) +
        Ma.comp (partialDeriv n j 0 1 (by norm_num))
    exact hsmooth_eval ((L.continuous.tendsto u).comp (fourierTrunc_tendsto_self 1 u))
  have hagree : ∀ N : ℕ,
      ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I *
        (Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (fourierTrunc 1 1 N u))).coeff m =
      (Mda (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (fourierTrunc 1 1 N u)) +
        Ma (partialDeriv n j 0 1 (by norm_num) (fourierTrunc 1 1 N u))).coeff m := fun N => by
    have h := hsmooth_rule (trunc N)
    rw [htrunc_eq N, htrunc_d N] at h
    exact h
  exact tendsto_nhds_unique (hlhs_tend.congr hagree) hrhs_tend

theorem mulLipH1_norm_bound {n : ℕ} (a : (Fin n → ℝ) → ℝ) {K : NNReal}
    (ha_lip : LipschitzWith K a) (ha_per : IsPeriodicZ a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M)
    (u v : SobolevScalar n 1)
    (hv : ∀ m, v.coeff m =
      (mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff m) :
    ‖v‖ ≤ Real.sqrt (2 * M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2) * ‖u‖ := by
  let Ma := mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
  let Mda : Fin n → SobolevScalar n 0 →L[ℝ] SobolevScalar n 0 := fun j =>
    mulL2PeriodicCLM (lipWeakDeriv a j) (measurable_lipWeakDeriv ha_lip.continuous.measurable j)
      (K : ℝ) K.coe_nonneg (abs_lipWeakDeriv_le ha_lip j)
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (2 * M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2) * ‖u‖) ^ 2 := by
    rw [norm_H1_sq_eq n v, mul_pow, Real.sq_sqrt (by positivity)]
    have h0 : ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) v‖ ≤
        M * ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ := by
      have heq : sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) v =
          Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) := by
        ext m; rw [sobolevEmbed_coeff, hv m]
      rw [heq]
      exact (Ma.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (opNorm_mulL2PeriodicCLM_le _ _ _ _ _) (norm_nonneg _))
    have hj : ∀ j : Fin n, ‖partialDeriv n j 0 1 (by norm_num) v‖ ^ 2 ≤
        2 * (K : ℝ) ^ 2 * ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 +
          2 * M ^ 2 * ‖partialDeriv n j 0 1 (by norm_num) u‖ ^ 2 := fun j => by
      have heq : partialDeriv n j 0 1 (by norm_num) v =
          Mda j (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) +
            Ma (partialDeriv n j 0 1 (by norm_num) u) := by
        ext m; rw [partialDeriv_coeff, hv m]
        exact lip_leibniz_coeff a ha_lip ha_per M hM ha_bd u j m
      rw [heq]
      have h1 : ‖Mda j (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)‖ ≤
          (K : ℝ) * ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ :=
        ((Mda j).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (opNorm_mulL2PeriodicCLM_le _ _ _ _ _) (norm_nonneg _))
      have h2 : ‖Ma (partialDeriv n j 0 1 (by norm_num) u)‖ ≤
          M * ‖partialDeriv n j 0 1 (by norm_num) u‖ :=
        (Ma.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (opNorm_mulL2PeriodicCLM_le _ _ _ _ _) (norm_nonneg _))
      have htri := norm_add_le
        (Mda j (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u))
        (Ma (partialDeriv n j 0 1 (by norm_num) u))
      have hsq_add : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
        nlinarith [sq_nonneg (x - y)]
      have h_ab : ‖Mda j (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) +
          Ma (partialDeriv n j 0 1 (by norm_num) u)‖ ^ 2 ≤
        2 * ‖Mda j (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)‖ ^ 2 +
          2 * ‖Ma (partialDeriv n j 0 1 (by norm_num) u)‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq_add _ _)
      have h1sq : ‖Mda j (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)‖ ^ 2 ≤
          (K : ℝ) ^ 2 * ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2sq : ‖Ma (partialDeriv n j 0 1 (by norm_num) u)‖ ^ 2 ≤
          M ^ 2 * ‖partialDeriv n j 0 1 (by norm_num) u‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    have hsum_j := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum_j
    have h0sq : ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) v‖ ^ 2 ≤
        M ^ 2 * ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hsnn : 0 ≤ ∑ j : Fin n, ‖partialDeriv n j 0 1 (by norm_num) u‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have h2M_le : 2 * M ^ 2 ≤ 2 * M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (K : ℝ), Nat.cast_nonneg (α := ℝ) n]
    calc ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) v‖ ^ 2 +
          ∑ j : Fin n, ‖partialDeriv n j 0 1 (by norm_num) v‖ ^ 2
        ≤ M ^ 2 * ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 +
          ((n : ℝ) * (2 * (K : ℝ) ^ 2 * ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2) +
            2 * M ^ 2 * ∑ j : Fin n, ‖partialDeriv n j 0 1 (by norm_num) u‖ ^ 2) :=
          add_le_add h0sq hsum_j
      _ = (M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2) *
            ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 +
          2 * M ^ 2 * ∑ j : Fin n, ‖partialDeriv n j 0 1 (by norm_num) u‖ ^ 2 := by ring
      _ ≤ (2 * M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2) *
            ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 +
          (2 * M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2) *
            ∑ j : Fin n, ‖partialDeriv n j 0 1 (by norm_num) u‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg M]) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right h2M_le hsnn)
      _ = (2 * M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2) * ‖u‖ ^ 2 := by
          rw [← mul_add, ← norm_H1_sq_eq n u]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

/-- Bounded `H¹` multiplication operator `M_a : H¹(𝕋ⁿ) →L[ℝ] H¹(𝕋ⁿ)` for a periodic
`K`-Lipschitz function `a : W^{1,∞}(𝕋ⁿ)` bounded by `M`. -/
def mulLipH1CLM {n : ℕ} (a : (Fin n → ℝ) → ℝ) {K : NNReal}
    (ha_lip : LipschitzWith K a) (ha_per : IsPeriodicZ a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M) :
    SobolevScalar n 1 →L[ℝ] SobolevScalar n 1 :=
  let Ma := mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
  let Mda : Fin n → SobolevScalar n 0 →L[ℝ] SobolevScalar n 0 := fun j =>
    mulL2PeriodicCLM (lipWeakDeriv a j)
      (measurable_lipWeakDeriv ha_lip.continuous.measurable j)
      (K : ℝ) K.coe_nonneg (abs_lipWeakDeriv_le ha_lip j)
  have hmem : ∀ u : SobolevScalar n 1,
      Memℓp (fun m => (sobolevWeight 1 m : ℂ) *
        (Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff m) 2 := fun u => by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
    have hrew : (fun m : Freq n =>
        ‖(sobolevWeight 1 m : ℂ) *
          (Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff m‖ ^ (2 : ℝ≥0∞).toReal) =
      fun m => (sobolevWeight 0 m) ^ 2 *
          ‖(Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff m‖ ^ 2 +
        ∑ j : Fin n, (sobolevWeight 0 m) ^ 2 *
          ‖(Mda j (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) +
            Ma (partialDeriv n j 0 1 (by norm_num) u)).coeff m‖ ^ 2 := by
      ext m
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sobolevWeight_pos 1 m).le, mul_pow, sobolevWeight_one_sq,
        sobolevWeight_zero, one_pow, one_mul, freqBracketSq, freqNormSq]
      have hsum : ∑ j : Fin n,
          ‖(Mda j (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) +
            Ma (partialDeriv n j 0 1 (by norm_num) u)).coeff m‖ ^ 2 =
          (2 * Real.pi) ^ 2 * (∑ j : Fin n, (m j : ℝ) ^ 2) *
            ‖(Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff m‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← lip_leibniz_coeff a ha_lip ha_per M hM ha_bd u j m, norm_mul, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      rw [hsum]; ring
    rw [hrew]
    exact (SobolevScalar.summable_weighted_norm_sq _).add
      (summable_sum fun j _ => SobolevScalar.summable_weighted_norm_sq _)
  let lift : SobolevScalar n 1 →ₗ[ℝ] SobolevScalar n 1 :=
    { toFun := fun u =>
        { coeff := (Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff
          herm := (Ma (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).herm
          memℓp := hmem u }
      map_add' := fun u v => by ext m; simp [map_add]
      map_smul' := fun r u => by ext m; simp [map_smul] }
  LinearMap.mkContinuous lift (Real.sqrt (2 * M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2)) fun u =>
    mulLipH1_norm_bound a ha_lip ha_per M hM ha_bd u (lift u) (fun _ => rfl)

theorem opNorm_mulLipH1CLM_le {n : ℕ} (a : (Fin n → ℝ) → ℝ) {K : NNReal}
    (ha_lip : LipschitzWith K a) (ha_per : IsPeriodicZ a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M) :
    ‖mulLipH1CLM a ha_lip ha_per M hM ha_bd‖ ≤
      Real.sqrt (2 * M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u =>
    mulLipH1_norm_bound a ha_lip ha_per M hM ha_bd u _ (fun _ => rfl)

theorem mulLipH1CLM_embed {n : ℕ} (a : (Fin n → ℝ) → ℝ) {K : NNReal}
    (ha_lip : LipschitzWith K a) (ha_per : IsPeriodicZ a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M) (u : SobolevScalar n 1) :
    sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulLipH1CLM a ha_lip ha_per M hM ha_bd u) =
      mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) := by
  ext m; simp [mulLipH1CLM, sobolevEmbed_coeff]

theorem mulLipH1CLM_leibniz {n : ℕ} (a : (Fin n → ℝ) → ℝ) {K : NNReal}
    (ha_lip : LipschitzWith K a) (ha_per : IsPeriodicZ a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M) (j : Fin n) (u : SobolevScalar n 1) :
    partialDeriv n j 0 1 (by norm_num) (mulLipH1CLM a ha_lip ha_per M hM ha_bd u) =
      mulL2PeriodicCLM (lipWeakDeriv a j)
        (measurable_lipWeakDeriv ha_lip.continuous.measurable j)
        (K : ℝ) K.coe_nonneg (abs_lipWeakDeriv_le ha_lip j)
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) +
      mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
        (partialDeriv n j 0 1 (by norm_num) u) := by
  ext m
  have h := mulLipH1CLM_embed a ha_lip ha_per M hM ha_bd u
  rw [partialDeriv_coeff]
  have h1 : (mulLipH1CLM a ha_lip ha_per M hM ha_bd u).coeff m =
      (mulL2PeriodicCLM a ha_lip.continuous.measurable M hM ha_bd
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff m := by
    rw [← h, sobolevEmbed_coeff]
  rw [h1]
  exact lip_leibniz_coeff a ha_lip ha_per M hM ha_bd u j m

/-! ### Smooth (`C^∞`) multipliers on `H^k(𝕋ⁿ)` for every `k : ℕ` -/

/-- Bounded `H^0` operator for a `SmoothPeriodic n` function, choosing a uniform bound. -/
def mulSmoothL2 {n : ℕ} (a : SmoothPeriodic n) :
    SobolevScalar n 0 →L[ℝ] SobolevScalar n 0 :=
  let M := Classical.choose a.exists_bound
  let hM := Classical.choose_spec a.exists_bound
  mulL2PeriodicCLM a.toFun a.continuous.measurable M hM.1 hM.2

theorem mulSmoothL2_eq {n : ℕ} (a : SmoothPeriodic n) (M : ℝ) (hM : 0 ≤ M)
    (ha_bd : ∀ x, |a x| ≤ M) :
    mulSmoothL2 a = mulL2PeriodicCLM a.toFun a.continuous.measurable M hM ha_bd := by
  ext u m; apply congrArg (fun x => (torusL2Equiv n x).coeff m); apply Lp.ext
  let f := (torusL2Equiv n).symm u
  let ha_tm : AEStronglyMeasurable (periodicToTorusFun a.toFun) (torusMeasure n) :=
    (measurable_periodicToTorusFun a.continuous.measurable).aestronglyMeasurable
  let M0 := Classical.choose a.exists_bound
  let hM0 := Classical.choose_spec a.exists_bound
  exact (coeFn_mulLp2CLM (periodicToTorusFun a.toFun) ha_tm M0 hM0.1
      (Filter.Eventually.of_forall fun _ => hM0.2 _) f).trans
    (coeFn_mulLp2CLM (periodicToTorusFun a.toFun) ha_tm M hM
      (Filter.Eventually.of_forall fun _ => ha_bd _) f).symm

theorem mulSmoothL2_leibniz_coeff {n : ℕ} (a : SmoothPeriodic n) (j : Fin n)
    (u : SobolevScalar n 1) (m : Freq n) :
    ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I *
      (mulSmoothL2 a (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u)).coeff m =
    (mulSmoothL2 (SmoothPeriodic.partialDeriv n j a)
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u) +
      mulSmoothL2 a (partialDeriv n j 0 1 (by norm_num) u)).coeff m := by
  obtain ⟨M, hM, ha_bd⟩ := a.exists_bound
  obtain ⟨Ka, hKa⟩ : ∃ Ka : NNReal, LipschitzWith Ka a.toFun := by
    let Kset : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
    obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ => isCompact_Icc : IsCompact Kset)
      |>.exists_bound_of_continuousOn
        (a.smooth.continuous_fderiv (by simp)).continuousOn
    refine ⟨Real.toNNReal (max B 0), ?_⟩
    refine lipschitzWith_of_nnNorm_fderiv_le (a.smooth.differentiable (by simp)) fun x => ?_
    let k : Freq n := fun i => ⌊x i⌋
    have hshift : (fun y => a.toFun (y + fun i => ((-k i : ℤ) : ℝ))) = a.toFun :=
      funext fun y => a.periodic y (-k)
    have hfd_eq : fderiv ℝ a.toFun x = fderiv ℝ a.toFun (x + fun i => ((-k i : ℤ) : ℝ)) := by
      have h := congrArg (fun g => fderiv ℝ g x) hshift
      rw [fderiv_comp_add_right] at h; exact h.symm
    have hmem : (x + fun i => ((-k i : ℤ) : ℝ)) ∈ Kset := fun i _ => by
      simp only [Pi.add_apply, Int.cast_neg, k]
      constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
    have hle : ‖fderiv ℝ a.toFun x‖ ≤ max B 0 := by
      rw [hfd_eq]; exact (hB _ hmem).trans (le_max_left _ _)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact hle
  have hda_eq : ∀ x, lipWeakDeriv a.toFun j x = SmoothPeriodic.partialDeriv n j a x := fun x => by
    have hd : DifferentiableAt ℝ (fun t : ℝ => a.toFun (x + t • Pi.single j (1 : ℝ))) 0 :=
      (a.smooth.differentiable (by simp) _).comp 0
        ((differentiableAt_const x).add (differentiableAt_id.smul_const _))
    rw [lipWeakDeriv_eq_deriv_of_differentiableAt j x hd]
    have hlin : HasDerivAt (fun t : ℝ => x + t • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
    have hc : HasDerivAt (fun t : ℝ => a.toFun (x + t • Pi.single j (1 : ℝ)))
        (fderiv ℝ a.toFun (x + (0 : ℝ) • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ))) 0 :=
      (a.smooth.differentiable (by simp)
        (x + (0 : ℝ) • Pi.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hlin
    simpa [SmoothPeriodic.partialDeriv_apply] using hc.deriv
  have hMda_eq : mulSmoothL2 (SmoothPeriodic.partialDeriv n j a) =
      mulL2PeriodicCLM (lipWeakDeriv a.toFun j)
        (measurable_lipWeakDeriv a.continuous.measurable j)
        (Ka : ℝ) Ka.coe_nonneg (abs_lipWeakDeriv_le hKa j) := by
    rw [mulSmoothL2_eq _ (Ka : ℝ) Ka.coe_nonneg (fun x => by
      rw [← hda_eq x]; exact abs_lipWeakDeriv_le hKa j x)]
    ext v r
    have he : (SmoothPeriodic.partialDeriv n j a).toFun = lipWeakDeriv a.toFun j :=
      funext fun x => (hda_eq x).symm
    simp only [mulL2PeriodicCLM, he]
  rw [mulSmoothL2_eq a M hM ha_bd, hMda_eq]
  exact lip_leibniz_coeff a.toFun hKa a.periodic M hM ha_bd u j m

/-- Inductive `H^k` regularity and uniform norm bound for `mulSmoothL2 a`. -/
theorem mulSmoothL2_mem_and_bound {n : ℕ} (k : ℕ) (a : SmoothPeriodic n) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : SobolevScalar n (k : ℝ),
        Memℓp (fun m => (sobolevWeight (k : ℝ) m : ℂ) *
          (mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k) u)).coeff m) 2) ∧
      (∀ (u : SobolevScalar n (k : ℝ)) (hu : Memℓp (fun m => (sobolevWeight (k : ℝ) m : ℂ) *
          (mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k) u)).coeff m) 2),
        ‖(⟨(mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k) u)).coeff,
          (mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k) u)).herm, hu⟩ :
          SobolevScalar n (k : ℝ))‖ ≤ C * ‖u‖) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨M, hM, ha_bd⟩ := a.exists_bound
    let Ma := mulSmoothL2 a
    refine ⟨M, hM, fun u => ?_, fun u hu => ?_⟩
    · have hm := (Ma (sobolevEmbed (Nat.cast_nonneg 0) u)).memℓp
      simpa only [Nat.cast_zero] using hm
    · let u0 : SobolevScalar n 0 := sobolevEmbed (Nat.cast_nonneg 0) u
      have hu0_norm : ‖u0‖ = ‖u‖ := by
        have hsq : ‖u0‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
          congr 1; ext m; simp [u0, sobolevEmbed_coeff]
        exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
          (le_of_sq_le_sq hsq.ge (norm_nonneg u0))
      have hv_norm : ‖(⟨(Ma u0).coeff, (Ma u0).herm, hu⟩ : SobolevScalar n ((0 : ℕ) : ℝ))‖ =
          ‖Ma u0‖ := by
        have hsq : ‖(⟨(Ma u0).coeff, (Ma u0).herm, hu⟩ : SobolevScalar n ((0 : ℕ) : ℝ))‖ ^ 2 =
            ‖Ma u0‖ ^ 2 := by
          rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
          congr 1; ext m; simp
        exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
          (le_of_sq_le_sq hsq.ge (norm_nonneg _))
      rw [hv_norm, ← hu0_norm]
      change ‖mulSmoothL2 a u0‖ ≤ M * ‖u0‖
      rw [mulSmoothL2_eq a M hM ha_bd]
      exact ((mulL2PeriodicCLM a.toFun a.continuous.measurable M hM ha_bd).le_opNorm u0).trans
        (mul_le_mul_of_nonneg_right (opNorm_mulL2PeriodicCLM_le _ _ _ _ _) (norm_nonneg u0))
  | succ k ih =>
    obtain ⟨Ca, hCa_nn, hma, hba⟩ := ih a
    have hdj : ∀ j : Fin n, ∃ Cj : ℝ, 0 ≤ Cj ∧
        (∀ u : SobolevScalar n (k : ℝ),
          Memℓp (fun m => (sobolevWeight (k : ℝ) m : ℂ) *
            (mulSmoothL2 (SmoothPeriodic.partialDeriv n j a)
              (sobolevEmbed (Nat.cast_nonneg k) u)).coeff m) 2) ∧
        (∀ (u : SobolevScalar n (k : ℝ)) (hu : Memℓp (fun m => (sobolevWeight (k : ℝ) m : ℂ) *
            (mulSmoothL2 (SmoothPeriodic.partialDeriv n j a)
              (sobolevEmbed (Nat.cast_nonneg k) u)).coeff m) 2),
          ‖(⟨(mulSmoothL2 (SmoothPeriodic.partialDeriv n j a)
              (sobolevEmbed (Nat.cast_nonneg k) u)).coeff,
            (mulSmoothL2 _ _).herm, hu⟩ : SobolevScalar n (k : ℝ))‖ ≤ Cj * ‖u‖) :=
      fun j => ih (SmoothPeriodic.partialDeriv n j a)
    choose Cd hCd_nn hmd hbd using hdj
    let C : ℝ := Real.sqrt (Ca ^ 2 + 2 * (∑ j : Fin n, (Cd j) ^ 2) + 2 * Ca ^ 2)
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    have hmem_succ : ∀ u : SobolevScalar n ((k + 1 : ℕ) : ℝ),
        Memℓp (fun m => (sobolevWeight ((k + 1 : ℕ) : ℝ) m : ℂ) *
          (mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg (k + 1)) u)).coeff m)
          2 := fun u => by
      let u0 := sobolevEmbed (Nat.cast_nonneg (k + 1)) u
      let uk := sobolevEmbed (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u
      have huk0 : sobolevEmbed (Nat.cast_nonneg k) uk = u0 := by
        ext r; simp [uk, u0, sobolevEmbed_coeff]
      have hma_u0 : Memℓp (fun m => (sobolevWeight (k : ℝ) m : ℂ) *
          (mulSmoothL2 a u0).coeff m) 2 := by
        rw [← huk0]; exact hma uk
      have hmd_u0 : ∀ j : Fin n, Memℓp (fun m => (sobolevWeight (k : ℝ) m : ℂ) *
          (mulSmoothL2 (SmoothPeriodic.partialDeriv n j a) u0).coeff m) 2 := fun j => by
        rw [← huk0]; exact hmd j uk
      have hma_du : ∀ j : Fin n, Memℓp (fun m => (sobolevWeight (k : ℝ) m : ℂ) *
          (mulSmoothL2 a (partialDeriv n j 0 ((k + 1 : ℕ) : ℝ)
            (by push_cast; linarith) u)).coeff m) 2 := fun j => by
        have hd_eq : sobolevEmbed (Nat.cast_nonneg k)
            (partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u) =
            partialDeriv n j 0 ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u := by
          ext r; simp [sobolevEmbed_coeff, partialDeriv_coeff]
        rw [← hd_eq]; exact hma _
      let vk : SobolevScalar n (k : ℝ) :=
        ⟨(mulSmoothL2 a u0).coeff, (mulSmoothL2 a u0).herm, hma_u0⟩
      let wj : Fin n → SobolevScalar n (k : ℝ) := fun j =>
        (⟨(mulSmoothL2 (SmoothPeriodic.partialDeriv n j a) u0).coeff,
          (mulSmoothL2 (SmoothPeriodic.partialDeriv n j a) u0).herm, hmd_u0 j⟩ :
            SobolevScalar n (k : ℝ)) +
        (⟨(mulSmoothL2 a (partialDeriv n j 0 ((k + 1 : ℕ) : ℝ)
            (by push_cast; linarith) u)).coeff,
          (mulSmoothL2 a (partialDeriv n j 0 ((k + 1 : ℕ) : ℝ)
            (by push_cast; linarith) u)).herm, hma_du j⟩ : SobolevScalar n (k : ℝ))
      refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
      have hrew : (fun m : Freq n =>
          ‖(sobolevWeight ((k + 1 : ℕ) : ℝ) m : ℂ) * (mulSmoothL2 a u0).coeff m‖ ^
            (2 : ℝ≥0∞).toReal) =
        fun m => (sobolevWeight (k : ℝ) m) ^ 2 * ‖vk.coeff m‖ ^ 2 +
          ∑ j : Fin n, (sobolevWeight (k : ℝ) m) ^ 2 * ‖(wj j).coeff m‖ ^ 2 := by
        ext m
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sobolevWeight_pos _ m).le, mul_pow, sobolevWeight_sq, hcast]
        rw [Real.rpow_add (freqBracketSq_pos m), Real.rpow_one]
        have hsum : ∑ j : Fin n, (freqBracketSq m) ^ (k : ℝ) * ‖(wj j).coeff m‖ ^ 2 =
            (freqBracketSq m) ^ (k : ℝ) * ((2 * Real.pi) ^ 2 * ∑ j : Fin n, (m j : ℝ) ^ 2) *
              ‖(mulSmoothL2 a u0).coeff m‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hleib := mulSmoothL2_leibniz_coeff a j
            (sobolevEmbed (by push_cast; linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) m
          have h1u : sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
              (sobolevEmbed (by push_cast; linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) = u0 := by
            ext r; simp [u0, sobolevEmbed_coeff]
          have h1d : partialDeriv n j 0 1 (by norm_num)
              (sobolevEmbed (by push_cast; linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) =
              partialDeriv n j 0 ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u := by
            ext r; simp [sobolevEmbed_coeff, partialDeriv_coeff]
          rw [h1u, h1d] at hleib
          have h1 : (wj j).coeff m =
              ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (mulSmoothL2 a u0).coeff m := by
            change ((mulSmoothL2 (SmoothPeriodic.partialDeriv n j a) u0).coeff m +
              (mulSmoothL2 a (partialDeriv n j 0 ((k + 1 : ℕ) : ℝ)
                (by push_cast; linarith) u)).coeff m) = _
            rw [← SobolevScalar.add_coeff]
            exact hleib.symm
          rw [h1, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        rw [hsum, freqBracketSq, freqNormSq]
        change (1 + (2 * Real.pi) ^ 2 * ∑ j : Fin n, (m j : ℝ) ^ 2) ^ (k : ℝ) *
            (1 + (2 * Real.pi) ^ 2 * ∑ j : Fin n, (m j : ℝ) ^ 2) *
            ‖(mulSmoothL2 a u0).coeff m‖ ^ 2 = _
        ring
      rw [hrew]
      exact (SobolevScalar.summable_weighted_norm_sq vk).add
        (summable_sum fun j _ => SobolevScalar.summable_weighted_norm_sq (wj j))
    refine ⟨C, Real.sqrt_nonneg _, hmem_succ, fun u hu => ?_⟩
    let u0 := sobolevEmbed (Nat.cast_nonneg (k + 1)) u
    let uk := sobolevEmbed (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u
    let v : SobolevScalar n ((k : ℝ) + 1) :=
      ⟨(mulSmoothL2 a u0).coeff, (mulSmoothL2 a u0).herm, by
        simpa only [hcast] using hu⟩
    have hv_norm : ‖(⟨(mulSmoothL2 a u0).coeff, (mulSmoothL2 a u0).herm, hu⟩ :
        SobolevScalar n ((k + 1 : ℕ) : ℝ))‖ = ‖v‖ := by
      have hsq : ‖(⟨(mulSmoothL2 a u0).coeff, (mulSmoothL2 a u0).herm, hu⟩ :
          SobolevScalar n ((k + 1 : ℕ) : ℝ))‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
        congr 1; ext m; simp [v, hcast]
      exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg v))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _))
    rw [hv_norm]
    have hsq : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
      rw [norm_succ_sq_eq n (k : ℝ) v, mul_pow, Real.sq_sqrt (by positivity)]
      have huk0 : sobolevEmbed (Nat.cast_nonneg k) uk = u0 := by
        ext r; simp [uk, u0, sobolevEmbed_coeff]
      have h0 : ‖sobolevEmbed (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) v‖ ≤ Ca * ‖uk‖ := by
        have h' := hba uk (hma uk)
        have he : (⟨(mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k) uk)).coeff,
            (mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k) uk)).herm, hma uk⟩ :
            SobolevScalar n (k : ℝ)) =
            sobolevEmbed (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) v := by
          ext r; simp [v, huk0, sobolevEmbed_coeff]
        exact he ▸ h'
      have hj : ∀ j : Fin n,
          ‖partialDeriv n j (k : ℝ) ((k : ℝ) + 1) (by linarith) v‖ ^ 2 ≤
          2 * (Cd j) ^ 2 * ‖uk‖ ^ 2 +
            2 * Ca ^ 2 * ‖partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ)
              (by push_cast; linarith) u‖ ^ 2 := fun j => by
        let dku := partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u
        have hdu_eq : sobolevEmbed (Nat.cast_nonneg k) dku =
            partialDeriv n j 0 ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u := by
          ext r; simp [dku, sobolevEmbed_coeff, partialDeriv_coeff]
        let t1 : SobolevScalar n (k : ℝ) :=
          ⟨(mulSmoothL2 (SmoothPeriodic.partialDeriv n j a)
              (sobolevEmbed (Nat.cast_nonneg k) uk)).coeff,
            (mulSmoothL2 (SmoothPeriodic.partialDeriv n j a) _).herm, hmd j uk⟩
        let t2 : SobolevScalar n (k : ℝ) :=
          ⟨(mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k) dku)).coeff,
            (mulSmoothL2 a _).herm, hma dku⟩
        have heq : partialDeriv n j (k : ℝ) ((k : ℝ) + 1) (by linarith) v = t1 + t2 := by
          ext m
          have hleib := mulSmoothL2_leibniz_coeff a j
            (sobolevEmbed (by push_cast; linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) m
          have h1u : sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
              (sobolevEmbed (by push_cast; linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) = u0 := by
            ext r; simp [u0, sobolevEmbed_coeff]
          have h1d : partialDeriv n j 0 1 (by norm_num)
              (sobolevEmbed (by push_cast; linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) =
              sobolevEmbed (Nat.cast_nonneg k) dku := by
            ext r; simp [dku, sobolevEmbed_coeff, partialDeriv_coeff]
          rw [h1u, h1d, ← huk0] at hleib
          simpa [partialDeriv_coeff, v, t1, t2, huk0] using hleib
        rw [heq]
        have h1 : ‖t1‖ ≤ Cd j * ‖uk‖ := hbd j uk (hmd j uk)
        have h2 : ‖t2‖ ≤ Ca * ‖dku‖ := hba dku (hma dku)
        have htri := norm_add_le t1 t2
        have hsq_add : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
          nlinarith [sq_nonneg (x - y)]
        have h_ab : ‖t1 + t2‖ ^ 2 ≤ 2 * ‖t1‖ ^ 2 + 2 * ‖t2‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq_add _ _)
        have h1sq : ‖t1‖ ^ 2 ≤ (Cd j) ^ 2 * ‖uk‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h2sq : ‖t2‖ ^ 2 ≤ Ca ^ 2 * ‖partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ)
            (by push_cast; linarith) u‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      have hsum_j := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_j
      rw [← Finset.mul_sum] at hsum_j
      have hnorm_u : ‖u‖ ^ 2 = ‖uk‖ ^ 2 +
          ∑ j : Fin n, ‖partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ)
            (by push_cast; linarith) u‖ ^ 2 := by
        let u' : SobolevScalar n ((k : ℝ) + 1) :=
          ⟨u.coeff, u.herm, by simpa only [hcast] using u.memℓp⟩
        have heq_n : ‖u‖ ^ 2 = ‖u'‖ ^ 2 := by
          rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
          congr 1; ext m; simp [u', hcast]
        rw [heq_n, norm_succ_sq_eq n (k : ℝ) u']; rfl
      have h0sq : ‖sobolevEmbed (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) v‖ ^ 2 ≤
          Ca ^ 2 * ‖uk‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h0 2
      have hsnn : 0 ≤ ∑ j : Fin n,
          ‖partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      calc ‖sobolevEmbed (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) v‖ ^ 2 +
            ∑ j : Fin n, ‖partialDeriv n j (k : ℝ) ((k : ℝ) + 1) (by linarith) v‖ ^ 2
          ≤ Ca ^ 2 * ‖uk‖ ^ 2 +
            (2 * (∑ j : Fin n, (Cd j) ^ 2) * ‖uk‖ ^ 2 +
              2 * Ca ^ 2 * ∑ j : Fin n,
                ‖partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u‖ ^ 2) :=
            add_le_add h0sq hsum_j
        _ = (Ca ^ 2 + 2 * ∑ j : Fin n, (Cd j) ^ 2) * ‖uk‖ ^ 2 +
            2 * Ca ^ 2 * ∑ j : Fin n,
              ‖partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u‖ ^ 2 := by
            ring
        _ ≤ (Ca ^ 2 + 2 * (∑ j : Fin n, (Cd j) ^ 2) + 2 * Ca ^ 2) * ‖uk‖ ^ 2 +
            (Ca ^ 2 + 2 * (∑ j : Fin n, (Cd j) ^ 2) + 2 * Ca ^ 2) *
              ∑ j : Fin n,
                ‖partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u‖ ^ 2 :=
            add_le_add
              (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Ca]) (sq_nonneg _))
              (mul_le_mul_of_nonneg_right (by
                have hcd : 0 ≤ ∑ j : Fin n, (Cd j) ^ 2 :=
                  Finset.sum_nonneg fun j _ => sq_nonneg (Cd j)
                linarith [sq_nonneg Ca]) hsnn)
        _ = (Ca ^ 2 + 2 * (∑ j : Fin n, (Cd j) ^ 2) + 2 * Ca ^ 2) * ‖u‖ ^ 2 := by
            rw [← mul_add, ← hnorm_u]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

/-- Bounded multiplication operator `M_a : H^k(𝕋ⁿ) →L[ℝ] H^k(𝕋ⁿ)` for every `k : ℕ` and
`a : SmoothPeriodic n`. -/
def mulSmoothCLM {n : ℕ} (a : SmoothPeriodic n) (k : ℕ) :
    SobolevScalar n k →L[ℝ] SobolevScalar n k :=
  let h := mulSmoothL2_mem_and_bound k a
  let C := Classical.choose h
  let hC := Classical.choose_spec h
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨(mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k) u)).coeff,
          (mulSmoothL2 a _).herm, hC.2.1 u⟩
      map_add' := fun u v => by ext m; simp [map_add]
      map_smul' := fun r u => by ext m; simp [map_smul] }
    C (fun u => hC.2.2 u (hC.2.1 u))

theorem mulSmoothCLM_embedL2 {n : ℕ} (a : SmoothPeriodic n) (k : ℕ) (u : SobolevScalar n k) :
    sobolevEmbed (Nat.cast_nonneg k) (mulSmoothCLM a k u) =
      mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k) u) := by ext m; rw [sobolevEmbed_coeff]; rfl
theorem mulSmoothCLM_leibniz {n : ℕ} (a : SmoothPeriodic n) (k : ℕ) (j : Fin n)
    (u : SobolevScalar n ((k + 1 : ℕ) : ℝ)) :
    partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith)
      (mulSmoothCLM a (k + 1) u) =
      mulSmoothCLM (SmoothPeriodic.partialDeriv n j a) k
        (sobolevEmbed (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) +
      mulSmoothCLM a k
        (partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u) := by
  ext m
  have hleib := mulSmoothL2_leibniz_coeff a j
    (sobolevEmbed (by push_cast; linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) m
  have he1 : sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
      (sobolevEmbed (by push_cast; linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) =
      sobolevEmbed (Nat.cast_nonneg (k + 1)) u := by ext r; simp [sobolevEmbed_coeff]
  have he2 : sobolevEmbed (Nat.cast_nonneg k)
      (sobolevEmbed (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) =
      sobolevEmbed (Nat.cast_nonneg (k + 1)) u := by ext r; simp [sobolevEmbed_coeff]
  have he3 : partialDeriv n j 0 1 (by norm_num)
      (sobolevEmbed (by push_cast; linarith : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) =
      sobolevEmbed (Nat.cast_nonneg k)
        (partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u) := by
    ext r; simp [sobolevEmbed_coeff, partialDeriv_coeff]
  rw [he1, he3] at hleib
  rw [partialDeriv_coeff, SobolevScalar.add_coeff]
  change ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I *
      (mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg (k + 1)) u)).coeff m =
    (mulSmoothL2 (SmoothPeriodic.partialDeriv n j a)
        (sobolevEmbed (Nat.cast_nonneg k)
          (sobolevEmbed (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u))).coeff m +
      (mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg k)
        (partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u))).coeff m
  rw [he2]
  simpa only [SobolevScalar.add_coeff] using hleib

/-- **Theorem 2.2 (Sobolev Embedding, Smooth Intersection, Rellich–Kondrachov, & Multipliers)**
on `𝕋ⁿ`. -/
theorem thm_sobolev_embedding_rellich_multiplier (n : ℕ) :
    (∀ (s : ℝ) (r : ℕ), (r : ℝ) + (n : ℝ) / 2 < s →
      ∀ u : SobolevScalar n s,
        ContDiff ℝ r (sobolevEval n s u) ∧
        ∀ k : ℕ, k ≤ r → ∀ x : Fin n → ℝ,
          ‖iteratedFDeriv ℝ k (sobolevEval n s u) x‖ ≤
            (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k *
              Real.sqrt (∑' m : Freq n, (freqBracketSq m) ^ (-(s - (k : ℝ)))) * ‖u‖) ∧
    (Nonempty (SmoothPeriodic n ≃ₗ[ℝ] AllSobolev n)) ∧
    (∀ (s t : ℝ) (hst : s < t),
      IsCompactOperator (sobolevEmbed (n := n) hst.le)) ∧
    (∀ (a : Lp ℝ ∞ (torusMeasure n)), ‖mulL2LpCLM a‖ ≤ ‖a‖) ∧
    (∀ (a : (Fin n → ℝ) → ℝ) (K : NNReal) (ha_lip : LipschitzWith K a)
      (ha_per : IsPeriodicZ a) (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M),
      ‖mulLipH1CLM a ha_lip ha_per M hM ha_bd‖ ≤
        Real.sqrt (2 * M ^ 2 + 2 * (n : ℝ) * (K : ℝ) ^ 2)) ∧
    (∀ (a : SmoothPeriodic n) (k : ℕ) (j : Fin n) (u : SobolevScalar n ((k + 1 : ℕ) : ℝ)),
      partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (mulSmoothCLM a (k + 1) u) =
        mulSmoothCLM (SmoothPeriodic.partialDeriv n j a) k
          (sobolevEmbed (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) u) +
        mulSmoothCLM a k
          (partialDeriv n j (k : ℝ) ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) u)) :=
  ⟨fun _ _ hs u => sobolevEval_contDiff_and_bound hs u,
    ⟨smoothPeriodicEquivAllSobolev n⟩,
    fun _ _ hst => sobolevEmbed_isCompact hst,
    fun a => opNorm_mulL2LpCLM_le a,
    fun a _ hl hp M hM hb => opNorm_mulLipH1CLM_le a hl hp M hM hb,
    fun a k j u => mulSmoothCLM_leibniz a k j u⟩

end BotgeAnalysis2Lean.Flat
