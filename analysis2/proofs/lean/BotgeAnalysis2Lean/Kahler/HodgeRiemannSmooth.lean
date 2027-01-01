/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.CurvedKahler
public import BotgeAnalysis2Lean.Kahler.HodgeRiemannPointwise

/-!
# Smooth curved Weil primitive identity & Hodge–Riemann bilinear relations

Lifts the pointwise Weil primitive Hodge star identity
(`Kahler.HodgeRiemannPointwise.curvedPointwise_weil_primitive_star`) to smooth forms on
`(𝕋^{2m}, J₀, g)` and proves the First and Second Hodge–Riemann bilinear relations:

* `curvedSmoothIterL`: iterated smooth curved Lefschetz operator `L_g^r`.
* `cSmoothCurvedHodgeStar`: complexified smooth curved Hodge star `⋆_g = ⋆₀ ∘ M_k(g)`.
* `conj_primitiveStarSign_mul_weilFactor`: exact sign conjugation identity.
* `curvedSmooth_weil_primitive_star`: smooth Weil primitive Hodge star identity.
* `curvedWedgeIntegral` and `curvedHodgeRiemannForm`: metric-independent wedge pairing and `Q_g`.
* `curvedHodgeRiemannForm_formPQ_orth` (First Hodge–Riemann relation).
* `curvedHodgeRiemannForm_primitive_eq_inner` and `curvedHodgeRiemannForm_primitive_pos`
  (Second Hodge–Riemann relation).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap MeasureTheory

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part 1: Iterated Lefschetz, smooth curved Hodge star, and Weil sign identity -/

/-- Iterated smooth curved Lefschetz operator `L_g^r : Ω^k(𝕋^{2m}) →ₗ[ℂ] Ω^{k+2r}(𝕋^{2m})`. -/
def curvedSmoothIterL {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    (r : ℕ) → ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m (k + 2 * r)
  | 0 => LinearMap.id
  | r + 1 => (curvedSmoothL g (k + 2 * r)).comp (curvedSmoothIterL g k r)

theorem curvedSmoothIterL_zero {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (α : ComplexSmoothForm m k) :
    curvedSmoothIterL g k 0 α = α := rfl

theorem curvedSmoothIterL_succ {m : ℕ} (g : SmoothKahlerMetric m) (k r : ℕ)
    (α : ComplexSmoothForm m k) :
    curvedSmoothIterL g k (r + 1) α =
      curvedSmoothL g (k + 2 * r) (curvedSmoothIterL g k r α) := rfl

/-- Complexified smooth curved Hodge star `⋆_g = ⋆₀ ∘ M_k(g)`. -/
def cSmoothCurvedHodgeStar {m k : ℕ} (g : SmoothKahlerMetric m) (hk : k ≤ 2 * m) :
    ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m (2 * m - k) :=
  (Complexify.mapLM (smoothHodgeStarPair (Nat.add_sub_of_le hk))).comp
    (cSmoothMetricWeight g k)

theorem cSmoothCurvedHodgeStar_apply {m k : ℕ} (g : SmoothKahlerMetric m) (hk : k ≤ 2 * m)
    (α : ComplexSmoothForm m k) :
    cSmoothCurvedHodgeStar g hk α =
      Complexify.mapLM (smoothHodgeStarPair (Nat.add_sub_of_le hk))
        (cSmoothMetricWeight g k α) := rfl

/-- Exact sign conjugation identity reconciling `primitiveStarSign` with `hodgeRiemannSign`:
`conj (primitiveStarSign (p + q) * weilFactor p q) = hodgeRiemannSign (p + q) * weilFactor p q`. -/
theorem conj_primitiveStarSign_mul_weilFactor (p q : ℕ) :
    conj (primitiveStarSign (p + q) * weilFactor p q) =
      hodgeRiemannSign (p + q) * weilFactor p q := by
  have hps : conj (primitiveStarSign (p + q)) = primitiveStarSign (p + q) := by
    simp [primitiveStarSign]
  have hw : conj (weilFactor p q) = (-1 : ℂ) ^ (p + q) * weilFactor p q := by
    rw [weilFactor_conj]
    simp only [weilFactor, pow_add]
    have h1 : (-Complex.I) ^ p = (-1 : ℂ) ^ p * Complex.I ^ p := by
      rw [show -Complex.I = (-1 : ℂ) * Complex.I by ring, mul_pow]
    have h2 : (-Complex.I) ^ q = (-1 : ℂ) ^ q * Complex.I ^ q := by
      rw [show -Complex.I = (-1 : ℂ) * Complex.I by ring, mul_pow]
    have hq : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
      rw [← mul_pow]; norm_num
    rw [h1, h2]
    linear_combination (Complex.I ^ p * Complex.I ^ q * (-1 : ℂ) ^ p) * hq.symm
  have hsign : primitiveStarSign (p + q) * (-1 : ℂ) ^ (p + q) = hodgeRiemannSign (p + q) := by
    rw [primitiveStarSign, hodgeRiemannSign, ← pow_add]
    have he : (p + q) * (p + q + 1) / 2 + (p + q) =
        (p + q) * (p + q - 1) / 2 + 2 * (p + q) := by
      cases h : p + q with
      | zero => simp
      | succ k =>
        have h1 : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by norm_num)]
        omega
    rw [he, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  rw [map_mul, hps, hw]
  calc primitiveStarSign (p + q) * ((-1 : ℂ) ^ (p + q) * weilFactor p q)
      = (primitiveStarSign (p + q) * (-1 : ℂ) ^ (p + q)) * weilFactor p q := by ring
    _ = hodgeRiemannSign (p + q) * weilFactor p q := by rw [hsign]

theorem hodgeRiemannSign_two : hodgeRiemannSign 2 = -1 := by
  norm_num [hodgeRiemannSign]

theorem weilFactor_one_one : weilFactor 1 1 = 1 := by
  simp [weilFactor, Complex.I_mul_I]

theorem weilFactor_ne_zero (p q : ℕ) : weilFactor p q ≠ 0 := by
  simp [weilFactor, Complex.I_ne_zero]

/-! ### Part 2: Pointwise-to-smooth lifting on `𝕋^{2m}` -/

/-- Pointwise evaluation of a `ComplexL2Form` as a `CExtForm`-valued function on `𝕋^{2m}`. -/
def hrToTorusVal {m k : ℕ} (u : ComplexL2Form m k)
    (t : UnitAddTorus (Fin (2 * m))) : CExtForm m k :=
  (cExtBasis m k).repr.symm (WithLp.toLp 2 fun I =>
    ((formToTorusLp u.re I t : ℝ) : ℂ) + Complex.I * ((formToTorusLp u.im I t : ℝ) : ℂ))

theorem hrToTorusVal_repr {m k : ℕ} (u : ComplexL2Form m k)
    (t : UnitAddTorus (Fin (2 * m))) (I : FormIdx (2 * m) k) :
    (cExtBasis m k).repr (hrToTorusVal u t) I =
      ((formToTorusLp u.re I t : ℝ) : ℂ) + Complex.I * ((formToTorusLp u.im I t : ℝ) : ℂ) := by
  simp [hrToTorusVal]

theorem hrToTorusVal_eq_zero_iff {m k : ℕ} (u : ComplexL2Form m k) :
    (hrToTorusVal u =ᵐ[torusMeasure (2 * m)] 0) ↔ u = 0 := by
  constructor
  · intro h
    refine Complexify.ext ?_ ?_
    · apply WithLp.ofLp_injective 2; funext I
      apply (torusL2Equiv (2 * m)).symm.injective; apply Lp.ext
      filter_upwards [h, Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))] with t ht hz
      have hr := congrArg (fun β => (cExtBasis m k).repr β I) ht
      rw [hrToTorusVal_repr, Pi.zero_apply, map_zero, WithLp.ofLp_zero, Pi.zero_apply] at hr
      rw [show (Complexify.re (0 : ComplexL2Form m k)).ofLp I = 0 from rfl,
        map_zero, hz, Pi.zero_apply]
      have hre := congrArg Complex.re hr
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.zero_re, mul_zero, zero_mul, sub_zero, add_zero] at hre
      exact hre
    · apply WithLp.ofLp_injective 2; funext I
      apply (torusL2Equiv (2 * m)).symm.injective; apply Lp.ext
      filter_upwards [h, Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))] with t ht hz
      have hr := congrArg (fun β => (cExtBasis m k).repr β I) ht
      rw [hrToTorusVal_repr, Pi.zero_apply, map_zero, WithLp.ofLp_zero, Pi.zero_apply] at hr
      rw [show (Complexify.im (0 : ComplexL2Form m k)).ofLp I = 0 from rfl,
        map_zero, hz, Pi.zero_apply]
      have him := congrArg Complex.im hr
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.zero_im, one_mul, mul_zero, zero_add] at him
      exact him
  · rintro rfl
    have hre : ∀ I : FormIdx (2 * m) k,
        (formToTorusLp (0 : ComplexL2Form m k).re I : UnitAddTorus (Fin (2 * m)) → ℝ)
          =ᵐ[torusMeasure (2 * m)] 0 := fun I => by
      change ((torusL2Equiv (2 * m)).symm 0 : UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] 0
      rw [map_zero]; exact Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))
    have him : ∀ I : FormIdx (2 * m) k,
        (formToTorusLp (0 : ComplexL2Form m k).im I : UnitAddTorus (Fin (2 * m)) → ℝ)
          =ᵐ[torusMeasure (2 * m)] 0 := fun I => by
      change ((torusL2Equiv (2 * m)).symm 0 : UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] 0
      rw [map_zero]; exact Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))
    filter_upwards [ae_all_iff.mpr hre, ae_all_iff.mpr him] with t hrt hit
    apply (cExtBasis m k).repr.injective; ext I
    rw [hrToTorusVal_repr, hrt I, hit I]; simp

private theorem integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum' s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Real `L²` inner product of `L2Form` as a torus integral. -/
theorem l2Form_inner_eq_integral {n k : ℕ} (u v : L2Form n k) :
    ⟪u, v⟫_ℝ = ∫ t, ∑ I : FormIdx n k,
      formToTorusLp u I t * formToTorusLp v I t ∂(torusMeasure n) := by
  have h1 : ⟪u, v⟫_ℝ = ∑ I : FormIdx n k, ⟪u.ofLp I, v.ofLp I⟫_ℝ := PiLp.inner_apply u v
  rw [h1]
  have hterm : ∀ I : FormIdx n k, ⟪u.ofLp I, v.ofLp I⟫_ℝ =
      ∫ t, formToTorusLp u I t * formToTorusLp v I t ∂(torusMeasure n) := fun I => by
    rw [← (torusL2Equiv n).symm.inner_map_map (u.ofLp I) (v.ofLp I), L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change formToTorusLp v I t * formToTorusLp u I t = _
    exact mul_comm _ _
  simp_rw [hterm]
  rw [← integral_finset_sum' Finset.univ
    (f := fun I t => formToTorusLp u I t * formToTorusLp v I t) fun I _ =>
    (Lp.memLp (formToTorusLp u I)).integrable_mul (Lp.memLp (formToTorusLp v I))]

/-- Complex `L²` inner product equals the torus integral of pointwise `CExtForm` inner products. -/
theorem complexL2_inner_eq_integral {m k : ℕ} (u v : ComplexL2Form m k) :
    ⟪u, v⟫_ℂ = ∫ t, ⟪hrToTorusVal u t, hrToTorusVal v t⟫_ℂ ∂(torusMeasure (2 * m)) := by
  have hint_fn : ∀ (a b : L2Form (2 * m) k),
      Integrable (fun t => ∑ I : FormIdx (2 * m) k,
        formToTorusLp a I t * formToTorusLp b I t) (torusMeasure (2 * m)) := fun a b =>
    integrable_finset_sum' Finset.univ fun I _ =>
      (Lp.memLp (formToTorusLp a I)).integrable_mul (Lp.memLp (formToTorusLp b I))
  have hpt : ∀ t, ⟪hrToTorusVal u t, hrToTorusVal v t⟫_ℂ =
      (((∑ I : FormIdx (2 * m) k, (formToTorusLp u.re I t * formToTorusLp v.re I t +
              formToTorusLp u.im I t * formToTorusLp v.im I t)) : ℝ) : ℂ) +
      Complex.I * (((∑ I : FormIdx (2 * m) k, (formToTorusLp u.re I t * formToTorusLp v.im I t -
                          formToTorusLp u.im I t * formToTorusLp v.re I t)) : ℝ) : ℂ) := fun t => by
    rw [← (cExtBasis m k).repr.inner_map_map, PiLp.inner_apply]
    simp_rw [hrToTorusVal_repr]
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    change (((formToTorusLp v.re I t : ℝ) : ℂ) + Complex.I * (formToTorusLp v.im I t : ℂ)) *
        conj (((formToTorusLp u.re I t : ℝ) : ℂ) + Complex.I * (formToTorusLp u.im I t : ℂ)) = _
    apply Complex.ext <;> simp <;> ring
  simp_rw [hpt]
  have hr_i : Integrable (fun t =>
      ∑ I : FormIdx (2 * m) k, (formToTorusLp u.re I t * formToTorusLp v.re I t +
        formToTorusLp u.im I t * formToTorusLp v.im I t)) (torusMeasure (2 * m)) := by
    have hsum := (hint_fn u.re v.re).add (hint_fn u.im v.im)
    exact hsum.congr (Filter.Eventually.of_forall fun t =>
      (Finset.sum_add_distrib (f := fun I => formToTorusLp u.re I t * formToTorusLp v.re I t)
        (g := fun I => formToTorusLp u.im I t * formToTorusLp v.im I t)).symm)
  have hi_i : Integrable (fun t =>
      ∑ I : FormIdx (2 * m) k, (formToTorusLp u.re I t * formToTorusLp v.im I t -
        formToTorusLp u.im I t * formToTorusLp v.re I t)) (torusMeasure (2 * m)) := by
    have hsub := (hint_fn u.re v.im).sub (hint_fn u.im v.re)
    exact hsub.congr (Filter.Eventually.of_forall fun t =>
      (Finset.sum_sub_distrib (f := fun I => formToTorusLp u.re I t * formToTorusLp v.im I t)
        (g := fun I => formToTorusLp u.im I t * formToTorusLp v.re I t)).symm)
  have hr_c : Integrable (fun t =>
      (((∑ I : FormIdx (2 * m) k, (formToTorusLp u.re I t * formToTorusLp v.re I t +
        formToTorusLp u.im I t * formToTorusLp v.im I t)) : ℝ) : ℂ)) (torusMeasure (2 * m)) :=
    hr_i.ofReal
  have hi_c : Integrable (fun t =>
      Complex.I * (((∑ I : FormIdx (2 * m) k, (formToTorusLp u.re I t * formToTorusLp v.im I t -
        formToTorusLp u.im I t * formToTorusLp v.re I t)) : ℝ) : ℂ)) (torusMeasure (2 * m)) :=
    hi_i.ofReal.const_mul Complex.I
  rw [integral_add hr_c hi_c,
    integral_complex_ofReal, integral_const_mul, integral_complex_ofReal]
  have h1 : (∫ t, ∑ I : FormIdx (2 * m) k, (formToTorusLp u.re I t * formToTorusLp v.re I t +
      formToTorusLp u.im I t * formToTorusLp v.im I t) ∂(torusMeasure (2 * m))) =
      ⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ := by
    simp_rw [Finset.sum_add_distrib]
    rw [integral_add (hint_fn u.re v.re) (hint_fn u.im v.im),
      ← l2Form_inner_eq_integral, ← l2Form_inner_eq_integral]
  have h2 : (∫ t, ∑ I : FormIdx (2 * m) k, (formToTorusLp u.re I t * formToTorusLp v.im I t -
      formToTorusLp u.im I t * formToTorusLp v.re I t) ∂(torusMeasure (2 * m))) =
      ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ := by
    simp_rw [Finset.sum_sub_distrib]
    rw [integral_sub (hint_fn u.re v.im) (hint_fn u.im v.re),
      ← l2Form_inner_eq_integral, ← l2Form_inner_eq_integral]
  rw [h1, h2]
  apply Complex.ext
  · simp [Complexify.inner_re]
  · simp [Complexify.inner_im]

theorem hrToTorusVal_cSmoothMatOp {m k₁ k₂ : ℕ}
    (M : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m))
    (ω : ComplexSmoothForm m k₁) :
    hrToTorusVal (complexSmoothToL2 m k₂ (cSmoothMatOp M ω)) =ᵐ[torusMeasure (2 * m)]
      fun t => cMatrixOp (Matrix.of fun I J =>
        periodicToTorusFun (M I J).toFun t) (hrToTorusVal (complexSmoothToL2 m k₁ ω) t) := by
  have hsum : ∀ (I : FormIdx (2 * m) k₂) (v : AllSobolevForm (2 * m) k₁),
      (formToTorusLp (allSobolevFormToL2 (smoothMatOp M v)) I :
        UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[torusMeasure (2 * m)]
      fun t => ∑ J : FormIdx (2 * m) k₁,
        periodicToTorusFun (M I J).toFun t * formToTorusLp (allSobolevFormToL2 v) J t :=
    fun I v => by
      rw [show formToTorusLp (allSobolevFormToL2 (smoothMatOp M v)) I =
          (torusL2Equiv (2 * m)).symm
            (∑ J, mulSmoothL2 (M I J) ((allSobolevFormToL2 v).ofLp J)) by
        dsimp only [formToTorusLp]; rw [smoothMatOp_toL2]]
      classical
      have hi : ∀ (S : Finset (FormIdx (2 * m) k₁)),
          ((torusL2Equiv (2 * m)).symm
              (∑ J ∈ S, mulSmoothL2 (M I J) ((allSobolevFormToL2 v).ofLp J)) :
            UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[torusMeasure (2 * m)]
          fun t => ∑ J ∈ S, periodicToTorusFun (M I J).toFun t *
            formToTorusLp (allSobolevFormToL2 v) J t := fun S => by
        induction S using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))] with t hz
          rw [Finset.sum_empty, Finset.sum_empty, map_zero, hz, Pi.zero_apply]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, map_add]
          filter_upwards [Lp.coeFn_add
              ((torusL2Equiv (2 * m)).symm (mulSmoothL2 (M I a) ((allSobolevFormToL2 v).ofLp a)))
              ((torusL2Equiv (2 * m)).symm
                (∑ J ∈ S, mulSmoothL2 (M I J) ((allSobolevFormToL2 v).ofLp J))),
            mulSmoothL2_ae_eq (M I a) ((allSobolevFormToL2 v).ofLp a), ih] with t hadd ha' ih'
          rw [hadd, Pi.add_apply, ha', ih', Finset.sum_insert ha]; rfl
      exact hi Finset.univ
  filter_upwards [ae_all_iff.mpr fun I => hsum I ω.re,
    ae_all_iff.mpr fun I => hsum I ω.im] with t hre him
  apply (cExtBasis m k₂).repr.injective; ext I
  rw [hrToTorusVal_repr, cMatrixOp_repr]
  change ((formToTorusLp (allSobolevFormToL2 (smoothMatOp M ω.re)) I t : ℝ) : ℂ) +
      Complex.I * ((formToTorusLp (allSobolevFormToL2 (smoothMatOp M ω.im)) I t : ℝ) : ℂ) = _
  rw [hre I, him I]
  have h1 : ∀ J, (cExtBasis m k₁).repr (hrToTorusVal (complexSmoothToL2 m k₁ ω) t) J =
      ((formToTorusLp (allSobolevFormToL2 ω.re) J t : ℝ) : ℂ) +
        Complex.I * ((formToTorusLp (allSobolevFormToL2 ω.im) J t : ℝ) : ℂ) := fun J =>
    hrToTorusVal_repr _ t J
  simp_rw [h1, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ => by ring

theorem hrToTorusVal_sub {m k : ℕ} (v w : ComplexL2Form m k) :
    hrToTorusVal (v - w) =ᵐ[torusMeasure (2 * m)] fun t => hrToTorusVal v t - hrToTorusVal w t := by
  have hre : ∀ I, (formToTorusLp (v - w).re I : UnitAddTorus (Fin (2 * m)) → ℝ)
      =ᵐ[torusMeasure (2 * m)] fun t => formToTorusLp v.re I t - formToTorusLp w.re I t := fun I =>
    by change ((torusL2Equiv (2 * m)).symm (v.re.ofLp I - w.re.ofLp I) :
        UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] _
       rw [map_sub]; exact Lp.coeFn_sub _ _
  have him : ∀ I, (formToTorusLp (v - w).im I : UnitAddTorus (Fin (2 * m)) → ℝ)
      =ᵐ[torusMeasure (2 * m)] fun t => formToTorusLp v.im I t - formToTorusLp w.im I t := fun I =>
    by change ((torusL2Equiv (2 * m)).symm (v.im.ofLp I - w.im.ofLp I) :
        UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] _
       rw [map_sub]; exact Lp.coeFn_sub _ _
  filter_upwards [ae_all_iff.mpr hre, ae_all_iff.mpr him] with t hrt hit
  apply (cExtBasis m k).repr.injective; ext I
  rw [map_sub, WithLp.ofLp_sub, Pi.sub_apply, hrToTorusVal_repr, hrToTorusVal_repr,
    hrToTorusVal_repr, hrt I, hit I]
  push_cast; ring

theorem hrToTorusVal_smul {m k : ℕ} (c : ℂ) (v : ComplexL2Form m k) :
    hrToTorusVal (c • v) =ᵐ[torusMeasure (2 * m)] fun t => c • hrToTorusVal v t := by
  have hre : ∀ I, (formToTorusLp (c • v).re I : UnitAddTorus (Fin (2 * m)) → ℝ)
      =ᵐ[torusMeasure (2 * m)] fun t =>
        c.re * formToTorusLp v.re I t - c.im * formToTorusLp v.im I t := fun I => by
    change ((torusL2Equiv (2 * m)).symm (c.re • v.re.ofLp I - c.im • v.im.ofLp I) :
      UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] _
    rw [map_sub, map_smul, map_smul]
    change ((c.re • formToTorusLp v.re I - c.im • formToTorusLp v.im I :
      Lp ℝ 2 (torusMeasure (2 * m))) : UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] _
    filter_upwards [Lp.coeFn_sub (c.re • formToTorusLp v.re I) (c.im • formToTorusLp v.im I),
      Lp.coeFn_smul c.re (formToTorusLp v.re I),
      Lp.coeFn_smul c.im (formToTorusLp v.im I)] with t hs s1 s2
    rw [hs, Pi.sub_apply, s1, s2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have him : ∀ I, (formToTorusLp (c • v).im I : UnitAddTorus (Fin (2 * m)) → ℝ)
      =ᵐ[torusMeasure (2 * m)] fun t =>
        c.im * formToTorusLp v.re I t + c.re * formToTorusLp v.im I t := fun I => by
    change ((torusL2Equiv (2 * m)).symm (c.im • v.re.ofLp I + c.re • v.im.ofLp I) :
      UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] _
    rw [map_add, map_smul, map_smul]
    change ((c.im • formToTorusLp v.re I + c.re • formToTorusLp v.im I :
      Lp ℝ 2 (torusMeasure (2 * m))) : UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[_] _
    filter_upwards [Lp.coeFn_add (c.im • formToTorusLp v.re I) (c.re • formToTorusLp v.im I),
      Lp.coeFn_smul c.im (formToTorusLp v.re I),
      Lp.coeFn_smul c.re (formToTorusLp v.im I)] with t ha s1 s2
    rw [ha, Pi.add_apply, s1, s2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hre, ae_all_iff.mpr him] with t hrt hit
  apply (cExtBasis m k).repr.injective; ext I
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hrToTorusVal_repr,
    hrToTorusVal_repr, hrt I, hit I]
  apply Complex.ext <;> simp; ring

private theorem hrSum_ae {m k₁ : ℕ}
    (f : FormIdx (2 * m) k₁ → Lp ℝ 2 (torusMeasure (2 * m)))
    (S : Finset (FormIdx (2 * m) k₁)) :
    ((∑ J ∈ S, f J : Lp ℝ 2 (torusMeasure (2 * m))) : UnitAddTorus (Fin (2 * m)) → ℝ)
      =ᵐ[torusMeasure (2 * m)] fun t => ∑ J ∈ S, f J t := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ J ∈ S, f J), ih] with t hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

theorem hrToTorusVal_liftCExtL2 {m k₁ k₂ : ℕ}
    (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂) (u : ComplexL2Form m k₁) :
    hrToTorusVal (liftCExtL2 T u) =ᵐ[torusMeasure (2 * m)] fun t => T (hrToTorusVal u t) := by
  let A : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → ℂ :=
    fun I J => (cExtBasis m k₂).repr (T (cExtBasis m k₁ J)) I
  have hT_repr : ∀ (v : CExtForm m k₁) (I : FormIdx (2 * m) k₂),
      (cExtBasis m k₂).repr (T v) I = ∑ J, A I J * (cExtBasis m k₁).repr v J := fun v I => by
    conv_lhs => rw [← (cExtBasis m k₁).sum_repr v]
    rw [map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_smul, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have hlin : ∀ (I : FormIdx (2 * m) k₂),
      (liftCExtL2 T u).re.ofLp I =
        ∑ J, ((A I J).re • u.re.ofLp J - (A I J).im • u.im.ofLp J) ∧
      (liftCExtL2 T u).im.ofLp I =
        ∑ J, ((A I J).im • u.re.ofLp J + (A I J).re • u.im.ofLp J) := fun I => by
    have hcoeff : ∀ ν : Freq (2 * m),
        ((liftCExtL2 T u).re.ofLp I).coeff ν +
          Complex.I * ((liftCExtL2 T u).im.ofLp I).coeff ν =
        (∑ J, ((A I J).re • u.re.ofLp J - (A I J).im • u.im.ofLp J)).coeff ν +
          Complex.I * (∑ J, ((A I J).im • u.re.ofLp J + (A I J).re • u.im.ofLp J)).coeff ν :=
      fun ν => by
        rw [← complexSobolevCoeff_repr, liftCExtL2_coeff, hT_repr, scalarSumCoeff, scalarSumCoeff,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [complexSobolevCoeff_repr, SobolevScalar.sub_coeff, SobolevScalar.add_coeff,
          SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          SobolevScalar.smul_coeff, SobolevScalar.smul_coeff]
        apply Complex.ext <;> simp <;> ring
    have heq : ∀ ν : Freq (2 * m),
        ((liftCExtL2 T u).re.ofLp I).coeff ν =
          (∑ J, ((A I J).re • u.re.ofLp J - (A I J).im • u.im.ofLp J)).coeff ν ∧
        ((liftCExtL2 T u).im.ofLp I).coeff ν =
          (∑ J, ((A I J).im • u.re.ofLp J + (A I J).re • u.im.ofLp J)).coeff ν := fun ν => by
      have h1 := hcoeff ν
      have h2 := congrArg conj (hcoeff (-ν))
      simp only [map_add, map_mul, Complex.conj_I,
        ((liftCExtL2 T u).re.ofLp I).herm ν, ((liftCExtL2 T u).im.ofLp I).herm ν,
        (∑ J, ((A I J).re • u.re.ofLp J - (A I J).im • u.im.ofLp J)).herm ν,
        (∑ J, ((A I J).im • u.re.ofLp J + (A I J).re • u.im.ofLp J)).herm ν,
        starRingEnd_self_apply] at h2
      constructor
      · linear_combination (h1 + h2) / 2
      · have hs : 2 * Complex.I * (((liftCExtL2 T u).im.ofLp I).coeff ν -
            (∑ J, ((A I J).im • u.re.ofLp J + (A I J).re • u.im.ofLp J)).coeff ν) = 0 := by
          linear_combination h1 - h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (by simp [Complex.I_ne_zero]))
    exact ⟨by ext ν; exact (heq ν).1, by ext ν; exact (heq ν).2⟩
  have hre_ae : ∀ I, (formToTorusLp (liftCExtL2 T u).re I : UnitAddTorus (Fin (2 * m)) → ℝ)
      =ᵐ[torusMeasure (2 * m)] fun t => ∑ J,
        ((A I J).re * formToTorusLp u.re J t - (A I J).im * formToTorusLp u.im J t) := fun I => by
    have h1 : formToTorusLp (liftCExtL2 T u).re I =
        ∑ J, ((A I J).re • formToTorusLp u.re J - (A I J).im • formToTorusLp u.im J) := by
      dsimp only [formToTorusLp]; rw [(hlin I).1, map_sum]
      exact Finset.sum_congr rfl fun J _ => by rw [map_sub, map_smul, map_smul]
    rw [h1]
    have hterm : ∀ J,
        (((A I J).re • formToTorusLp u.re J - (A I J).im • formToTorusLp u.im J :
          Lp ℝ 2 (torusMeasure (2 * m))) : UnitAddTorus (Fin (2 * m)) → ℝ)
          =ᵐ[torusMeasure (2 * m)] fun t =>
          (A I J).re * formToTorusLp u.re J t - (A I J).im * formToTorusLp u.im J t := fun J => by
      filter_upwards [Lp.coeFn_sub ((A I J).re • formToTorusLp u.re J)
          ((A I J).im • formToTorusLp u.im J),
        Lp.coeFn_smul (A I J).re (formToTorusLp u.re J),
        Lp.coeFn_smul (A I J).im (formToTorusLp u.im J)] with t hsub hs1 hs2
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    filter_upwards [hrSum_ae _ Finset.univ, ae_all_iff.mpr hterm] with t hs ht
    rw [hs]; exact Finset.sum_congr rfl fun J _ => ht J
  have him_ae : ∀ I, (formToTorusLp (liftCExtL2 T u).im I : UnitAddTorus (Fin (2 * m)) → ℝ)
      =ᵐ[torusMeasure (2 * m)] fun t => ∑ J,
        ((A I J).im * formToTorusLp u.re J t + (A I J).re * formToTorusLp u.im J t) := fun I => by
    have h1 : formToTorusLp (liftCExtL2 T u).im I =
        ∑ J, ((A I J).im • formToTorusLp u.re J + (A I J).re • formToTorusLp u.im J) := by
      dsimp only [formToTorusLp]; rw [(hlin I).2, map_sum]
      exact Finset.sum_congr rfl fun J _ => by rw [map_add, map_smul, map_smul]
    rw [h1]
    have hterm : ∀ J,
        (((A I J).im • formToTorusLp u.re J + (A I J).re • formToTorusLp u.im J :
          Lp ℝ 2 (torusMeasure (2 * m))) : UnitAddTorus (Fin (2 * m)) → ℝ)
          =ᵐ[torusMeasure (2 * m)] fun t =>
          (A I J).im * formToTorusLp u.re J t + (A I J).re * formToTorusLp u.im J t := fun J => by
      filter_upwards [Lp.coeFn_add ((A I J).im • formToTorusLp u.re J)
          ((A I J).re • formToTorusLp u.im J),
        Lp.coeFn_smul (A I J).im (formToTorusLp u.re J),
        Lp.coeFn_smul (A I J).re (formToTorusLp u.im J)] with t hadd hs1 hs2
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    filter_upwards [hrSum_ae _ Finset.univ, ae_all_iff.mpr hterm] with t hs ht
    rw [hs]; exact Finset.sum_congr rfl fun J _ => ht J
  filter_upwards [ae_all_iff.mpr hre_ae, ae_all_iff.mpr him_ae] with t hrt hit
  apply (cExtBasis m k₂).repr.injective; ext I
  rw [hrToTorusVal_repr, hT_repr, hrt I, hit I]
  simp_rw [hrToTorusVal_repr, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  apply Complex.ext <;> simp; ring

theorem hrLiftCExtL2_smooth {m k₁ k₂ : ℕ}
    (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂) (ω : ComplexSmoothForm m k₁) :
    liftCExtL2 T (complexSmoothToL2 m k₁ ω) = complexSmoothToL2 m k₂ (liftCExtSmooth T ω) := by
  apply (complexL2Equiv m k₂).injective; apply lp.ext; funext μ
  rw [complexL2Equiv_apply, complexL2Equiv_apply, liftCExtL2_coeff,
    complexSmoothToL2_coeff, complexSmoothToL2_coeff, liftCExtSmooth_coeff]

theorem hrToTorusVal_mem_formPQ {m p q : ℕ} {ω : ComplexSmoothForm m (p + q)}
    (hω : ω ∈ SmoothFormPQ m p q) :
    ∀ᵐ t ∂(torusMeasure (2 * m)),
      hrToTorusVal (complexSmoothToL2 m (p + q) ω) t ∈ FormPQ m p q := by
  have hl : liftCExtL2 (projPQ m p q) (complexSmoothToL2 m (p + q) ω) =
      complexSmoothToL2 m (p + q) ω := by
    apply (complexL2Equiv m (p + q)).injective; apply lp.ext; funext ν
    rw [complexL2Equiv_apply, complexL2Equiv_apply, liftCExtL2_coeff,
      complexSmoothToL2_coeff, projPQ_eq_self_of_mem (hω ν)]
  filter_upwards [hrToTorusVal_liftCExtL2 (projPQ m p q) (complexSmoothToL2 m (p + q) ω)] with t ht
  rw [hl] at ht; rw [ht]; exact projPQ_mem m p q _

theorem hrToTorusVal_curvedSmoothIterL {m k r : ℕ} (g : SmoothKahlerMetric m)
    (α : ComplexSmoothForm m k) :
    hrToTorusVal (complexSmoothToL2 m (k + 2 * r) (curvedSmoothIterL g k r α))
      =ᵐ[torusMeasure (2 * m)] fun t =>
        cCurvedIterL (g.g (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1)) k r
          (hrToTorusVal (complexSmoothToL2 m k α) t) := by
  induction r with
  | zero => filter_upwards with t; rfl
  | succ r ih =>
    rw [curvedSmoothIterL_succ, curvedSmoothL]
    filter_upwards [hrToTorusVal_cSmoothMatOp (curvedLefschetzSmooth g (k + 2 * r))
      (curvedSmoothIterL g k r α), ih] with t hm hih
    exact hm.trans (congrArg _ hih)

private theorem cSmoothCurvedHodgeStar_eq_matOp {m k : ℕ} (g : SmoothKahlerMetric m)
    (hk : k ≤ 2 * m) (α : ComplexSmoothForm m k) :
    cSmoothCurvedHodgeStar g hk α =
      cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (hodgeStarMatrix (2 * m) k hk I J))
        (cSmoothMetricWeight g k α) := by
  rw [cSmoothCurvedHodgeStar_apply, cSmoothMatOp_const_eq_liftCExtSmooth]
  refine complexSmoothCoeff_ext fun ν => ?_
  rw [liftCExtSmooth_coeff, ← cHodgeStar_eq_cMatrixOp hk]
  have hs := cSmoothBarStarFlat_coeff hk (cSmoothMetricWeight g k α) (-ν)
  rw [cSmoothBarStarFlat_apply, complexSmoothCoeff_cconj, neg_neg, barHodgeStar_apply] at hs
  have := congrArg Complexify.cconj hs
  simpa [Complexify.cconj_cconj] using this

theorem hrToTorusVal_curvedHodgeStar {m k : ℕ} (g : SmoothKahlerMetric m) (hk : k ≤ 2 * m)
    (α : ComplexSmoothForm m k) :
    hrToTorusVal (complexSmoothToL2 m (2 * m - k) (cSmoothCurvedHodgeStar g hk α))
      =ᵐ[torusMeasure (2 * m)] fun t =>
        cCurvedHodgeStar hk (g.g (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1))
          (hrToTorusVal (complexSmoothToL2 m k α) t) := by
  rw [cSmoothCurvedHodgeStar_eq_matOp]
  let hMat := fun I J => constSmoothPeriodic (2 * m) (hodgeStarMatrix (2 * m) k hk I J)
  filter_upwards [hrToTorusVal_cSmoothMatOp hMat (cSmoothMetricWeight g k α),
    hrToTorusVal_cSmoothMatOp (g.metricWeightSmooth k) α] with t h1 h2
  have h1' := h1.trans (congrArg _ h2)
  refine h1'.trans ?_
  let gt := g.g (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1)
  have h1m : (Matrix.of fun I J => periodicToTorusFun (hMat I J).toFun t) =
      hodgeStarMatrix (2 * m) k hk := by
    ext I J; simp [hMat, constSmoothPeriodic, periodicToTorusFun]
  have h2m : (Matrix.of fun I J => periodicToTorusFun (g.metricWeightSmooth k I J).toFun t) =
      metricWeightMatrix k gt := by
    ext I J; simp [SmoothMetric.metricWeightSmooth, periodicToTorusFun, gt]
  rw [h1m, h2m, cCurvedHodgeStar, curvedHodgeStarMatrix, cMatrixOp_mul,
    ContinuousLinearMap.comp_apply]

theorem complexSmoothToL2_injective {m k : ℕ} :
    Function.Injective (complexSmoothToL2 m k) := fun _ _ h =>
  complexSmoothCoeff_ext fun ν => by
    have := congrArg (fun u => complexSobolevCoeff u ν) h
    simpa [complexSmoothToL2_coeff] using this

/-! ### Part 3: Smooth Weil primitive identity & Hodge–Riemann relations -/

private theorem curvedSmooth_prim_ae {m k : ℕ} (g : SmoothKahlerMetric m)
    {α : ComplexSmoothForm m k}
    (hprim : ∀ k' : ℕ, (hk : k = k' + 2) →
      curvedSmoothLambda g k'
        (liftCExtSmooth (cExtFormCast hk).toLinearIsometry.toContinuousLinearMap α) = 0) :
    ∀ᵐ t ∂(torusMeasure (2 * m)),
      ∀ k' : ℕ, ∀ (hk : k = k' + 2),
        cCurvedDualLefschetzOp k' (g.g (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1))
          (cExtFormCast hk (hrToTorusVal (complexSmoothToL2 m k α) t)) = 0 := by
  refine ae_all_iff.mpr fun k' => ?_
  by_cases hk : k = k' + 2
  · let β := liftCExtSmooth (cExtFormCast hk).toLinearIsometry.toContinuousLinearMap α
    have hz : curvedSmoothLambda g k' β = 0 := hprim k' hk
    have hz_ae : hrToTorusVal (complexSmoothToL2 m k' (cSmoothMatOp
        (curvedDualLefschetzSmooth g k') β)) =ᵐ[torusMeasure (2 * m)] 0 := by
      rw [show cSmoothMatOp (curvedDualLefschetzSmooth g k') β = 0 from hz, map_zero]
      exact (hrToTorusVal_eq_zero_iff 0).mpr rfl
    filter_upwards [hz_ae,
      hrToTorusVal_cSmoothMatOp (curvedDualLefschetzSmooth g k') β,
      hrToTorusVal_liftCExtL2 (cExtFormCast hk).toLinearIsometry.toContinuousLinearMap
        (complexSmoothToL2 m k α)] with t h0 hm hl
    intro hk'
    rw [h0, Pi.zero_apply] at hm
    have hcast : cExtFormCast hk' (hrToTorusVal (complexSmoothToL2 m k α) t) =
        hrToTorusVal (complexSmoothToL2 m (k' + 2) β) t := by
      rw [← hrLiftCExtL2_smooth, hl]; rfl
    exact (congrArg _ hcast).trans hm.symm
  · exact Filter.Eventually.of_forall fun _ hk' => absurd hk' hk

private theorem curvedSmooth_weil_ae {m p q : ℕ} (g : SmoothKahlerMetric m)
    (hkm : p + q ≤ m) {α : ComplexSmoothForm m (p + q)} (hα : α ∈ SmoothFormPQ m p q)
    (hprim_ae : ∀ᵐ t ∂(torusMeasure (2 * m)),
      ∀ k' : ℕ, ∀ (hk : p + q = k' + 2),
        cCurvedDualLefschetzOp k' (g.g (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1))
          (cExtFormCast hk (hrToTorusVal (complexSmoothToL2 m (p + q) α) t)) = 0) :
    hrToTorusVal (complexSmoothToL2 m (2 * m - (p + q))
        (cSmoothCurvedHodgeStar g (by omega : p + q ≤ 2 * m) α) -
      (primitiveStarSign (p + q) * weilFactor p q / ((m - (p + q)).factorial : ℂ)) •
        complexSmoothToL2 m (2 * m - (p + q))
          (liftCExtSmooth
            (cExtFormCast (show (p + q) + 2 * (m - (p + q)) = 2 * m - (p + q) by omega)
              ).toLinearIsometry.toContinuousLinearMap
            (curvedSmoothIterL g (p + q) (m - (p + q)) α))) =ᵐ[torusMeasure (2 * m)] 0 := by
  let k := p + q
  let r := m - k
  let c : ℂ := primitiveStarSign k * weilFactor p q / (r.factorial : ℂ)
  let hdeg : k + 2 * r = 2 * m - k := by omega
  let uL := complexSmoothToL2 m (2 * m - k) (cSmoothCurvedHodgeStar g (by omega) α)
  let uR := complexSmoothToL2 m (2 * m - k)
    (liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
      (curvedSmoothIterL g k r α))
  filter_upwards [hrToTorusVal_sub uL (c • uR),
    hrToTorusVal_smul c uR,
    hrToTorusVal_curvedHodgeStar g (by omega) α,
    hrToTorusVal_liftCExtL2 (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
      (complexSmoothToL2 m (k + 2 * r) (curvedSmoothIterL g k r α)),
    hrToTorusVal_curvedSmoothIterL g α,
    hrToTorusVal_mem_formPQ hα,
    hprim_ae] with t hsub hsm hstar hl hit hpq hpr
  have hpt := curvedPointwise_weil_primitive_star hkm
    (g.toRoughMetric.isSpectralBounded (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1))
    (g.hermitian (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1))
    hpq hpr
  have huR : hrToTorusVal uR t =
      cExtFormCast hdeg (hrToTorusVal (complexSmoothToL2 m (k + 2 * r)
        (curvedSmoothIterL g k r α)) t) := by
    dsimp only [uR]; rw [← hrLiftCExtL2_smooth]; exact hl
  change hrToTorusVal (uL - c • uR) t = 0
  rw [hsub, hsm, hstar, huR, hit, hpt, sub_self]

/-- **Smooth curved Weil primitive Hodge star identity**:
for every smooth `g`-primitive `(p, q)`-form `α` (`p + q = k ≤ m`),
`⋆_g α = (primitiveStarSign k * weilFactor p q / (m - k)!) • L_g^{m - k} α`. -/
theorem curvedSmooth_weil_primitive_star {m p q : ℕ} (g : SmoothKahlerMetric m)
    (hkm : p + q ≤ m) {α : ComplexSmoothForm m (p + q)} (hα : α ∈ SmoothFormPQ m p q)
    (hprim : ∀ k' : ℕ, (hk : p + q = k' + 2) →
      curvedSmoothLambda g k'
        (liftCExtSmooth (cExtFormCast hk).toLinearIsometry.toContinuousLinearMap α) = 0) :
    cSmoothCurvedHodgeStar g (by omega : p + q ≤ 2 * m) α =
      (primitiveStarSign (p + q) * weilFactor p q / ((m - (p + q)).factorial : ℂ)) •
        liftCExtSmooth
          (cExtFormCast (show (p + q) + 2 * (m - (p + q)) = 2 * m - (p + q) by omega)
            ).toLinearIsometry.toContinuousLinearMap
          (curvedSmoothIterL g (p + q) (m - (p + q)) α) := by
  apply complexSmoothToL2_injective
  have heq := sub_eq_zero.mp ((hrToTorusVal_eq_zero_iff _).mp
    (curvedSmooth_weil_ae g hkm hα (curvedSmooth_prim_ae g hprim)))
  simpa [map_smul] using heq

/-- Metric-independent wedge-and-integrate pairing `∫_{𝕋^{2m}} α ∧ β` on smooth forms,
matching `curvedSerrePairing` identically on harmonic forms. -/
def curvedWedgeIntegral {m k : ℕ} (hk : k ≤ 2 * m)
    (α : ComplexSmoothForm m k) (β : ComplexSmoothForm m (2 * m - k)) : ℂ :=
  ⟪complexSmoothToL2 m k
      (((-1 : ℂ) ^ (k * (2 * m - k))) •
        liftCExtSmooth
          (cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
            ).toLinearIsometry.toContinuousLinearMap
          (cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) β)),
    complexSmoothToL2 m k α⟫_ℂ

/-- Curved Hodge–Riemann bilinear form on smooth `k`-forms (`k ≤ m`):
`Q_g(α, β) = (hodgeRiemannSign k / (m - k)!) * ∫_{𝕋^{2m}} α ∧ L_g^{m - k} β`. -/
def curvedHodgeRiemannForm {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) (hk : k ≤ m)
    (α β : ComplexSmoothForm m k) : ℂ :=
  (hodgeRiemannSign k / ((m - k).factorial : ℂ)) *
    curvedWedgeIntegral (show k ≤ 2 * m by omega) α
      (liftCExtSmooth
        (cExtFormCast (show k + 2 * (m - k) = 2 * m - k by omega)
          ).toLinearIsometry.toContinuousLinearMap
        (curvedSmoothIterL g k (m - k) β))

theorem curvedWedgeIntegral_cconj_hodgeStar {m k : ℕ} (g : SmoothKahlerMetric m)
    (hk : k ≤ 2 * m) (α β : ComplexSmoothForm m k) :
    curvedWedgeIntegral hk α (Complexify.cconj (cSmoothCurvedHodgeStar g hk β)) =
      curvedSmoothInner g k β α := by
  rw [curvedWedgeIntegral, cSmoothCurvedHodgeStar_apply,
    show Complexify.cconj (Complexify.mapLM (smoothHodgeStarPair (Nat.add_sub_of_le hk))
        (cSmoothMetricWeight g k β)) = cSmoothBarStarFlat hk (cSmoothMetricWeight g k β) from rfl,
    cSmoothBarStarFlat_cSmoothBarStarFlat, smul_smul, ← mul_pow,
    show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul]
  rfl

theorem curvedSmoothIterL_cconj {m k r : ℕ} (g : SmoothKahlerMetric m)
    (α : ComplexSmoothForm m k) :
    curvedSmoothIterL g k r (Complexify.cconj α) =
      Complexify.cconj (curvedSmoothIterL g k r α) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [curvedSmoothIterL_succ, curvedSmoothIterL_succ, ih]
    exact Complexify.ext rfl (by
      change smoothMatOp (curvedLefschetzSmooth g (k + 2 * r)) (-(curvedSmoothIterL g k r α).im) =
        -(smoothMatOp (curvedLefschetzSmooth g (k + 2 * r)) (curvedSmoothIterL g k r α).im)
      exact map_neg _ _)

private theorem curvedSmoothIterL_mem_formPQ {m p q r : ℕ} (g : SmoothKahlerMetric m)
    {α : ComplexSmoothForm m (p + q)} (hα : α ∈ SmoothFormPQ m p q) :
    liftCExtSmooth
      (cExtFormCast (show (p + q) + 2 * r = (p + r) + (q + r) by omega)
        ).toLinearIsometry.toContinuousLinearMap
      (curvedSmoothIterL g (p + q) r α) ∈ SmoothFormPQ m (p + r) (q + r) := by
  induction r with
  | zero =>
    have hs : liftCExtSmooth (cExtFormCast (rfl : p + q = p + q)
        ).toLinearIsometry.toContinuousLinearMap α = α :=
      complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
    change liftCExtSmooth (cExtFormCast (rfl : p + q = p + q)
      ).toLinearIsometry.toContinuousLinearMap α ∈ SmoothFormPQ m p q
    rw [hs]; exact hα
  | succ r ih =>
    have hstep := curvedSmoothL_mem_formPQ g ih
    have hcomm : ∀ {a b : ℕ} (he : a = b) (x : ComplexSmoothForm m a),
        curvedSmoothL g b (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap
          x) = liftCExtSmooth (cExtFormCast (show a + 2 = b + 2 by omega)
            ).toLinearIsometry.toContinuousLinearMap (curvedSmoothL g a x) := by
      intro _ _ he _; subst he
      have hs : ∀ {c : ℕ} (y : ComplexSmoothForm m c),
          liftCExtSmooth (cExtFormCast (rfl : c = c)).toLinearIsometry.toContinuousLinearMap y =
            y := fun y => complexSmoothCoeff_ext fun ν => by
              simp [liftCExtSmooth_coeff, cExtFormCast_refl]
      rw [hs, hs]
    refine fun ν => ?_
    have h0 := hstep ν
    rw [curvedSmoothIterL_succ, liftCExtSmooth_coeff]
    rw [hcomm, liftCExtSmooth_coeff, liftCExtSmooth_coeff] at h0
    change cExtFormCast _ (cExtFormCast _ _) ∈ FormPQ m (p + r + 1) (q + r + 1) at h0
    rw [cExtFormCast_cExtFormCast] at h0
    exact h0

private theorem formPQ_cconj {m p q : ℕ} {α : ComplexSmoothForm m (p + q)}
    (hα : α ∈ SmoothFormPQ m p q) :
    liftCExtSmooth (cExtFormCast (show p + q = q + p by omega)
      ).toLinearIsometry.toContinuousLinearMap (Complexify.cconj α) ∈ SmoothFormPQ m q p := by
  intro ν
  rw [liftCExtSmooth_coeff, complexSmoothCoeff_cconj]
  exact cconj_mem_formPQ (hα (-ν))

private theorem liftCExtSmooth_cExtFormCast_refl {m c : ℕ} (y : ComplexSmoothForm m c) :
    liftCExtSmooth (cExtFormCast (rfl : c = c)).toLinearIsometry.toContinuousLinearMap y = y :=
  complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]

private theorem curvedSmoothIterL_cExtFormCast {m a b : ℕ} (g : SmoothKahlerMetric m)
    (he : a = b) (r : ℕ) (x : ComplexSmoothForm m a) :
    curvedSmoothIterL g b r
      (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap x) =
    liftCExtSmooth (cExtFormCast (show a + 2 * r = b + 2 * r by omega)
      ).toLinearIsometry.toContinuousLinearMap (curvedSmoothIterL g a r x) := by
  subst he
  rw [liftCExtSmooth_cExtFormCast_refl, liftCExtSmooth_cExtFormCast_refl]

private theorem liftCExtSmooth_cExtFormCast_cconj {m a b : ℕ} (he : a = b)
    (x : ComplexSmoothForm m a) :
    liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap (Complexify.cconj x) =
    Complexify.cconj (liftCExtSmooth (cExtFormCast he).toLinearIsometry.toContinuousLinearMap
      x) := by
  subst he
  rw [liftCExtSmooth_cExtFormCast_refl, liftCExtSmooth_cExtFormCast_refl]

private theorem barHodgeStar_cExtFormCast {m a b : ℕ} (he : a = b) (hb : b ≤ 2 * m)
    (ha : a ≤ 2 * m) (x : CExtForm m a) :
    barHodgeStar hb (cExtFormCast he x) =
      cExtFormCast (show 2 * m - a = 2 * m - b by omega) (barHodgeStar ha x) := by
  subst he; rfl

private theorem formPQ_cExtFormCast_eq {m a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {z : CExtForm m (a₁ + b₁)} (hz : z ∈ FormPQ m a₁ b₁) :
    cExtFormCast (by rw [ha, hb]) z ∈ FormPQ m a₂ b₂ := by
  subst ha; subst hb; rwa [cExtFormCast_refl]

private theorem cast_barStar_cast_pair {m a b c₁ c₂ d e : ℕ}
    (h1 : a = b) (h2 : b = c₁) (h3 : 2 * m - c₁ = e)
    (h5 : a = c₂) (h6 : 2 * m - c₂ = d) (h4 : d = e) (hc₁ : c₁ ≤ 2 * m) (hc₂ : c₂ ≤ 2 * m)
    (x : CExtForm m a) :
    cExtFormCast h4 (cExtFormCast h6 (barHodgeStar hc₂ (cExtFormCast h5 x))) =
      cExtFormCast h3 (barHodgeStar hc₁ (cExtFormCast h2 (cExtFormCast h1 x))) := by
  subst h1; subst h2; subst h3; subst h5; subst h6; rfl

private theorem curvedSmooth_iterL_barStar_mem_formPQAt {m p q p' q' : ℕ}
    (g : SmoothKahlerMetric m) (hkm : p + q ≤ m) (h2 : p' + q' = p + q)
    {β : ComplexSmoothForm m (p' + q')} (hβ : β ∈ SmoothFormPQ m p' q') (ν : Freq (2 * m)) :
    complexSmoothCoeff
      (((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) •
        liftCExtSmooth
          (cExtFormCast (show 2 * m - (2 * m - (p + q)) = p + q by omega)
            ).toLinearIsometry.toContinuousLinearMap
          (cSmoothBarStarFlat (show 2 * m - (p + q) ≤ 2 * m by omega)
            (liftCExtSmooth
              (cExtFormCast (show (p + q) + 2 * (m - (p + q)) = 2 * m - (p + q) by omega)
                ).toLinearIsometry.toContinuousLinearMap
              (curvedSmoothIterL g (p + q) (m - (p + q))
                (liftCExtSmooth (cExtFormCast h2).toLinearIsometry.toContinuousLinearMap
                  (Complexify.cconj β)))))) ν ∈ FormPQAt m p' q' (p + q) := by
  let r := m - (p + q)
  have hbc : liftCExtSmooth (cExtFormCast (show p' + q' = q' + p' by omega)
      ).toLinearIsometry.toContinuousLinearMap (Complexify.cconj β) ∈ SmoothFormPQ m q' p' :=
    formPQ_cconj hβ
  have hit := curvedSmoothIterL_mem_formPQ g (r := r) hbc (-ν)
  rw [liftCExtSmooth_coeff, curvedSmoothIterL_cExtFormCast, liftCExtSmooth_coeff] at hit
  change cExtFormCast _ (cExtFormCast _ _) ∈ FormPQ m (q' + r) (p' + r) at hit
  rw [cExtFormCast_cExtFormCast] at hit
  let γ : CExtForm m ((q' + r) + (p' + r)) :=
    cExtFormCast (show (p' + q') + 2 * r = (q' + r) + (p' + r) by omega)
      (complexSmoothCoeff (curvedSmoothIterL g (p' + q') r (Complexify.cconj β)) (-ν))
  have hmem : cExtFormCast (show 2 * m - ((q' + r) + (p' + r)) = (m - (q' + r)) + (m - (p' + r)) by
      omega) (barHodgeStar (show (q' + r) + (p' + r) ≤ 2 * m by omega) γ) ∈
      FormPQ m (m - (q' + r)) (m - (p' + r)) :=
    barHodgeStar_mem_formPQ (show q' + r ≤ m by omega) (show p' + r ≤ m by omega) hit
  rw [complexSmoothCoeff_smul, liftCExtSmooth_coeff, cSmoothBarStarFlat_coeff, FormPQAt,
    dite_eq_left h2]
  refine ⟨((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) •
    cExtFormCast (show 2 * m - ((q' + r) + (p' + r)) = p' + q' by omega)
      (barHodgeStar (show (q' + r) + (p' + r) ≤ 2 * m by omega) γ), ?_, ?_⟩
  · refine Submodule.smul_mem _ _ ?_
    have hmem' : cExtFormCast
        (show (m - (q' + r)) + (m - (p' + r)) = p' + q' by omega)
        (cExtFormCast (show 2 * m - ((q' + r) + (p' + r)) =
          (m - (q' + r)) + (m - (p' + r)) by omega)
          (barHodgeStar (show (q' + r) + (p' + r) ≤ 2 * m by omega) γ)) ∈
        FormPQ m p' q' :=
      formPQ_cExtFormCast_eq (by omega) (by omega) hmem
    rwa [cExtFormCast_cExtFormCast] at hmem'
  · rw [map_smul]
    congr 1
    dsimp only [γ]
    rw [liftCExtSmooth_coeff, curvedSmoothIterL_cExtFormCast, liftCExtSmooth_coeff]
    generalize complexSmoothCoeff (curvedSmoothIterL g (p' + q') (m - (p + q))
      (Complexify.cconj β)) (-ν) = z
    have hq_eq : q' + (m - (p + q)) + (p' + (m - (p + q))) =
        (p' + q') + 2 * (m - (p + q)) := by omega
    have hr_eq : (p' + q') + 2 * (m - (p + q)) = (p + q) + 2 * (m - (p + q)) := by omega
    have hc_eq : (p + q) + 2 * (m - (p + q)) = 2 * m - (p + q) := by omega
    exact cast_barStar_cast_pair hr_eq hc_eq
      (show 2 * m - (2 * m - (p + q)) = p + q by omega)
      hq_eq.symm (show 2 * m - (q' + (m - (p + q)) + (p' + (m - (p + q)))) = p' + q' by omega)
      h2 (by omega) (by omega) z

/-- **First Hodge–Riemann Bilinear Relation**: bidegree orthogonality of `Q_g`:
for `α ∈ SmoothFormPQ m p q` and `β ∈ SmoothFormPQ m p' q'` with `p + q = p' + q' = k ≤ m`
and `(p, q) ≠ (p', q')`, `Q_g(α, β̄) = 0`. -/
theorem curvedHodgeRiemannForm_formPQ_orth {m p q p' q' k : ℕ} (g : SmoothKahlerMetric m)
    (hk : k ≤ m) (h1 : p + q = k) (h2 : p' + q' = k) (hne : (p, q) ≠ (p', q'))
    {α : ComplexSmoothForm m (p + q)} (hα : α ∈ SmoothFormPQ m p q)
    {β : ComplexSmoothForm m (p' + q')} (hβ : β ∈ SmoothFormPQ m p' q') :
    curvedHodgeRiemannForm g k hk
      (liftCExtSmooth (cExtFormCast h1).toLinearIsometry.toContinuousLinearMap α)
      (liftCExtSmooth (cExtFormCast h2).toLinearIsometry.toContinuousLinearMap
        (Complexify.cconj β)) = 0 := by
  subst h1
  rw [curvedHodgeRiemannForm, liftCExtSmooth_cExtFormCast_refl, curvedWedgeIntegral,
    complexL2_inner_eq_tsum]
  have hterm : ∀ ν : Freq (2 * m),
      ⟪complexSobolevCoeff (complexSmoothToL2 m (p + q)
          (((-1 : ℂ) ^ ((p + q) * (2 * m - (p + q)))) •
            liftCExtSmooth
              (cExtFormCast (show 2 * m - (2 * m - (p + q)) = p + q by omega)
                ).toLinearIsometry.toContinuousLinearMap
              (cSmoothBarStarFlat (show 2 * m - (p + q) ≤ 2 * m by omega)
                (liftCExtSmooth
                  (cExtFormCast (show (p + q) + 2 * (m - (p + q)) = 2 * m - (p + q) by omega)
                    ).toLinearIsometry.toContinuousLinearMap
                  (curvedSmoothIterL g (p + q) (m - (p + q))
                    (liftCExtSmooth (cExtFormCast h2).toLinearIsometry.toContinuousLinearMap
                      (Complexify.cconj β))))))) ν,
       complexSobolevCoeff (complexSmoothToL2 m (p + q) α) ν⟫_ℂ = 0 := fun ν => by
    rw [complexSmoothToL2_coeff, complexSmoothToL2_coeff]
    have hL_star := curvedSmooth_iterL_barStar_mem_formPQAt g hk h2 hβ ν
    have hα_at : complexSmoothCoeff α ν ∈ FormPQAt m p q (p + q) := by
      rw [FormPQAt, dite_eq_left (rfl : p + q = p + q)]
      exact ⟨_, hα ν, cExtFormCast_refl _⟩
    exact formPQ_orthogonal (Ne.symm hne) hL_star hα_at
  simp_rw [hterm]; rw [tsum_zero, mul_zero]

private theorem curvedWedgeIntegral_smul_right {m k : ℕ} (hk : k ≤ 2 * m) (c : ℂ)
    (α : ComplexSmoothForm m k) (β : ComplexSmoothForm m (2 * m - k)) :
    curvedWedgeIntegral hk α (c • β) = c * curvedWedgeIntegral hk α β := by
  unfold curvedWedgeIntegral
  have h1 : ((-1 : ℂ) ^ (k * (2 * m - k))) •
      liftCExtSmooth (cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
        ).toLinearIsometry.toContinuousLinearMap
        (cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) (c • β)) =
      conj c • (((-1 : ℂ) ^ (k * (2 * m - k))) •
        liftCExtSmooth (cExtFormCast (show 2 * m - (2 * m - k) = k by omega)
          ).toLinearIsometry.toContinuousLinearMap
          (cSmoothBarStarFlat (show 2 * m - k ≤ 2 * m by omega) β)) := by
    rw [map_smulₛₗ, map_smul, smul_comm]
  rw [h1, map_smul, inner_smul_left, Complex.conj_conj]

/-- **Second Hodge–Riemann Bilinear Relation**: for every smooth `g`-primitive `(p, q)`-form `α`
(`p + q = k ≤ m`),
`weilFactor p q * Q_g(α, ᾱ) = curvedSmoothInner g (p + q) α α`. -/
theorem curvedHodgeRiemannForm_primitive_eq_inner {m p q : ℕ} (g : SmoothKahlerMetric m)
    (hkm : p + q ≤ m) {α : ComplexSmoothForm m (p + q)} (hα : α ∈ SmoothFormPQ m p q)
    (hprim : ∀ k' : ℕ, (hk : p + q = k' + 2) →
      curvedSmoothLambda g k'
        (liftCExtSmooth (cExtFormCast hk).toLinearIsometry.toContinuousLinearMap α) = 0) :
    weilFactor p q * curvedHodgeRiemannForm g (p + q) hkm α (Complexify.cconj α) =
      curvedSmoothInner g (p + q) α α := by
  let k := p + q
  let r := m - k
  have hfac_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hsign_ne : primitiveStarSign k ≠ 0 := by simp [primitiveStarSign]
  have hw_ne : weilFactor p q ≠ 0 := weilFactor_ne_zero p q
  let c : ℂ := primitiveStarSign k * weilFactor p q / (r.factorial : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hsign_ne hw_ne) hfac_ne
  have hweil := curvedSmooth_weil_primitive_star g hkm hα hprim
  have hinv : liftCExtSmooth
      (cExtFormCast (show k + 2 * r = 2 * m - k by omega)
        ).toLinearIsometry.toContinuousLinearMap (curvedSmoothIterL g k r α) =
      c⁻¹ • cSmoothCurvedHodgeStar g (by omega : k ≤ 2 * m) α := by
    rw [hweil, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  rw [curvedHodgeRiemannForm, curvedSmoothIterL_cconj, liftCExtSmooth_cExtFormCast_cconj, hinv,
    Complexify.cconj_smul_complex, curvedWedgeIntegral_smul_right,
    curvedWedgeIntegral_cconj_hodgeStar]
  have hcoeff_one : weilFactor p q * ((hodgeRiemannSign k / (r.factorial : ℂ)) * conj c⁻¹) = 1 := by
    dsimp only [c, k]
    rw [map_inv₀, map_div₀, conj_primitiveStarSign_mul_weilFactor p q]
    have hhr_ne : hodgeRiemannSign (p + q) ≠ 0 := by simp [hodgeRiemannSign]
    rw [Complex.conj_natCast r.factorial]
    field_simp [hfac_ne, hhr_ne, hw_ne]
  change weilFactor p q * ((hodgeRiemannSign k / (r.factorial : ℂ)) *
      (conj c⁻¹ * curvedSmoothInner g k α α)) = curvedSmoothInner g k α α
  calc weilFactor p q * ((hodgeRiemannSign k / (r.factorial : ℂ)) *
          (conj c⁻¹ * curvedSmoothInner g k α α))
      = (weilFactor p q * ((hodgeRiemannSign k / (r.factorial : ℂ)) * conj c⁻¹)) *
          curvedSmoothInner g k α α := by ring
    _ = curvedSmoothInner g k α α := by rw [hcoeff_one, one_mul]

/-- Strict positivity in the Second Hodge–Riemann Bilinear Relation. -/
theorem curvedHodgeRiemannForm_primitive_pos {m p q : ℕ} (g : SmoothKahlerMetric m)
    (hkm : p + q ≤ m) {α : ComplexSmoothForm m (p + q)} (hα : α ∈ SmoothFormPQ m p q)
    (hprim : ∀ k' : ℕ, (hk : p + q = k' + 2) →
      curvedSmoothLambda g k'
        (liftCExtSmooth (cExtFormCast hk).toLinearIsometry.toContinuousLinearMap α) = 0) :
    0 ≤ (weilFactor p q * curvedHodgeRiemannForm g (p + q) hkm α (Complexify.cconj α)).re ∧
    (0 < (weilFactor p q * curvedHodgeRiemannForm g (p + q) hkm α (Complexify.cconj α)).re ↔
      α ≠ 0) := by
  rw [curvedHodgeRiemannForm_primitive_eq_inner g hkm hα hprim]
  refine ⟨curvedSmoothInner_re_nonneg g α, ?_⟩
  constructor
  · intro hpos h0; subst h0
    simp [curvedSmoothInner_eq_curvedL2] at hpos
  · intro hne
    refine lt_of_le_of_ne (curvedSmoothInner_re_nonneg g α) fun heq => hne ?_
    have h0 : curvedSmoothInner g (p + q) α α = 0 := by
      rw [curvedSmoothInner_eq_curvedL2, inner_self_eq_norm_sq_to_K] at heq ⊢
      have hn : ‖curvedSmoothToComplexL2 g (p + q) α‖ ^ 2 = 0 := by
        simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using heq.symm
      rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hn]; simp
    exact (curvedSmoothInner_self_eq_zero_iff g (p + q) α).mp h0

end BotgeAnalysis2Lean.Kahler
