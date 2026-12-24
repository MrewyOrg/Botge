/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.LipschitzWeights
public import BotgeAnalysis2Lean.Curved.PeriodicBump

/-!
# Tier B (Part 2): Gårding's inequality for arbitrary Lipschitz metrics

For any uniformly elliptic `ℤⁿ`-periodic Lipschitz Riemannian metric `g` (no smallness assumption
on `g`), this module proves **Gårding's inequality** (`curved_garding_ineq`):

`∃ cG CG : ℝ, 0 < cG ∧ 0 ≤ CG ∧ ∀ ω : SobolevForm n k 1,`
`  cG * ‖ω‖_{H¹}² ≤ ‖d_g ω‖_g² + ‖d*_g ω‖_g² + CG * ‖ω‖_g²`,

by freezing `g` on the smooth quadratic partition of unity `pou n N hN` and collapsing all
principal and `O(1/N²)` freezing-error sums via `pou_sum_sq`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators
open Filter Topology MeasureTheory

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Partition-of-unity Leibniz, freezing, and metric norm bounds -/

private theorem torusProj_surj (n : ℕ) : Function.Surjective (torusProj n) := fun t => by
  choose x hx using fun i : Fin n => QuotientAddGroup.mk_surjective (t i)
  exact ⟨x, funext hx⟩

private theorem torusL2Equiv_symm_mulL2Periodic {n : ℕ}
    (a : (Fin n → ℝ) → ℝ) (ha_m : Measurable a)
    (M : ℝ) (hM : 0 ≤ M) (ha_bd : ∀ x, |a x| ≤ M) (u : SobolevScalar n 0) :
    (torusL2Equiv n).symm (mulL2PeriodicCLM a ha_m M hM ha_bd u) =
      mulLp2CLM (periodicToTorusFun a) (measurable_periodicToTorusFun ha_m).aestronglyMeasurable
        M hM (Filter.Eventually.of_forall fun _ => ha_bd _) ((torusL2Equiv n).symm u) :=
  LinearIsometryEquiv.symm_apply_apply _ _

private theorem mulSmooth_comm_metricH1 {n k : ℕ} (φ : SmoothPeriodic n)
    (Mφ : ℝ) (hMφ : 0 ≤ Mφ) (hφ_bd : ∀ x, |φ x| ≤ Mφ)
    (g : LipschitzMetric n) (ω : SobolevForm n k 1) :
    metricH1Op g k (mulSmooth1FormCLM φ ω) = mulSmooth1FormCLM φ (metricH1Op g k ω) := by
  refine flatFormEmbed_injective (by norm_num : (0 : ℝ) ≤ 1) ?_
  rw [embed_metricH1Op, mulSmooth1FormCLM_embed, mulSmooth1FormCLM_embed, embed_metricH1Op]
  apply WithLp.ofLp_injective 2; funext I; apply (torusL2Equiv n).symm.injective; apply Lp.ext
  have hφ_ae : ∀ (η : L2Form n k) (J : FormIdx n k),
      (formToTorusLp (mulSmooth0FormCLM φ η) J : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
      fun t => periodicToTorusFun φ.toFun t * formToTorusLp η J t := fun η J => by
    rw [mulSmooth0FormCLM_eq_mulL2 φ Mφ hMφ hφ_bd η]
    have hmul_eq : formToTorusLp (WithLp.toLp 2 fun P =>
          mulL2PeriodicCLM φ.toFun φ.continuous.measurable Mφ hMφ hφ_bd (η.ofLp P)) J =
        mulLp2CLM (periodicToTorusFun φ.toFun)
          (measurable_periodicToTorusFun φ.continuous.measurable).aestronglyMeasurable
          Mφ hMφ (Filter.Eventually.of_forall fun _ => hφ_bd _) (formToTorusLp η J) :=
      LinearIsometryEquiv.symm_apply_apply _ _
    rw [hmul_eq]
    exact coeFn_mulLp2CLM (periodicToTorusFun φ.toFun)
      (measurable_periodicToTorusFun φ.continuous.measurable).aestronglyMeasurable
      Mφ hMφ (Filter.Eventually.of_forall fun _ => hφ_bd _) (formToTorusLp η J)
  have hm_ae := fun η J => formToTorusLp_matMul (fun x => metricWeightMatrix k (g.g x))
    (g.toRoughMetric.weight_measurable k) (metricHi g.c₀ g.C₀ n k)
    (metricHi_pos g.hc₀ g.hle n k).le
    (fun x P Q => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) P Q) η J
  let ω0 := flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω
  filter_upwards [hm_ae (mulSmooth0FormCLM φ ω0) I, ae_all_iff.mpr (hφ_ae ω0),
    hφ_ae (metricOp g.toRoughMetric k ω0) I, hm_ae ω0 I] with t h1 h2 h3 h4
  change formToTorusLp (matMulL2FormCLM (fun x => metricWeightMatrix k (g.g x))
      (g.toRoughMetric.weight_measurable k) (metricHi g.c₀ g.C₀ n k)
      (metricHi_pos g.hc₀ g.hle n k).le
      (fun x P Q => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) P Q)
      (mulSmooth0FormCLM φ ω0)) I t =
    formToTorusLp (mulSmooth0FormCLM φ (metricOp g.toRoughMetric k ω0)) I t
  rw [h1, h3]
  change _ = periodicToTorusFun φ.toFun t *
    formToTorusLp (matMulL2FormCLM (fun x => metricWeightMatrix k (g.g x))
      (g.toRoughMetric.weight_measurable k) (metricHi g.c₀ g.C₀ n k)
      (metricHi_pos g.hc₀ g.hle n k).le
      (fun x P Q => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) P Q)
      ω0) I t
  rw [h4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [h2 J]; ring

private theorem integral_finset_sum_torus {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin n) → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (torusMeasure n)) :
    ∫ t, ∑ i ∈ s, f i t ∂(torusMeasure n) = ∑ i ∈ s, ∫ t, f i t ∂(torusMeasure n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_int : ∀ t_s : Finset ι, (∀ i ∈ t_s, Integrable (f i) (torusMeasure n)) →
        Integrable (fun t => ∑ i ∈ t_s, f i t) (torusMeasure n) := fun t_s ht => by
      induction t_s using Finset.induction_on with
      | empty => simp
      | insert b u hb ihu =>
        simp_rw [Finset.sum_insert hb]
        exact (ht b (Finset.mem_insert_self b u)).add
          (ihu fun i hi => ht i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hsum_int s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem pou_norm_sq {n k N : ℕ} (hN : 3 ≤ N) (ω : L2Form n k) :
    ∑ α : Fin n → Fin N, ‖mulSmooth0FormCLM (pou n N hN α) ω‖ ^ 2 = ‖ω‖ ^ 2 := by
  have hscalar : ∀ u : SobolevScalar n 0,
      ∑ α : Fin n → Fin N, ‖mulSmooth0CLM (pou n N hN α) u‖ ^ 2 = ‖u‖ ^ 2 := fun u => by
    let u_lp := (torusL2Equiv n).symm u
    have hsq : ∀ α : Fin n → Fin N,
        ‖mulSmooth0CLM (pou n N hN α) u‖ ^ 2 =
          ∫ t, (periodicToTorusFun (pou n N hN α).toFun t * u_lp t) ^ 2 ∂(torusMeasure n) :=
      fun α => by
        have hφ_bd : ∀ x, |pou n N hN α x| ≤ 1 := fun x => by
          have h1 := Finset.single_le_sum (fun b _ => sq_nonneg (pou n N hN b x))
            (Finset.mem_univ α)
          rw [pou_sum_sq] at h1
          nlinarith [sq_abs (pou n N hN α x), abs_nonneg (pou n N hN α x)]
        rw [mulSmooth0CLM_eq_mulL2 (pou n N hN α) 1 zero_le_one hφ_bd u]
        have h1 : ‖mulL2PeriodicCLM (pou n N hN α).toFun (pou n N hN α).continuous.measurable
              1 zero_le_one hφ_bd u‖ =
            ‖mulLp2CLM (periodicToTorusFun (pou n N hN α).toFun)
              (measurable_periodicToTorusFun
                (pou n N hN α).continuous.measurable).aestronglyMeasurable
              1 zero_le_one (Filter.Eventually.of_forall fun _ => hφ_bd _) u_lp‖ := by
          rw [← torusL2Equiv_symm_mulL2Periodic, LinearIsometryEquiv.norm_map]
        rw [h1, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def (𝕜 := ℝ)]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_mulLp2CLM _ _ 1 zero_le_one _ u_lp] with t ht
        rw [ht]; simp only [RCLike.inner_apply, conj_trivial, pow_two]
    simp_rw [hsq]
    have hint_α : ∀ α : Fin n → Fin N,
        Integrable (fun t => (periodicToTorusFun (pou n N hN α).toFun t * u_lp t) ^ 2)
          (torusMeasure n) := fun α =>
      ((Lp.memLp u_lp).integrable_sq).mono'
        ((((measurable_periodicToTorusFun (pou n N hN α).continuous.measurable)
          |>.aestronglyMeasurable).mul (Lp.aestronglyMeasurable _)).pow 2)
        (Filter.Eventually.of_forall fun t => by
          change |(periodicToTorusFun (pou n N hN α).toFun t * u_lp t) ^ 2| ≤ _
          rw [abs_of_nonneg (sq_nonneg _), mul_pow]
          obtain ⟨x, rfl⟩ := torusProj_surj n t
          rw [periodicToTorusFun_apply (pou n N hN α).periodic x]
          have h1 := Finset.single_le_sum (fun b _ => sq_nonneg (pou n N hN b x))
            (Finset.mem_univ α)
          rw [pou_sum_sq] at h1
          nlinarith [sq_nonneg (u_lp (torusProj n x))])
    rw [← integral_finset_sum_torus Finset.univ _ fun α _ => hint_α α]
    have hrhs : ‖u‖ ^ 2 = ∫ t, (u_lp t) ^ 2 ∂(torusMeasure n) := by
      rw [show ‖u‖ = ‖u_lp‖ from (LinearIsometryEquiv.norm_map _ _).symm,
        ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def (𝕜 := ℝ)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by
        simp only [RCLike.inner_apply, conj_trivial, pow_two])
    rw [hrhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    obtain ⟨x, rfl⟩ := torusProj_surj n t
    simp_rw [periodicToTorusFun_apply (pou n N hN _).periodic x, mul_pow, ← Finset.sum_mul,
      pou_sum_sq, one_mul]
  simp_rw [sobolevForm_norm_sq_eq_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ => hscalar (ω.ofLp I)

private theorem norm_mulL2_le_of_mul_le {n : ℕ}
    (a b : (Fin n → ℝ) → ℝ) (ha_m : Measurable a) (hb_m : Measurable b)
    (ha_p : IsPeriodicZ a) (hb_p : IsPeriodicZ b)
    (Ma Mb C : ℝ) (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hC : 0 ≤ C)
    (ha_bd : ∀ x, |a x| ≤ Ma) (hb_bd : ∀ x, |b x| ≤ Mb)
    (hpt : ∀ x, |a x| ≤ C * |b x|) (u : SobolevScalar n 0) :
    ‖mulL2PeriodicCLM a ha_m Ma hMa ha_bd u‖ ≤
      C * ‖mulL2PeriodicCLM b hb_m Mb hMb hb_bd u‖ := by
  have hsq : ∀ (f : (Fin n → ℝ) → ℝ) (hf_m : Measurable f) (Mf : ℝ) (hMf : 0 ≤ Mf)
      (hf_bd : ∀ x, |f x| ≤ Mf),
      ‖mulL2PeriodicCLM f hf_m Mf hMf hf_bd u‖ ^ 2 =
        ∫ t, (periodicToTorusFun f t * (torusL2Equiv n).symm u t) ^ 2 ∂(torusMeasure n) :=
    fun f hf_m Mf hMf hf_bd => by
      let lp := mulLp2CLM (periodicToTorusFun f)
        (measurable_periodicToTorusFun hf_m).aestronglyMeasurable Mf hMf
        (Filter.Eventually.of_forall fun _ => hf_bd _)
      have h1 : ‖mulL2PeriodicCLM f hf_m Mf hMf hf_bd u‖ =
          ‖lp ((torusL2Equiv n).symm u)‖ := by
        change ‖torusL2Equiv n (lp ((torusL2Equiv n).symm u))‖ = _
        exact LinearIsometryEquiv.norm_map _ _
      rw [h1, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def (𝕜 := ℝ)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_mulLp2CLM _ _ Mf hMf _ ((torusL2Equiv n).symm u)] with t ht
      rw [ht]; simp only [RCLike.inner_apply, conj_trivial, pow_two]
  have hsq_le : ‖mulL2PeriodicCLM a ha_m Ma hMa ha_bd u‖ ^ 2 ≤
      (C * ‖mulL2PeriodicCLM b hb_m Mb hMb hb_bd u‖) ^ 2 := by
    rw [hsq a ha_m Ma hMa ha_bd, mul_pow, hsq b hb_m Mb hMb hb_bd, ← integral_const_mul]
    have hdom : Integrable (fun t =>
        C ^ 2 * (periodicToTorusFun b t * (torusL2Equiv n).symm u t) ^ 2) (torusMeasure n) :=
      (((Lp.memLp ((torusL2Equiv n).symm u)).integrable_sq.const_mul (Mb ^ 2)).mono'
        ((((measurable_periodicToTorusFun hb_m).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable _)).pow 2)
        (Filter.Eventually.of_forall fun t => by
          change |(periodicToTorusFun b t * (torusL2Equiv n).symm u t) ^ 2| ≤ _
          rw [abs_of_nonneg (sq_nonneg _), mul_pow]
          obtain ⟨x, rfl⟩ := torusProj_surj n t
          rw [periodicToTorusFun_apply hb_p x]
          have hb1 : (b x) ^ 2 ≤ Mb ^ 2 :=
            sq_le_sq.mpr (by simpa [abs_of_nonneg hMb] using hb_bd x)
          exact mul_le_mul_of_nonneg_right hb1 (sq_nonneg _))).const_mul (C ^ 2)
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hdom
      (Filter.Eventually.of_forall fun t => ?_)
    obtain ⟨x, rfl⟩ := torusProj_surj n t
    dsimp only
    rw [periodicToTorusFun_apply ha_p x, periodicToTorusFun_apply hb_p x]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
    rw [sq_abs, mul_pow, sq_abs] at h1
    change (a x * (torusL2Equiv n).symm u (torusProj n x)) ^ 2 ≤
      C ^ 2 * (b x * (torusL2Equiv n).symm u (torusProj n x)) ^ 2
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  exact le_of_sq_le_sq hsq_le (mul_nonneg hC (norm_nonneg _))

private theorem flatD_mulSmooth_leibniz {n k : ℕ} (φ : SmoothPeriodic n) (ω : SobolevForm n k 1) :
    flatD n k 0 1 (by norm_num) (mulSmooth1FormCLM φ ω) =
      mulSmooth0FormCLM φ (flatD n k 0 1 (by norm_num) ω) +
      WithLp.toLp 2 fun J => ∑ j : Fin n, if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) •
          mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ)
            (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (ω.ofLp (eraseIdx J j hj)))
      else 0 := by
  apply WithLp.ofLp_injective 2; funext J; ext m
  rw [flatD_apply, scalarSumCoeff, WithLp.ofLp_add, Pi.add_apply, SobolevScalar.add_coeff,
    mulSmooth0FormCLM, sobolevFormMap_apply, flatD_apply]
  have hms : (mulSmooth0CLM φ (∑ j : Fin n, if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) • partialDeriv n j 0 1 (by norm_num) (ω.ofLp (eraseIdx J j hj))
    else 0)).coeff m =
      ∑ j : Fin n, if hj : j ∈ J.val then
        (wedgeSign j (J.val.erase j) : ℂ) *
          (mulSmooth0CLM φ
            (partialDeriv n j 0 1 (by norm_num) (ω.ofLp (eraseIdx J j hj)))).coeff m
      else 0 := by
    rw [map_sum, coeff_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj, map_smul, SobolevScalar.smul_coeff]
    · rw [dite_eq_right hj, dite_eq_right hj, map_zero, SobolevScalar.zero_coeff]
  change (∑ j : Fin n, (if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) • partialDeriv n j 0 1 (by norm_num)
        ((mulSmooth1FormCLM φ ω).ofLp (eraseIdx J j hj)) else 0).coeff m) = _
  rw [hms, WithLp.ofLp_toLp, coeff_finset_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj,
      show (mulSmooth1FormCLM φ ω).ofLp (eraseIdx J j hj) =
        mulSmooth1CLM φ (ω.ofLp (eraseIdx J j hj)) from rfl,
      mulSmooth1CLM_leibniz φ j (ω.ofLp (eraseIdx J j hj)),
      SobolevScalar.smul_coeff, SobolevScalar.smul_coeff, SobolevScalar.add_coeff,
      mul_add, add_comm]
  · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, SobolevScalar.zero_coeff, add_zero]

private theorem flatCodiff_mulSmooth_leibniz {n k : ℕ} (φ : SmoothPeriodic n)
    (η : SobolevForm n (k + 1) 1) :
    flatCodiff n k 0 1 (by norm_num) (mulSmooth1FormCLM φ η) =
      mulSmooth0FormCLM φ (flatCodiff n k 0 1 (by norm_num) η) +
      WithLp.toLp 2 fun I => ∑ j : Fin n, if hj : j ∉ I.val then
        (-wedgeSign j I.val) •
          mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ)
            (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (η.ofLp (insertIdx I j hj)))
      else 0 := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatCodiff_apply, scalarSumCoeff, WithLp.ofLp_add, Pi.add_apply, SobolevScalar.add_coeff,
    mulSmooth0FormCLM, sobolevFormMap_apply, flatCodiff_apply]
  have hms : (mulSmooth0CLM φ (∑ j : Fin n, if hj : j ∉ I.val then
      (-wedgeSign j I.val) • partialDeriv n j 0 1 (by norm_num) (η.ofLp (insertIdx I j hj))
    else 0)).coeff m =
      ∑ j : Fin n, if hj : j ∉ I.val then
        ((-wedgeSign j I.val : ℝ) : ℂ) *
          (mulSmooth0CLM φ
            (partialDeriv n j 0 1 (by norm_num) (η.ofLp (insertIdx I j hj)))).coeff m
      else 0 := by
    rw [map_sum, coeff_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ I.val
    · rw [dite_eq_left hj, dite_eq_left hj, map_smul, SobolevScalar.smul_coeff]
    · rw [dite_eq_right hj, dite_eq_right hj, map_zero, SobolevScalar.zero_coeff]
  change (∑ j : Fin n, (if hj : j ∉ I.val then
      (-wedgeSign j I.val) • partialDeriv n j 0 1 (by norm_num)
        ((mulSmooth1FormCLM φ η).ofLp (insertIdx I j hj)) else 0).coeff m) = _
  rw [hms, WithLp.ofLp_toLp, coeff_finset_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∉ I.val
  · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj,
      show (mulSmooth1FormCLM φ η).ofLp (insertIdx I j hj) =
        mulSmooth1CLM φ (η.ofLp (insertIdx I j hj)) from rfl,
      mulSmooth1CLM_leibniz φ j (η.ofLp (insertIdx I j hj)),
      SobolevScalar.smul_coeff, SobolevScalar.smul_coeff, SobolevScalar.add_coeff,
      mul_add, add_comm]
  · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, SobolevScalar.zero_coeff, add_zero]

private theorem metricOp_norm_le {n k : ℕ} (g : RoughMetric n) (ω : L2Form n k) :
    ‖metricOp g k ω‖ ≤ metricHi g.c₀ g.C₀ n k * ‖ω‖ := by
  have hlo : 0 < metricLo g.c₀ g.C₀ n k := metricLo_pos g.hc₀ g.hle n k
  have hhi : 0 < metricHi g.c₀ g.C₀ n k := metricHi_pos g.hc₀ g.hle n k
  have h1 : ∀ u : L2Form n k, 0 ≤ ⟪metricOp g k u, u⟫ := fun u =>
    (mul_nonneg hlo.le (sq_nonneg ‖u‖)).trans (metricOp_quad_bounds g k u).1
  have h2 : ∀ u : L2Form n k, ⟪metricOp g k u, u⟫ ≤ metricHi g.c₀ g.C₀ n k * ‖u‖ ^ 2 :=
    fun u => (metricOp_quad_bounds g k u).2
  have hcs : ∀ u v : L2Form n k,
      ⟪metricOp g k u, v⟫ ^ 2 ≤ ⟪metricOp g k u, u⟫ * ⟪metricOp g k v, v⟫ := fun u v => by
    by_cases h0 : ⟪metricOp g k v, v⟫ = 0
    · have hv0 : v = 0 := by
        have hlv := (metricOp_quad_bounds g k v).1
        have hsq0 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
      simp [hv0]
    · have hpos : 0 < ⟪metricOp g k v, v⟫ := lt_of_le_of_ne (h1 v) (Ne.symm h0)
      have hq : 0 ≤ ⟪metricOp g k (u - (⟪metricOp g k u, v⟫ / ⟪metricOp g k v, v⟫) • v),
          u - (⟪metricOp g k u, v⟫ / ⟪metricOp g k v, v⟫) • v⟫ := h1 _
      have hsym : ⟪metricOp g k v, u⟫ = ⟪metricOp g k u, v⟫ := by
        calc ⟪metricOp g k v, u⟫ = ⟪v, metricOp g k u⟫ := metricOp_isSymmetric g k v u
          _ = ⟪metricOp g k u, v⟫ := real_inner_comm _ _
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hsym] at hq
      have hsimp : ⟪metricOp g k u, v⟫ / ⟪metricOp g k v, v⟫ * ⟪metricOp g k u, v⟫ +
          ⟪metricOp g k u, v⟫ / ⟪metricOp g k v, v⟫ * ⟪metricOp g k u, v⟫ -
          ⟪metricOp g k u, v⟫ / ⟪metricOp g k v, v⟫ *
            (⟪metricOp g k u, v⟫ / ⟪metricOp g k v, v⟫ * ⟪metricOp g k v, v⟫) =
          ⟪metricOp g k u, v⟫ ^ 2 / ⟪metricOp g k v, v⟫ := by
        field_simp [hpos.ne']; ring
      have hle := (div_le_iff₀ hpos).mp (by linarith :
        ⟪metricOp g k u, v⟫ ^ 2 / ⟪metricOp g k v, v⟫ ≤ ⟪metricOp g k u, u⟫)
      linarith
  have hsq : ‖metricOp g k ω‖ ^ 4 ≤
      (metricHi g.c₀ g.C₀ n k * ‖ω‖ * ‖metricOp g k ω‖) ^ 2 := by
    have h := hcs ω (metricOp g k ω)
    rw [real_inner_self_eq_norm_sq] at h
    calc ‖metricOp g k ω‖ ^ 4 = (‖metricOp g k ω‖ ^ 2) ^ 2 := by ring
      _ ≤ ⟪metricOp g k ω, ω⟫ * ⟪metricOp g k (metricOp g k ω), metricOp g k ω⟫ := h
      _ ≤ (metricHi g.c₀ g.C₀ n k * ‖ω‖ ^ 2) *
            (metricHi g.c₀ g.C₀ n k * ‖metricOp g k ω‖ ^ 2) :=
          mul_le_mul (h2 ω) (h2 _) (h1 _) (by positivity)
      _ = (metricHi g.c₀ g.C₀ n k * ‖ω‖ * ‖metricOp g k ω‖) ^ 2 := by ring
  by_cases hw0 : ‖metricOp g k ω‖ = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ‖metricOp g k ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    have h2' : ‖metricOp g k ω‖ ^ 2 ≤ (metricHi g.c₀ g.C₀ n k * ‖ω‖) ^ 2 := by
      nlinarith [sq_pos_of_pos hw_pos]
    exact le_of_sq_le_sq h2' (by positivity)

theorem metricOp_norm_sq_le {n k : ℕ} (g : RoughMetric n) (ω : L2Form n k) :
    ‖metricOp g k ω‖ ^ 2 ≤
      (metricHi g.c₀ g.C₀ n k) ^ 2 / metricLo g.c₀ g.C₀ n k * ‖(⟨ω⟩ : CurvedL2Form g k)‖ ^ 2 := by
  have hlo : 0 < metricLo g.c₀ g.C₀ n k := metricLo_pos g.hc₀ g.hle n k
  have hsq : ‖metricOp g k ω‖ ^ 2 ≤ (metricHi g.c₀ g.C₀ n k) ^ 2 * ‖ω‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (metricOp_norm_le g ω) 2
  have hq : metricLo g.c₀ g.C₀ n k * ‖ω‖ ^ 2 ≤ ‖(⟨ω⟩ : CurvedL2Form g k)‖ ^ 2 := by
    rw [CurvedL2Form.norm_sq_def]; exact (metricOp_quad_bounds g k ω).1
  have hω_le : ‖ω‖ ^ 2 ≤ (metricLo g.c₀ g.C₀ n k)⁻¹ * ‖(⟨ω⟩ : CurvedL2Form g k)‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hlo.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlo.ne', one_mul] at this
  calc ‖metricOp g k ω‖ ^ 2
      ≤ (metricHi g.c₀ g.C₀ n k) ^ 2 * ‖ω‖ ^ 2 := hsq
    _ ≤ (metricHi g.c₀ g.C₀ n k) ^ 2 *
          ((metricLo g.c₀ g.C₀ n k)⁻¹ * ‖(⟨ω⟩ : CurvedL2Form g k)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hω_le (by positivity)
    _ = _ := by ring

private theorem weight_diff_lip {n k : ℕ} (g : LipschitzMetric n) (x₀ : Fin n → ℝ)
    (J L : FormIdx n k) :
    LipschitzWith (g.weightLipConst k)
      (fun x => metricWeightMatrix k (g.g x₀) J L - metricWeightMatrix k (g.g x) J L) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, show (metricWeightMatrix k (g.g x₀) J L - metricWeightMatrix k (g.g x) J L) -
        (metricWeightMatrix k (g.g x₀) J L - metricWeightMatrix k (g.g y) J L) =
        metricWeightMatrix k (g.g y) J L - metricWeightMatrix k (g.g x) J L by ring,
      abs_sub_comm, ← Real.dist_eq]
    exact (g.weight_lip_uniform k J L).dist_le_mul x y

private theorem weight_diff_per {n k : ℕ} (g : LipschitzMetric n) (x₀ : Fin n → ℝ)
    (J L : FormIdx n k) :
    IsPeriodicZ (fun x => metricWeightMatrix k (g.g x₀) J L - metricWeightMatrix k (g.g x) J L) :=
  fun x m => by
    dsimp only
    rw [show metricWeightMatrix k (g.g (x + fun i => (m i : ℝ))) J L =
        metricWeightMatrix k (g.g x) J L from g.toRoughMetric.weight_periodic k J L x m]

private theorem weight_diff_bd {n k : ℕ} (g : LipschitzMetric n) (x₀ : Fin n → ℝ)
    (J L : FormIdx n k) (x : Fin n → ℝ) :
    |metricWeightMatrix k (g.g x₀) J L - metricWeightMatrix k (g.g x) J L| ≤
      2 * metricHi g.c₀ g.C₀ n k := by
  have h1 := metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x₀) J L
  have h2 := metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) J L
  calc _ ≤ |metricWeightMatrix k (g.g x₀) J L| + |metricWeightMatrix k (g.g x) J L| := abs_sub _ _
    _ ≤ metricHi g.c₀ g.C₀ n k + metricHi g.c₀ g.C₀ n k := add_le_add h1 h2
    _ = 2 * metricHi g.c₀ g.C₀ n k := by ring

private theorem freezing_deriv_bound {n k N : ℕ} (hN : 3 ≤ N) (α : Fin n → Fin N)
    (g : LipschitzMetric n) (J L : FormIdx n k) (j : Fin n) (B_dφ : ℝ) (hBdφ_nn : 0 ≤ B_dφ)
    (hBdφ : ∀ x, |SmoothPeriodic.partialDeriv n j (pou n N hN α) x| ≤ B_dφ)
    (u : SobolevScalar n 1) :
    let x₀ : Fin n → ℝ := fun i => ((α i).1 : ℝ) / (N : ℝ)
    let φ := pou n N hN α
    let hi_k := metricHi g.c₀ g.C₀ n k
    let hhi_k : 0 ≤ hi_k := (metricHi_pos g.hc₀ g.hle n k).le
    ‖partialDeriv n j 0 1 (by norm_num)
        (metricWeightMatrix k (g.g x₀) J L • mulSmooth1CLM φ u -
          mulLipH1CLM (fun x => metricWeightMatrix k (g.g x) J L)
            (g.weight_lip_uniform k J L) (g.toRoughMetric.weight_periodic k J L)
            hi_k hhi_k
            (fun x => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) J L)
            (mulSmooth1CLM φ u))‖ ^ 2 ≤
      3 * ((g.weightLipConst k : ℝ) ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2) *
          ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 +
      3 * ((g.weightLipConst k : ℝ) / (N : ℝ)) ^ 2 *
          ‖mulSmooth0CLM φ (partialDeriv n j 0 1 (by norm_num) u)‖ ^ 2 := by
  intro x₀ φ hi_k hhi_k
  let a : (Fin n → ℝ) → ℝ := fun x =>
    metricWeightMatrix k (g.g x₀) J L - metricWeightMatrix k (g.g x) J L
  have ha_lip := weight_diff_lip g x₀ J L
  have ha_per := weight_diff_per g x₀ J L
  let M_a : ℝ := 2 * hi_k
  have hM_a : 0 ≤ M_a := by positivity
  have ha_bd : ∀ x, |a x| ≤ M_a := weight_diff_bd g x₀ J L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x => by
    have hsq := Finset.single_le_sum (fun b _ => sq_nonneg (pou n N hN b x)) (Finset.mem_univ α)
    rw [pou_sum_sq] at hsq
    nlinarith [sq_abs (φ x), abs_nonneg (φ x)]
  have hsub_eq :
      metricWeightMatrix k (g.g x₀) J L • mulSmooth1CLM φ u -
        mulLipH1CLM (fun x => metricWeightMatrix k (g.g x) J L)
          (g.weight_lip_uniform k J L) (g.toRoughMetric.weight_periodic k J L)
          hi_k hhi_k
          (fun x => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) J L)
          (mulSmooth1CLM φ u) =
      mulLipH1CLM a ha_lip ha_per M_a hM_a ha_bd (mulSmooth1CLM φ u) := by
    apply sobolevEmbed_injective (by norm_num : (0 : ℝ) ≤ 1)
    rw [map_sub, map_smul, mulLipH1CLM_embed, mulLipH1CLM_embed]
    apply (torusL2Equiv n).symm.injective; apply Lp.ext
    let u_lp := (torusL2Equiv n).symm
      (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1CLM φ u))
    have hsm : ((torusL2Equiv n).symm (metricWeightMatrix k (g.g x₀) J L •
          sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1CLM φ u)) :
        UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
        fun t => metricWeightMatrix k (g.g x₀) J L * u_lp t := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (metricWeightMatrix k (g.g x₀) J L) u_lp] with t ht
      simpa [Pi.smul_apply, smul_eq_mul] using ht
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub
        ((torusL2Equiv n).symm (metricWeightMatrix k (g.g x₀) J L •
          sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1CLM φ u)))
        ((torusL2Equiv n).symm (mulL2PeriodicCLM (fun x => metricWeightMatrix k (g.g x) J L)
          (g.toRoughMetric.weight_measurable k J L) hi_k hhi_k
          (fun x => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) J L)
          (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1CLM φ u)))),
      hsm,
      torusL2Equiv_symm_mulL2Periodic (fun x => metricWeightMatrix k (g.g x) J L)
        (g.toRoughMetric.weight_measurable k J L) hi_k hhi_k
        (fun x => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) J L)
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1CLM φ u)) ▸
        coeFn_mulLp2CLM _ _ hi_k hhi_k _ u_lp,
      torusL2Equiv_symm_mulL2Periodic a ha_lip.continuous.measurable M_a hM_a ha_bd
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1CLM φ u)) ▸
        coeFn_mulLp2CLM _ _ M_a hM_a _ u_lp] with t hs h1 h2 h3
    rw [hs, Pi.sub_apply, h1, h2, h3]
    obtain ⟨x, rfl⟩ := torusProj_surj n t
    rw [periodicToTorusFun_apply (g.toRoughMetric.weight_periodic k J L) x,
      periodicToTorusFun_apply ha_per x]
    change metricWeightMatrix k (g.g x₀) J L * u_lp (torusProj n x) -
      metricWeightMatrix k (g.g x) J L * u_lp (torusProj n x) =
      (metricWeightMatrix k (g.g x₀) J L - metricWeightMatrix k (g.g x) J L) * u_lp (torusProj n x)
    ring
  rw [hsub_eq, mulLipH1CLM_leibniz a ha_lip ha_per M_a hM_a ha_bd j (mulSmooth1CLM φ u),
    mulSmooth1CLM_leibniz φ j u, map_add]
  let u0 := sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u
  let du := partialDeriv n j 0 1 (by norm_num) u
  let t1 := mulL2PeriodicCLM (lipWeakDeriv a j)
    (measurable_lipWeakDeriv ha_lip.continuous.measurable j)
    (g.weightLipConst k : ℝ) (g.weightLipConst k).coe_nonneg (abs_lipWeakDeriv_le ha_lip j)
    (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1CLM φ u))
  let t2 := mulL2PeriodicCLM a ha_lip.continuous.measurable M_a hM_a ha_bd
    (mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) u0)
  let t3 := mulL2PeriodicCLM a ha_lip.continuous.measurable M_a hM_a ha_bd (mulSmooth0CLM φ du)
  have htri : ‖t1 + (t2 + t3)‖ ^ 2 ≤ 3 * (‖t1‖ ^ 2 + ‖t2‖ ^ 2 + ‖t3‖ ^ 2) := by
    have hsum : ‖t1 + (t2 + t3)‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ :=
      (norm_add_le t1 (t2 + t3)).trans (by linarith [norm_add_le t2 t3])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    nlinarith [sq_nonneg (‖t1‖ - ‖t2‖), sq_nonneg (‖t1‖ - ‖t3‖), sq_nonneg (‖t2‖ - ‖t3‖)]
  have ht1 : ‖t1‖ ≤ (g.weightLipConst k : ℝ) * ‖u0‖ := by
    have hnorm_φu : ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (mulSmooth1CLM φ u)‖ ≤ ‖u0‖ := by
      rw [mulSmooth1CLM_embed, mulSmooth0CLM_eq_mulL2 φ 1 zero_le_one hφ_bd]
      have h1 := (mulL2PeriodicCLM φ.toFun φ.continuous.measurable 1 zero_le_one hφ_bd).le_opNorm u0
      have h2 := opNorm_mulL2PeriodicCLM_le φ.toFun φ.continuous.measurable 1 zero_le_one hφ_bd
      nlinarith [norm_nonneg u0]
    exact ((mulL2PeriodicCLM _ _ _ _ _).le_opNorm _).trans
      (mul_le_mul (opNorm_mulL2PeriodicCLM_le _ _ _ _ _) hnorm_φu
        (norm_nonneg _) (g.weightLipConst k).coe_nonneg)
  have ht2 : ‖t2‖ ≤ M_a * B_dφ * ‖u0‖ := by
    calc ‖t2‖ ≤ M_a * ‖mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) u0‖ :=
          ((mulL2PeriodicCLM _ _ M_a hM_a ha_bd).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (opNorm_mulL2PeriodicCLM_le _ _ _ _ _) (norm_nonneg _))
      _ ≤ M_a * (B_dφ * ‖u0‖) :=
          mul_le_mul_of_nonneg_left (mulSmooth0CLM_partial_norm_le φ j B_dφ hBdφ_nn hBdφ u0) hM_a
      _ = M_a * B_dφ * ‖u0‖ := by ring
  have ht3 : ‖t3‖ ≤ ((g.weightLipConst k : ℝ) / (N : ℝ)) * ‖mulSmooth0CLM φ du‖ := by
    have hcomp : t3 = mulL2PeriodicCLM (fun x => a x * φ x)
        (ha_lip.continuous.measurable.mul φ.continuous.measurable) M_a hM_a
        (fun x => by
          rw [abs_mul]
          calc |a x| * |φ x| ≤ M_a * 1 := mul_le_mul (ha_bd x) (hφ_bd x) (abs_nonneg _) hM_a
            _ = M_a := mul_one _) du := by
      change mulL2PeriodicCLM a _ M_a hM_a ha_bd (mulSmooth0CLM φ du) = _
      rw [mulSmooth0CLM_eq_mulL2 φ 1 zero_le_one hφ_bd]
      apply (torusL2Equiv n).symm.injective; apply Lp.ext
      rw [torusL2Equiv_symm_mulL2Periodic, torusL2Equiv_symm_mulL2Periodic,
        torusL2Equiv_symm_mulL2Periodic]
      filter_upwards [coeFn_mulLp2CLM _ _ M_a hM_a _ _,
        coeFn_mulLp2CLM _ _ 1 zero_le_one _ _,
        coeFn_mulLp2CLM (periodicToTorusFun (fun x => a x * φ x)) _ M_a hM_a _ _]
        with t h1 h2 h3
      rw [h1, h2, h3]
      obtain ⟨x, rfl⟩ := torusProj_surj n t
      rw [periodicToTorusFun_apply ha_per x, periodicToTorusFun_apply φ.periodic x,
        periodicToTorusFun_apply (fun y m => congrArg₂ (· * ·) (ha_per y m) (φ.periodic y m)) x]
      ring
    rw [hcomp, mulSmooth0CLM_eq_mulL2 φ 1 zero_le_one hφ_bd]
    exact norm_mulL2_le_of_mul_le (fun x => a x * φ x) φ.toFun _ φ.continuous.measurable
      (fun y m => congrArg₂ (· * ·) (ha_per y m) (φ.periodic y m))
      φ.periodic M_a 1 ((g.weightLipConst k : ℝ) / (N : ℝ)) hM_a zero_le_one (by positivity)
      (fun x => by
        rw [abs_mul]
        calc |a x| * |φ x| ≤ M_a * 1 := mul_le_mul (ha_bd x) (hφ_bd x) (abs_nonneg _) hM_a
          _ = M_a := mul_one _)
      hφ_bd
      (fun x => by
        rw [abs_mul]
        by_cases hφ0 : φ x = 0
        · simp [hφ0]
        · choose m hm using fun i : Fin n => pou_support_coord n N hN α hφ0 i
          have ha_eq : a x = a (x - fun i => (m i : ℝ)) := by
            have := ha_per (x - fun i => (m i : ℝ)) m
            simpa only [sub_add_cancel] using this
          have hdist : dist (x - fun i => (m i : ℝ)) x₀ ≤ 1 / (N : ℝ) := by
            rw [dist_eq_norm]
            exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
              rw [Pi.sub_apply, Real.norm_eq_abs,
                show (x - fun i => (m i : ℝ)) i - x₀ i = x i - x₀ i - (m i : ℝ) by simp; ring]
              exact (hm i).le
          have hdiff : |a x| ≤ (g.weightLipConst k : ℝ) / (N : ℝ) := by
            have ha0 : a x₀ = 0 := by dsimp [a]; ring
            rw [ha_eq, ← sub_zero (a (x - fun i => (m i : ℝ))), ← ha0, ← Real.dist_eq]
            calc dist (a (x - fun i => (m i : ℝ))) (a x₀)
                ≤ (g.weightLipConst k : ℝ) * dist (x - fun i => (m i : ℝ)) x₀ :=
                  ha_lip.dist_le_mul _ _
              _ ≤ (g.weightLipConst k : ℝ) * (1 / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdist (g.weightLipConst k).coe_nonneg
              _ = (g.weightLipConst k : ℝ) / (N : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)) du
  have hs1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
  have hs2 := pow_le_pow_left₀ (norm_nonneg _) ht2 2
  have hs3 := pow_le_pow_left₀ (norm_nonneg _) ht3 2
  rw [mul_pow] at hs1 hs2 hs3
  linarith [htri, hs1, hs2, hs3]

private theorem garding_lhs_pou_bound {n k N : ℕ} (hN : 3 ≤ N) (g : LipschitzMetric n)
    (α : Fin n → Fin N) (B_dφ : ℝ) (hBdφ_nn : 0 ≤ B_dφ)
    (hBdφ : ∀ (j : Fin n) (x : Fin n → ℝ),
      |SmoothPeriodic.partialDeriv n j (pou n N hN α) x| ≤ B_dφ)
    (ω : SobolevForm n k 1) :
    let φ := pou n N hN α
    let x₀ : Fin n → ℝ := fun i => ((α i).1 : ℝ) / (N : ℝ)
    let lo_k := metricLo g.c₀ g.C₀ n k
    let hi_k := metricHi g.c₀ g.C₀ n k
    let ω0 := flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω
    let v := mulSmooth1FormCLM φ ω
    (g.C₀⁻¹ * lo_k / 2) *
        (∑ j : Fin n, ‖mulSmooth0FormCLM φ
          (WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (ω.ofLp I))‖ ^ 2) -
      g.C₀⁻¹ * hi_k * (n : ℝ) * B_dφ ^ 2 * ‖ω0‖ ^ 2 ≤
    g.C₀⁻¹ *
      ∑ j : Fin n, ⟪matMulConstFormCLM (metricWeightMatrix k (g.g x₀))
        (WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)),
        WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)⟫ := by
  intro φ x₀ lo_k hi_k ω0 v
  have hlo_k : 0 < lo_k := metricLo_pos g.hc₀ g.hle n k
  have hC₀_pos : 0 < g.C₀ := lt_of_lt_of_le g.hc₀ g.hle
  have hgrad_j : ∀ j : Fin n,
      (1 / 2 : ℝ) * lo_k * ‖mulSmooth0FormCLM φ
          (WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (ω.ofLp I))‖ ^ 2 -
        lo_k * B_dφ ^ 2 * ‖ω0‖ ^ 2 ≤
      ⟪matMulConstFormCLM (metricWeightMatrix k (g.g x₀))
        (WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)),
        WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)⟫ := fun j => by
    let w : L2Form n k := WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (v.ofLp I)
    have hw_lo := (matMulConst_quad_bounds (metricWeightMatrix k (g.g x₀))
      (matQuadC_bounds_of_real _
        (metricWeightMatrix_isHermitian (g.toRoughMetric.isSpectralBounded x₀))
        (metricWeightMatrix_spectral_bounds (g.toRoughMetric.isSpectralBounded x₀))) w).1
    have hsplit_w : w =
        (WithLp.toLp 2 fun I => mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) (ω0.ofLp I)) +
        mulSmooth0FormCLM φ
          (WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (ω.ofLp I)) :=
      WithLp.ofLp_injective 2 (funext fun I => mulSmooth1CLM_leibniz φ j (ω.ofLp I))
    have hsub_w := hsplit_w ▸ norm_add_sq_ge_half
      (WithLp.toLp 2 fun I => mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) (ω0.ofLp I))
      (mulSmooth0FormCLM φ
        (WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (ω.ofLp I)))
    have hdφ_norm : ‖(WithLp.toLp 2 fun I =>
          mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) (ω0.ofLp I) : L2Form n k)‖ ^ 2 ≤
        B_dφ ^ 2 * ‖ω0‖ ^ 2 := by
      rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ => ?_
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (mulSmooth0CLM_partial_norm_le φ j B_dφ hBdφ_nn (hBdφ j) (ω0.ofLp I)) 2
    nlinarith [hlo_k]
  have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hgrad_j j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_j
  have hmul := mul_le_mul_of_nonneg_left hsum_j (by positivity : 0 ≤ g.C₀⁻¹)
  have hlo_le_hi : lo_k ≤ hi_k := metricLo_le_metricHi g.hc₀ g.hle n k
  have herr_le : g.C₀⁻¹ * (lo_k * B_dφ ^ 2 * ((n : ℝ) * ‖ω0‖ ^ 2)) ≤
      g.C₀⁻¹ * hi_k * (n : ℝ) * B_dφ ^ 2 * ‖ω0‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hlo_le_hi
      (by positivity : 0 ≤ g.C₀⁻¹ * (n : ℝ) * B_dφ ^ 2 * ‖ω0‖ ^ 2)
    linarith
  linarith [hmul, herr_le]

private theorem garding_d_pou_bound {n k N : ℕ} (hN : 3 ≤ N) (g : LipschitzMetric n)
    (α : Fin n → Fin N) (B_dφ : ℝ) (hBdφ_nn : 0 ≤ B_dφ)
    (hBdφ : ∀ (j : Fin n) (x : Fin n → ℝ),
      |SmoothPeriodic.partialDeriv n j (pou n N hN α) x| ≤ B_dφ)
    (ω : SobolevForm n k 1) :
    let φ := pou n N hN α
    let x₀ : Fin n → ℝ := fun i => ((α i).1 : ℝ) / (N : ℝ)
    let hi_k1 := metricHi g.c₀ g.C₀ n (k + 1)
    let ω0 := flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω
    let dω_f := flatD n k 0 1 (by norm_num) ω
    ⟪matMulConstFormCLM (metricWeightMatrix (k + 1) (g.g x₀))
        (flatD n k 0 1 (by norm_num) (mulSmooth1FormCLM φ ω)),
      flatD n k 0 1 (by norm_num) (mulSmooth1FormCLM φ ω)⟫ ≤
    2 * hi_k1 * ‖mulSmooth0FormCLM φ dω_f‖ ^ 2 +
      2 * hi_k1 * (Fintype.card (FormIdx n (k + 1)) : ℝ) * (n : ℝ) ^ 2 * B_dφ ^ 2 * ‖ω0‖ ^ 2 := by
  intro φ x₀ hi_k1 ω0 dω_f
  have hhi_k1 : 0 < hi_k1 := metricHi_pos g.hc₀ g.hle n (k + 1)
  have hhi := (matMulConst_quad_bounds (metricWeightMatrix (k + 1) (g.g x₀))
    (matQuadC_bounds_of_real _
      (metricWeightMatrix_isHermitian (g.toRoughMetric.isSpectralBounded x₀))
      (metricWeightMatrix_spectral_bounds (g.toRoughMetric.isSpectralBounded x₀)))
    (flatD n k 0 1 (by norm_num) (mulSmooth1FormCLM φ ω))).2
  rw [flatD_mulSmooth_leibniz] at hhi
  have htri := norm_add_sq_le_two (mulSmooth0FormCLM φ dω_f)
    (WithLp.toLp 2 fun J => ∑ j : Fin n, if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) •
        mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) (ω0.ofLp (eraseIdx J j hj))
    else 0)
  have hcomm_d : ‖(WithLp.toLp 2 fun J => ∑ j : Fin n, if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) •
          mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) (ω0.ofLp (eraseIdx J j hj))
      else 0 : L2Form n (k + 1))‖ ^ 2 ≤
      (Fintype.card (FormIdx n (k + 1)) : ℝ) * (n : ℝ) ^ 2 * B_dφ ^ 2 * ‖ω0‖ ^ 2 := by
    rw [sobolevForm_norm_sq_eq_sum]
    calc ∑ J : FormIdx n (k + 1), _
        ≤ ∑ _J : FormIdx n (k + 1), (n : ℝ) * ((n : ℝ) * B_dφ ^ 2 * ‖ω0‖ ^ 2) := by
          refine Finset.sum_le_sum fun J _ => ?_
          have hcs := norm_sum_sq_le_card (fun j : Fin n => if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) •
              mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) (ω0.ofLp (eraseIdx J j hj))
            else 0)
          rw [Fintype.card_fin] at hcs
          refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
          calc ∑ j : Fin n, _ ≤ ∑ _j : Fin n, B_dφ ^ 2 * ‖ω0‖ ^ 2 :=
                Finset.sum_le_sum fun j _ => by
                  by_cases hj : j ∈ J.val
                  · rw [dite_eq_left hj, norm_smul, Real.norm_eq_abs, abs_wedgeSign, one_mul]
                    have hbd := (mulSmooth0CLM_partial_norm_le φ j B_dφ hBdφ_nn (hBdφ j)
                      (ω0.ofLp (eraseIdx J j hj))).trans
                      (mul_le_mul_of_nonneg_left
                        (sobolevForm_coord_norm_le ω0 (eraseIdx J j hj)) hBdφ_nn)
                    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbd 2
                  · rw [dite_eq_right hj, norm_zero, zero_pow (by norm_num)]; positivity
            _ = (n : ℝ) * B_dφ ^ 2 * ‖ω0‖ ^ 2 := by simp [Finset.sum_const]; ring
      _ = _ := by simp [Finset.sum_const]; ring
  have hhi' : ⟪matMulConstFormCLM (metricWeightMatrix (k + 1) (g.g x₀))
        (mulSmooth0FormCLM φ dω_f + (WithLp.toLp 2 fun J => ∑ j : Fin n, if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) (ω0.ofLp (eraseIdx J j hj))
        else 0)),
      mulSmooth0FormCLM φ dω_f + (WithLp.toLp 2 fun J => ∑ j : Fin n, if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) (ω0.ofLp (eraseIdx J j hj))
        else 0)⟫ ≤
      hi_k1 * ‖mulSmooth0FormCLM φ dω_f + (WithLp.toLp 2 fun J => ∑ j : Fin n,
        if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ) (ω0.ofLp (eraseIdx J j hj))
        else 0)‖ ^ 2 := hhi
  have h1 := mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hcomm_d (by norm_num : (0 : ℝ) ≤ 2)))) hhi_k1.le
  calc ⟪matMulConstFormCLM (metricWeightMatrix (k + 1) (g.g x₀))
          (flatD n k 0 1 (by norm_num) (mulSmooth1FormCLM φ ω)),
        flatD n k 0 1 (by norm_num) (mulSmooth1FormCLM φ ω)⟫
      ≤ hi_k1 * _ := by rw [flatD_mulSmooth_leibniz]; exact hhi'
    _ ≤ hi_k1 * _ := h1
    _ = _ := by ring

private theorem garding_ds_comm_bound {n k' N : ℕ} (hN : 3 ≤ N) (g : LipschitzMetric n)
    (α : Fin n → Fin N) (B_dφ : ℝ) (hBdφ_nn : 0 ≤ B_dφ)
    (hBdφ : ∀ (j : Fin n) (x : Fin n → ℝ),
      |SmoothPeriodic.partialDeriv n j (pou n N hN α) x| ≤ B_dφ)
    (ω : SobolevForm n (k' + 1) 1) :
    let φ := pou n N hN α
    let hi_k := metricHi g.c₀ g.C₀ n (k' + 1)
    let cardK' := (Fintype.card (FormIdx n k') : ℝ)
    let ω0 := flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω
    ‖(WithLp.toLp 2 fun I => ∑ j : Fin n, if hj : j ∉ I.val then
      (-wedgeSign j I.val) • mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ)
        (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
          ((metricH1Op g (k' + 1) ω).ofLp (insertIdx I j hj)))
      else 0 : L2Form n k')‖ ^ 2 ≤
    cardK' * (n : ℝ) ^ 2 * hi_k ^ 2 * B_dφ ^ 2 * ‖ω0‖ ^ 2 := by
  intro φ hi_k cardK' ω0
  have hM_norm : ‖metricOp g.toRoughMetric (k' + 1) ω0‖ ≤ hi_k * ‖ω0‖ :=
    metricOp_norm_le g.toRoughMetric ω0
  rw [sobolevForm_norm_sq_eq_sum]
  calc ∑ I : FormIdx n k', _
      ≤ ∑ _I : FormIdx n k', (n : ℝ) * ((n : ℝ) * B_dφ ^ 2 * (hi_k * ‖ω0‖) ^ 2) := by
        refine Finset.sum_le_sum fun I _ => ?_
        have hcs := norm_sum_sq_le_card (fun j : Fin n => if hj : j ∉ I.val then
          (-wedgeSign j I.val) • mulSmooth0CLM (SmoothPeriodic.partialDeriv n j φ)
            (sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
              ((metricH1Op g (k' + 1) ω).ofLp (insertIdx I j hj)))
          else 0)
        rw [Fintype.card_fin] at hcs
        refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
        calc ∑ j : Fin n, _ ≤ ∑ _j : Fin n, B_dφ ^ 2 * (hi_k * ‖ω0‖) ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                by_cases hj : j ∉ I.val
                · rw [dite_eq_left hj, norm_smul, Real.norm_eq_abs, abs_neg, abs_wedgeSign,
                    one_mul]
                  have hemb_eq : sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)
                      ((metricH1Op g (k' + 1) ω).ofLp (insertIdx I j hj)) =
                      (metricOp g.toRoughMetric (k' + 1) ω0).ofLp (insertIdx I j hj) :=
                    congrFun (congrArg WithLp.ofLp (embed_metricH1Op g (k' + 1) ω)) _
                  rw [hemb_eq]
                  have hbd := (mulSmooth0CLM_partial_norm_le φ j B_dφ hBdφ_nn (hBdφ j)
                    ((metricOp g.toRoughMetric (k' + 1) ω0).ofLp (insertIdx I j hj))).trans
                    (mul_le_mul_of_nonneg_left
                      ((sobolevForm_coord_norm_le
                        (metricOp g.toRoughMetric (k' + 1) ω0) (insertIdx I j hj)).trans
                        hM_norm) hBdφ_nn)
                  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbd 2
                · rw [dite_eq_right hj, norm_zero, zero_pow (by norm_num)]; positivity
          _ = (n : ℝ) * B_dφ ^ 2 * (hi_k * ‖ω0‖) ^ 2 := by simp [Finset.sum_const]; ring
    _ = _ := by simp [Finset.sum_const, cardK']; ring

private theorem garding_ds_wdiff_bound {n k' N : ℕ} (hN : 3 ≤ N) (g : LipschitzMetric n)
    (α : Fin n → Fin N) (B_dφ : ℝ) (hBdφ_nn : 0 ≤ B_dφ)
    (hBdφ : ∀ (j : Fin n) (x : Fin n → ℝ),
      |SmoothPeriodic.partialDeriv n j (pou n N hN α) x| ≤ B_dφ)
    (ω : SobolevForm n (k' + 1) 1) :
    let φ := pou n N hN α
    let x₀ : Fin n → ℝ := fun i => ((α i).1 : ℝ) / (N : ℝ)
    let hi_k := metricHi g.c₀ g.C₀ n (k' + 1)
    let Lk := (g.weightLipConst (k' + 1) : ℝ)
    let cardK := (Fintype.card (FormIdx n (k' + 1)) : ℝ)
    let cardK' := (Fintype.card (FormIdx n k') : ℝ)
    let ω0 := flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω
    let w0 : SobolevForm n (k' + 1) 1 := WithLp.toLp 2 fun J =>
      ∑ L : FormIdx n (k' + 1), metricWeightMatrix (k' + 1) (g.g x₀) J L •
        (mulSmooth1FormCLM φ ω).ofLp L
    let wg := metricH1Op g (k' + 1) (mulSmooth1FormCLM φ ω)
    ‖flatCodiff n k' 0 1 (by norm_num) (w0 - wg)‖ ^ 2 ≤
    cardK' * (n : ℝ) * cardK * cardK *
      (3 * (n : ℝ) * (Lk ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2) * ‖ω0‖ ^ 2 +
        3 * (Lk / (N : ℝ)) ^ 2 * ∑ j : Fin n, ‖mulSmooth0FormCLM φ
          (WithLp.toLp 2 fun P => partialDeriv n j 0 1 (by norm_num) (ω.ofLp P))‖ ^ 2) := by
  intro φ x₀ hi_k Lk cardK cardK' ω0 w0 wg
  have hterm_j : ∀ (I : FormIdx n k') (j : Fin n),
      ‖if hj : j ∉ I.val then
        (-wedgeSign j I.val) • partialDeriv n j 0 1 (by norm_num)
          ((w0 - wg).ofLp (insertIdx I j hj))
      else 0‖ ^ 2 ≤
      cardK * cardK *
        (3 * (Lk ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2) * ‖ω0‖ ^ 2 +
          3 * (Lk / (N : ℝ)) ^ 2 * ‖mulSmooth0FormCLM φ
            (WithLp.toLp 2 fun P => partialDeriv n j 0 1 (by norm_num) (ω.ofLp P))‖ ^ 2) := by
    intro I j
    by_cases hj : j ∉ I.val
    · rw [dite_eq_left hj, norm_smul, Real.norm_eq_abs, abs_neg, abs_wedgeSign, one_mul]
      let J := insertIdx I j hj
      have hwdiff_eq : (w0 - wg).ofLp J = ∑ L : FormIdx n (k' + 1),
          (metricWeightMatrix (k' + 1) (g.g x₀) J L • (mulSmooth1FormCLM φ ω).ofLp L -
            mulLipH1CLM (fun x => metricWeightMatrix (k' + 1) (g.g x) J L)
              (g.weight_lip_uniform (k' + 1) J L)
              (g.toRoughMetric.weight_periodic (k' + 1) J L)
              hi_k (metricHi_pos g.hc₀ g.hle n (k' + 1)).le
              (fun x => metricWeightMatrix_entry_bound
                (g.toRoughMetric.isSpectralBounded x) J L)
              ((mulSmooth1FormCLM φ ω).ofLp L)) := by
        change (∑ L, metricWeightMatrix (k' + 1) (g.g x₀) J L • (mulSmooth1FormCLM φ ω).ofLp L) -
          (∑ L, mulLipH1CLM _ _ _ _ _ _ ((mulSmooth1FormCLM φ ω).ofLp L)) = _
        rw [← Finset.sum_sub_distrib]
      rw [hwdiff_eq, map_sum]
      have hcsL := norm_sum_sq_le_card (fun L : FormIdx n (k' + 1) =>
        partialDeriv n j 0 1 (by norm_num)
          (metricWeightMatrix (k' + 1) (g.g x₀) J L • (mulSmooth1FormCLM φ ω).ofLp L -
            mulLipH1CLM (fun x => metricWeightMatrix (k' + 1) (g.g x) J L)
              (g.weight_lip_uniform (k' + 1) J L)
              (g.toRoughMetric.weight_periodic (k' + 1) J L)
              hi_k (metricHi_pos g.hc₀ g.hle n (k' + 1)).le
              (fun x => metricWeightMatrix_entry_bound
                (g.toRoughMetric.isSpectralBounded x) J L)
              ((mulSmooth1FormCLM φ ω).ofLp L)))
      refine hcsL.trans ?_
      have hsumL : ∑ L : FormIdx n (k' + 1),
          ‖partialDeriv n j 0 1 (by norm_num)
            (metricWeightMatrix (k' + 1) (g.g x₀) J L • (mulSmooth1FormCLM φ ω).ofLp L -
              mulLipH1CLM (fun x => metricWeightMatrix (k' + 1) (g.g x) J L)
                (g.weight_lip_uniform (k' + 1) J L)
                (g.toRoughMetric.weight_periodic (k' + 1) J L)
                hi_k (metricHi_pos g.hc₀ g.hle n (k' + 1)).le
                (fun x => metricWeightMatrix_entry_bound
                  (g.toRoughMetric.isSpectralBounded x) J L)
                ((mulSmooth1FormCLM φ ω).ofLp L))‖ ^ 2 ≤
          cardK *
            (3 * (Lk ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2) * ‖ω0‖ ^ 2 +
              3 * (Lk / (N : ℝ)) ^ 2 * ‖mulSmooth0FormCLM φ
                (WithLp.toLp 2 fun P =>
                  partialDeriv n j 0 1 (by norm_num) (ω.ofLp P))‖ ^ 2) := by
        calc ∑ L : FormIdx n (k' + 1), _
            ≤ ∑ _L : FormIdx n (k' + 1),
                (3 * (Lk ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2) * ‖ω0‖ ^ 2 +
                  3 * (Lk / (N : ℝ)) ^ 2 * ‖mulSmooth0FormCLM φ
                    (WithLp.toLp 2 fun P =>
                      partialDeriv n j 0 1 (by norm_num) (ω.ofLp P))‖ ^ 2) :=
              Finset.sum_le_sum fun L _ => by
                have hf_bd := freezing_deriv_bound hN α g J L j B_dφ hBdφ_nn (hBdφ j) (ω.ofLp L)
                refine hf_bd.trans (add_le_add ?_ ?_)
                · exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _)
                      (sobolevForm_coord_norm_le ω0 L) 2) (by positivity)
                · exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _)
                      (sobolevForm_coord_norm_le (mulSmooth0FormCLM φ
                        (WithLp.toLp 2 fun P =>
                          partialDeriv n j 0 1 (by norm_num) (ω.ofLp P))) L) 2)
                    (by positivity)
          _ = cardK * _ := by simp [Finset.sum_const, cardK]; ring
      calc (Fintype.card (FormIdx n (k' + 1)) : ℝ) * ∑ L : FormIdx n (k' + 1), _
          ≤ cardK * (cardK * _) := mul_le_mul_of_nonneg_left hsumL (Nat.cast_nonneg _)
        _ = cardK * cardK * _ := by ring
    · rw [dite_eq_right hj, norm_zero, zero_pow (by norm_num)]; positivity
  rw [sobolevForm_norm_sq_eq_sum]
  calc ∑ I : FormIdx n k', ‖(flatCodiff n k' 0 1 (by norm_num) (w0 - wg)).ofLp I‖ ^ 2
      ≤ ∑ _I : FormIdx n k', (n : ℝ) * cardK * cardK *
          (3 * (n : ℝ) * (Lk ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2) * ‖ω0‖ ^ 2 +
            3 * (Lk / (N : ℝ)) ^ 2 * ∑ j : Fin n, ‖mulSmooth0FormCLM φ
              (WithLp.toLp 2 fun P => partialDeriv n j 0 1 (by norm_num) (ω.ofLp P))‖ ^ 2) :=
        Finset.sum_le_sum fun I _ => by
          rw [flatCodiff_apply]
          have hcs := norm_sum_sq_le_card (fun j : Fin n => if hj : j ∉ I.val then
            (-wedgeSign j I.val) • partialDeriv n j 0 1 (by norm_num)
              ((w0 - wg).ofLp (insertIdx I j hj))
            else 0)
          rw [Fintype.card_fin] at hcs
          refine hcs.trans ?_
          calc (n : ℝ) * ∑ j : Fin n, _
              ≤ (n : ℝ) * ∑ j : Fin n, cardK * cardK *
                  (3 * (Lk ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2) * ‖ω0‖ ^ 2 +
                    3 * (Lk / (N : ℝ)) ^ 2 * ‖mulSmooth0FormCLM φ
                      (WithLp.toLp 2 fun P => partialDeriv n j 0 1 (by norm_num) (ω.ofLp P))‖
                      ^ 2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm_j I j)
                  (Nat.cast_nonneg n)
            _ = _ := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
                ring
    _ = _ := by simp [Finset.sum_const, cardK']; ring

private theorem garding_ds_pou_bound {n k' N : ℕ} (hN : 3 ≤ N) (g : LipschitzMetric n)
    (α : Fin n → Fin N) (B_dφ : ℝ) (hBdφ_nn : 0 ≤ B_dφ)
    (hBdφ : ∀ (j : Fin n) (x : Fin n → ℝ),
      |SmoothPeriodic.partialDeriv n j (pou n N hN α) x| ≤ B_dφ)
    (ω : SobolevForm n (k' + 1) 1) :
    let φ := pou n N hN α
    let x₀ : Fin n → ℝ := fun i => ((α i).1 : ℝ) / (N : ℝ)
    let lo_k' := metricLo g.c₀ g.C₀ n k'
    let hi_k := metricHi g.c₀ g.C₀ n (k' + 1)
    let Lk := (g.weightLipConst (k' + 1) : ℝ)
    let cardK := (Fintype.card (FormIdx n (k' + 1)) : ℝ)
    let cardK' := (Fintype.card (FormIdx n k') : ℝ)
    let ω0 := flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω
    let dsg_f := flatCodiff n k' 0 1 (by norm_num) (metricH1Op g (k' + 1) ω)
    let w0 : SobolevForm n (k' + 1) 1 := WithLp.toLp 2 fun J =>
      ∑ L : FormIdx n (k' + 1), metricWeightMatrix (k' + 1) (g.g x₀) J L •
        (mulSmooth1FormCLM φ ω).ofLp L
    ⟪matMulConstFormCLM (metricWeightInvMatrix k' (g.g x₀)) (flatCodiff n k' 0 1 (by norm_num) w0),
      flatCodiff n k' 0 1 (by norm_num) w0⟫ ≤
    4 * lo_k'⁻¹ * ‖mulSmooth0FormCLM φ dsg_f‖ ^ 2 +
      4 * lo_k'⁻¹ * cardK' * (n : ℝ) *
        ((n : ℝ) * hi_k ^ 2 * B_dφ ^ 2 +
          3 * (n : ℝ) * cardK * cardK * (Lk ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2)) * ‖ω0‖ ^ 2 +
      6 * lo_k'⁻¹ * cardK' * (n : ℝ) * cardK * cardK * (Lk / (N : ℝ)) ^ 2 *
        ∑ j : Fin n, ‖mulSmooth0FormCLM φ
          (WithLp.toLp 2 fun P => partialDeriv n j 0 1 (by norm_num) (ω.ofLp P))‖ ^ 2 := by
  intro φ x₀ lo_k' hi_k Lk cardK cardK' ω0 dsg_f w0
  have hlo_k' : 0 < lo_k' := metricLo_pos g.hc₀ g.hle n k'
  have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x => by
    have hsq := Finset.single_le_sum (fun b _ => sq_nonneg (pou n N hN b x)) (Finset.mem_univ α)
    rw [pou_sum_sq] at hsq
    nlinarith [sq_abs (φ x), abs_nonneg (φ x)]
  let v := mulSmooth1FormCLM φ ω
  let wg := metricH1Op g (k' + 1) v
  let wdiff := w0 - wg
  have hsplit_w : w0 = wg + wdiff := by dsimp [wdiff]; abel
  have hds_hi : ⟪matMulConstFormCLM (metricWeightInvMatrix k' (g.g x₀))
        (flatCodiff n k' 0 1 (by norm_num) wg + flatCodiff n k' 0 1 (by norm_num) wdiff),
      flatCodiff n k' 0 1 (by norm_num) wg + flatCodiff n k' 0 1 (by norm_num) wdiff⟫ ≤
      lo_k'⁻¹ * ‖flatCodiff n k' 0 1 (by norm_num) wg +
        flatCodiff n k' 0 1 (by norm_num) wdiff‖ ^ 2 := by
    have h := (matMulConst_quad_bounds (metricWeightInvMatrix k' (g.g x₀))
      (matQuadC_bounds_of_real _
        (metricWeightInvMatrix_isHermitian (g.toRoughMetric.isSpectralBounded x₀))
        (metricWeightInvMatrix_spectral_bounds (g.toRoughMetric.isSpectralBounded x₀)))
      (flatCodiff n k' 0 1 (by norm_num) w0)).2
    rw [hsplit_w, map_add] at h
    exact h
  have hwg_eq : wg = mulSmooth1FormCLM φ (metricH1Op g (k' + 1) ω) :=
    mulSmooth_comm_metricH1 φ 1 zero_le_one hφ_bd g ω
  have hcomm_ds := garding_ds_comm_bound hN g α B_dφ hBdφ_nn hBdφ ω
  have hwdiff_bound := garding_ds_wdiff_bound hN g α B_dφ hBdφ_nn hBdφ ω
  have hwg_le : ‖flatCodiff n k' 0 1 (by norm_num) wg‖ ^ 2 ≤
      2 * ‖mulSmooth0FormCLM φ dsg_f‖ ^ 2 +
        2 * (cardK' * (n : ℝ) ^ 2 * hi_k ^ 2 * B_dφ ^ 2 * ‖ω0‖ ^ 2) := by
    rw [hwg_eq, flatCodiff_mulSmooth_leibniz]
    exact (norm_add_sq_le_two _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcomm_ds (by norm_num)))
  have hsum_le : ‖flatCodiff n k' 0 1 (by norm_num) wg +
        flatCodiff n k' 0 1 (by norm_num) wdiff‖ ^ 2 ≤
      2 * (2 * ‖mulSmooth0FormCLM φ dsg_f‖ ^ 2 +
        2 * (cardK' * (n : ℝ) ^ 2 * hi_k ^ 2 * B_dφ ^ 2 * ‖ω0‖ ^ 2)) +
      2 * (cardK' * (n : ℝ) * cardK * cardK *
        (3 * (n : ℝ) * (Lk ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2) * ‖ω0‖ ^ 2 +
          3 * (Lk / (N : ℝ)) ^ 2 * ∑ j : Fin n, ‖mulSmooth0FormCLM φ
            (WithLp.toLp 2 fun P => partialDeriv n j 0 1 (by norm_num) (ω.ofLp P))‖ ^ 2)) :=
    (norm_add_sq_le_two _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left hwg_le (by norm_num))
      (mul_le_mul_of_nonneg_left hwdiff_bound (by norm_num)))
  calc ⟪matMulConstFormCLM (metricWeightInvMatrix k' (g.g x₀))
          (flatCodiff n k' 0 1 (by norm_num) w0),
        flatCodiff n k' 0 1 (by norm_num) w0⟫
      = ⟪matMulConstFormCLM (metricWeightInvMatrix k' (g.g x₀))
          (flatCodiff n k' 0 1 (by norm_num) wg + flatCodiff n k' 0 1 (by norm_num) wdiff),
        flatCodiff n k' 0 1 (by norm_num) wg + flatCodiff n k' 0 1 (by norm_num) wdiff⟫ := by
          rw [hsplit_w, map_add]
    _ ≤ lo_k'⁻¹ * _ := hds_hi
    _ ≤ lo_k'⁻¹ * _ := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hlo_k'.le)
    _ ≤ _ := by
        have hnn : 0 ≤ lo_k'⁻¹ * cardK' * (n : ℝ) ^ 2 * cardK * cardK *
            (Lk ^ 2 + (2 * hi_k) ^ 2 * B_dφ ^ 2) * ‖ω0‖ ^ 2 := by positivity
        linarith

/-! ### Part 4: Gårding's inequality for arbitrary Lipschitz metrics (Theorem) -/

private theorem pou_deriv_bound {n N : ℕ} (hN : 3 ≤ N) (hn : 0 < n) :
    ∃ B_dφ : ℝ, 0 ≤ B_dφ ∧ ∀ (α : Fin n → Fin N) (j : Fin n) (x : Fin n → ℝ),
      |SmoothPeriodic.partialDeriv n j (pou n N hN α) x| ≤ B_dφ := by
  let f : (Fin n → Fin N) × Fin n → ℝ := fun p =>
    max 0 (Classical.choose (SmoothPeriodic.partialDeriv n p.2 (pou n N hN p.1)).exists_bound)
  let p0 : (Fin n → Fin N) × Fin n := (fun _ => ⟨0, by omega⟩, ⟨0, hn⟩)
  refine ⟨Finset.univ.sup' ⟨p0, Finset.mem_univ p0⟩ f,
    (le_max_left 0 _).trans (Finset.le_sup' f (Finset.mem_univ p0)), fun α j x => ?_⟩
  have hsp := (Classical.choose_spec
    (SmoothPeriodic.partialDeriv n j (pou n N hN α)).exists_bound).2 x
  exact hsp.trans ((le_max_right 0 _).trans (Finset.le_sup' f (Finset.mem_univ (α, j))))

private theorem grad_pou_sum {n k N : ℕ} (hN : 3 ≤ N) (ω : SobolevForm n k 1) :
    ∑ α : Fin n → Fin N, ∑ j : Fin n, ‖mulSmooth0FormCLM (pou n N hN α)
      (WithLp.toLp 2 fun I => partialDeriv n j 0 1 (by norm_num) (ω.ofLp I))‖ ^ 2 =
    ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
      partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n k)‖ ^ 2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => pou_norm_sq hN _

/-- **Gårding's inequality for arbitrary Lipschitz metrics (NO smallness assumption on `g`)**:
`∃ cG CG : ℝ, 0 < cG ∧ 0 ≤ CG ∧ ∀ ω : SobolevForm n k 1,`
`cG * ‖ω‖_{H¹}² ≤ ‖d_g ω‖_g² + ‖d*_g ω‖_g² + CG * ‖ω‖_g²`. -/
theorem curved_garding_ineq {n : ℕ} (g : LipschitzMetric n) (k : ℕ) :
    ∃ (cG CG : ℝ), 0 < cG ∧ 0 ≤ CG ∧ ∀ ω : SobolevForm n k 1,
      let ωL : CurvedL2Form g.toRoughMetric k :=
        ⟨flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω⟩
      let dω : CurvedL2Form g.toRoughMetric (k + 1) :=
        curvedDOp g.toRoughMetric k ⟨ωL, flatFormEmbed_mem_curvedDOp g k ω⟩
      let dsω : CurvedL2Form g.toRoughMetric (k - 1) :=
        match k with
        | 0 => 0
        | k' + 1 =>
          (curvedDOp g.toRoughMetric k')†
            ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω⟩,
              flatFormEmbed_mem_curvedDOp_adjoint g k' ω⟩
      cG * ‖ω‖ ^ 2 ≤ ‖dω‖ ^ 2 + ‖dsω‖ ^ 2 + CG * ‖ωL‖ ^ 2 := by
  let lo_k : ℝ := metricLo g.c₀ g.C₀ n k
  let hi_k : ℝ := metricHi g.c₀ g.C₀ n k
  have hlo_k : 0 < lo_k := metricLo_pos g.hc₀ g.hle n k
  have hhi_k : 0 < hi_k := metricHi_pos g.hc₀ g.hle n k
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, lo_k⁻¹, by norm_num, inv_nonneg.mpr hlo_k.le, fun ω => ?_⟩
    dsimp only
    have h1 := form_h1_norm_sq_split ω
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    rw [one_mul, h1]
    have hnorm : lo_k * ‖flatFormEmbed 0 k (by norm_num : (0 : ℝ) ≤ 1) ω‖ ^ 2 ≤
        ‖(⟨flatFormEmbed 0 k (by norm_num : (0 : ℝ) ≤ 1) ω⟩ :
          CurvedL2Form g.toRoughMetric k)‖ ^ 2 := by
      rw [CurvedL2Form.norm_sq_def]; exact (metricOp_quad_bounds g.toRoughMetric k _).1
    have hinv : ‖flatFormEmbed 0 k (by norm_num : (0 : ℝ) ≤ 1) ω‖ ^ 2 ≤
        lo_k⁻¹ * ‖(⟨flatFormEmbed 0 k (by norm_num : (0 : ℝ) ≤ 1) ω⟩ :
          CurvedL2Form g.toRoughMetric k)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hlo_k.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlo_k.ne', one_mul] at this
    have hd_nn : 0 ≤ ‖curvedDOp g.toRoughMetric k
        ⟨⟨flatFormEmbed 0 k (by norm_num : (0 : ℝ) ≤ 1) ω⟩,
          flatFormEmbed_mem_curvedDOp g k ω⟩‖ ^ 2 := sq_nonneg _
    cases k with
    | zero => dsimp only; linarith [sq_nonneg ‖(0 : CurvedL2Form g.toRoughMetric 0)‖]
    | succ k' =>
      dsimp only
      linarith [sq_nonneg ‖(curvedDOp g.toRoughMetric k')†
        ⟨⟨flatFormEmbed 0 (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω⟩,
          flatFormEmbed_mem_curvedDOp_adjoint g k' ω⟩‖]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hC₀_pos : 0 < g.C₀ := lt_of_lt_of_le g.hc₀ g.hle
  cases k with
  | zero =>
    obtain ⟨B_dφ, hBdφ_nn, hBdφ⟩ := pou_deriv_bound (n := n) (N := 3) (le_refl 3) hn_pos
    let lo_0 := metricLo g.c₀ g.C₀ n 0
    let hi_0 := metricHi g.c₀ g.C₀ n 0
    let lo_1 := metricLo g.c₀ g.C₀ n 1
    let hi_1 := metricHi g.c₀ g.C₀ n 1
    have hlo_0 : 0 < lo_0 := metricLo_pos g.hc₀ g.hle n 0
    have hhi_0 : 0 < hi_0 := metricHi_pos g.hc₀ g.hle n 0
    have hlo_1 : 0 < lo_1 := metricLo_pos g.hc₀ g.hle n 1
    have hhi_1 : 0 < hi_1 := metricHi_pos g.hc₀ g.hle n 1
    let α₀ : ℝ := g.C₀⁻¹ * lo_0 / 2
    let cardPou : ℝ := (Fintype.card (Fin n → Fin 3) : ℝ)
    let K_rhs : ℝ := max 1 (2 * hi_1 / lo_1)
    let C_zero : ℝ := cardPou * (g.C₀⁻¹ * hi_0 * (n : ℝ) * B_dφ ^ 2 +
      2 * hi_1 * (Fintype.card (FormIdx n 1) : ℝ) * (n : ℝ) ^ 2 * B_dφ ^ 2)
    have hα₀ : 0 < α₀ := by positivity
    have hK_pos : 0 < K_rhs := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨α₀ / K_rhs, (α₀ + C_zero) / (lo_0 * K_rhs), by positivity, by positivity, fun ω => ?_⟩
    dsimp only
    let ω0 := flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω
    let dω_f := flatD n 0 0 1 (by norm_num) ω
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) =>
      (garding_lhs_pou_bound (le_refl 3) g α B_dφ hBdφ_nn (hBdφ α) ω).trans
        ((frozen_clifford_H1_zero g (fun i => ((α i).1 : ℝ) / 3)
          (mulSmooth1FormCLM (pou n 3 (le_refl 3) α) ω)).trans
          (garding_d_pou_bound (le_refl 3) g α B_dφ hBdφ_nn (hBdφ α) ω))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [grad_pou_sum (le_refl 3) ω, pou_norm_sq (le_refl 3) dω_f] at hsum
    have hd_hi : ‖dω_f‖ ^ 2 ≤
        lo_1⁻¹ * ‖curvedDOp g.toRoughMetric 0 ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp g 0 ω⟩‖ ^ 2 := by
      have heq : (curvedDOp g.toRoughMetric 0 ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp g 0 ω⟩).ofFlat =
          dω_f := flatDOp_apply_embed ω
      have hlo := (metricOp_quad_bounds g.toRoughMetric 1 dω_f).1
      rw [CurvedL2Form.norm_sq_def, heq]
      have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlo_1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlo_1.ne', one_mul] at this
    have hω_hi : ‖ω0‖ ^ 2 ≤ lo_0⁻¹ * ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric 0)‖ ^ 2 := by
      have hlo := (metricOp_quad_bounds g.toRoughMetric 0 ω0).1
      rw [CurvedL2Form.norm_sq_def]
      have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlo_0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlo_0.ne', one_mul] at this
    have hKd : 2 * hi_1 * ‖dω_f‖ ^ 2 ≤
        K_rhs * ‖curvedDOp g.toRoughMetric 0 ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp g 0 ω⟩‖ ^ 2 := by
      calc 2 * hi_1 * ‖dω_f‖ ^ 2
          ≤ 2 * hi_1 * (lo_1⁻¹ * _) := mul_le_mul_of_nonneg_left hd_hi (by positivity)
        _ = (2 * hi_1 / lo_1) * _ := by ring
        _ ≤ K_rhs * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hfin : α₀ * ‖ω‖ ^ 2 ≤
        K_rhs * (‖curvedDOp g.toRoughMetric 0 ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp g 0 ω⟩‖ ^ 2 +
          ‖(0 : CurvedL2Form g.toRoughMetric 0)‖ ^ 2 +
          ((α₀ + C_zero) / (lo_0 * K_rhs)) * ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric 0)‖ ^ 2) := by
      rw [form_h1_norm_sq_split ω, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have hCG : K_rhs * ((α₀ + C_zero) / (lo_0 * K_rhs)) *
          ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric 0)‖ ^ 2 =
          (α₀ + C_zero) * (lo_0⁻¹ * ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric 0)‖ ^ 2) := by
        field_simp [hK_pos.ne', hlo_0.ne']
      have h1 : (α₀ + C_zero) * ‖ω0‖ ^ 2 ≤
          K_rhs * ((α₀ + C_zero) / (lo_0 * K_rhs)) *
            ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric 0)‖ ^ 2 := by
        rw [hCG]; exact mul_le_mul_of_nonneg_left hω_hi (by positivity)
      have hCz_eq : (g.C₀⁻¹ * hi_0 * (n : ℝ) * B_dφ ^ 2 +
          2 * hi_1 * (Fintype.card (FormIdx n 1) : ℝ) * (n : ℝ) ^ 2 * B_dφ ^ 2) *
          (cardPou * ‖ω0‖ ^ 2) = C_zero * ‖ω0‖ ^ 2 := by
        dsimp only [C_zero]; ring
      have hgrad_le : α₀ * ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
            partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n 0)‖ ^ 2 ≤
          2 * hi_1 * ‖dω_f‖ ^ 2 + C_zero * ‖ω0‖ ^ 2 := by
        have hsum' : α₀ * ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
              partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n 0)‖ ^ 2 -
            g.C₀⁻¹ * hi_0 * (n : ℝ) * B_dφ ^ 2 * (cardPou * ‖ω0‖ ^ 2) ≤
          2 * hi_1 * ‖dω_f‖ ^ 2 +
            2 * hi_1 * (Fintype.card (FormIdx n 1) : ℝ) * (n : ℝ) ^ 2 * B_dφ ^ 2 *
              (cardPou * ‖ω0‖ ^ 2) := hsum
        linarith [hsum', hCz_eq]
      linarith [hgrad_le, hKd, h1]
    have hdiv := mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr hK_pos.le)
    rw [← mul_assoc K_rhs⁻¹ K_rhs _, inv_mul_cancel₀ hK_pos.ne', one_mul] at hdiv
    rw [show α₀ / K_rhs * ‖ω‖ ^ 2 = K_rhs⁻¹ * (α₀ * ‖ω‖ ^ 2) by ring]
    exact hdiv
  | succ k' =>
    let lo_s := metricLo g.c₀ g.C₀ n (k' + 1)
    let hi_s := metricHi g.c₀ g.C₀ n (k' + 1)
    let lo_s1 := metricLo g.c₀ g.C₀ n (k' + 2)
    let hi_s1 := metricHi g.c₀ g.C₀ n (k' + 2)
    let lo_k' := metricLo g.c₀ g.C₀ n k'
    let hi_k' := metricHi g.c₀ g.C₀ n k'
    have hlo_s : 0 < lo_s := metricLo_pos g.hc₀ g.hle n (k' + 1)
    have hhi_s : 0 < hi_s := metricHi_pos g.hc₀ g.hle n (k' + 1)
    have hlo_s1 : 0 < lo_s1 := metricLo_pos g.hc₀ g.hle n (k' + 2)
    have hhi_s1 : 0 < hi_s1 := metricHi_pos g.hc₀ g.hle n (k' + 2)
    have hlo_k' : 0 < lo_k' := metricLo_pos g.hc₀ g.hle n k'
    have hhi_k' : 0 < hi_k' := metricHi_pos g.hc₀ g.hle n k'
    let α₀ : ℝ := g.C₀⁻¹ * lo_s / 2
    have hα₀ : 0 < α₀ := by positivity
    let Lk : ℝ := (g.weightLipConst (k' + 1) : ℝ)
    let cardK : ℝ := (Fintype.card (FormIdx n (k' + 1)) : ℝ)
    let cardK' : ℝ := (Fintype.card (FormIdx n k') : ℝ)
    let cardK1 : ℝ := (Fintype.card (FormIdx n (k' + 2)) : ℝ)
    let starC : ℝ := 6 * lo_k'⁻¹ * cardK' * (n : ℝ) * cardK * cardK * Lk ^ 2
    let N : ℕ := max 3 (Nat.ceil (Real.sqrt (2 * starC / α₀)) + 1)
    have hN : 3 ≤ N := le_max_left _ _
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hstar_small : starC / (N : ℝ) ^ 2 ≤ α₀ / 2 := by
      have h1 : Real.sqrt (2 * starC / α₀) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right _ _)))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hmul := (div_le_iff₀ hα₀).mp hsq
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2) (by norm_num : (0 : ℝ) < 2)]
      linarith
    obtain ⟨B_dφ, hBdφ_nn, hBdφ⟩ := pou_deriv_bound (n := n) (N := N) hN hn_pos
    let cardPou : ℝ := (Fintype.card (Fin n → Fin N) : ℝ)
    let K_rhs : ℝ := max (2 * hi_s1 / lo_s1) (4 * lo_k'⁻¹ * (hi_k' ^ 2 / lo_k'))
    have hK_pos : 0 < K_rhs := lt_of_lt_of_le (by positivity : 0 < 2 * hi_s1 / lo_s1)
      (le_max_left _ _)
    let C_zero : ℝ := cardPou *
      (g.C₀⁻¹ * hi_s * (n : ℝ) * B_dφ ^ 2 +
        2 * hi_s1 * cardK1 * (n : ℝ) ^ 2 * B_dφ ^ 2 +
        4 * lo_k'⁻¹ * cardK' * (n : ℝ) *
          ((n : ℝ) * hi_s ^ 2 * B_dφ ^ 2 +
            3 * (n : ℝ) * cardK * cardK * (Lk ^ 2 + (2 * hi_s) ^ 2 * B_dφ ^ 2)))
    refine ⟨(α₀ / 2) / K_rhs, ((α₀ / 2) + C_zero) / (lo_s * K_rhs),
      by positivity, by positivity, fun ω => ?_⟩
    dsimp only
    let ω0 := flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω
    let dω_f := flatD n (k' + 1) 0 1 (by norm_num) ω
    let dsg_f := flatCodiff n k' 0 1 (by norm_num) (metricH1Op g (k' + 1) ω)
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) =>
      (garding_lhs_pou_bound hN g α B_dφ hBdφ_nn (hBdφ α) ω).trans
        ((frozen_clifford_H1_succ g (fun i => ((α i).1 : ℝ) / (N : ℝ))
          (mulSmooth1FormCLM (pou n N hN α) ω)).trans
          (add_le_add (garding_d_pou_bound hN g α B_dφ hBdφ_nn (hBdφ α) ω)
            (garding_ds_pou_bound hN g α B_dφ hBdφ_nn (hBdφ α) ω)))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [grad_pou_sum hN ω, pou_norm_sq hN dω_f, pou_norm_sq hN dsg_f] at hsum
    have hd_hi : ‖dω_f‖ ^ 2 ≤
        lo_s1⁻¹ * ‖curvedDOp g.toRoughMetric (k' + 1)
          ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp g (k' + 1) ω⟩‖ ^ 2 := by
      have heq : (curvedDOp g.toRoughMetric (k' + 1)
          ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp g (k' + 1) ω⟩).ofFlat = dω_f := flatDOp_apply_embed ω
      have hlo := (metricOp_quad_bounds g.toRoughMetric (k' + 2) dω_f).1
      rw [CurvedL2Form.norm_sq_def, heq]
      have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlo_s1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlo_s1.ne', one_mul] at this
    have hds_hi : ‖dsg_f‖ ^ 2 ≤
        hi_k' ^ 2 / lo_k' * ‖(curvedDOp g.toRoughMetric k')†
          ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp_adjoint g k' ω⟩‖ ^ 2 := by
      have heq : dsg_f = metricOp g.toRoughMetric k'
          ((curvedDOp g.toRoughMetric k')†
            ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp_adjoint g k' ω⟩).ofFlat := by
        rw [curvedDOp_adjoint_apply_embed, metricOp_metricInvOp]
      rw [heq]; exact metricOp_norm_sq_le g.toRoughMetric _
    have hω_hi : ‖ω0‖ ^ 2 ≤ lo_s⁻¹ * ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2 := by
      have hlo := (metricOp_quad_bounds g.toRoughMetric (k' + 1) ω0).1
      rw [CurvedL2Form.norm_sq_def]
      have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlo_s.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlo_s.ne', one_mul] at this
    have hKd : 2 * hi_s1 * ‖dω_f‖ ^ 2 ≤
        K_rhs * ‖curvedDOp g.toRoughMetric (k' + 1)
          ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp g (k' + 1) ω⟩‖ ^ 2 := by
      calc 2 * hi_s1 * ‖dω_f‖ ^ 2
          ≤ 2 * hi_s1 * (lo_s1⁻¹ * _) := mul_le_mul_of_nonneg_left hd_hi (by positivity)
        _ = (2 * hi_s1 / lo_s1) * _ := by ring
        _ ≤ K_rhs * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hKds : 4 * lo_k'⁻¹ * ‖dsg_f‖ ^ 2 ≤
        K_rhs * ‖(curvedDOp g.toRoughMetric k')†
          ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp_adjoint g k' ω⟩‖ ^ 2 := by
      calc 4 * lo_k'⁻¹ * ‖dsg_f‖ ^ 2
          ≤ 4 * lo_k'⁻¹ * (hi_k' ^ 2 / lo_k' * _) :=
            mul_le_mul_of_nonneg_left hds_hi (by positivity)
        _ = (4 * lo_k'⁻¹ * (hi_k' ^ 2 / lo_k')) * _ := by ring
        _ ≤ K_rhs * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have habs : 6 * lo_k'⁻¹ * cardK' * (n : ℝ) * cardK * cardK * (Lk / (N : ℝ)) ^ 2 =
        starC / (N : ℝ) ^ 2 := by dsimp only [starC]; ring
    rw [habs] at hsum
    have hgnn : 0 ≤ ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
        partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n (k' + 1))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfin : (α₀ / 2) * ‖ω‖ ^ 2 ≤
        K_rhs * (‖curvedDOp g.toRoughMetric (k' + 1)
            ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp g (k' + 1) ω⟩‖ ^ 2 +
          ‖(curvedDOp g.toRoughMetric k')†
            ⟨⟨ω0⟩, flatFormEmbed_mem_curvedDOp_adjoint g k' ω⟩‖ ^ 2 +
          (((α₀ / 2) + C_zero) / (lo_s * K_rhs)) *
            ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2) := by
      rw [form_h1_norm_sq_split ω]
      have hCG : K_rhs * (((α₀ / 2) + C_zero) / (lo_s * K_rhs)) *
          ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2 =
          ((α₀ / 2) + C_zero) * (lo_s⁻¹ * ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2) :=
        by field_simp [hK_pos.ne', hlo_s.ne']
      have h1 : ((α₀ / 2) + C_zero) * ‖ω0‖ ^ 2 ≤
          K_rhs * (((α₀ / 2) + C_zero) / (lo_s * K_rhs)) *
            ‖(⟨ω0⟩ : CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2 := by
        rw [hCG]; exact mul_le_mul_of_nonneg_left hω_hi (by positivity)
      have hCz_eq : (g.C₀⁻¹ * hi_s * (n : ℝ) * B_dφ ^ 2 +
          2 * hi_s1 * cardK1 * (n : ℝ) ^ 2 * B_dφ ^ 2 +
          4 * lo_k'⁻¹ * cardK' * (n : ℝ) *
            ((n : ℝ) * hi_s ^ 2 * B_dφ ^ 2 +
              3 * (n : ℝ) * cardK * cardK * (Lk ^ 2 + (2 * hi_s) ^ 2 * B_dφ ^ 2))) *
          (cardPou * ‖ω0‖ ^ 2) = C_zero * ‖ω0‖ ^ 2 := by
        dsimp only [C_zero]; ring
      have habs_le : starC / (N : ℝ) ^ 2 * ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
            partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n (k' + 1))‖ ^ 2 ≤
          (α₀ / 2) * ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
            partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n (k' + 1))‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hstar_small hgnn
      have hgrad_le : (α₀ / 2) * ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
            partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n (k' + 1))‖ ^ 2 ≤
          2 * hi_s1 * ‖dω_f‖ ^ 2 + 4 * lo_k'⁻¹ * ‖dsg_f‖ ^ 2 + C_zero * ‖ω0‖ ^ 2 := by
        have hsum' : α₀ * ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
              partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n (k' + 1))‖ ^ 2 -
            g.C₀⁻¹ * hi_s * (n : ℝ) * B_dφ ^ 2 * (cardPou * ‖ω0‖ ^ 2) ≤
          2 * hi_s1 * ‖dω_f‖ ^ 2 +
            2 * hi_s1 * cardK1 * (n : ℝ) ^ 2 * B_dφ ^ 2 * (cardPou * ‖ω0‖ ^ 2) +
            (4 * lo_k'⁻¹ * ‖dsg_f‖ ^ 2 +
              4 * lo_k'⁻¹ * cardK' * (n : ℝ) *
                ((n : ℝ) * hi_s ^ 2 * B_dφ ^ 2 +
                  3 * (n : ℝ) * cardK * cardK * (Lk ^ 2 + (2 * hi_s) ^ 2 * B_dφ ^ 2)) *
                (cardPou * ‖ω0‖ ^ 2) +
              starC / (N : ℝ) ^ 2 * ∑ j : Fin n, ‖(WithLp.toLp 2 fun I =>
                partialDeriv n j 0 1 (by norm_num) (ω.ofLp I) : L2Form n (k' + 1))‖ ^ 2) :=
          hsum
        linarith [hsum', hCz_eq, habs_le]
      linarith [hgrad_le, hKd, hKds, h1]
    have hdiv := mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr hK_pos.le)
    rw [← mul_assoc K_rhs⁻¹ K_rhs _, inv_mul_cancel₀ hK_pos.ne', one_mul] at hdiv
    rw [show (α₀ / 2) / K_rhs * ‖ω‖ ^ 2 = K_rhs⁻¹ * ((α₀ / 2) * ‖ω‖ ^ 2) by ring]
    exact hdiv

end BotgeAnalysis2Lean.Curved
