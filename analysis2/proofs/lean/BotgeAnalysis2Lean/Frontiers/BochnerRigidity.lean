/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.BochnerWeitzenbock
public import BotgeAnalysis2Lean.Curved.SmoothMetric
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Curved Bochner Flatness Rigidity of `𝕋ⁿ` and Theorem 5.1

Bridges `BotgeAnalysis2Lean.Curved.curvedSmoothHarmonic g ⟨1, hn⟩` to coordinate smooth 1-forms
`Fin n → SmoothPeriodic n`, establishing:

* `closed_oneForm_pd_symm`: `smoothD n 1 ω = 0 ⇒ ∂_i ω_j = ∂_j ω_i`;
* `curvedInner_oneForm_eq_spIntegral`: exact equality between the `CurvedL2Form` inner product
  and `spIntegral (sqrtDetSmooth g * ∑ i j, gInvEntry g i j * η_i * ζ_j)`;
* `coclosed_oneForm_dStar1Pt_eq_zero`: every `ω ∈ curvedSmoothHarmonic g ⟨1, hn⟩` satisfies
  `dStar1Pt g (oneFormComp ω.1) = 0`;
* `gramPt_const_of_parallel`: if `∇^g η ≡ 0` and `∇^g ζ ≡ 0`, then `g⁻¹(η, ζ)` is constant on `𝕋ⁿ`;
* `bochner_flatness_rigidity`: for `1 ≤ n` and `Ric_g ≥ 0` everywhere on `𝕋ⁿ`, every harmonic
  1-form is parallel, the `n` basis harmonic 1-forms form a global parallel coframe, and
  consequently `R^p_{ijk} ≡ 0` and `Ric_{jk} ≡ 0` identically;
* `no_strictly_positive_ricci_on_torus`: no smooth Riemannian metric on `𝕋ⁿ` (`1 ≤ n`) has
  `Ric_g ≥ 0` everywhere and `Ric_g(x₀)(v, v) > 0` at some point and tangent vector;
* `thm_curved_bochner_rigidity`: **Theorem 5.1** capstone bundling all four results.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace LinearPMap ENNReal
open MeasureTheory BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 1: Coordinate 1-form bridge `AllSobolevForm n 1 ≃ (Fin n → SmoothPeriodic n)` -/

/-- Canonical degree-1 multi-index `{i} : FormIdx n 1`. -/
def oneFormIdx {n : ℕ} (i : Fin n) : FormIdx n 1 :=
  ⟨{i}, Finset.card_singleton i⟩

/-- Every `FormIdx n 1` is `oneFormIdx i` for a unique `i : Fin n`. -/
theorem eq_oneFormIdx_of_card_one {n : ℕ} (I : FormIdx n 1) :
    ∃ i : Fin n, I = oneFormIdx i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp I.prop
  exact ⟨i, Subtype.ext hi⟩

theorem oneFormIdx_injective {n : ℕ} : Function.Injective (oneFormIdx (n := n)) := fun _ _ h =>
  Finset.singleton_injective (congrArg Subtype.val h)

theorem oneFormIdx_surjective {n : ℕ} : Function.Surjective (oneFormIdx (n := n)) := fun I => by
  obtain ⟨i, hi⟩ := eq_oneFormIdx_of_card_one I
  exact ⟨i, hi.symm⟩

/-- Equivalence `Fin n ≃ FormIdx n 1`. -/
def oneFormIdxEquiv (n : ℕ) : Fin n ≃ FormIdx n 1 :=
  Equiv.ofBijective oneFormIdx ⟨oneFormIdx_injective, oneFormIdx_surjective⟩

/-- Extract the `i`-th smooth periodic component of a smooth 1-form. -/
def oneFormComp {n : ℕ} (ω : AllSobolevForm n 1) (i : Fin n) : SmoothPeriodic n :=
  allSobolevToSmooth n (ω (oneFormIdx i))

/-- Construct a smooth 1-form from its `n` smooth periodic components. -/
def mkOneForm {n : ℕ} (η : Fin n → SmoothPeriodic n) : AllSobolevForm n 1 :=
  fun I => smoothToAllSobolev n (η ((oneFormIdxEquiv n).symm I))

theorem oneFormComp_mkOneForm {n : ℕ} (η : Fin n → SmoothPeriodic n) (i : Fin n) :
    oneFormComp (mkOneForm η) i = η i := by
  dsimp only [oneFormComp, mkOneForm]
  have h : (oneFormIdxEquiv n).symm (oneFormIdx i) = i :=
    (oneFormIdxEquiv n).symm_apply_apply i
  rw [h]
  exact (smoothPeriodicEquivAllSobolev n).symm_apply_apply (η i)

theorem mkOneForm_oneFormComp {n : ℕ} (ω : AllSobolevForm n 1) :
    mkOneForm (oneFormComp ω) = ω := by
  funext I
  obtain ⟨i, rfl⟩ := eq_oneFormIdx_of_card_one I
  dsimp only [mkOneForm, oneFormComp]
  have h : (oneFormIdxEquiv n).symm (oneFormIdx i) = i :=
    (oneFormIdxEquiv n).symm_apply_apply i
  rw [h]
  exact (smoothPeriodicEquivAllSobolev n).apply_symm_apply (ω (oneFormIdx i))

theorem oneFormComp_add {n : ℕ} (ω η : AllSobolevForm n 1) (i : Fin n) :
    oneFormComp (ω + η) i = oneFormComp ω i + oneFormComp η i :=
  map_add (allSobolevToSmooth n) _ _

theorem oneFormComp_smul {n : ℕ} (c : ℝ) (ω : AllSobolevForm n 1) (i : Fin n) :
    oneFormComp (c • ω) i = c • oneFormComp ω i :=
  map_smul (allSobolevToSmooth n) c _

theorem oneFormComp_eq_zero_iff {n : ℕ} (ω : AllSobolevForm n 1) :
    (∀ i : Fin n, oneFormComp ω i = 0) ↔ ω = 0 := by
  constructor
  · intro h
    rw [← mkOneForm_oneFormComp ω]
    funext I
    simp [mkOneForm, h]
  · intro h i
    subst h
    exact map_zero (allSobolevToSmooth n)

/-- A closed smooth 1-form (`smoothD n 1 ω = 0`) has symmetric coordinate partials
`∂_i ω_j = ∂_j ω_i`. -/
theorem closed_oneForm_pd_symm {n : ℕ} {ω : AllSobolevForm n 1} (hd : smoothD n 1 ω = 0)
    (i j : Fin n) :
    SmoothPeriodic.partialDeriv n i (oneFormComp ω j) =
      SmoothPeriodic.partialDeriv n j (oneFormComp ω i) := by
  by_cases hij : i = j
  · subst hij; rfl
  let J : FormIdx n 2 := ⟨{i, j}, Finset.card_pair hij⟩
  apply (smoothPeriodicEquivAllSobolev n).injective
  ext s ν
  have hL : ((smoothToAllSobolev n (SmoothPeriodic.partialDeriv n i (oneFormComp ω j))).atLevel
      s).coeff ν = (2 * Real.pi * Complex.I * (ν i : ℂ)) * ((ω (oneFormIdx j)).atLevel 0).coeff ν
      := by
    change periodicFourierCoeff n (SmoothPeriodic.partialDeriv n i (oneFormComp ω j)) ν = _
    rw [← periodicFourierCoeff_partialDeriv n i (oneFormComp ω j) ν]
    have hfc : periodicFourierCoeff n (oneFormComp ω j) ν =
        ((ω (oneFormIdx j)).atLevel 0).coeff ν := by
      have h := congrArg (fun u : AllSobolev n => (u.atLevel 0).coeff ν)
        ((smoothPeriodicEquivAllSobolev n).apply_symm_apply (ω (oneFormIdx j)))
      exact h
    rw [hfc]; push_cast; ring
  have hR : ((smoothToAllSobolev n (SmoothPeriodic.partialDeriv n j (oneFormComp ω i))).atLevel
      s).coeff ν = (2 * Real.pi * Complex.I * (ν j : ℂ)) * ((ω (oneFormIdx i)).atLevel 0).coeff ν
      := by
    change periodicFourierCoeff n (SmoothPeriodic.partialDeriv n j (oneFormComp ω i)) ν = _
    rw [← periodicFourierCoeff_partialDeriv n j (oneFormComp ω i) ν]
    have hfc : periodicFourierCoeff n (oneFormComp ω i) ν =
        ((ω (oneFormIdx i)).atLevel 0).coeff ν := by
      have h := congrArg (fun u : AllSobolev n => (u.atLevel 0).coeff ν)
        ((smoothPeriodicEquivAllSobolev n).apply_symm_apply (ω (oneFormIdx i)))
      exact h
    rw [hfc]; push_cast; ring
  change ((smoothToAllSobolev n _).atLevel s).coeff ν =
    ((smoothToAllSobolev n _).atLevel s).coeff ν
  rw [hL, hR]
  have hdJ : ((smoothD n 1 ω J).atLevel 0).coeff ν = 0 := by rw [hd]; rfl
  rw [smoothD] at hdJ
  change (∑ k : Fin n, if hk : k ∈ J.val then
      wedgeSign k (J.val.erase k) •
        partialDeriv n k 0 (0 + 1) (by linarith) ((ω (eraseIdx J k hk)).atLevel (0 + 1))
    else 0).coeff ν = 0 at hdJ
  rw [scalarSumCoeff] at hdJ
  have hsum2 : ∑ k : Fin n, (if hk : k ∈ J.val then
      wedgeSign k (J.val.erase k) •
        partialDeriv n k 0 (0 + 1) (by linarith) ((ω (eraseIdx J k hk)).atLevel (0 + 1))
    else 0).coeff ν =
      (wedgeSign i ({j} : Finset (Fin n)) : ℂ) *
        (2 * Real.pi * Complex.I * (ν i : ℂ) * ((ω (oneFormIdx j)).atLevel 0).coeff ν) +
      (wedgeSign j ({i} : Finset (Fin n)) : ℂ) *
        (2 * Real.pi * Complex.I * (ν j : ℂ) * ((ω (oneFormIdx i)).atLevel 0).coeff ν) := by
    have hpair : ∑ k : Fin n, (if hk : k ∈ J.val then
        wedgeSign k (J.val.erase k) •
          partialDeriv n k 0 (0 + 1) (by linarith) ((ω (eraseIdx J k hk)).atLevel (0 + 1))
      else 0).coeff ν =
      ∑ k ∈ ({i, j} : Finset (Fin n)), (if hk : k ∈ J.val then
        wedgeSign k (J.val.erase k) •
          partialDeriv n k 0 (0 + 1) (by linarith) ((ω (eraseIdx J k hk)).atLevel (0 + 1))
      else 0).coeff ν :=
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
        rw [dite_eq_right (show k ∉ J.val from hk)]; rfl).symm
    rw [hpair, Finset.sum_pair hij]
    have hiJ : i ∈ J.val := by simp [J]
    have hjJ : j ∈ J.val := by simp [J]
    have hei : J.val.erase i = {j} := by
      simp [J, Finset.erase_insert (show i ∉ ({j} : Finset (Fin n)) by simp [hij])]
    have hej : J.val.erase j = {i} := by
      simp [J, Finset.pair_comm i j,
        Finset.erase_insert (show j ∉ ({i} : Finset (Fin n)) by simp [Ne.symm hij])]
    have hidx_i : eraseIdx J i hiJ = oneFormIdx j := Subtype.ext hei
    have hidx_j : eraseIdx J j hjJ = oneFormIdx i := Subtype.ext hej
    rw [dite_eq_left hiJ, dite_eq_left hjJ, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff, hei, hej, hidx_i, hidx_j,
      allSobolevForm_coeff_eq ω (oneFormIdx j) (0 + 1) 0 ν,
      allSobolevForm_coeff_eq ω (oneFormIdx i) (0 + 1) 0 ν]
    push_cast; ring
  rw [hsum2] at hdJ
  have hsigns : wedgeSign i ({j} : Finset (Fin n)) = -wedgeSign j ({i} : Finset (Fin n)) := by
    by_cases hlt : i < j
    · have hc1 : ({x ∈ ({j} : Finset (Fin n)) | x < i}).card = 0 := by
        simp [Finset.filter_singleton, not_lt.mpr hlt.le]
      have hc2 : ({x ∈ ({i} : Finset (Fin n)) | x < j}).card = 1 := by
        simp [Finset.filter_singleton, hlt]
      simp [wedgeSign, hc1, hc2]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      have hc1 : ({x ∈ ({j} : Finset (Fin n)) | x < i}).card = 1 := by
        simp [Finset.filter_singleton, hgt]
      have hc2 : ({x ∈ ({i} : Finset (Fin n)) | x < j}).card = 0 := by
        simp [Finset.filter_singleton, not_lt.mpr hgt.le]
      simp [wedgeSign, hc1, hc2]
  rw [hsigns] at hdJ
  have hws_ne : (wedgeSign j ({i} : Finset (Fin n)) : ℂ) ≠ 0 := by
    unfold wedgeSign; exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)
  have hfac : (wedgeSign j ({i} : Finset (Fin n)) : ℂ) *
      (2 * Real.pi * Complex.I * (ν j : ℂ) * ((ω (oneFormIdx i)).atLevel 0).coeff ν -
       2 * Real.pi * Complex.I * (ν i : ℂ) * ((ω (oneFormIdx j)).atLevel 0).coeff ν) = 0 := by
    push_cast at hdJ; linear_combination hdJ
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hws_ne)).symm

/-! ### Part 2: Smooth 1-form inner product and codifferential vanishing -/

/-- Entry formula for the 1-form compound matrix: `(Λ¹ B)_{{i},{j}} = B_{ij}`. -/
theorem compoundMatrix_one_entry {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    compoundMatrix 1 B (oneFormIdx i) (oneFormIdx j) = B i j := by
  change (B.submatrix (formEmb (oneFormIdx i)) (formEmb (oneFormIdx j))).det = B i j
  rw [Matrix.det_unique]
  change B (formEmb (oneFormIdx i) 0) (formEmb (oneFormIdx j) 0) = B i j
  have hi : formEmb (oneFormIdx i) 0 = i := by
    have hmem := formEmb_mem (oneFormIdx i) 0
    exact Finset.mem_singleton.mp hmem
  have hj : formEmb (oneFormIdx j) 0 = j := by
    have hmem := formEmb_mem (oneFormIdx j) 0
    exact Finset.mem_singleton.mp hmem
  rw [hi, hj]

/-- Entry formula for the 1-form metric weight matrix:
`M₁(A)_{{i},{j}} = √(det A) · A⁻¹_{ij}`. -/
theorem metricWeightMatrix_one_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    metricWeightMatrix 1 A (oneFormIdx i) (oneFormIdx j) = Real.sqrt A.det * A⁻¹ i j := by
  rw [metricWeightMatrix, Matrix.smul_apply, smul_eq_mul, compoundMatrix_one_entry]

/-- `formToTorusLp` of a smooth periodic scalar equals its descended torus function a.e. -/
theorem formToTorusLp_smooth_ae {n : ℕ} (f : SmoothPeriodic n) :
    ((torusL2Equiv n).symm ((smoothToAllSobolev n f).atLevel 0) :
      UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
    fun t => periodicToTorusFun f.toFun t := by
  let gC : ContinuousMap (UnitAddTorus (Fin n)) ℝ :=
    periodicToTorusCMap f.toFun f.continuous f.periodic
  have hC_eq : ∀ t : UnitAddTorus (Fin n), gC t = periodicToTorusFun f.toFun t := fun t => by
    obtain ⟨x, rfl⟩ := torusProj_surjective n t
    exact (periodicToTorusCMap_apply f.toFun f.continuous f.periodic x).trans
      (periodicToTorusFun_apply f.periodic x).symm
  let gLp : Lp ℝ 2 (torusMeasure n) := gC.toLp 2 (torusMeasure n) ℝ
  have hEq : (torusL2Equiv n).symm ((smoothToAllSobolev n f).atLevel 0) = gLp := by
    apply (torusL2Equiv n).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext ν
    rw [torusL2Equiv_coeff]
    have hcoe : (torusFourierCoeff n (Complex.ofRealCLM.compLp gLp) ν) =
        torusFourierCoeff n (fun t => (gC t : ℂ)) ν := by
      unfold torusFourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp gLp,
        ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) (torusMeasure n) gC] with t h1 h2
      rw [h1, h2]; rfl
    rw [hcoe, torusFourierCoeff_periodicToTorus f.toFun f.continuous f.periodic ν]
    rfl
  rw [hEq]
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) (torusMeasure n) gC]
    with t ht
  rw [ht, hC_eq t]

/-- Exact equality between the `CurvedL2Form` inner product on smooth 1-forms and
`spIntegral (√det g · ∑_{i,j} g^{ij} η_i ζ_j)`. -/
theorem curvedInner_oneForm_eq_spIntegral {n : ℕ} (g : SmoothMetric n)
    (η ζ : Fin n → SmoothPeriodic n) :
    ⟪(⟨allSobolevFormToL2 (mkOneForm η)⟩ : CurvedL2Form g.toRoughMetric 1),
     ⟨allSobolevFormToL2 (mkOneForm ζ)⟩⟫ =
    spIntegral (sqrtDetSmooth g *
      ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η i * ζ j) := by
  rw [CurvedL2Form.inner_def, metricOp, matMulL2FormCLM_inner_eq_integral]
  have hae_η : ∀ I : FormIdx n 1,
      (formToTorusLp (allSobolevFormToL2 (mkOneForm η)) I : UnitAddTorus (Fin n) → ℝ)
        =ᵐ[torusMeasure n]
      fun t => periodicToTorusFun (η ((oneFormIdxEquiv n).symm I)).toFun t :=
    fun I => formToTorusLp_smooth_ae _
  have hae_ζ : ∀ I : FormIdx n 1,
      (formToTorusLp (allSobolevFormToL2 (mkOneForm ζ)) I : UnitAddTorus (Fin n) → ℝ)
        =ᵐ[torusMeasure n]
      fun t => periodicToTorusFun (ζ ((oneFormIdxEquiv n).symm I)).toFun t :=
    fun I => formToTorusLp_smooth_ae _
  have hcont_rhs : Continuous (fun t : UnitAddTorus (Fin n) =>
      periodicToTorusFun (sqrtDetSmooth g *
        ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η i * ζ j).toFun t) := by
    let pC := periodicToTorusCMap
      (sqrtDetSmooth g * ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η i * ζ j).toFun
      (sqrtDetSmooth g * _).continuous (sqrtDetSmooth g * _).periodic
    have heq : (fun t : UnitAddTorus (Fin n) =>
        periodicToTorusFun (sqrtDetSmooth g *
          ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η i * ζ j).toFun t) = pC := by
      funext t; obtain ⟨x, rfl⟩ := torusProj_surjective n t
      exact (periodicToTorusFun_apply (sqrtDetSmooth g * _).periodic x).trans
        (periodicToTorusCMap_apply _ _ _ x).symm
    rw [heq]; exact pC.continuous
  calc ∫ t, ∑ I : FormIdx n 1,
          formToTorusLp (allSobolevFormToL2 (mkOneForm ζ)) I t *
            ((Matrix.of fun I' J' => periodicToTorusFun
                (fun x => metricWeightMatrix 1 (g.g x) I' J') t).mulVec
              (fun J' => formToTorusLp (allSobolevFormToL2 (mkOneForm η)) J' t)) I
          ∂(torusMeasure n)
      = ∫ t, periodicToTorusFun (sqrtDetSmooth g *
          ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η i * ζ j).toFun t
          ∂(torusMeasure n) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hae_η, ae_all_iff.mpr hae_ζ] with t hηt hζt
        let x := fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1
        have hlift : ∀ (f : SmoothPeriodic n), periodicToTorusFun f.toFun t = f x :=
          fun f => rfl
        have hsum_eq :
            ∑ I : FormIdx n 1,
              formToTorusLp (allSobolevFormToL2 (mkOneForm ζ)) I t *
                ((Matrix.of fun I' J' => periodicToTorusFun
                    (fun y => metricWeightMatrix 1 (g.g y) I' J') t).mulVec
                  (fun J' => formToTorusLp (allSobolevFormToL2 (mkOneForm η)) J' t)) I =
            ∑ j : Fin n, ∑ i : Fin n,
              ζ j x * (Real.sqrt (g.g x).det * (g.g x)⁻¹ j i * η i x) := by
          rw [← (oneFormIdxEquiv n).sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hζt (oneFormIdxEquiv n j), Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
            ← (oneFormIdxEquiv n).sum_comp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hηt (oneFormIdxEquiv n i), Equiv.symm_apply_apply, hlift, hlift]
          congr 1
          change periodicToTorusFun
            (fun y => metricWeightMatrix 1 (g.g y) (oneFormIdx j) (oneFormIdx i)) t * η i x = _
          have hm : periodicToTorusFun
              (fun y => metricWeightMatrix 1 (g.g y) (oneFormIdx j) (oneFormIdx i)) t =
              Real.sqrt (g.g x).det * (g.g x)⁻¹ j i :=
            metricWeightMatrix_one_entry (g.g x) j i
          rw [hm]
        rw [hsum_eq, hlift]
        simp only [sp_mul_apply, sp_sum_apply, sqrtDetSmooth, gInvEntry, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hsym : (g.g x)⁻¹ j i = (g.g x)⁻¹ i j :=
          congrArg (fun f : SmoothPeriodic n => f x) (gInvEntry_symm g j i)
        rw [hsym]; ring
    _ = ∫ x in unitCube n, (sqrtDetSmooth g *
          ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η i * ζ j).toFun x := by
        rw [integral_unitAddTorus_eq_unitCube _ hcont_rhs]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact periodicToTorusFun_apply (sqrtDetSmooth g * _).periodic x
    _ = spIntegral (sqrtDetSmooth g *
          ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η i * ζ j) := rfl

/-- Coordinate formula for `smoothD n 0 f` viewed as a smooth 1-form. -/
theorem smoothD_zero_eq_mkOneForm {n : ℕ} (f : SmoothPeriodic n) :
    smoothD n 0 (fun _ => smoothToAllSobolev n f) =
      mkOneForm (fun i => SmoothPeriodic.partialDeriv n i f) := by
  funext I
  obtain ⟨i, rfl⟩ := eq_oneFormIdx_of_card_one I
  ext s ν
  dsimp only [mkOneForm]
  rw [show (oneFormIdxEquiv n).symm (oneFormIdx i) = i from
    (oneFormIdxEquiv n).symm_apply_apply i]
  change (∑ j : Fin n, if hj : j ∈ (oneFormIdx i).val then
      wedgeSign j ((oneFormIdx i).val.erase j) •
        partialDeriv n j s (s + 1) (by linarith) ((smoothToAllSobolev n f).atLevel (s + 1))
    else 0).coeff ν =
    periodicFourierCoeff n (SmoothPeriodic.partialDeriv n i f).toFun ν
  rw [scalarSumCoeff, Finset.sum_eq_single i]
  · have hi : i ∈ (oneFormIdx i).val := Finset.mem_singleton_self i
    rw [dite_eq_left hi, SobolevScalar.smul_coeff, partialDeriv_coeff]
    have hws : wedgeSign i ((oneFormIdx i).val.erase i) = 1 := by
      simp [wedgeSign, oneFormIdx]
    rw [hws, Complex.ofReal_one, one_mul]
    exact periodicFourierCoeff_partialDeriv n i f ν
  · intro j _ hji
    have hj : j ∉ (oneFormIdx i).val := by simp [oneFormIdx, hji]
    rw [dite_eq_right hj]; rfl
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Every smooth curved harmonic 1-form `ω ∈ curvedSmoothHarmonic g ⟨1, hn⟩` satisfies
`dStar1Pt g (oneFormComp ω.1) = 0` identically on `𝕋ⁿ`. -/
theorem coclosed_oneForm_dStar1Pt_eq_zero {n : ℕ} (g : SmoothMetric n) (hn : 1 ≤ n)
    (ω : curvedSmoothHarmonic g ⟨1, by omega⟩) :
    dStar1Pt g (oneFormComp ω.1) = 0 := by
  let η : Fin n → SmoothPeriodic n := oneFormComp ω.1
  let f : SmoothPeriodic n := dStar1Pt g η
  have hω_L2 := (curvedSmoothHarmonicEquivL2 g ⟨1, by omega⟩ ω).2
  have hω_d0s : (⟨allSobolevFormToL2 ω.1⟩ : CurvedL2Form g.toRoughMetric 1) ∈
      (curvedSegment g.toRoughMetric ⟨1, by omega⟩).d₀†.domain :=
    (mem_kerSub_iff.mp hω_L2.2).1
  have hω_d0s_zero : (curvedSegment g.toRoughMetric ⟨1, by omega⟩).d₀† ⟨_, hω_d0s⟩ = 0 :=
    (mem_kerSub_iff.mp hω_L2.2).2
  let f₀ : AllSobolevForm n 0 := fun _ => smoothToAllSobolev n f
  obtain ⟨hf_dom, hf_eq⟩ := allSobolevForm_toL2_mem_curvedDOp g 0 f₀
  have horth : ⟪(⟨allSobolevFormToL2 ω.1⟩ : CurvedL2Form g.toRoughMetric 1),
      ⟨allSobolevFormToL2 (smoothD n 0 f₀)⟩⟫ = 0 := by
    have hfa := LinearPMap.adjoint_isFormalAdjoint
      (curvedSegment g.toRoughMetric ⟨1, by omega⟩).d₀_dense
      ⟨⟨allSobolevFormToL2 ω.1⟩, hω_d0s⟩ ⟨⟨allSobolevFormToL2 f₀⟩, hf_dom⟩
    have hd_eq : (curvedSegment g.toRoughMetric ⟨1, by omega⟩).d₀
        ⟨⟨allSobolevFormToL2 f₀⟩, hf_dom⟩ = ⟨allSobolevFormToL2 (smoothD n 0 f₀)⟩ :=
      CurvedL2Form.ext hf_eq
    rw [hd_eq] at hfa
    rw [← hfa, hω_d0s_zero, inner_zero_left]
  rw [← mkOneForm_oneFormComp ω.1, smoothD_zero_eq_mkOneForm f,
    curvedInner_oneForm_eq_spIntegral] at horth
  have hdiv := spIntegral_div_scalar_mul_oneForm g η f
  have hswap : spIntegral (sqrtDetSmooth g *
      ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η i * SmoothPeriodic.partialDeriv n j f) =
      spIntegral (sqrtDetSmooth g *
        ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η j * SmoothPeriodic.partialDeriv n i f) := by
    congr 1; apply sp_ext; intro x
    simp only [sp_mul_apply, sp_sum_apply]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hsym := congrArg (fun h : SmoothPeriodic n => h x) (gInvEntry_symm g i j)
    rw [hsym]
  rw [hswap] at horth
  have hsq_zero : spIntegral (sqrtDetSmooth g * (f * f)) = 0 := by
    have heq : sqrtDetSmooth g * (f * f) =
        -(sqrtDetSmooth g * (f * ∑ i : Fin n, ∑ j : Fin n,
          gInvEntry g i j * covDeriv1 g η i j)) := by
      apply sp_ext; intro x; simp [f, dStar1Pt, sp_sum_apply]
    have hdiv' : spIntegral (sqrtDetSmooth g *
        (f * ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * covDeriv1 g η i j)) = 0 := by
      rw [hdiv, horth, neg_zero]
    rw [heq, spIntegral_neg, hdiv', neg_zero]
  have hnn : ∀ x, 0 ≤ (sqrtDetSmooth g * (f * f)) x := fun x =>
    mul_nonneg (Real.sqrt_pos.mpr (g.det_pos x)).le (mul_self_nonneg (f x))
  apply sp_ext; intro x
  have hx := eq_zero_of_spIntegral_eq_zero hnn hsq_zero x
  have hff : f x * f x = 0 :=
    (mul_eq_zero.mp hx).resolve_left (Real.sqrt_pos.mpr (g.det_pos x)).ne'
  exact mul_self_eq_zero.mp hff

/-! ### Part 3: Parallel coframes, flatness rigidity, and Theorem 5.1 -/

/-- Pointwise inner product `g⁻¹(η, ζ) = ∑_{i,j} g^{ij} η_i ζ_j` of two smooth 1-forms. -/
def gramPt {n : ℕ} (g : SmoothMetric n) (η ζ : Fin n → SmoothPeriodic n) : SmoothPeriodic n :=
  ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * η i * ζ j

/-- If `∇^g η ≡ 0` and `∇^g ζ ≡ 0`, then `∂_k (g⁻¹(η, ζ)) = 0` everywhere. -/
theorem partialDeriv_gramPt_eq_zero_of_parallel {n : ℕ} (g : SmoothMetric n)
    (η ζ : Fin n → SmoothPeriodic n)
    (hη : ∀ i j x, covDeriv1 g η i j x = 0)
    (hζ : ∀ i j x, covDeriv1 g ζ i j x = 0)
    (k : Fin n) (x : Fin n → ℝ) :
    SmoothPeriodic.partialDeriv n k (gramPt g η ζ) x = 0 := by
  have hpd_η : ∀ i, SmoothPeriodic.partialDeriv n k (η i) x =
      ∑ l : Fin n, christoffel g l k i x * η l x := fun i => by
    have h0 := hη k i x
    simp only [covDeriv1, sp_sub_apply, sp_sum_apply, sp_mul_apply] at h0
    linarith
  have hpd_ζ : ∀ j, SmoothPeriodic.partialDeriv n k (ζ j) x =
      ∑ l : Fin n, christoffel g l k j x * ζ l x := fun j => by
    have h0 := hζ k j x
    simp only [covDeriv1, sp_sub_apply, sp_sum_apply, sp_mul_apply] at h0
    linarith
  unfold gramPt
  rw [sp_pd_sum, sp_sum_apply]
  have hpt : ∀ i j : Fin n, SmoothPeriodic.partialDeriv n k (gInvEntry g i j * η i * ζ j) x =
      (SmoothPeriodic.partialDeriv n k (gInvEntry g i j) x) * η i x * ζ j x +
      gInvEntry g i j x * (SmoothPeriodic.partialDeriv n k (η i) x) * ζ j x +
      gInvEntry g i j x * η i x * (SmoothPeriodic.partialDeriv n k (ζ j) x) := fun i j => by
    rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply,
      sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply, sp_mul_apply]; ring
  simp_rw [sp_pd_sum, sp_sum_apply, hpt, partialDeriv_gInvEntry, hpd_η, hpd_ζ]
  simp only [neg_mul, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.mul_sum]
  have c1 : ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      christoffel g i k l x * gInvEntry g l j x * η i x * ζ j x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        gInvEntry g i j x * (christoffel g l k i x * η l x) * ζ j x := by
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            christoffel g i k l x * gInvEntry g l j x * η i x * ζ j x
        = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
            christoffel g i k l x * gInvEntry g l j x * η i x * ζ j x :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            christoffel g i k l x * gInvEntry g l j x * η i x * ζ j x := Finset.sum_comm
      _ = ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            gInvEntry g l j x * (christoffel g i k l x * η i x) * ζ j x :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have c2 : ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      christoffel g j k l x * gInvEntry g i l x * η i x * ζ j x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        gInvEntry g i j x * η i x * (christoffel g l k j x * ζ l x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  linarith [c1, c2]

/-- A smooth function `f : SmoothPeriodic n` with `∂_k f ≡ 0` for all `k` is constant. -/
theorem eq_at_zero_of_partialDeriv_eq_zero {n : ℕ} (f : SmoothPeriodic n)
    (hpd : ∀ (k : Fin n) (x : Fin n → ℝ), SmoothPeriodic.partialDeriv n k f x = 0)
    (x : Fin n → ℝ) : f x = f 0 := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ n),
      f (fun i => if i.1 < m then x i else 0) = f 0 := fun m hm => by
    induction m with
    | zero =>
      congr 1
    | succ r ih =>
      let k : Fin n := ⟨r, by omega⟩
      let y₀ : Fin n → ℝ := fun i => if i.1 < r then x i else 0
      let γ : ℝ → ℝ := fun t => f.toFun (Function.update y₀ k t)
      have hderiv : ∀ t : ℝ, HasDerivAt γ 0 t := fun t => by
        have hlin : HasDerivAt (fun s : ℝ => Function.update y₀ k s) (Pi.single k 1) t := by
          have h1 : HasFDerivAt (fun s : ℝ => Function.update y₀ k s)
              (ContinuousLinearMap.pi fun i : Fin n =>
                if i = k then ContinuousLinearMap.id ℝ ℝ else 0) t := by
            refine hasFDerivAt_pi.mpr fun i => ?_
            by_cases hik : i = k
            · rw [ite_eq_left hik]
              subst hik
              have heq : (fun s : ℝ => Function.update y₀ k s k) = fun s : ℝ => s :=
                funext fun s => Function.update_self k s y₀
              rw [heq]; exact hasFDerivAt_id (𝕜 := ℝ) t
            · rw [ite_eq_right hik]
              have heq : (fun s : ℝ => Function.update y₀ k s i) = fun _ : ℝ => y₀ i :=
                funext fun s => Function.update_of_ne hik s y₀
              rw [heq]; exact hasFDerivAt_const (𝕜 := ℝ) (y₀ i) t
          have h2 : (ContinuousLinearMap.pi fun i : Fin n =>
              if i = k then ContinuousLinearMap.id ℝ ℝ else 0) 1 = Pi.single k 1 := by
            funext i; by_cases hik : i = k <;> simp [hik]
          simpa [h2] using h1.hasDerivAt
        have hf_diff : HasFDerivAt f.toFun (fderiv ℝ f.toFun (Function.update y₀ k t))
            (Function.update y₀ k t) :=
          (f.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
        have hcomp := hf_diff.comp_hasDerivAt t hlin
        have hz : fderiv ℝ f.toFun (Function.update y₀ k t) (Pi.single k 1) = 0 :=
          hpd k (Function.update y₀ k t)
        rwa [hz] at hcomp
      have hconst : γ (x k) = γ 0 :=
        is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
          (fun t => (hderiv t).deriv) (x k) 0
      have heq1 : Function.update y₀ k (x k) = fun i => if i.1 < r + 1 then x i else 0 := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [k]
        · rw [Function.update_of_ne hik]
          dsimp only [y₀]
          have : i.1 < r + 1 ↔ i.1 < r := by
            have hne : i.1 ≠ r := fun h => hik (Fin.ext h)
            omega
          simp [this]
      have heq2 : Function.update y₀ k 0 = y₀ := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [y₀, k]
        · exact Function.update_of_ne hik _ _
      have hγ0 : γ 0 = f y₀ := by dsimp only [γ]; rw [heq2]
      rw [← heq1]
      exact hconst.trans (hγ0.trans (ih (by omega)))
  simpa [Fin.is_lt] using hstep n le_rfl

/-- Constant Gram matrix of two parallel 1-forms. -/
theorem gramPt_const_of_parallel {n : ℕ} (g : SmoothMetric n)
    (η ζ : Fin n → SmoothPeriodic n)
    (hη : ∀ i j x, covDeriv1 g η i j x = 0)
    (hζ : ∀ i j x, covDeriv1 g ζ i j x = 0)
    (x : Fin n → ℝ) : gramPt g η ζ x = gramPt g η ζ 0 :=
  eq_at_zero_of_partialDeriv_eq_zero (gramPt g η ζ)
    (partialDeriv_gramPt_eq_zero_of_parallel g η ζ hη hζ) x

/-- **Bochner Flatness Rigidity of `𝕋ⁿ`**: if `1 ≤ n` and `g : SmoothMetric n` satisfies
`Ric_g ≥ 0` everywhere, then `R^p_{ijk} ≡ 0` and `Ric_{jk} ≡ 0` identically on `𝕋ⁿ`. -/
theorem bochner_flatness_rigidity {n : ℕ} (g : SmoothMetric n) (hn : 1 ≤ n)
    (hric_nn : ∀ (x : Fin n → ℝ) (v : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ l : Fin n, ricci g i l x * v i * v l) :
    (∀ (p i j k : Fin n) (x : Fin n → ℝ), riemann g p i j k x = 0) ∧
    (∀ (j k : Fin n) (x : Fin n → ℝ), ricci g j k x = 0) := by
  have h1 : 1 < n + 1 := by omega
  have hdim : Module.finrank ℝ (curvedSmoothHarmonic g ⟨1, h1⟩) = n := by
    rw [finrank_curvedSmoothHarmonic]; exact Nat.choose_one_right n
  have : Module.Finite ℝ (curvedSmoothHarmonic g ⟨1, h1⟩) :=
    Module.finite_of_finrank_pos (by rw [hdim]; omega)
  let b : Module.Basis (Fin n) ℝ (curvedSmoothHarmonic g ⟨1, h1⟩) :=
    (Module.finBasis ℝ (curvedSmoothHarmonic g ⟨1, h1⟩)).reindex (finCongr hdim)
  let E : Fin n → Fin n → SmoothPeriodic n := fun α => oneFormComp (b α).1
  have hpar : ∀ (α i j : Fin n) (x : Fin n → ℝ), covDeriv1 g (E α) i j x = 0 := fun α => by
    have hcl := covDeriv1_symm_of_pd_symm g (E α)
      (closed_oneForm_pd_symm (b α).2.1)
    have hcocl := coclosed_oneForm_dStar1Pt_eq_zero g hn (b α)
    exact (parallel_of_harmonic_ricci_nonneg g (E α) hcl hcocl hric_nn).1
  -- The Gram matrix G_{α,β}(x) := g⁻¹(E α, E β)(x) is constant in x and positive definite at 0.
  let G0 : Matrix (Fin n) (Fin n) ℝ := fun α β => gramPt g (E α) (E β) 0
  have hG_const : ∀ (α β : Fin n) (x : Fin n → ℝ), gramPt g (E α) (E β) x = G0 α β :=
    fun α β x => gramPt_const_of_parallel g (E α) (E β) (hpar α) (hpar β) x
  have hG0_pos : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ α : Fin n, ∑ β : Fin n, c α * G0 α β * c β := by
    intro c hc
    let ω : curvedSmoothHarmonic g ⟨1, by omega⟩ := ∑ α : Fin n, c α • b α
    have hω_ne : ω ≠ 0 := by
      intro h0
      have hc0 : ∀ α : Fin n, c α = 0 := fun α => by
        have hr := congrArg (fun u => b.repr u α) h0
        simpa [ω, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using hr
      exact hc (funext hc0)
    have hcomp_ω : oneFormComp ω.1 = fun i => ∑ α : Fin n, c α • E α i := by
      funext i
      have hsum_val : ω.1 (oneFormIdx i) =
          ∑ α : Fin n, c α • (b α).1 (oneFormIdx i) := by
        have hcoe : ω.1 = ∑ α : Fin n, c α • (b α).1 := by
          change (∑ α : Fin n, c α • b α : curvedSmoothHarmonic g ⟨1, by omega⟩).1 = _
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
        rw [hcoe]
        exact Finset.sum_apply (oneFormIdx i) Finset.univ (fun α => c α • (b α).1)
      change allSobolevToSmooth n (ω.1 (oneFormIdx i)) = _
      rw [hsum_val, map_sum]
      exact Finset.sum_congr rfl fun α _ => map_smul (allSobolevToSmooth n) _ _
    have hω_norm_pos : 0 < spIntegral (sqrtDetSmooth g *
        ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * oneFormComp ω.1 i * oneFormComp ω.1 j) := by
      rw [← curvedInner_oneForm_eq_spIntegral, mkOneForm_oneFormComp]
      have hL2_ne : (⟨allSobolevFormToL2 ω.1⟩ : CurvedL2Form g.toRoughMetric 1) ≠ 0 := fun h =>
        hω_ne (Subtype.ext (allSobolevFormToL2_injective (congrArg CurvedL2Form.ofFlat h)))
      exact real_inner_self_pos.mpr hL2_ne
    have hquad_eq : ∀ x : Fin n → ℝ,
        (∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j x * oneFormComp ω.1 i x * oneFormComp ω.1 j x)
        = ∑ α : Fin n, ∑ β : Fin n, c α * G0 α β * c β := fun x => by
      simp_rw [← hG_const _ _ x, gramPt, hcomp_ω, sp_sum_apply, sp_smul_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ β : Fin n, ∑ α : Fin n,
              gInvEntry g i j x * (c α * E α i x) * (c β * E β j x)
          = ∑ i : Fin n, ∑ β : Fin n, ∑ j : Fin n, ∑ α : Fin n,
              gInvEntry g i j x * (c α * E α i x) * (c β * E β j x) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ β : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin n,
              gInvEntry g i j x * (c α * E α i x) * (c β * E β j x) := Finset.sum_comm
        _ = ∑ β : Fin n, ∑ i : Fin n, ∑ α : Fin n, ∑ j : Fin n,
              gInvEntry g i j x * (c α * E α i x) * (c β * E β j x) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ β : Fin n, ∑ α : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              c α * (gInvEntry g i j x * E α i x * E β j x) * c β :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ α : Fin n, ∑ β : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              c α * (gInvEntry g i j x * E α i x * E β j x) * c β := Finset.sum_comm
    have hpt_eq : sqrtDetSmooth g *
        ∑ i : Fin n, ∑ j : Fin n, gInvEntry g i j * oneFormComp ω.1 i * oneFormComp ω.1 j =
        (∑ α : Fin n, ∑ β : Fin n, c α * G0 α β * c β) • sqrtDetSmooth g :=
      sp_ext fun x => by
        simp only [sp_mul_apply, sp_sum_apply, sp_smul_apply]
        rw [hquad_eq x]; ring
    rw [hpt_eq, spIntegral_smul] at hω_norm_pos
    have hvol_pos : 0 < spIntegral (sqrtDetSmooth g) := by
      have hpos0 : ∀ x, 0 ≤ (sqrtDetSmooth g) x := fun x =>
        (Real.sqrt_pos.mpr (g.det_pos x)).le
      have hnn := spIntegral_nonneg hpos0
      refine lt_of_le_of_ne hnn fun h0 => ?_
      have hz := eq_zero_of_spIntegral_eq_zero hpos0 h0.symm 0
      exact (Real.sqrt_pos.mpr (g.det_pos 0)).ne' hz
    exact pos_of_mul_pos_left hω_norm_pos hvol_pos.le
  -- At every point x, the coframe matrix M(x)_{α, p} := E α p x is invertible.
  have hM_inj : ∀ (x : Fin n → ℝ) (c : Fin n → ℝ),
      (∀ p : Fin n, ∑ α : Fin n, c α * E α p x = 0) → c = 0 := fun x c hc => by
    by_contra hne
    have hpos := hG0_pos c hne
    have hzero : ∑ α : Fin n, ∑ β : Fin n, c α * G0 α β * c β = 0 := by
      simp_rw [← hG_const _ _ x, gramPt, sp_sum_apply, sp_mul_apply]
      calc ∑ α : Fin n, ∑ β : Fin n,
              c α * (∑ p : Fin n, ∑ q : Fin n, gInvEntry g p q x * E α p x * E β q x) * c β
          = ∑ α : Fin n, ∑ β : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              c α * (gInvEntry g p q x * E α p x * E β q x) * c β :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ α : Fin n, ∑ p : Fin n, ∑ β : Fin n, ∑ q : Fin n,
              c α * (gInvEntry g p q x * E α p x * E β q x) * c β :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ q : Fin n,
              c α * (gInvEntry g p q x * E α p x * E β q x) * c β := Finset.sum_comm
        _ = ∑ p : Fin n, ∑ α : Fin n, ∑ q : Fin n, ∑ β : Fin n,
              c α * (gInvEntry g p q x * E α p x * E β q x) * c β :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p : Fin n, ∑ q : Fin n, ∑ α : Fin n, ∑ β : Fin n,
              gInvEntry g p q x * (c α * E α p x) * (c β * E β q x) :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ p : Fin n, ∑ q : Fin n,
              gInvEntry g p q x * (∑ α : Fin n, c α * E α p x) * (∑ β : Fin n, c β * E β q x) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
              rw [Finset.sum_comm]
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = 0 := by simp [hc]
    linarith
  have hriem : ∀ (p i j k : Fin n) (x : Fin n → ℝ), riemann g p i j k x = 0 := fun p i j k x => by
    -- By the Ricci identity, since ∇ E_α ≡ 0, ∑_p R^p_{ijk}(x) E_α p x = 0 for all α.
    have hrow : ∀ α : Fin n, ∑ q : Fin n, riemann g q i j k x * E α q x = 0 := fun α => by
      have hid := ricci_identity_oneForm g (E α) i j k x
      have hc2_zero : ∀ a b c : Fin n, covDeriv2 g (E α) a b c x = 0 := fun a b c => by
        have hcb : covDeriv1 g (E α) b c = 0 := sp_ext fun y => hpar α b c y
        have hcp : ∀ r, covDeriv1 g (E α) r c = 0 := fun r => sp_ext fun y => hpar α r c y
        have hcq : ∀ r, covDeriv1 g (E α) b r = 0 := fun r => sp_ext fun y => hpar α b r y
        simp only [covDeriv2, hcb, hcp, hcq, sp_sub_apply, sp_sum_apply, sp_mul_apply,
          sp_zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
        exact show (fderiv ℝ (fun _ : Fin n → ℝ => (0 : ℝ)) x) (Pi.single a 1) = 0 by simp
      rw [hc2_zero i j k, hc2_zero j i k, sub_self] at hid
      linarith
    -- Since the rows α ↦ (E α · x) span ℝⁿ (by injectivity of Mᵀ), v = 0.
    let M : Matrix (Fin n) (Fin n) ℝ := fun α q => E α q x
    have hM_mul_inj : Function.Injective M.transpose.mulVec := fun c₁ c₂ heq => by
      have hsub : c₁ - c₂ = 0 := hM_inj x (c₁ - c₂) fun q => by
        have hq := congrFun heq q
        simp only [Matrix.mulVec, dotProduct, M] at hq
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        have hq' : ∑ x_1, c₁ x_1 * E x_1 q x = ∑ x_1, c₂ x_1 * E x_1 q x := by
          have hl : ∑ α : Fin n, c₁ α * E α q x =
              ∑ α : Fin n, M.transpose q α * c₁ α :=
            Finset.sum_congr rfl fun α _ => by
              rw [Matrix.transpose_apply]; exact mul_comm _ _
          have hr : ∑ α : Fin n, M.transpose q α * c₂ α =
              ∑ α : Fin n, c₂ α * E α q x :=
            Finset.sum_congr rfl fun α _ => by
              rw [Matrix.transpose_apply]; exact mul_comm _ _
          exact hl.trans (hq.trans hr)
        exact sub_eq_zero.mpr hq'
      exact sub_eq_zero.mp hsub
    have hM_unit : IsUnit M.det := by
      have hlin := LinearMap.injective_iff_surjective (f := M.transpose.mulVecLin) |>.mp hM_mul_inj
      have hinv : M.transpose.det ≠ 0 := by
        intro hd
        have : ¬ Function.Injective M.transpose.mulVec := by
          obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
          intro hinj; exact hv_ne (hinj (by rw [hv0, Matrix.mulVec_zero]))
        exact this hM_mul_inj
      rw [Matrix.det_transpose] at hinv
      exact isUnit_iff_ne_zero.mpr hinv
    have hMv : M.mulVec (fun q => riemann g q i j k x) = 0 := by
      funext α
      simpa [Matrix.mulVec, dotProduct, M, mul_comm] using hrow α
    have hv0 : (fun q => riemann g q i j k x) = 0 := by
      have hinv_eq : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_unit
      calc (fun q => riemann g q i j k x)
          = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (fun q => riemann g q i j k x) := by
            simp [Matrix.one_mulVec]
        _ = (M⁻¹ * M).mulVec (fun q => riemann g q i j k x) := by rw [hinv_eq]
        _ = M⁻¹.mulVec (M.mulVec (fun q => riemann g q i j k x)) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hMv, Matrix.mulVec_zero]
    exact congrFun hv0 p
  refine ⟨hriem, fun j k x => ?_⟩
  change (∑ i : Fin n, riemann g i i j k).toFun x = 0
  rw [sp_sum_apply]
  exact Finset.sum_eq_zero fun i _ => hriem i i j k x

/-- **Positive-Ricci obstruction on `𝕋ⁿ` (`1 ≤ n`)**: no smooth Riemannian metric on `𝕋ⁿ` has
`Ric_g ≥ 0` everywhere and `Ric_g(x₀)(v, v) > 0` at some point and nonzero vector. -/
theorem no_strictly_positive_ricci_on_torus {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ g : SmoothMetric n,
      (∀ (x : Fin n → ℝ) (v : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ l : Fin n, ricci g i l x * v i * v l) ∧
      (∃ (x₀ : Fin n → ℝ) (v : Fin n → ℝ),
        0 < ∑ i : Fin n, ∑ l : Fin n, ricci g i l x₀ * v i * v l) := by
  rintro ⟨g, hnn, x₀, v, hpos⟩
  have hzero := (bochner_flatness_rigidity g hn hnn).2
  simp [hzero] at hpos

/-! ### Part 4: Theorem 5.1 Capstone -/

/-- **Theorem 5.1 (Curved Bochner–Weitzenböck Identity, Flatness Rigidity & Positive-Ricci
Obstruction on `𝕋ⁿ`)**: for every smooth uniformly elliptic `ℤⁿ`-periodic Riemannian metric `g`:

1. **Metric compatibility & Voss–Weyl identity** for the Levi-Civita connection `∇^g` and
   **algebraic symmetries** of `rmnLow` and `ricci`;
2. **Integrated curved Bochner–Weitzenböck identity** on smooth 1-forms with verified **`+Ric_g`**
   sign: `∫ (|dη|²_g + |d*_g η|²) √det g = ∫ (|∇^g η|²_g + Ric_g(η♯, η♯)) √det g`;
3. **Bochner flatness rigidity of `𝕋ⁿ`**: for `1 ≤ n`, `Ric_g ≥ 0 ⇒ R^p_{ijk} ≡ 0` and
   `Ric_{jk} ≡ 0` everywhere;
4. **Positive-Ricci obstruction**: for `1 ≤ n`, no smooth Riemannian metric on `𝕋ⁿ` has `Ric_g ≥ 0`
   everywhere and strictly positive Ricci curvature at any point. -/
theorem thm_curved_bochner_rigidity {n : ℕ} (g : SmoothMetric n) :
    (∀ (k i j : Fin n) (x : Fin n → ℝ),
      SmoothPeriodic.partialDeriv n k (gEntry g i j) x =
        ∑ l : Fin n, (christoffel g l k i x * gEntry g l j x +
                      christoffel g l k j x * gEntry g i l x)) ∧
    (∀ (i : Fin n) (x : Fin n → ℝ),
      SmoothPeriodic.partialDeriv n i (sqrtDetSmooth g) x =
        sqrtDetSmooth g x * ∑ k : Fin n, christoffel g k i k x) ∧
    (∀ (j k : Fin n) (x : Fin n → ℝ), ricci g j k x = ricci g k j x) ∧
    (∀ eta : Fin n → SmoothPeriodic n,
      spIntegral (sqrtDetSmooth g * d1NormSqPt g eta) +
        spIntegral (sqrtDetSmooth g * (dStar1Pt g eta * dStar1Pt g eta)) =
      spIntegral (sqrtDetSmooth g * covNormSqPt g eta) +
        spIntegral (sqrtDetSmooth g * ricciQuadPt g eta)) ∧
    (1 ≤ n →
      (∀ (x : Fin n → ℝ) (v : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ l : Fin n, ricci g i l x * v i * v l) →
      (∀ (p i j k : Fin n) (x : Fin n → ℝ), riemann g p i j k x = 0) ∧
      (∀ (j k : Fin n) (x : Fin n → ℝ), ricci g j k x = 0)) ∧
    (1 ≤ n →
      ¬ ∃ h : SmoothMetric n,
        (∀ (x : Fin n → ℝ) (v : Fin n → ℝ),
          0 ≤ ∑ i : Fin n, ∑ l : Fin n, ricci h i l x * v i * v l) ∧
        (∃ (x₀ : Fin n → ℝ) (v : Fin n → ℝ),
          0 < ∑ i : Fin n, ∑ l : Fin n, ricci h i l x₀ * v i * v l)) :=
  ⟨partialDeriv_gEntry g,
   partialDeriv_sqrtDetSmooth g,
   fun j k x => congrArg (fun f : SmoothPeriodic n => f x) (ricci_symm g j k),
   bochner_weitzenbock_oneForm g,
   fun hn hnn => bochner_flatness_rigidity g hn hnn,
   fun hn => no_strictly_positive_ricci_on_torus hn⟩

end BotgeAnalysis2Lean.Frontiers
