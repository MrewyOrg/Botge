/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.CurvedSmoothOps

/-!
# Curved smooth complex operators, adjointness, bidegree preservation, and `𝔰𝔩₂(ℂ)`

Completes the smooth curved complex operator layer above `Kahler.CurvedSmoothOps`:

* `curvedLefschetzSmooth`, `curvedDualLefschetzSmooth`, and
  `curvedDualLefschetzSmooth_partialDeriv`.
* Curved smooth operators `cSmoothMetricWeight`, `cSmoothMetricWeightInv`,
  `cSmoothCurvedCodiff`, `curvedSmoothDelStar`, `curvedSmoothDelBarStar`,
  `curvedSmoothL`, `curvedSmoothLambda`, `cSmoothDc`, and `curvedSmoothInner`.
* Exact identities `cSmoothCurvedCodiff_eq_weight_conj`,
  `cSmoothCurvedCodiff_eq_delStar_add_delBarStar`, and `cSmoothDc_eq_I_mul_delBar_sub_del`.
* `curvedSmoothToComplexL2` and `curvedSmoothInner_eq_curvedL2`, sesquilinearity, positivity,
  and exact `L²_g`-adjointness of `(d, d*_g)`, `(∂, ∂*_g)`, `(∂̄, ∂̄*_g)`, and `(L_g, Λ_g)`.
* Pointwise-to-smooth bidegree preservation (`cSmoothMatOp_mem_formPQ`), `SmoothFormPQ`
  preservation/vanishing/orthogonality, `curvedSmoothDelStar_sq`, `curvedSmoothDelBarStar_sq`,
  and smooth pointwise `𝔰𝔩₂(ℂ)` commutators.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap MeasureTheory

namespace BotgeAnalysis2Lean.Kahler

private theorem sp_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SmoothPeriodic n)
    (x : Fin n → ℝ) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.add_apply, ih]

private theorem contDiff_finset_sum_c {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem complexSmoothCoeff_sum {m k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ComplexSmoothForm m k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (∑ i ∈ s, f i) ν = ∑ i ∈ s, complexSmoothCoeff (f i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexSmoothCoeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, complexSmoothCoeff_add, ih]

/-! ### Part 1: Curved Lefschetz smooth matrices and derivative -/

/-- Smooth periodic curved Lefschetz matrix entries `(L_g)_{I J}`. -/
def curvedLefschetzSmooth {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (I : FormIdx (2 * m) (k + 2)) (J : FormIdx (2 * m) k) : SmoothPeriodic (2 * m) where
  toFun x := curvedLefschetzMatrix k (g.g x) I J
  smooth := by
    have heq : (fun x => curvedLefschetzMatrix k (g.g x) I J) = fun x =>
        (1 / 2 : ℝ) * ∑ i, ∑ j, ((J0 m)ᵀ * g.g x) i j *
          (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j) I J :=
      funext fun x => by
        simp [curvedLefschetzMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [heq]
    refine contDiff_const.mul (contDiff_finset_sum_c Finset.univ _ fun i _ =>
      contDiff_finset_sum_c Finset.univ _ fun j _ => ?_)
    exact (contDiff_finset_sum_c Finset.univ _ fun l _ =>
      contDiff_const.mul (g.smooth l j)).mul contDiff_const
  periodic x z := by
    simp only [curvedLefschetzMatrix, g.toRoughMetric.entry_eq_periodic x z]

/-- Smooth periodic curved dual Lefschetz matrix entries `(Λ_g)_{I J}`. -/
def curvedDualLefschetzSmooth {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (I : FormIdx (2 * m) k) (J : FormIdx (2 * m) (k + 2)) : SmoothPeriodic (2 * m) where
  toFun x := curvedDualLefschetzMatrix k (g.g x) I J
  smooth := by
    have heq : (fun x => curvedDualLefschetzMatrix k (g.g x) I J) = fun x =>
        (1 / 2 : ℝ) * ∑ i, ∑ j, ((g.g x)⁻¹ * J0 m) i j *
          (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j) I J :=
      funext fun x => by
        simp [curvedDualLefschetzMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [heq]
    refine contDiff_const.mul (contDiff_finset_sum_c Finset.univ _ fun i _ =>
      contDiff_finset_sum_c Finset.univ _ fun j _ => ?_)
    exact (contDiff_finset_sum_c Finset.univ _ fun l _ =>
      (g.inv_entry_smooth i l).mul contDiff_const).mul contDiff_const
  periodic x z := by
    simp only [curvedDualLefschetzMatrix, g.toRoughMetric.entry_eq_periodic x z]

theorem curvedDualLefschetzSmooth_partialDeriv {m k : ℕ} (g : SmoothKahlerMetric m)
    (x : Fin (2 * m) → ℝ) (r : Fin (2 * m)) :
    Matrix.of (fun I J =>
      SmoothPeriodic.partialDeriv (2 * m) r (curvedDualLefschetzSmooth g k I J) x) =
      curvedDualLefschetzDerivMatrix k (g.g x) (g.dA x r) := by
  let A : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun t => g.g (x + t • Pi.single r 1)
  have hA0 : A 0 = g.g x := by simp [A]
  have hA' : ∀ i j, HasDerivAt (fun t => A t i j) (g.dA x r i j) 0 := fun i j => by
    have hf : HasFDerivAt (fun y => g.g y i j) (fderiv ℝ (fun y => g.g y i j) x)
        (x + (0 : ℝ) • Pi.single r 1) := by
      simpa using (g.smooth i j).differentiable (by simp) |>.differentiableAt.hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => x + t • Pi.single r (1 : ℝ)) (Pi.single r 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single r (1 : ℝ))).const_add x
    exact hf.comp_hasDerivAt 0 hl
  have hAinv_diff : ∀ i j, DifferentiableAt ℝ (fun t => (A t)⁻¹ i j) 0 := fun i j =>
    ((g.inv_entry_smooth i j).differentiable (by simp)).differentiableAt.comp 0 (by fun_prop)
  have hu : ∀ t, A t * (A t)⁻¹ = 1 := fun t =>
    Matrix.mul_nonsing_inv _ (isUnit_det_of_spectral (g.toRoughMetric.isSpectralBounded _))
  have hAinv' : ∀ i j, HasDerivAt (fun t => (A t)⁻¹ i j)
      ((-(g.g x)⁻¹ * g.dA x r * (g.g x)⁻¹) i j) 0 := fun i j => by
    simpa [hA0] using hasDerivAt_inv_at_zero hAinv_diff hA' hu i j
  ext I J
  have hl := hasDerivAt_line (curvedDualLefschetzSmooth g k I J) x r
  have hr : HasDerivAt (fun t : ℝ => curvedDualLefschetzSmooth g k I J (x + t • Pi.single r 1))
      ((1 / 2 : ℝ) * ∑ i, ∑ j, ((-(g.g x)⁻¹ * g.dA x r * (g.g x)⁻¹) * J0 m) i j *
        (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j) I J) 0 := by
    have hd : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ∑ i, ∑ j,
        (∑ l, (A t)⁻¹ i l * J0 m l j) *
          (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j) I J)
        ((1 / 2 : ℝ) * ∑ i, ∑ j,
          (∑ l, (-(g.g x)⁻¹ * g.dA x r * (g.g x)⁻¹) i l * J0 m l j) *
            (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j) I J) 0 :=
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
            (hAinv' i l).mul_const (J0 m l j)).mul_const _).const_mul _
    have hfun : (fun t : ℝ => curvedDualLefschetzSmooth g k I J (x + t • Pi.single r 1)) =
        fun t : ℝ => (1 / 2 : ℝ) * ∑ i, ∑ j, (∑ l, (A t)⁻¹ i l * J0 m l j) *
          (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j) I J :=
      funext fun t => by
        simp [curvedDualLefschetzSmooth, curvedDualLefschetzMatrix, A,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul]
    rw [hfun]; simpa [Matrix.mul_apply] using hd
  rw [Matrix.of_apply, hl.unique hr, curvedDualLefschetzDerivMatrix]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, neg_mul,
    Matrix.neg_apply, Finset.sum_neg_distrib]
  ring

/-! ### Part 2: Curved smooth complex operators and exact algebraic identities -/

/-- Complexified smooth curved metric weight operator `M_k(g)`. -/
def cSmoothMetricWeight {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k :=
  cSmoothMatOp (g.metricWeightSmooth k)

/-- Complexified smooth curved inverse metric weight operator `M_k(g)⁻¹`. -/
def cSmoothMetricWeightInv {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k :=
  cSmoothMatOp (g.metricWeightInvSmooth k)

/-- Complexified smooth curved codifferential `d*_g`. -/
def cSmoothCurvedCodiff {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m (k + 1) →ₗ[ℂ] ComplexSmoothForm m k :=
  Complexify.mapLM (curvedSmoothCodiffAll g.toSmoothMetric k)

/-- Smooth curved adjoint `∂*_g = M_k⁻¹ ∂* M_{k+1}`. -/
def curvedSmoothDelStar {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m (k + 1) →ₗ[ℂ] ComplexSmoothForm m k :=
  (cSmoothMetricWeightInv g k).comp ((smoothDelStar m k).comp (cSmoothMetricWeight g (k + 1)))

/-- Smooth curved adjoint `∂̄*_g = M_k⁻¹ ∂̄* M_{k+1}`. -/
def curvedSmoothDelBarStar {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m (k + 1) →ₗ[ℂ] ComplexSmoothForm m k :=
  (cSmoothMetricWeightInv g k).comp ((smoothDelBarStar m k).comp (cSmoothMetricWeight g (k + 1)))

/-- Smooth curved Lefschetz operator `L_g = ω_g ∧ ·`. -/
def curvedSmoothL {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m (k + 2) :=
  cSmoothMatOp (curvedLefschetzSmooth g k)

/-- Smooth curved dual Lefschetz operator `Λ_g = L_g^{*_g}`. -/
def curvedSmoothLambda {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m (k + 2) →ₗ[ℂ] ComplexSmoothForm m k :=
  cSmoothMatOp (curvedDualLefschetzSmooth g k)

/-- Smooth twisted differential `d^c = ∑_r d^c_r ∂_r`. -/
def cSmoothDc (m k : ℕ) : ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m (k + 1) :=
  ∑ r : Fin (2 * m),
    (cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I J))).comp
      (cSmoothPartialDeriv r)

/-- Curved `L²_g` inner product on `ComplexSmoothForm m k`. -/
def curvedSmoothInner {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω η : ComplexSmoothForm m k) : ℂ :=
  ⟪complexSmoothToL2 m k (cSmoothMetricWeight g k ω), complexSmoothToL2 m k η⟫_ℂ

theorem cSmoothMatOp_comp {m k₁ k₂ k₃ : ℕ}
    (M : FormIdx (2 * m) k₃ → FormIdx (2 * m) k₂ → SmoothPeriodic (2 * m))
    (N : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m)) :
    (cSmoothMatOp M).comp (cSmoothMatOp N) =
      cSmoothMatOp (fun I J => ∑ L : FormIdx (2 * m) k₂, M I L * N L J) := by
  refine LinearMap.ext fun ω => Complexify.ext ?_ ?_
  · exact congrArg (fun T => T ω.re) (smoothMatOp_comp M N)
  · exact congrArg (fun T => T ω.im) (smoothMatOp_comp M N)

theorem cSmoothMetricWeight_inv {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) :
    cSmoothMetricWeight g k (cSmoothMetricWeightInv g k ω) = ω := by
  have hc := smoothMatOp_comp (g.metricWeightSmooth k) (g.metricWeightInvSmooth k)
  have h1 : (fun I J => ∑ L, g.metricWeightSmooth k I L * g.metricWeightInvSmooth k L J) =
      fun I J => constSmoothPeriodic (2 * m) ((1 : Matrix _ _ ℝ) I J) := by
    funext I J; apply SmoothPeriodic.ext; funext x
    rw [sp_sum_apply, constSmoothPeriodic_apply]
    simp_rw [SmoothPeriodic.mul_apply]
    have hm := congrFun (congrFun
      (metricWeightMatrix_mul_inv (g.toRoughMetric.isSpectralBounded x) (k := k)) I) J
    simpa [Matrix.mul_apply, SmoothMetric.metricWeightSmooth, SmoothMetric.metricWeightInvSmooth]
      using hm
  refine Complexify.ext ?_ ?_
  · change ((smoothMatOp (g.metricWeightSmooth k)).comp
      (smoothMatOp (g.metricWeightInvSmooth k))) ω.re = ω.re
    rw [hc, h1, smoothMatOp_one, LinearMap.id_apply]
  · change ((smoothMatOp (g.metricWeightSmooth k)).comp
      (smoothMatOp (g.metricWeightInvSmooth k))) ω.im = ω.im
    rw [hc, h1, smoothMatOp_one, LinearMap.id_apply]

theorem cSmoothMetricWeightInv_op {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) :
    cSmoothMetricWeightInv g k (cSmoothMetricWeight g k ω) = ω := by
  have hc := smoothMatOp_comp (g.metricWeightInvSmooth k) (g.metricWeightSmooth k)
  have h1 : (fun I J => ∑ L, g.metricWeightInvSmooth k I L * g.metricWeightSmooth k L J) =
      fun I J => constSmoothPeriodic (2 * m) ((1 : Matrix _ _ ℝ) I J) := by
    funext I J; apply SmoothPeriodic.ext; funext x
    rw [sp_sum_apply, constSmoothPeriodic_apply]
    simp_rw [SmoothPeriodic.mul_apply]
    have hm := congrFun (congrFun
      (metricWeightInvMatrix_mul (g.toRoughMetric.isSpectralBounded x) (k := k)) I) J
    simpa [Matrix.mul_apply, SmoothMetric.metricWeightSmooth, SmoothMetric.metricWeightInvSmooth]
      using hm
  refine Complexify.ext ?_ ?_
  · change ((smoothMatOp (g.metricWeightInvSmooth k)).comp
      (smoothMatOp (g.metricWeightSmooth k))) ω.re = ω.re
    rw [hc, h1, smoothMatOp_one, LinearMap.id_apply]
  · change ((smoothMatOp (g.metricWeightInvSmooth k)).comp
      (smoothMatOp (g.metricWeightSmooth k))) ω.im = ω.im
    rw [hc, h1, smoothMatOp_one, LinearMap.id_apply]

theorem cSmoothCodiff_eq_neg_sum_interior (m k : ℕ) :
    cSmoothCodiff m k =
      -(∑ r : Fin (2 * m),
        (cSmoothMatOp (fun I J =>
          constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r I J))).comp
          (cSmoothPartialDeriv r)) := by
  refine LinearMap.ext fun ω => complexSmoothCoeff_ext fun ν => ?_
  rw [cSmoothCodiff_coeff, LinearMap.neg_apply, complexSmoothCoeff_neg,
    LinearMap.sum_apply, complexSmoothCoeff_sum, dStarSymbol]
  simp only [smul_apply, sum_apply, smul_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hmc : cSmoothMatOp (fun I J =>
      constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r I J)) =
      liftCExtSmooth (cMatrixOp (interiorUnitMatrix (2 * m) k r)) :=
    cSmoothMatOp_const_eq_liftCExtSmooth (interiorUnitMatrix (2 * m) k r)
  have hint : cMatrixOp (interiorUnitMatrix (2 * m) k r) = cInteriorUnit m k r := by
    refine ContinuousLinearMap.ext fun α => (cExtBasis m k).repr.injective ?_; ext I
    rw [cMatrixOp_repr]; exact (interiorUnitMatrix_mul_cExt r α I).symm
  rw [LinearMap.comp_apply, hmc, liftCExtSmooth_coeff, cSmoothPartialDeriv_coeff,
    map_smul, hint]
  rw [← neg_smul]; congr 1; push_cast; ring

private theorem complexify_mapLM_sum {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ι : Type*} (s : Finset ι) (f : ι → (V →ₗ[ℝ] W)) (x : Complexify V) :
    (Complexify.mapLM (∑ i ∈ s, f i) x).re = (∑ i ∈ s, Complexify.mapLM (f i) x).re ∧
    (Complexify.mapLM (∑ i ∈ s, f i) x).im = (∑ i ∈ s, Complexify.mapLM (f i) x).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨by change f a x.re + (Complexify.mapLM (∑ i ∈ s, f i) x).re =
                 (Complexify.mapLM (f a) x).re + (∑ i ∈ s, Complexify.mapLM (f i) x).re
              rw [ih.1]; rfl,
           by change f a x.im + (Complexify.mapLM (∑ i ∈ s, f i) x).im =
                 (Complexify.mapLM (f a) x).im + (∑ i ∈ s, Complexify.mapLM (f i) x).im
              rw [ih.2]; rfl⟩

theorem cSmoothCurvedCodiff_eq_weight_conj {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    cSmoothCurvedCodiff g k =
      (cSmoothMetricWeightInv g k).comp
        ((cSmoothCodiff m k).comp (cSmoothMetricWeight g (k + 1))) := by
  rw [cSmoothCodiff_eq_neg_sum_interior]
  have hflat := curvedSmoothCodiffAll_eq_matrix (k := k) g.toSmoothMetric
  let F : Fin (2 * m) → AllSobolevForm (2 * m) (k + 1) →ₗ[ℝ] AllSobolevForm (2 * m) k :=
    fun r => (smoothMatOp (fun I J =>
      constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r I J))).comp
      (smoothPartialDerivForm r)
  have hsum_eq : (∑ r : Fin (2 * m),
      (cSmoothMatOp (fun I J =>
        constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r I J))).comp
        (cSmoothPartialDeriv r)) = Complexify.mapLM (∑ r : Fin (2 * m), F r) := by
    refine LinearMap.ext fun η => Complexify.ext ?_ ?_
    · rw [LinearMap.sum_apply]
      exact (complexify_mapLM_sum Finset.univ F η).1.symm
    · rw [LinearMap.sum_apply]
      exact (complexify_mapLM_sum Finset.univ F η).2.symm
  rw [hsum_eq]
  refine LinearMap.ext fun ω => Complexify.ext ?_ ?_
  · exact congrArg (fun T => T ω.re) hflat
  · exact congrArg (fun T => T ω.im) hflat

theorem cSmoothCurvedCodiff_eq_delStar_add_delBarStar {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m (k + 1)) :
    cSmoothCurvedCodiff g k ω = curvedSmoothDelStar g k ω + curvedSmoothDelBarStar g k ω := by
  rw [cSmoothCurvedCodiff_eq_weight_conj, LinearMap.comp_apply, LinearMap.comp_apply,
    curvedSmoothDelStar, curvedSmoothDelBarStar, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
  congr 1; refine complexSmoothCoeff_ext fun ν => ?_
  rw [cSmoothCodiff_coeff, complexSmoothCoeff_add, smoothDelStar_coeff, smoothDelBarStar_coeff,
    ← smul_add, ← add_apply, delStarSymbol_add_delBarStarSymbol]

private theorem freqHolo_linear_sum {m : ℕ} (ν : Freq (2 * m)) (a : Fin m) :
    ∑ r : Fin (2 * m), (ν r : ℂ) * freqHolo (Pi.single (M := fun _ => ℝ) r 1) a =
      freqHolo (fun j => (ν j : ℝ)) a := by
  have hcoord : ∀ j : Fin (2 * m),
      (ν j : ℝ) = ∑ r : Fin (2 * m), (ν r : ℝ) * Pi.single (M := fun _ => ℝ) r 1 j := fun j => by
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr.symm]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  simp only [freqHolo, hcoord (xIdx a), hcoord (yIdx a), Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast; ring

theorem cSmoothDc_eq_I_mul_delBar_sub_del (m k : ℕ) (ω : ComplexSmoothForm m k) :
    cSmoothDc m k ω = Complex.I • (smoothDelBar m k ω - smoothDel m k ω) := by
  refine complexSmoothCoeff_ext fun ν => ?_
  rw [cSmoothDc, LinearMap.sum_apply, complexSmoothCoeff_sum, complexSmoothCoeff_smul,
    complexSmoothCoeff_sub, smoothDelBar_coeff, smoothDel_coeff]
  apply (cExtBasis m (k + 1)).repr.injective; ext I
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ r : Fin (2 * m),
      (cExtBasis m (k + 1)).repr (complexSmoothCoeff
        (cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I J))
          (cSmoothPartialDeriv r ω)) ν) I =
      (((2 * Real.pi * (ν r : ℝ) : ℝ) : ℂ) * Complex.I) *
        (cExtBasis m (k + 1)).repr
          (delBarSymbol m k (Pi.single r 1) (complexSmoothCoeff ω ν) -
            delSymbol m k (Pi.single r 1) (complexSmoothCoeff ω ν)) I := fun r => by
    have hmc : cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I J)) =
        liftCExtSmooth (cMatrixOp (dcUnitMatrix m k r)) :=
      cSmoothMatOp_const_eq_liftCExtSmooth (dcUnitMatrix m k r)
    rw [hmc, liftCExtSmooth_coeff, cSmoothPartialDeriv_coeff,
      map_smul, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      dcUnitMatrix_eq_symbol_diff]
  simp_rw [LinearMap.comp_apply, hterm]
  have hsum_db :
      ∑ r : Fin (2 * m), ((ν r : ℂ) • delBarSymbol m k (Pi.single r 1) (complexSmoothCoeff ω ν)) =
        delBarSymbol m k (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν) := by
    simp only [delBarSymbol, smul_apply, sum_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]; congr 1
    have hc := congrArg conj (freqHolo_linear_sum ν a)
    simp only [map_sum, map_mul, map_intCast] at hc
    rw [← hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hsum_d :
      ∑ r : Fin (2 * m), ((ν r : ℂ) • delSymbol m k (Pi.single r 1) (complexSmoothCoeff ω ν)) =
        delSymbol m k (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν) := by
    simp only [delSymbol, smul_apply, sum_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]; congr 1
    rw [← freqHolo_linear_sum ν a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hvec : ∑ r : Fin (2 * m),
      (((2 * Real.pi * (ν r : ℝ) : ℝ) : ℂ) * Complex.I) •
        (delBarSymbol m k (Pi.single r 1) (complexSmoothCoeff ω ν) -
          delSymbol m k (Pi.single r 1) (complexSmoothCoeff ω ν)) =
      Complex.I • ((2 * Real.pi : ℂ) • delBarSymbol m k (fun j => (ν j : ℝ))
          (complexSmoothCoeff ω ν) -
        (2 * Real.pi : ℂ) • delSymbol m k (fun j => (ν j : ℝ)) (complexSmoothCoeff ω ν)) := by
    rw [← hsum_db, ← hsum_d, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => by
      rw [smul_sub, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
      congr 1 <;> (congr 1; push_cast; ring)
  have hrepr := congrArg (fun x => (cExtBasis m (k + 1)).repr x I) hvec
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply] at hrepr
  simpa only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hrepr

/-! ### Part 3: Curved `L²_g` inner product and exact adjointness -/

theorem allSobolevFormToL2_metricWeight {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : AllSobolevForm (2 * m) k) :
    allSobolevFormToL2 (smoothMatOp (g.metricWeightSmooth k) ω) =
      metricOp g.toRoughMetric k (allSobolevFormToL2 ω) := by
  apply WithLp.ofLp_injective 2; funext I
  apply (torusL2Equiv (2 * m)).symm.injective; apply Lp.ext
  have hae_l := formToTorusLp_matMul (fun x => metricWeightMatrix k (g.g x))
    (g.toRoughMetric.weight_measurable k) (metricHi g.c₀ g.C₀ (2 * m) k)
    (metricHi_pos g.hc₀ g.hle (2 * m) k).le
    (fun x P Q => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) P Q)
    (allSobolevFormToL2 ω) I
  have hsum : ∀ (S : Finset (FormIdx (2 * m) k)),
      ((torusL2Equiv (2 * m)).symm
          (∑ J ∈ S, mulSmoothL2 (g.metricWeightSmooth k I J) ((allSobolevFormToL2 ω).ofLp J)) :
        UnitAddTorus (Fin (2 * m)) → ℝ) =ᵐ[torusMeasure (2 * m)]
      fun t => ∑ J ∈ S, periodicToTorusFun (g.metricWeightSmooth k I J).toFun t *
        formToTorusLp (allSobolevFormToL2 ω) J t := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))] with t hz
      rw [Finset.sum_empty, Finset.sum_empty, map_zero, hz, Pi.zero_apply]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, map_add]
      filter_upwards [Lp.coeFn_add
          ((torusL2Equiv (2 * m)).symm
            (mulSmoothL2 (g.metricWeightSmooth k I a) ((allSobolevFormToL2 ω).ofLp a)))
          ((torusL2Equiv (2 * m)).symm
            (∑ J ∈ S, mulSmoothL2 (g.metricWeightSmooth k I J) ((allSobolevFormToL2 ω).ofLp J))),
        mulSmoothL2_ae_eq (g.metricWeightSmooth k I a) ((allSobolevFormToL2 ω).ofLp a), ih]
        with t hadd ha' ih'
      rw [hadd, Pi.add_apply, ha', ih', Finset.sum_insert ha]; rfl
  rw [smoothMatOp_toL2]
  exact (hsum Finset.univ).trans hae_l.symm

/-- Inclusion of smooth complex forms into `Complexify (CurvedL2Form g k)`. -/
def curvedSmoothToComplexL2 {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    ComplexSmoothForm m k →ₗ[ℂ] Complexify (CurvedL2Form g.toRoughMetric k) :=
  Complexify.mapLM
    { toFun := fun ω => ⟨allSobolevFormToL2 ω⟩
      map_add' := fun ω η => CurvedL2Form.ext (map_add _ ω η)
      map_smul' := fun r ω => CurvedL2Form.ext (map_smul _ r ω) }

theorem curvedSmoothToComplexL2_injective {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ) :
    Function.Injective (curvedSmoothToComplexL2 g k) := fun ω η h => by
  have hre : allSobolevFormToL2 ω.re = allSobolevFormToL2 η.re :=
    congrArg CurvedL2Form.ofFlat (congrArg Complexify.re h)
  have him : allSobolevFormToL2 ω.im = allSobolevFormToL2 η.im :=
    congrArg CurvedL2Form.ofFlat (congrArg Complexify.im h)
  exact Complexify.ext (allSobolevFormToL2_injective hre) (allSobolevFormToL2_injective him)

theorem curvedSmoothInner_eq_curvedL2 {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω η : ComplexSmoothForm m k) :
    curvedSmoothInner g k ω η =
      ⟪curvedSmoothToComplexL2 g k ω, curvedSmoothToComplexL2 g k η⟫_ℂ := by
  unfold curvedSmoothInner
  apply Complex.ext
  · rw [Complexify.inner_re, Complexify.inner_re]
    change ⟪allSobolevFormToL2 (smoothMatOp (g.metricWeightSmooth k) ω.re),
        allSobolevFormToL2 η.re⟫_ℝ +
      ⟪allSobolevFormToL2 (smoothMatOp (g.metricWeightSmooth k) ω.im),
        allSobolevFormToL2 η.im⟫_ℝ =
      ⟪metricOp g.toRoughMetric k (allSobolevFormToL2 ω.re), allSobolevFormToL2 η.re⟫_ℝ +
      ⟪metricOp g.toRoughMetric k (allSobolevFormToL2 ω.im), allSobolevFormToL2 η.im⟫_ℝ
    rw [allSobolevFormToL2_metricWeight, allSobolevFormToL2_metricWeight]
  · rw [Complexify.inner_im, Complexify.inner_im]
    change ⟪allSobolevFormToL2 (smoothMatOp (g.metricWeightSmooth k) ω.re),
        allSobolevFormToL2 η.im⟫_ℝ -
      ⟪allSobolevFormToL2 (smoothMatOp (g.metricWeightSmooth k) ω.im),
        allSobolevFormToL2 η.re⟫_ℝ =
      ⟪metricOp g.toRoughMetric k (allSobolevFormToL2 ω.re), allSobolevFormToL2 η.im⟫_ℝ -
      ⟪metricOp g.toRoughMetric k (allSobolevFormToL2 ω.im), allSobolevFormToL2 η.re⟫_ℝ
    rw [allSobolevFormToL2_metricWeight, allSobolevFormToL2_metricWeight]

theorem curvedSmoothInner_conj_symm {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω η : ComplexSmoothForm m k) :
    conj (curvedSmoothInner g k ω η) = curvedSmoothInner g k η ω := by
  rw [curvedSmoothInner_eq_curvedL2, curvedSmoothInner_eq_curvedL2, inner_conj_symm]

theorem curvedSmoothInner_add_left {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω₁ ω₂ η : ComplexSmoothForm m k) :
    curvedSmoothInner g k (ω₁ + ω₂) η = curvedSmoothInner g k ω₁ η + curvedSmoothInner g k ω₂ η :=
  by rw [curvedSmoothInner_eq_curvedL2, curvedSmoothInner_eq_curvedL2,
      curvedSmoothInner_eq_curvedL2, map_add, inner_add_left]

theorem curvedSmoothInner_add_right {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω η₁ η₂ : ComplexSmoothForm m k) :
    curvedSmoothInner g k ω (η₁ + η₂) = curvedSmoothInner g k ω η₁ + curvedSmoothInner g k ω η₂ :=
  by rw [curvedSmoothInner_eq_curvedL2, curvedSmoothInner_eq_curvedL2,
      curvedSmoothInner_eq_curvedL2, map_add, inner_add_right]

theorem curvedSmoothInner_smul_left {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (c : ℂ) (ω η : ComplexSmoothForm m k) :
    curvedSmoothInner g k (c • ω) η = conj c * curvedSmoothInner g k ω η := by
  rw [curvedSmoothInner_eq_curvedL2, curvedSmoothInner_eq_curvedL2, map_smul, inner_smul_left]

theorem curvedSmoothInner_smul_right {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (c : ℂ) (ω η : ComplexSmoothForm m k) :
    curvedSmoothInner g k ω (c • η) = c * curvedSmoothInner g k ω η := by
  rw [curvedSmoothInner_eq_curvedL2, curvedSmoothInner_eq_curvedL2, map_smul, inner_smul_right]

theorem curvedSmoothInner_self_eq_zero_iff {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) :
    curvedSmoothInner g k ω ω = 0 ↔ ω = 0 := by
  rw [curvedSmoothInner_eq_curvedL2, inner_self_eq_zero]
  exact ⟨fun h => curvedSmoothToComplexL2_injective g k (by rwa [map_zero]),
    fun h => by rw [h, map_zero]⟩

private theorem cSmoothMatOp_flat_adjoint {m k₁ k₂ : ℕ}
    (M : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m))
    (u : ComplexSmoothForm m k₁) (v : ComplexSmoothForm m k₂) :
    ⟪complexSmoothToL2 m k₂ (cSmoothMatOp M u), complexSmoothToL2 m k₂ v⟫_ℂ =
      ⟪complexSmoothToL2 m k₁ u, complexSmoothToL2 m k₁ (cSmoothMatOp (fun J I => M I J) v)⟫_ℂ := by
  apply Complex.ext
  · rw [Complexify.inner_re, Complexify.inner_re]
    change ⟪allSobolevFormToL2 (smoothMatOp M u.re), allSobolevFormToL2 v.re⟫_ℝ +
        ⟪allSobolevFormToL2 (smoothMatOp M u.im), allSobolevFormToL2 v.im⟫_ℝ =
      ⟪allSobolevFormToL2 u.re, allSobolevFormToL2 (smoothMatOp (fun J I => M I J) v.re)⟫_ℝ +
        ⟪allSobolevFormToL2 u.im, allSobolevFormToL2 (smoothMatOp (fun J I => M I J) v.im)⟫_ℝ
    rw [smoothMatOp_L2_inner, smoothMatOp_L2_inner]
  · rw [Complexify.inner_im, Complexify.inner_im]
    change ⟪allSobolevFormToL2 (smoothMatOp M u.re), allSobolevFormToL2 v.im⟫_ℝ -
        ⟪allSobolevFormToL2 (smoothMatOp M u.im), allSobolevFormToL2 v.re⟫_ℝ =
      ⟪allSobolevFormToL2 u.re, allSobolevFormToL2 (smoothMatOp (fun J I => M I J) v.im)⟫_ℝ -
        ⟪allSobolevFormToL2 u.im, allSobolevFormToL2 (smoothMatOp (fun J I => M I J) v.re)⟫_ℝ
    rw [smoothMatOp_L2_inner, smoothMatOp_L2_inner]

theorem cSmoothMetricWeight_flat_symm {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (u v : ComplexSmoothForm m k) :
    ⟪complexSmoothToL2 m k (cSmoothMetricWeight g k u), complexSmoothToL2 m k v⟫_ℂ =
      ⟪complexSmoothToL2 m k u, complexSmoothToL2 m k (cSmoothMetricWeight g k v)⟫_ℂ := by
  have hsym : (fun J I => g.metricWeightSmooth k I J) = g.metricWeightSmooth k := by
    funext J I; apply SmoothPeriodic.ext; funext x
    have := congrFun (congrFun
      (metricWeightMatrix_isHermitian (k := k) (g.toRoughMetric.isSpectralBounded x)).eq J) I
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at this
    exact this
  have h := cSmoothMatOp_flat_adjoint (g.metricWeightSmooth k) u v
  rwa [hsym] at h

theorem cSmoothMetricWeightInv_flat_symm {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (u v : ComplexSmoothForm m k) :
    ⟪complexSmoothToL2 m k (cSmoothMetricWeightInv g k u), complexSmoothToL2 m k v⟫_ℂ =
      ⟪complexSmoothToL2 m k u, complexSmoothToL2 m k (cSmoothMetricWeightInv g k v)⟫_ℂ := by
  have hsym : (fun J I => g.metricWeightInvSmooth k I J) = g.metricWeightInvSmooth k := by
    funext J I; apply SmoothPeriodic.ext; funext x
    have := congrFun (congrFun
      (metricWeightInvMatrix_isHermitian (k := k) (g.toRoughMetric.isSpectralBounded x)).eq J) I
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at this
    exact this
  have h := cSmoothMatOp_flat_adjoint (g.metricWeightInvSmooth k) u v
  rwa [hsym] at h

private theorem flat_symbol_adjoint {m k₁ k₂ : ℕ}
    (T : ComplexSmoothForm m k₁ →ₗ[ℂ] ComplexSmoothForm m k₂)
    (S : ComplexSmoothForm m k₂ →ₗ[ℂ] ComplexSmoothForm m k₁)
    (F : Freq (2 * m) → (CExtForm m k₁ →L[ℂ] CExtForm m k₂))
    (hT : ∀ ω ν, complexSmoothCoeff (T ω) ν = F ν (complexSmoothCoeff ω ν))
    (hS : ∀ η ν, complexSmoothCoeff (S η) ν = (F ν).adjoint (complexSmoothCoeff η ν))
    (ω : ComplexSmoothForm m k₁) (η : ComplexSmoothForm m k₂) :
    ⟪complexSmoothToL2 m k₂ (T ω), complexSmoothToL2 m k₂ η⟫_ℂ =
      ⟪complexSmoothToL2 m k₁ ω, complexSmoothToL2 m k₁ (S η)⟫_ℂ := by
  rw [complexL2_inner_eq_tsum, complexL2_inner_eq_tsum]
  refine tsum_congr fun ν => ?_
  rw [complexSmoothToL2_coeff, complexSmoothToL2_coeff, complexSmoothToL2_coeff,
    complexSmoothToL2_coeff, hT, hS, ContinuousLinearMap.adjoint_inner_right]

theorem smoothDel_flat_adjoint (m k : ℕ) (ω : ComplexSmoothForm m k)
    (η : ComplexSmoothForm m (k + 1)) :
    ⟪complexSmoothToL2 m (k + 1) (smoothDel m k ω), complexSmoothToL2 m (k + 1) η⟫_ℂ =
      ⟪complexSmoothToL2 m k ω, complexSmoothToL2 m k (smoothDelStar m k η)⟫_ℂ :=
  flat_symbol_adjoint (smoothDel m k) (smoothDelStar m k)
    (fun ν => (2 * Real.pi : ℂ) • delSymbol m k (fun j => (ν j : ℝ)))
    (smoothDel_coeff)
    (fun η ν => by
      rw [smoothDelStar_coeff, ContinuousLinearMap.adjoint.map_smulₛₗ, delSymbol_adjoint,
        show conj (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.conj_ofReal], smul_apply])
    ω η

theorem smoothDelBar_flat_adjoint (m k : ℕ) (ω : ComplexSmoothForm m k)
    (η : ComplexSmoothForm m (k + 1)) :
    ⟪complexSmoothToL2 m (k + 1) (smoothDelBar m k ω), complexSmoothToL2 m (k + 1) η⟫_ℂ =
      ⟪complexSmoothToL2 m k ω, complexSmoothToL2 m k (smoothDelBarStar m k η)⟫_ℂ :=
  flat_symbol_adjoint (smoothDelBar m k) (smoothDelBarStar m k)
    (fun ν => (2 * Real.pi : ℂ) • delBarSymbol m k (fun j => (ν j : ℝ)))
    (smoothDelBar_coeff)
    (fun η ν => by
      rw [smoothDelBarStar_coeff, ContinuousLinearMap.adjoint.map_smulₛₗ, delBarSymbol_adjoint,
        show conj (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.conj_ofReal], smul_apply])
    ω η

theorem cSmoothD_flat_adjoint (m k : ℕ) (ω : ComplexSmoothForm m k)
    (η : ComplexSmoothForm m (k + 1)) :
    ⟪complexSmoothToL2 m (k + 1) (cSmoothD m k ω), complexSmoothToL2 m (k + 1) η⟫_ℂ =
      ⟪complexSmoothToL2 m k ω, complexSmoothToL2 m k (cSmoothCodiff m k η)⟫_ℂ := by
  have hd : cSmoothD m k ω = smoothDel m k ω + smoothDelBar m k ω :=
    (smoothDel_add_smoothDelBar m k ω).symm
  have hds : cSmoothCodiff m k η = smoothDelStar m k η + smoothDelBarStar m k η :=
    complexSmoothCoeff_ext fun ν => by
      rw [cSmoothCodiff_coeff, complexSmoothCoeff_add, smoothDelStar_coeff, smoothDelBarStar_coeff,
        ← smul_add, ← add_apply, delStarSymbol_add_delBarStarSymbol]
  rw [hd, hds, map_add, map_add, inner_add_left, inner_add_right,
    smoothDel_flat_adjoint, smoothDelBar_flat_adjoint]

theorem curvedSmoothDelStar_adjoint {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) (η : ComplexSmoothForm m (k + 1)) :
    curvedSmoothInner g (k + 1) (smoothDel m k ω) η =
      curvedSmoothInner g k ω (curvedSmoothDelStar g k η) := by
  unfold curvedSmoothInner
  rw [cSmoothMetricWeight_flat_symm, smoothDel_flat_adjoint, curvedSmoothDelStar,
    LinearMap.comp_apply, LinearMap.comp_apply, cSmoothMetricWeight_flat_symm,
    cSmoothMetricWeight_inv]

theorem curvedSmoothDelBarStar_adjoint {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) (η : ComplexSmoothForm m (k + 1)) :
    curvedSmoothInner g (k + 1) (smoothDelBar m k ω) η =
      curvedSmoothInner g k ω (curvedSmoothDelBarStar g k η) := by
  unfold curvedSmoothInner
  rw [cSmoothMetricWeight_flat_symm, smoothDelBar_flat_adjoint, curvedSmoothDelBarStar,
    LinearMap.comp_apply, LinearMap.comp_apply, cSmoothMetricWeight_flat_symm,
    cSmoothMetricWeight_inv]

theorem cSmoothCurvedCodiff_adjoint {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m k) (η : ComplexSmoothForm m (k + 1)) :
    curvedSmoothInner g (k + 1) (cSmoothD m k ω) η =
      curvedSmoothInner g k ω (cSmoothCurvedCodiff g k η) := by
  rw [cSmoothCurvedCodiff_eq_delStar_add_delBarStar, curvedSmoothInner_add_right,
    ← curvedSmoothDelStar_adjoint, ← curvedSmoothDelBarStar_adjoint,
    ← curvedSmoothInner_add_left, smoothDel_add_smoothDelBar]

theorem curvedSmoothLambda_adjoint {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m (k + 2)) (η : ComplexSmoothForm m k) :
    curvedSmoothInner g k (curvedSmoothLambda g k ω) η =
      curvedSmoothInner g (k + 2) ω (curvedSmoothL g k η) := by
  unfold curvedSmoothInner
  have hM : (fun I J => ∑ L, g.metricWeightSmooth k I L * curvedDualLefschetzSmooth g k L J) =
      fun I J => ∑ L, g.metricWeightSmooth (k + 2) J L * curvedLefschetzSmooth g k L I := by
    funext I J; apply SmoothPeriodic.ext; funext x
    rw [sp_sum_apply, sp_sum_apply]
    simp_rw [SmoothPeriodic.mul_apply]
    have hadj := curvedDualLefschetzMatrix_adjoint
      (g.toRoughMetric.isSpectralBounded x) (g.hermitian x) (k := k)
    have hwt : ∀ L, metricWeightMatrix k (g.g x) L I = metricWeightMatrix k (g.g x) I L :=
      fun L => by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (congrFun (congrFun
            (metricWeightMatrix_isHermitian (k := k) (g.toRoughMetric.isSpectralBounded x)).eq L)
            I).symm
    have hji := congrFun (congrFun hadj J) I
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hji
    calc ∑ L, metricWeightMatrix k (g.g x) I L * curvedDualLefschetzMatrix k (g.g x) L J
        = ∑ L, curvedDualLefschetzMatrix k (g.g x) L J * metricWeightMatrix k (g.g x) L I :=
          Finset.sum_congr rfl fun L _ => by rw [hwt L, mul_comm]
      _ = ∑ L, metricWeightMatrix (k + 2) (g.g x) J L * curvedLefschetzMatrix k (g.g x) L I := hji
  rw [curvedSmoothLambda, cSmoothMetricWeight,
    show cSmoothMatOp (g.metricWeightSmooth k) (cSmoothMatOp (curvedDualLefschetzSmooth g k) ω) =
      cSmoothMatOp (fun I J => ∑ L, g.metricWeightSmooth k I L * curvedDualLefschetzSmooth g k L J)
        ω from congrArg (fun T => T ω)
          (cSmoothMatOp_comp (g.metricWeightSmooth k) (curvedDualLefschetzSmooth g k)),
    hM, cSmoothMatOp_flat_adjoint]
  have hrhs : cSmoothMatOp
      (fun I J => ∑ L, g.metricWeightSmooth (k + 2) I L * curvedLefschetzSmooth g k L J) η =
      cSmoothMetricWeight g (k + 2) (curvedSmoothL g k η) := by
    rw [cSmoothMetricWeight, curvedSmoothL]
    exact (congrArg (fun T => T η)
      (cSmoothMatOp_comp (g.metricWeightSmooth (k + 2)) (curvedLefschetzSmooth g k))).symm
  rw [hrhs, ← cSmoothMetricWeight_flat_symm]

/-! ### Part 4: Pointwise-to-smooth `SmoothFormPQ` preservation and orthogonality -/

private def toTorusVal {m k : ℕ} (u : ComplexL2Form m k)
    (t : UnitAddTorus (Fin (2 * m))) : CExtForm m k :=
  (cExtBasis m k).repr.symm (WithLp.toLp 2 fun I =>
    ((formToTorusLp u.re I t : ℝ) : ℂ) + Complex.I * ((formToTorusLp u.im I t : ℝ) : ℂ))

private theorem toTorusVal_repr {m k : ℕ} (u : ComplexL2Form m k)
    (t : UnitAddTorus (Fin (2 * m))) (I : FormIdx (2 * m) k) :
    (cExtBasis m k).repr (toTorusVal u t) I =
      ((formToTorusLp u.re I t : ℝ) : ℂ) + Complex.I * ((formToTorusLp u.im I t : ℝ) : ℂ) := by
  simp [toTorusVal]

private theorem toTorusVal_sub {m k : ℕ} (v w : ComplexL2Form m k) :
    toTorusVal (v - w) =ᵐ[torusMeasure (2 * m)] fun t => toTorusVal v t - toTorusVal w t := by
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
  rw [map_sub, WithLp.ofLp_sub, Pi.sub_apply, toTorusVal_repr, toTorusVal_repr,
    toTorusVal_repr, hrt I, hit I]
  push_cast; ring

private theorem liftCExtL2_complexSmoothToL2 {m k₁ k₂ : ℕ}
    (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂) (ω : ComplexSmoothForm m k₁) :
    liftCExtL2 T (complexSmoothToL2 m k₁ ω) = complexSmoothToL2 m k₂ (liftCExtSmooth T ω) := by
  apply (complexL2Equiv m k₂).injective; apply lp.ext; funext μ
  rw [complexL2Equiv_apply, complexL2Equiv_apply, liftCExtL2_coeff,
    complexSmoothToL2_coeff, complexSmoothToL2_coeff, liftCExtSmooth_coeff]

private theorem toTorusVal_eq_zero_iff {m k : ℕ} (u : ComplexL2Form m k) :
    (toTorusVal u =ᵐ[torusMeasure (2 * m)] 0) ↔ u = 0 := by
  constructor
  · intro h
    refine Complexify.ext ?_ ?_
    · apply WithLp.ofLp_injective 2; funext I
      apply (torusL2Equiv (2 * m)).symm.injective; apply Lp.ext
      filter_upwards [h, Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))] with t ht hz
      have hr := congrArg (fun β => (cExtBasis m k).repr β I) ht
      rw [toTorusVal_repr, Pi.zero_apply, map_zero, WithLp.ofLp_zero, Pi.zero_apply] at hr
      rw [show (Complexify.re (0 : ComplexL2Form m k)).ofLp I = 0 from rfl,
        map_zero, hz, Pi.zero_apply]
      change ((formToTorusLp u.re I t : ℝ)) = 0
      simpa using congrArg Complex.re hr
    · apply WithLp.ofLp_injective 2; funext I
      apply (torusL2Equiv (2 * m)).symm.injective; apply Lp.ext
      filter_upwards [h, Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))] with t ht hz
      have hr := congrArg (fun β => (cExtBasis m k).repr β I) ht
      rw [toTorusVal_repr, Pi.zero_apply, map_zero, WithLp.ofLp_zero, Pi.zero_apply] at hr
      rw [show (Complexify.im (0 : ComplexL2Form m k)).ofLp I = 0 from rfl,
        map_zero, hz, Pi.zero_apply]
      change ((formToTorusLp u.im I t : ℝ)) = 0
      simpa using congrArg Complex.im hr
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
    rw [toTorusVal_repr, hrt I, hit I]; simp

private theorem toTorusVal_cSmoothMatOp {m k₁ k₂ : ℕ}
    (M : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m))
    (ω : ComplexSmoothForm m k₁) :
    toTorusVal (complexSmoothToL2 m k₂ (cSmoothMatOp M ω)) =ᵐ[torusMeasure (2 * m)]
      fun t => cMatrixOp (Matrix.of fun I J =>
        periodicToTorusFun (M I J).toFun t) (toTorusVal (complexSmoothToL2 m k₁ ω) t) := by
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
  rw [toTorusVal_repr, cMatrixOp_repr]
  change ((formToTorusLp (allSobolevFormToL2 (smoothMatOp M ω.re)) I t : ℝ) : ℂ) +
      Complex.I * ((formToTorusLp (allSobolevFormToL2 (smoothMatOp M ω.im)) I t : ℝ) : ℂ) = _
  rw [hre I, him I]
  have h1 : ∀ J, (cExtBasis m k₁).repr (toTorusVal (complexSmoothToL2 m k₁ ω) t) J =
      ((formToTorusLp (allSobolevFormToL2 ω.re) J t : ℝ) : ℂ) +
        Complex.I * ((formToTorusLp (allSobolevFormToL2 ω.im) J t : ℝ) : ℂ) := fun J =>
    toTorusVal_repr _ t J
  simp_rw [h1, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ => by ring

private theorem toTorusVal_liftCExtL2 {m k₁ k₂ : ℕ}
    (T : CExtForm m k₁ →L[ℂ] CExtForm m k₂) (u : ComplexL2Form m k₁) :
    toTorusVal (liftCExtL2 T u) =ᵐ[torusMeasure (2 * m)] fun t => T (toTorusVal u t) := by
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
        apply Complex.ext <;> (simp; ring)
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
  have hsum_ae : ∀ (f : FormIdx (2 * m) k₁ → Lp ℝ 2 (torusMeasure (2 * m)))
      (S : Finset (FormIdx (2 * m) k₁)),
      ((∑ J ∈ S, f J : Lp ℝ 2 (torusMeasure (2 * m))) : UnitAddTorus (Fin (2 * m)) → ℝ)
        =ᵐ[torusMeasure (2 * m)] fun t => ∑ J ∈ S, f J t := fun f S => by
    classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 (torusMeasure (2 * m))
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ J ∈ S, f J), ih] with t hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
  have hcoord_ae : ∀ (I : FormIdx (2 * m) k₂),
      ((formToTorusLp (liftCExtL2 T u).re I : UnitAddTorus (Fin (2 * m)) → ℝ)
        =ᵐ[torusMeasure (2 * m)] fun t => ∑ J,
          ((A I J).re * formToTorusLp u.re J t - (A I J).im * formToTorusLp u.im J t)) ∧
      ((formToTorusLp (liftCExtL2 T u).im I : UnitAddTorus (Fin (2 * m)) → ℝ)
        =ᵐ[torusMeasure (2 * m)] fun t => ∑ J,
          ((A I J).im * formToTorusLp u.re J t + (A I J).re * formToTorusLp u.im J t)) :=
    fun I => by
      constructor
      · have h1 : formToTorusLp (liftCExtL2 T u).re I =
            ∑ J, ((A I J).re • formToTorusLp u.re J - (A I J).im • formToTorusLp u.im J) := by
          dsimp only [formToTorusLp]; rw [(hlin I).1, map_sum]
          exact Finset.sum_congr rfl fun J _ => by rw [map_sub, map_smul, map_smul]
        rw [h1]
        have hterm : ∀ J,
            (((A I J).re • formToTorusLp u.re J - (A I J).im • formToTorusLp u.im J :
              Lp ℝ 2 (torusMeasure (2 * m))) : UnitAddTorus (Fin (2 * m)) → ℝ)
              =ᵐ[torusMeasure (2 * m)] fun t =>
              (A I J).re * formToTorusLp u.re J t - (A I J).im * formToTorusLp u.im J t :=
          fun J => by
            filter_upwards [Lp.coeFn_sub ((A I J).re • formToTorusLp u.re J)
                ((A I J).im • formToTorusLp u.im J),
              Lp.coeFn_smul (A I J).re (formToTorusLp u.re J),
              Lp.coeFn_smul (A I J).im (formToTorusLp u.im J)] with t hsub hs1 hs2
            rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul]
        filter_upwards [hsum_ae _ Finset.univ, ae_all_iff.mpr hterm] with t hs ht
        rw [hs]; exact Finset.sum_congr rfl fun J _ => ht J
      · have h1 : formToTorusLp (liftCExtL2 T u).im I =
            ∑ J, ((A I J).im • formToTorusLp u.re J + (A I J).re • formToTorusLp u.im J) := by
          dsimp only [formToTorusLp]; rw [(hlin I).2, map_sum]
          exact Finset.sum_congr rfl fun J _ => by rw [map_add, map_smul, map_smul]
        rw [h1]
        have hterm : ∀ J,
            (((A I J).im • formToTorusLp u.re J + (A I J).re • formToTorusLp u.im J :
              Lp ℝ 2 (torusMeasure (2 * m))) : UnitAddTorus (Fin (2 * m)) → ℝ)
              =ᵐ[torusMeasure (2 * m)] fun t =>
              (A I J).im * formToTorusLp u.re J t + (A I J).re * formToTorusLp u.im J t :=
          fun J => by
            filter_upwards [Lp.coeFn_add ((A I J).im • formToTorusLp u.re J)
                ((A I J).re • formToTorusLp u.im J),
              Lp.coeFn_smul (A I J).im (formToTorusLp u.re J),
              Lp.coeFn_smul (A I J).re (formToTorusLp u.im J)] with t hadd hs1 hs2
            rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul]
        filter_upwards [hsum_ae _ Finset.univ, ae_all_iff.mpr hterm] with t hs ht
        rw [hs]; exact Finset.sum_congr rfl fun J _ => ht J
  filter_upwards [ae_all_iff.mpr fun I => (hcoord_ae I).1,
    ae_all_iff.mpr fun I => (hcoord_ae I).2] with t hrt hit
  apply (cExtBasis m k₂).repr.injective; ext I
  rw [toTorusVal_repr, hT_repr, hrt I, hit I]
  simp_rw [toTorusVal_repr, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  apply Complex.ext <;> simp; ring

private theorem toTorusVal_mem_formPQ_of_smooth {m p q : ℕ} {ω : ComplexSmoothForm m (p + q)}
    (hω : ω ∈ SmoothFormPQ m p q) :
    ∀ᵐ t ∂(torusMeasure (2 * m)), toTorusVal (complexSmoothToL2 m (p + q) ω) t ∈ FormPQ m p q := by
  have hl : liftCExtL2 (projPQ m p q) (complexSmoothToL2 m (p + q) ω) =
      complexSmoothToL2 m (p + q) ω := by
    apply (complexL2Equiv m (p + q)).injective; apply lp.ext; funext ν
    rw [complexL2Equiv_apply, complexL2Equiv_apply, liftCExtL2_coeff,
      complexSmoothToL2_coeff, projPQ_eq_self_of_mem (hω ν)]
  filter_upwards [toTorusVal_liftCExtL2 (projPQ m p q) (complexSmoothToL2 m (p + q) ω)] with t ht
  rw [hl] at ht; rw [ht]; exact projPQ_mem m p q _

/-- Universal pointwise-to-smooth `(p, q)`-bidegree preservation for `cSmoothMatOp`. -/
theorem cSmoothMatOp_mem_formPQ {m p₁ q₁ p₂ q₂ : ℕ}
    (M : FormIdx (2 * m) (p₂ + q₂) → FormIdx (2 * m) (p₁ + q₁) → SmoothPeriodic (2 * m))
    (hM : ∀ (x : Fin (2 * m) → ℝ) (α : CExtForm m (p₁ + q₁)),
      α ∈ FormPQ m p₁ q₁ → cMatrixOp (Matrix.of fun I J => M I J x) α ∈ FormPQ m p₂ q₂)
    {ω : ComplexSmoothForm m (p₁ + q₁)} (hω : ω ∈ SmoothFormPQ m p₁ q₁) :
    cSmoothMatOp M ω ∈ SmoothFormPQ m p₂ q₂ := by
  let u := complexSmoothToL2 m (p₂ + q₂) (cSmoothMatOp M ω)
  have hproj_ae : toTorusVal (liftCExtL2 (projPQ m p₂ q₂) u - u)
      =ᵐ[torusMeasure (2 * m)] 0 := by
    filter_upwards [toTorusVal_sub (liftCExtL2 (projPQ m p₂ q₂) u) u,
      toTorusVal_liftCExtL2 (projPQ m p₂ q₂) u,
      toTorusVal_cSmoothMatOp M ω,
      toTorusVal_mem_formPQ_of_smooth hω] with t hs hl hm hmem
    rw [hs, hl, hm, Pi.zero_apply]
    have hmp := hM (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1) _ hmem
    dsimp only [periodicToTorusFun]
    rw [projPQ_eq_self_of_mem hmp, sub_self]
  have heq : liftCExtL2 (projPQ m p₂ q₂) u = u :=
    sub_eq_zero.mp ((toTorusVal_eq_zero_iff _).mp hproj_ae)
  intro ν
  have hν := congrArg (fun x => complexSobolevCoeff x ν) heq
  rw [liftCExtL2_coeff, complexSmoothToL2_coeff] at hν
  rw [← hν]; exact projPQ_mem m p₂ q₂ _

/-- Universal pointwise-to-smooth vanishing for `cSmoothMatOp`. -/
theorem cSmoothMatOp_eq_zero_of_formPQ {m p₁ q₁ k₂ : ℕ}
    (M : FormIdx (2 * m) k₂ → FormIdx (2 * m) (p₁ + q₁) → SmoothPeriodic (2 * m))
    (hM : ∀ (x : Fin (2 * m) → ℝ) (α : CExtForm m (p₁ + q₁)),
      α ∈ FormPQ m p₁ q₁ → cMatrixOp (Matrix.of fun I J => M I J x) α = 0)
    {ω : ComplexSmoothForm m (p₁ + q₁)} (hω : ω ∈ SmoothFormPQ m p₁ q₁) :
    cSmoothMatOp M ω = 0 := by
  have hz_ae : toTorusVal (complexSmoothToL2 m k₂ (cSmoothMatOp M ω))
      =ᵐ[torusMeasure (2 * m)] 0 := by
    filter_upwards [toTorusVal_cSmoothMatOp M ω, toTorusVal_mem_formPQ_of_smooth hω]
      with t hm hmem
    rw [hm, Pi.zero_apply]
    exact hM (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1) _ hmem
  have hu : complexSmoothToL2 m k₂ (cSmoothMatOp M ω) = 0 := (toTorusVal_eq_zero_iff _).mp hz_ae
  refine complexSmoothCoeff_ext fun ν => ?_
  rw [complexSmoothCoeff_zero, ← complexSmoothToL2_coeff, hu]
  apply (cExtBasis m k₂).repr.injective; ext I; simp [complexSobolevCoeff_repr]

private theorem cMatrixOp_curvedLefschetz_one_eq (m k : ℕ) :
    cMatrixOp (curvedLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)) =
      lefschetzOp m k := by
  refine ContinuousLinearMap.ext fun α => (cExtBasis m (k + 2)).repr.injective ?_; ext I
  rw [cMatrixOp_repr, curvedLefschetzMatrix_one, lefschetzOp_eq_sum, sum_apply,
    map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Matrix.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [comp_apply, wedgeUnitMatrix_mul_cExt]
  simp_rw [wedgeUnitMatrix_mul_cExt, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem cMatrixOp_curvedLefschetz_eq_conj {m k : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    cMatrixOp (curvedLefschetzMatrix k A) =
      (compoundCExtOp m (k + 2) (spdSqrt A h.2.2.1)).comp
        ((lefschetzOp m k).comp (compoundCExtOp m k (spdSqrt A h.2.2.1)⁻¹)) := by
  rw [curvedLefschetzMatrix_eq_conj h hH, cMatrixOp_mul, cMatrixOp_mul,
    cMatrixOp_curvedLefschetz_one_eq]; rfl

theorem cMatrixOp_curvedDualLefschetz_eq_conj {m k : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    cMatrixOp (curvedDualLefschetzMatrix k A) =
      (compoundCExtOp m k (spdSqrt A h.2.2.1)).comp
        ((dualLefschetzOp m k).comp (compoundCExtOp m (k + 2) (spdSqrt A h.2.2.1)⁻¹)) := by
  have h1 : (curvedDualLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)) =
      (curvedLefschetzMatrix k 1)ᵀ := by
    rw [curvedDualLefschetzMatrix_one, curvedLefschetzMatrix_one, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun a _ => by simp [Matrix.transpose_mul, interiorUnitMatrix]
  rw [curvedDualLefschetzMatrix_eq_conj h hH, cMatrixOp_mul, cMatrixOp_mul, h1, ← cMatrixOp_adjoint,
    cMatrixOp_curvedLefschetz_one_eq, dualLefschetzOp]; rfl

private theorem cSmoothMatOp_eq_cast_of_eq {m k₁ k₂ k₁' k₂' : ℕ}
    (h1 : k₁ = k₁') (h2 : k₂ = k₂')
    (M : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m))
    (ω : ComplexSmoothForm m k₁) :
    liftCExtSmooth (cExtFormCast h2).toLinearIsometry.toContinuousLinearMap (cSmoothMatOp M ω) =
      cSmoothMatOp (fun (I : FormIdx (2 * m) k₂') (J : FormIdx (2 * m) k₁') =>
        M ⟨I.val, I.prop.trans h2.symm⟩ ⟨J.val, J.prop.trans h1.symm⟩)
        (liftCExtSmooth (cExtFormCast h1).toLinearIsometry.toContinuousLinearMap ω) := by
  subst h1; subst h2
  have hself : liftCExtSmooth (cExtFormCast (rfl : k₁ = k₁)).toLinearIsometry.toContinuousLinearMap
      ω = ω :=
    complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
  have hself' : liftCExtSmooth (cExtFormCast (rfl : k₂ = k₂)).toLinearIsometry.toContinuousLinearMap
      (cSmoothMatOp M ω) = cSmoothMatOp M ω :=
    complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
  rw [hself, hself']

theorem cSmoothMetricWeight_mem_formPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (p + q)} (hω : ω ∈ SmoothFormPQ m p q) :
    cSmoothMetricWeight g (p + q) ω ∈ SmoothFormPQ m p q :=
  cSmoothMatOp_mem_formPQ (g.metricWeightSmooth (p + q))
    (fun x _ hα => metricWeightCExtOp_mem_formPQ
      (g.toRoughMetric.isSpectralBounded x) (g.hermitian x) hα) hω

theorem cSmoothMetricWeightInv_mem_formPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (p + q)} (hω : ω ∈ SmoothFormPQ m p q) :
    cSmoothMetricWeightInv g (p + q) ω ∈ SmoothFormPQ m p q :=
  cSmoothMatOp_mem_formPQ (g.metricWeightInvSmooth (p + q))
    (fun x _ hα => metricWeightInvCExtOp_mem_formPQ
      (g.toRoughMetric.isSpectralBounded x) (g.hermitian x) hα) hω

theorem curvedSmoothL_mem_formPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (p + q)} (hω : ω ∈ SmoothFormPQ m p q) :
    let hdeg : p + q + 2 = (p + 1) + (q + 1) := by omega
    liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
      (curvedSmoothL g (p + q) ω) ∈ SmoothFormPQ m (p + 1) (q + 1) := by
  intro hdeg
  have hcast := cSmoothMatOp_eq_cast_of_eq (rfl : p + q = p + q) hdeg
    (curvedLefschetzSmooth g (p + q)) ω
  have hself : liftCExtSmooth (cExtFormCast (rfl : p + q = p + q)
      ).toLinearIsometry.toContinuousLinearMap ω = ω :=
    complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
  rw [curvedSmoothL, hcast, hself]
  refine cSmoothMatOp_mem_formPQ _ (fun x α hα => ?_) hω
  have hsp := g.toRoughMetric.isSpectralBounded x
  have hH := g.hermitian x
  have hS := spdSqrt_isSpectralBounded hsp
  have hcS := (isHermitianMatrix_iff_comm _).mp (isHermitianMatrix_spdSqrt hsp hH)
  have hcSi := (isHermitianMatrix_iff_comm _).mp
    (isHermitianMatrix_inv hS (isHermitianMatrix_spdSqrt hsp hH))
  have hmc : cMatrixOp (Matrix.of fun I J =>
      curvedLefschetzSmooth g (p + q) ⟨I.val, I.prop.trans hdeg.symm⟩ J x) α =
      cExtFormCast hdeg (cMatrixOp (curvedLefschetzMatrix (p + q) (g.g x)) α) := by
    apply (cExtBasis m _).repr.injective; ext I
    rw [cMatrixOp_repr, cExtFormCast_repr, cMatrixOp_repr]; rfl
  rw [hmc, cMatrixOp_curvedLefschetz_eq_conj hsp hH, comp_apply, comp_apply]
  have hc_op : ∀ {a b : ℕ} (he : a = b) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
      (β : CExtForm m a), cExtFormCast he (compoundCExtOp m a B β) =
        compoundCExtOp m b B (cExtFormCast he β) := by intro _ _ he _ _; subst he; rfl
  rw [hc_op hdeg]
  exact compoundCExtOp_mem_formPQ hcS
    (lefschetzOp_mem_formPQ (compoundCExtOp_mem_formPQ hcSi hα))

private theorem dualLefschetzOp_mem_formPQ {m p q : ℕ}
    {α : CExtForm m ((p + 1) + (q + 1))} (hα : α ∈ FormPQ m (p + 1) (q + 1)) :
    dualLefschetzOp m (p + q) (cExtFormCast (show (p + 1) + (q + 1) = p + q + 2 by omega) α) ∈
      FormPQ m p q := by
  have hdeg : (p + 1) + (q + 1) = p + q + 2 := by omega
  let β := dualLefschetzOp m (p + q) (cExtFormCast hdeg α)
  have heq : β = projPQ m p q β := by
    refine ext_inner_left ℂ fun γ => ?_
    rw [← sum_projPQ_eq_id m (p + q) γ, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr1 : r.1 + (p + q - r.1) = p + q := by omega
    let x : CExtForm m (r.1 + (p + q - r.1)) :=
      projPQ m r.1 (p + q - r.1) ((cExtFormCast hr1).symm γ)
    have hx : x ∈ FormPQ m r.1 (p + q - r.1) := projPQ_mem _ _ _ _
    by_cases hr : r.1 = p
    · have hc_pq : ∀ {a b : ℕ} (ha : a = p) (hb : b = q) (y : CExtForm m (a + b)),
          y ∈ FormPQ m a b → cExtFormCast (show a + b = p + q by omega) y ∈ FormPQ m p q := by
        intro _ _ ha hb _ hy; subst ha; subst hb; simpa [cExtFormCast_refl] using hy
      have he : cExtFormCast hr1 x ∈ FormPQ m p q := hc_pq hr (by omega) x hx
      have hadj := (ContinuousLinearMap.adjoint_inner_right (projPQ m p q)
        (cExtFormCast hr1 x) β).symm
      rw [projPQ_adjoint, projPQ_eq_self_of_mem he] at hadj
      exact hadj
    · have hzero : ∀ δ ∈ FormPQ m p q, ⟪cExtFormCast hr1 x, δ⟫_ℂ = 0 :=
        fun δ hδ => formPQ_orthogonal (p := r.1) (q := p + q - r.1) (p' := p) (q' := q)
          (fun h => hr (congrArg Prod.fst h))
          (by rw [FormPQAt, dite_eq_left hr1]; exact ⟨x, hx, rfl⟩)
          (by rw [FormPQAt, dite_eq_left (rfl : p + q = p + q)]
              exact ⟨δ, hδ, cExtFormCast_refl δ⟩)
      rw [hzero _ (projPQ_mem m p q β)]
      change ⟪cExtFormCast hr1 x, dualLefschetzOp m (p + q) (cExtFormCast hdeg α)⟫_ℂ = 0
      rw [dualLefschetzOp, ContinuousLinearMap.adjoint_inner_right]
      have hL_at : lefschetzOp m (p + q) (cExtFormCast hr1 x) ∈
          FormPQAt m (r.1 + 1) (p + q - r.1 + 1) (p + q + 2) := by
        have hr2 : (r.1 + 1) + (p + q - r.1 + 1) = p + q + 2 := by omega
        have hr3 : r.1 + (p + q - r.1) + 2 = (r.1 + 1) + (p + q - r.1 + 1) := by omega
        rw [FormPQAt, dite_eq_left hr2]
        have hcL : ∀ {a b : ℕ} (he : a = b) (y : CExtForm m a),
            lefschetzOp m b (cExtFormCast he y) =
              cExtFormCast (show a + 2 = b + 2 by omega) (lefschetzOp m a y) := by
          intro _ _ he _; subst he; rfl
        refine ⟨cExtFormCast hr3 (lefschetzOp m (r.1 + (p + q - r.1)) x),
          lefschetzOp_mem_formPQ hx, ?_⟩
        change cExtFormCast hr2 (cExtFormCast hr3 (lefschetzOp m (r.1 + (p + q - r.1)) x)) = _
        rw [hcL hr1 x, cExtFormCast_cExtFormCast]
      have hα_at : cExtFormCast hdeg α ∈ FormPQAt m (p + 1) (q + 1) (p + q + 2) := by
        rw [FormPQAt, dite_eq_left hdeg]; exact ⟨α, hα, rfl⟩
      exact formPQ_orthogonal (p := r.1 + 1) (q := p + q - r.1 + 1)
        (p' := p + 1) (q' := q + 1)
        (fun h => hr (by have := congrArg Prod.fst h; omega)) hL_at hα_at
  rw [show dualLefschetzOp m (p + q) (cExtFormCast hdeg α) = β from rfl, heq]
  exact projPQ_mem m p q β

theorem curvedSmoothLambda_mem_formPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m ((p + 1) + (q + 1))} (hω : ω ∈ SmoothFormPQ m (p + 1) (q + 1)) :
    curvedSmoothLambda g (p + q)
      (liftCExtSmooth (cExtFormCast (show (p + 1) + (q + 1) = p + q + 2 by omega)
        ).toLinearIsometry.toContinuousLinearMap ω) ∈ SmoothFormPQ m p q := by
  have hdeg : (p + 1) + (q + 1) = p + q + 2 := by omega
  have hcast := cSmoothMatOp_eq_cast_of_eq hdeg.symm (rfl : p + q = p + q)
    (curvedDualLefschetzSmooth g (p + q))
    (liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap ω)
  have hself : liftCExtSmooth (cExtFormCast (rfl : p + q = p + q)
      ).toLinearIsometry.toContinuousLinearMap
      (curvedSmoothLambda g (p + q)
        (liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap ω)) =
      curvedSmoothLambda g (p + q)
        (liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap ω) :=
    complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
  have hinv : liftCExtSmooth (cExtFormCast hdeg.symm).toLinearIsometry.toContinuousLinearMap
      (liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap ω) = ω :=
    complexSmoothCoeff_ext fun ν => by
      simp [liftCExtSmooth_coeff, cExtFormCast_cExtFormCast, cExtFormCast_refl]
  rw [← hself, curvedSmoothLambda, hcast, hinv]
  refine cSmoothMatOp_mem_formPQ _ (fun x α hα => ?_) hω
  have hsp := g.toRoughMetric.isSpectralBounded x
  have hH := g.hermitian x
  have hS := spdSqrt_isSpectralBounded hsp
  have hcS := (isHermitianMatrix_iff_comm _).mp (isHermitianMatrix_spdSqrt hsp hH)
  have hcSi := (isHermitianMatrix_iff_comm _).mp
    (isHermitianMatrix_inv hS (isHermitianMatrix_spdSqrt hsp hH))
  have hmc : cMatrixOp (Matrix.of fun I J =>
      curvedDualLefschetzSmooth g (p + q) I ⟨J.val, J.prop.trans hdeg⟩ x) α =
      cMatrixOp (curvedDualLefschetzMatrix (p + q) (g.g x)) (cExtFormCast hdeg α) := by
    apply (cExtBasis m _).repr.injective; ext I
    rw [cMatrixOp_repr, cMatrixOp_repr]
    refine Finset.sum_bij (fun J _ => ⟨J.val, J.prop.trans hdeg⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun s : FormIdx (2 * m) (p + q + 2) => s.1) h))
      (fun J _ => ⟨⟨J.val, J.prop.trans hdeg.symm⟩, Finset.mem_univ _, rfl⟩)
      (fun J _ => by rw [cExtFormCast_repr]; rfl)
  rw [hmc, cMatrixOp_curvedDualLefschetz_eq_conj hsp hH, comp_apply, comp_apply]
  have hc_op : ∀ {a b : ℕ} (he : a = b) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
      (β : CExtForm m a), compoundCExtOp m b B (cExtFormCast he β) =
        cExtFormCast he (compoundCExtOp m a B β) := by intro _ _ he _ _; subst he; rfl
  rw [hc_op hdeg]
  exact compoundCExtOp_mem_formPQ hcS
    (dualLefschetzOp_mem_formPQ (compoundCExtOp_mem_formPQ hcSi hα))

private theorem metricWeightSmooth_cast {n k₁ k₂ : ℕ} (h : k₁ = k₂) (g : SmoothMetric n)
    (I J : FormIdx n k₂) :
    g.metricWeightSmooth k₂ I J =
      g.metricWeightSmooth k₁ ⟨I.val, I.prop.trans h.symm⟩ ⟨J.val, J.prop.trans h.symm⟩ := by
  subst h; rfl

theorem curvedSmoothDelStar_mem_formPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m ((p + 1) + q)} (hω : ω ∈ SmoothFormPQ m (p + 1) q) :
    curvedSmoothDelStar g (p + q)
      (liftCExtSmooth (cExtFormCast (show (p + 1) + q = p + q + 1 by omega)
        ).toLinearIsometry.toContinuousLinearMap ω) ∈ SmoothFormPQ m p q := by
  let hdeg : (p + 1) + q = p + q + 1 := by omega
  have hMw : cSmoothMetricWeight g (p + q + 1)
      (liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap ω) =
      liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
        (cSmoothMetricWeight g ((p + 1) + q) ω) := by
    have hcast := cSmoothMatOp_eq_cast_of_eq hdeg hdeg (g.metricWeightSmooth ((p + 1) + q)) ω
    have hmeq : (fun (I J : FormIdx (2 * m) (p + q + 1)) =>
        g.metricWeightSmooth ((p + 1) + q) ⟨I.val, I.prop.trans hdeg.symm⟩
          ⟨J.val, J.prop.trans hdeg.symm⟩) = g.metricWeightSmooth (p + q + 1) :=
      funext fun I => funext fun J => (metricWeightSmooth_cast hdeg g.toSmoothMetric I J).symm
    exact (hcast.trans (by rw [hmeq]; rfl)).symm
  rw [curvedSmoothDelStar, LinearMap.comp_apply, LinearMap.comp_apply, hMw]
  refine cSmoothMetricWeightInv_mem_formPQ g fun ν => ?_
  rw [smoothDelStar_coeff, liftCExtSmooth_coeff]
  exact Submodule.smul_mem _ _
    (delStarSymbol_mem_formPQ _ (cSmoothMetricWeight_mem_formPQ g hω ν))

theorem curvedSmoothDelBarStar_mem_formPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (p + (q + 1))} (hω : ω ∈ SmoothFormPQ m p (q + 1)) :
    curvedSmoothDelBarStar g (p + q) ω ∈ SmoothFormPQ m p q := by
  rw [curvedSmoothDelBarStar, LinearMap.comp_apply, LinearMap.comp_apply]
  refine cSmoothMetricWeightInv_mem_formPQ g fun ν => ?_
  rw [smoothDelBarStar_coeff]
  exact Submodule.smul_mem _ _
    (delBarStarSymbol_mem_formPQ _ (cSmoothMetricWeight_mem_formPQ g hω ν))

theorem curvedSmoothDelStar_sq {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m (k + 2)) :
    curvedSmoothDelStar g k (curvedSmoothDelStar g (k + 1) ω) = 0 := by
  rw [← curvedSmoothInner_self_eq_zero_iff g k, ← curvedSmoothDelStar_adjoint,
    ← curvedSmoothDelStar_adjoint, smoothDel_sq, curvedSmoothInner_eq_curvedL2,
    map_zero, inner_zero_left]

theorem curvedSmoothDelBarStar_sq {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω : ComplexSmoothForm m (k + 2)) :
    curvedSmoothDelBarStar g k (curvedSmoothDelBarStar g (k + 1) ω) = 0 := by
  rw [← curvedSmoothInner_self_eq_zero_iff g k, ← curvedSmoothDelBarStar_adjoint,
    ← curvedSmoothDelBarStar_adjoint, smoothDelBar_sq, curvedSmoothInner_eq_curvedL2,
    map_zero, inner_zero_left]

theorem curvedSmoothInner_formPQ_orth {m p₁ q₁ p₂ q₂ k : ℕ} (g : SmoothKahlerMetric m)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) (h1 : p₁ + q₁ = k) (h2 : p₂ + q₂ = k)
    {ω η : ComplexSmoothForm m k}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m p₁ q₁ k)
    (hη : ∀ ν, complexSmoothCoeff η ν ∈ FormPQAt m p₂ q₂ k) :
    curvedSmoothInner g k ω η = 0 := by
  subst h1
  have hω₀ : ω ∈ SmoothFormPQ m p₁ q₁ := fun ν => by
    have h := hω ν
    rw [FormPQAt, dite_eq_left (rfl : p₁ + q₁ = p₁ + q₁)] at h
    rcases h with ⟨α, hα, hαeq⟩
    change cExtFormCast (rfl : p₁ + q₁ = p₁ + q₁) α = complexSmoothCoeff ω ν at hαeq
    rw [cExtFormCast_refl] at hαeq; rw [← hαeq]; exact hα
  have hM : ∀ ν, complexSmoothCoeff (cSmoothMetricWeight g (p₁ + q₁) ω) ν ∈
      FormPQAt m p₁ q₁ (p₁ + q₁) := fun ν => by
    rw [FormPQAt, dite_eq_left (rfl : p₁ + q₁ = p₁ + q₁)]
    exact ⟨_, cSmoothMetricWeight_mem_formPQ g hω₀ ν, cExtFormCast_refl _⟩
  rw [curvedSmoothInner, complexL2_inner_eq_tsum]
  have hz : ∀ ν, ⟪complexSobolevCoeff (complexSmoothToL2 m (p₁ + q₁)
        (cSmoothMetricWeight g (p₁ + q₁) ω)) ν,
      complexSobolevCoeff (complexSmoothToL2 m (p₁ + q₁) η) ν⟫_ℂ = 0 := fun ν => by
    rw [complexSmoothToL2_coeff, complexSmoothToL2_coeff]
    exact formPQ_orthogonal hne (hM ν) (hη ν)
  simp_rw [hz]; exact tsum_zero

/-! ### Part 5: Smooth pointwise `𝔰𝔩₂(ℂ)` identities -/

theorem curvedSmoothLambda_L_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    curvedSmoothLambda g 0 (curvedSmoothL g 0 ω) = (m : ℂ) • ω := by
  have hmat : (fun I J => ∑ L, curvedDualLefschetzSmooth g 0 I L * curvedLefschetzSmooth g 0 L J) =
      fun I J => (m : ℝ) • constSmoothPeriodic (2 * m) ((1 : Matrix _ _ ℝ) I J) := by
    funext I J; apply SmoothPeriodic.ext; funext x
    rw [sp_sum_apply, SmoothPeriodic.smul_apply, constSmoothPeriodic_apply]
    simp_rw [SmoothPeriodic.mul_apply]
    have h := congrFun (congrFun (curved_sl2_matrix_comm_zero
      (g.toRoughMetric.isSpectralBounded x) (g.hermitian x)) I) J
    simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      curvedDualLefschetzSmooth, curvedLefschetzSmooth] using h
  have hc := cSmoothMatOp_comp (curvedDualLefschetzSmooth g 0) (curvedLefschetzSmooth g 0)
  change ((curvedSmoothLambda g 0).comp (curvedSmoothL g 0)) ω = (m : ℂ) • ω
  rw [curvedSmoothLambda, curvedSmoothL, hc, hmat]
  apply Complexify.ext
  · change smoothMatOp (fun I J =>
      (m : ℝ) • constSmoothPeriodic (2 * m) ((1 : Matrix _ _ ℝ) I J)) ω.re = ((m : ℂ) • ω).re
    rw [smoothMatOp_smul, smoothMatOp_one, LinearMap.smul_apply, LinearMap.id_apply]; simp
  · change smoothMatOp (fun I J =>
      (m : ℝ) • constSmoothPeriodic (2 * m) ((1 : Matrix _ _ ℝ) I J)) ω.im = ((m : ℂ) • ω).im
    rw [smoothMatOp_smul, smoothMatOp_one, LinearMap.smul_apply, LinearMap.id_apply]; simp

theorem curvedSmoothLambda_L_one {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 1) :
    curvedSmoothLambda g 1 (curvedSmoothL g 1 ω) = ((m : ℂ) - 1) • ω := by
  have hmat : (fun I J => ∑ L, curvedDualLefschetzSmooth g 1 I L * curvedLefschetzSmooth g 1 L J) =
      fun I J => ((m : ℝ) - 1) • constSmoothPeriodic (2 * m) ((1 : Matrix _ _ ℝ) I J) := by
    funext I J; apply SmoothPeriodic.ext; funext x
    rw [sp_sum_apply, SmoothPeriodic.smul_apply, constSmoothPeriodic_apply]
    simp_rw [SmoothPeriodic.mul_apply]
    have h := congrFun (congrFun (curved_sl2_matrix_comm_one
      (g.toRoughMetric.isSpectralBounded x) (g.hermitian x)) I) J
    simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      curvedDualLefschetzSmooth, curvedLefschetzSmooth] using h
  have hc := cSmoothMatOp_comp (curvedDualLefschetzSmooth g 1) (curvedLefschetzSmooth g 1)
  change ((curvedSmoothLambda g 1).comp (curvedSmoothL g 1)) ω = ((m : ℂ) - 1) • ω
  rw [curvedSmoothLambda, curvedSmoothL, hc, hmat]
  apply Complexify.ext
  · change smoothMatOp (fun I J =>
      ((m : ℝ) - 1) • constSmoothPeriodic (2 * m) ((1 : Matrix _ _ ℝ) I J)) ω.re =
      (((m : ℂ) - 1) • ω).re
    rw [smoothMatOp_smul, smoothMatOp_one, LinearMap.smul_apply, LinearMap.id_apply]; simp
  · change smoothMatOp (fun I J =>
      ((m : ℝ) - 1) • constSmoothPeriodic (2 * m) ((1 : Matrix _ _ ℝ) I J)) ω.im =
      (((m : ℂ) - 1) • ω).im
    rw [smoothMatOp_smul, smoothMatOp_one, LinearMap.smul_apply, LinearMap.id_apply]; simp

theorem curvedSmoothLambda_L_succ_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 2)) :
    curvedSmoothLambda g (k + 2) (curvedSmoothL g (k + 2) ω) -
      curvedSmoothL g k (curvedSmoothLambda g k ω) =
      ((m : ℂ) - ((k + 2 : ℕ) : ℂ)) • ω := by
  have hmat :
      (fun I J => ∑ L, curvedDualLefschetzSmooth g (k + 2) I L *
          curvedLefschetzSmooth g (k + 2) L J) =
      fun I J => (∑ L, curvedLefschetzSmooth g k I L * curvedDualLefschetzSmooth g k L J) +
        ((m : ℝ) - ((k + 2 : ℕ) : ℝ)) • constSmoothPeriodic (2 * m) ((1 : Matrix _ _ ℝ) I J) := by
    funext I J; apply SmoothPeriodic.ext; funext x
    rw [sp_sum_apply, SmoothPeriodic.add_apply, sp_sum_apply, SmoothPeriodic.smul_apply,
      constSmoothPeriodic_apply]
    simp_rw [SmoothPeriodic.mul_apply]
    have h := congrFun (congrFun (curved_sl2_matrix_comm_succ_succ (k := k)
      (g.toRoughMetric.isSpectralBounded x) (g.hermitian x)) I) J
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    dsimp only [curvedDualLefschetzSmooth, curvedLefschetzSmooth]
    linarith
  have hc1 := cSmoothMatOp_comp (curvedDualLefschetzSmooth g (k + 2))
    (curvedLefschetzSmooth g (k + 2))
  have hc2 := cSmoothMatOp_comp (curvedLefschetzSmooth g k) (curvedDualLefschetzSmooth g k)
  refine sub_eq_iff_eq_add'.mpr ?_
  change ((curvedSmoothLambda g (k + 2)).comp (curvedSmoothL g (k + 2))) ω =
    ((curvedSmoothL g k).comp (curvedSmoothLambda g k)) ω + ((m : ℂ) - ((k + 2 : ℕ) : ℂ)) • ω
  rw [curvedSmoothLambda, curvedSmoothL, hc1, curvedSmoothL, curvedSmoothLambda, hc2, hmat]
  apply Complexify.ext
  · change smoothMatOp _ ω.re =
      smoothMatOp _ ω.re + (((m : ℂ) - ((k + 2 : ℕ) : ℂ)) • ω).re
    rw [smoothMatOp_add, smoothMatOp_smul, smoothMatOp_one, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply]; simp
  · change smoothMatOp _ ω.im =
      smoothMatOp _ ω.im + (((m : ℂ) - ((k + 2 : ℕ) : ℂ)) • ω).im
    rw [smoothMatOp_add, smoothMatOp_smul, smoothMatOp_one, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply]; simp

end BotgeAnalysis2Lean.Kahler
