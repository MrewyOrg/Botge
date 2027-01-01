/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.HodgeDiracQuadratic
public import BotgeAnalysis2Lean.Curved.MetricWeight
public import BotgeAnalysis2Lean.Flat.FlatHodge
public import BotgeAnalysis2Lean.Flat.SobolevMultipliers

/-!
# Tier A: Hodge–Dirac theory for arbitrary rough `L^∞` Riemannian metrics (Theorem 3.1)

For any uniformly elliptic, measurable, `ℤⁿ`-periodic symmetric matrix field `g : ℝⁿ → Matₙ(ℝ)`
satisfying `c₀ I ≤ g(x) ≤ C₀ I` (**no differentiability on `g` required**), we construct:

* Bounded symmetric invertible `L²` weight operators `metricOp g k` and `metricInvOp g k` on
  `L2Form n k` with exact spectral bounds `metricLo ≤ M_k ≤ metricHi`.
* The curved Hilbert space `CurvedL2Form g k` with inner product `⟪ω, η⟫_g = ⟪M_k ω, η⟫_{L²}`,
  complete via `CurvedL2Form.toFlatEquiv g k : CurvedL2Form g k ≃L[ℝ] L2Form n k`.
* The curved Hilbert complex segment `curvedSegment g k` and `abbrev curvedGradedComplex g`,
  inheriting closed ranges directly from `flatSegment n k`.
* Exact curved adjoint formula `d*_{g,k} = M_k⁻¹ d*_{flat,k} M_{k+1}`.
* **Curved Hodge star & Poincaré duality with zero derivatives on `g`**:
  `curvedHodgeStar g hk : CurvedL2Form g k ≃ₗᵢ[ℝ] CurvedL2Form g (n - k)` satisfies
  `⋆_g² = (-1)^{k(n-k)}` and restricts to `curvedHarmonicStar g k`.
* Universal self-adjointness of `diracOp (curvedGradedComplex g).extDeriv`, closed-range Hodge
  decomposition, mixed Hodge well-posedness, metric-independent Betti numbers
  `finrank ℝ H^k_g = n.choose k`, vanishing Euler characteristic (`n ≥ 1`), and canonical
  cohomology chain `SmoothDeRham n k ≃ₗ[ℝ] Cohomology_g ≃ₗ[ℝ] H^k_g ≃ₗ[ℝ] ExtForm n k`
  (**Theorem 3.1**, `thm_rough_curved_hodge_dirac`).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators ENNReal
open Filter Topology Submodule MeasureTheory

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Part 1: Rough `L^∞` periodic metric and measurability/periodicity of weights -/

/-- A uniformly elliptic measurable `ℤⁿ`-periodic Riemannian metric `g ∈ L^∞(𝕋ⁿ; SPD_n)`. -/
structure RoughMetric (n : ℕ) where
  /-- Pointwise metric matrix `g(x)`. -/
  g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Lower ellipticity constant `c₀ > 0`. -/
  c₀ : ℝ
  /-- Upper ellipticity constant `C₀ ≥ c₀`. -/
  C₀ : ℝ
  /-- Strict positivity of `c₀`. -/
  hc₀ : 0 < c₀
  /-- Ordering `c₀ ≤ C₀`. -/
  hle : c₀ ≤ C₀
  /-- Pointwise symmetry `g(x)ᵀ = g(x)`. -/
  symm : ∀ x, (g x).IsHermitian
  /-- Lower ellipticity `c₀ ‖v‖² ≤ vᵀ g(x) v`. -/
  elliptic_lo : ∀ x (v : Fin n → ℝ), c₀ * ∑ i : Fin n, (v i) ^ 2 ≤ dotProduct v ((g x).mulVec v)
  /-- Upper ellipticity `vᵀ g(x) v ≤ C₀ ‖v‖²`. -/
  elliptic_hi : ∀ x (v : Fin n → ℝ), dotProduct v ((g x).mulVec v) ≤ C₀ * ∑ i : Fin n, (v i) ^ 2
  /-- `ℤⁿ`-periodicity of every matrix entry. -/
  periodic : ∀ i j, IsPeriodicZ (fun x => g x i j)
  /-- Borel measurability of every matrix entry. -/
  measurable : ∀ i j, Measurable (fun x => g x i j)

namespace RoughMetric

variable {n : ℕ} (g : RoughMetric n)

theorem isSpectralBounded (x : Fin n → ℝ) : IsSpectralBounded (g.g x) g.c₀ g.C₀ :=
  ⟨g.hc₀, g.hle, g.symm x, g.elliptic_lo x, g.elliptic_hi x⟩

theorem det_measurable : Measurable (fun x => (g.g x).det) := by
  have heq : (fun x => (g.g x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ i : Fin n, g.g x (σ i) i :=
    funext fun x => Matrix.det_apply' (g.g x)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ => g.measurable (σ i) i)

theorem entry_eq_periodic (x : Fin n → ℝ) (m : Fin n → ℤ) :
    g.g (x + fun i => (m i : ℝ)) = g.g x := by
  ext i j; exact g.periodic i j x m

theorem det_periodic : IsPeriodicZ (fun x => (g.g x).det) := fun x m =>
  congrArg Matrix.det (g.entry_eq_periodic x m)

theorem inv_measurable (i j : Fin n) : Measurable (fun x => (g.g x)⁻¹ i j) := by
  have heq : (fun x => (g.g x)⁻¹ i j) =
      fun x => (g.g x).det⁻¹ * (g.g x).adjugate i j := funext fun x => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  refine g.det_measurable.inv.mul ?_
  have hadj : (fun x => (g.g x).adjugate i j) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ) *
          ∏ a : Fin n, (Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ))) (σ a) a :=
    funext fun x => by rw [Matrix.adjugate_apply, Matrix.det_apply']
  rw [hadj]
  refine Finset.measurable_sum Finset.univ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod Finset.univ fun a _ => ?_)
  by_cases h : σ a = j
  · have hfn : (fun x => Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ)) (σ a) a) =
        fun _ => ((Pi.single i (1 : ℝ) : Fin n → ℝ) a) := funext fun x => by
      rw [h, Matrix.updateRow_self]
    rw [hfn]; exact measurable_const
  · have hfn : (fun x => Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ)) (σ a) a) =
        fun x => g.g x (σ a) a := funext fun x => by rw [Matrix.updateRow_ne h]
    rw [hfn]; exact g.measurable (σ a) a

theorem inv_periodic (i j : Fin n) : IsPeriodicZ (fun x => (g.g x)⁻¹ i j) := fun x m => by
  change (g.g (x + fun i => (m i : ℝ)))⁻¹ i j = (g.g x)⁻¹ i j
  rw [g.entry_eq_periodic x m]

theorem compound_measurable {k : ℕ} {B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, Measurable (fun x => B x i j)) (I J : FormIdx n k) :
    Measurable (fun x => compoundMatrix k (B x) I J) := by
  have heq : (fun x => compoundMatrix k (B x) I J) =
      fun x => ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ a : Fin k, B x (formEmb I (σ a)) (formEmb J a) :=
    funext fun x => by
      change ((B x).submatrix (formEmb I) (formEmb J)).det = _
      rw [Matrix.det_apply']; simp [Matrix.submatrix_apply]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod Finset.univ fun a _ =>
      hB (formEmb I (σ a)) (formEmb J a))

theorem weight_measurable (k : ℕ) (I J : FormIdx n k) :
    Measurable (fun x => metricWeightMatrix k (g.g x) I J) := by
  change Measurable (fun x => Real.sqrt (g.g x).det * compoundMatrix k (g.g x)⁻¹ I J)
  exact (Real.continuous_sqrt.measurable.comp g.det_measurable).mul
    (compound_measurable g.inv_measurable I J)

theorem weightInv_measurable (k : ℕ) (I J : FormIdx n k) :
    Measurable (fun x => metricWeightInvMatrix k (g.g x) I J) := by
  change Measurable (fun x => (Real.sqrt (g.g x).det)⁻¹ * compoundMatrix k (g.g x) I J)
  exact (Real.continuous_sqrt.measurable.comp g.det_measurable).inv.mul
    (compound_measurable g.measurable I J)

theorem weight_periodic (k : ℕ) (I J : FormIdx n k) :
    IsPeriodicZ (fun x => metricWeightMatrix k (g.g x) I J) := fun x m => by
  change metricWeightMatrix k (g.g (x + fun i => (m i : ℝ))) I J = _
  rw [g.entry_eq_periodic x m]

theorem weightInv_periodic (k : ℕ) (I J : FormIdx n k) :
    IsPeriodicZ (fun x => metricWeightInvMatrix k (g.g x) I J) := fun x m => by
  change metricWeightInvMatrix k (g.g (x + fun i => (m i : ℝ))) I J = _
  rw [g.entry_eq_periodic x m]

end RoughMetric

/-! ### Part 2: Matrix multiplication operators on `L2Form n k` -/

section MatMul

private theorem integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Pointwise matrix-valued `L^∞` multiplication operator on `L2Form n k`. -/
def matMulL2FormCLM {n k : ℕ}
    (M : (Fin n → ℝ) → Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (hM_m : ∀ I J, Measurable (fun x => M x I J))
    (B : ℝ) (hB : 0 ≤ B) (hM_bd : ∀ x I J, |M x I J| ≤ B) :
    L2Form n k →L[ℝ] L2Form n k :=
  let lin : L2Form n k →ₗ[ℝ] L2Form n k :=
    { toFun := fun ω => WithLp.toLp 2 fun I =>
        ∑ J : FormIdx n k,
          mulL2PeriodicCLM (fun x => M x I J) (hM_m I J) B hB (fun x => hM_bd x I J) (ω.ofLp J)
      map_add' := fun ω η => by
        apply WithLp.ofLp_injective 2; funext I
        simp only [WithLp.ofLp_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r ω => by
        apply WithLp.ofLp_injective 2; funext I
        simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  LinearMap.mkContinuous lin ((Fintype.card (FormIdx n k) : ℝ) * B) fun ω => by
    have hsq : ‖lin ω‖ ^ 2 ≤ ((Fintype.card (FormIdx n k) : ℝ) * B * ‖ω‖) ^ 2 := by
      rw [sobolevForm_norm_sq_eq_sum, mul_pow, mul_pow, sobolevForm_norm_sq_eq_sum]
      have hrow : ∀ I : FormIdx n k,
          ‖(lin ω).ofLp I‖ ^ 2 ≤
            (Fintype.card (FormIdx n k) : ℝ) * B ^ 2 * ∑ J : FormIdx n k, ‖ω.ofLp J‖ ^ 2 :=
        fun I => by
        have htri : ‖(lin ω).ofLp I‖ ≤
            ∑ J : FormIdx n k, B * ‖ω.ofLp J‖ := by
          calc ‖∑ J : FormIdx n k,
                  mulL2PeriodicCLM (fun x => M x I J) (hM_m I J) B hB
                    (fun x => hM_bd x I J) (ω.ofLp J)‖
              ≤ ∑ J : FormIdx n k,
                  ‖mulL2PeriodicCLM (fun x => M x I J) (hM_m I J) B hB
                    (fun x => hM_bd x I J) (ω.ofLp J)‖ := norm_sum_le _ _
            _ ≤ ∑ J : FormIdx n k, B * ‖ω.ofLp J‖ :=
                Finset.sum_le_sum fun J _ =>
                  ((mulL2PeriodicCLM _ _ B hB _).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (opNorm_mulL2PeriodicCLM_le _ _ _ _ _)
                      (norm_nonneg _))
        rw [← Finset.mul_sum] at htri
        have hcs : (∑ J : FormIdx n k, ‖ω.ofLp J‖) ^ 2 ≤
            (Fintype.card (FormIdx n k) : ℝ) * ∑ J : FormIdx n k, ‖ω.ofLp J‖ ^ 2 := by
          have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (FormIdx n k))
            (fun _ => (1 : ℝ)) (fun J => ‖ω.ofLp J‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one] at h
          have hsq' := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) h 2
          rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq'
        calc ‖(lin ω).ofLp I‖ ^ 2
            ≤ (B * ∑ J : FormIdx n k, ‖ω.ofLp J‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = B ^ 2 * (∑ J : FormIdx n k, ‖ω.ofLp J‖) ^ 2 := mul_pow _ _ _
          _ ≤ B ^ 2 * ((Fintype.card (FormIdx n k) : ℝ) *
                ∑ J : FormIdx n k, ‖ω.ofLp J‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = (Fintype.card (FormIdx n k) : ℝ) * B ^ 2 *
                ∑ J : FormIdx n k, ‖ω.ofLp J‖ ^ 2 := by ring
      calc ∑ I : FormIdx n k, ‖(lin ω).ofLp I‖ ^ 2
          ≤ ∑ _I : FormIdx n k,
              ((Fintype.card (FormIdx n k) : ℝ) * B ^ 2 * ∑ J : FormIdx n k, ‖ω.ofLp J‖ ^ 2) :=
            Finset.sum_le_sum fun I _ => hrow I
        _ = (Fintype.card (FormIdx n k) : ℝ) ^ 2 * B ^ 2 * ∑ J : FormIdx n k, ‖ω.ofLp J‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    exact le_of_sq_le_sq hsq (by positivity)

/-- Componentwise `torusL2Equiv.symm` on `L2Form n k`. -/
def formToTorusLp {n k : ℕ} (ω : L2Form n k) (I : FormIdx n k) : Lp ℝ 2 (torusMeasure n) :=
  (torusL2Equiv n).symm (ω.ofLp I)

theorem formToTorusLp_inner {n k : ℕ} (ω η : L2Form n k) :
    ⟪ω, η⟫ = ∑ I : FormIdx n k,
      ∫ t, formToTorusLp ω I t * formToTorusLp η I t ∂(torusMeasure n) := by
  rw [sobolevForm_inner_eq_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h1 : ⟪ω.ofLp I, η.ofLp I⟫ = ⟪formToTorusLp ω I, formToTorusLp η I⟫ := by
    dsimp only [formToTorusLp]; exact ((torusL2Equiv n).symm.inner_map_map _ _).symm
  rw [h1, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by
    simp [RCLike.inner_apply, mul_comm])

theorem formToTorusLp_norm_sq {n k : ℕ} (ω : L2Form n k) :
    ‖ω‖ ^ 2 = ∫ t, ∑ I : FormIdx n k, (formToTorusLp ω I t) ^ 2 ∂(torusMeasure n) := by
  rw [← real_inner_self_eq_norm_sq, formToTorusLp_inner]
  symm
  rw [integral_finset_sum_aux Finset.univ fun I _ => (Lp.memLp (formToTorusLp ω I)).integrable_sq]
  exact Finset.sum_congr rfl fun _ _ =>
    integral_congr_ae (Filter.Eventually.of_forall fun _ => pow_two _)

theorem formToTorusLp_matMul {n k : ℕ}
    (M : (Fin n → ℝ) → Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (hM_m : ∀ I J, Measurable (fun x => M x I J))
    (B : ℝ) (hB : 0 ≤ B) (hM_bd : ∀ x I J, |M x I J| ≤ B)
    (ω : L2Form n k) (I : FormIdx n k) :
    (formToTorusLp (matMulL2FormCLM M hM_m B hB hM_bd ω) I : UnitAddTorus (Fin n) → ℝ)
      =ᵐ[torusMeasure n]
    fun t => ∑ J : FormIdx n k,
      periodicToTorusFun (fun x => M x I J) t * formToTorusLp ω J t := by
  have heq : formToTorusLp (matMulL2FormCLM M hM_m B hB hM_bd ω) I =
      ∑ J : FormIdx n k, mulLp2CLM (periodicToTorusFun (fun x => M x I J))
        (measurable_periodicToTorusFun (hM_m I J)).aestronglyMeasurable B hB
        (Filter.Eventually.of_forall fun _ => hM_bd _ I J) (formToTorusLp ω J) := by
    dsimp only [formToTorusLp, matMulL2FormCLM]
    change (torusL2Equiv n).symm (∑ J : FormIdx n k,
      mulL2PeriodicCLM (fun x => M x I J) (hM_m I J) B hB (fun x => hM_bd x I J) (ω.ofLp J)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    change (torusL2Equiv n).symm (torusL2Equiv n
      (mulLp2CLM (periodicToTorusFun (fun x => M x I J))
        (measurable_periodicToTorusFun (hM_m I J)).aestronglyMeasurable B hB
        (Filter.Eventually.of_forall fun _ => hM_bd _ I J) ((torusL2Equiv n).symm (ω.ofLp J)))) = _
    exact (torusL2Equiv n).symm_apply_apply _
  rw [heq]
  have hsum : ∀ (s : Finset (FormIdx n k)),
      ((∑ J ∈ s, mulLp2CLM (periodicToTorusFun (fun x => M x I J))
          (measurable_periodicToTorusFun (hM_m I J)).aestronglyMeasurable B hB
          (Filter.Eventually.of_forall fun _ => hM_bd _ I J) (formToTorusLp ω J) :
        Lp ℝ 2 (torusMeasure n)) : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
      fun t => ∑ J ∈ s, periodicToTorusFun (fun x => M x I J) t * formToTorusLp ω J t := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 (torusMeasure n)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add
          (mulLp2CLM (periodicToTorusFun (fun x => M x I a))
            (measurable_periodicToTorusFun (hM_m I a)).aestronglyMeasurable B hB
            (Filter.Eventually.of_forall fun _ => hM_bd _ I a) (formToTorusLp ω a))
          (∑ J ∈ s, mulLp2CLM (periodicToTorusFun (fun x => M x I J))
            (measurable_periodicToTorusFun (hM_m I J)).aestronglyMeasurable B hB
            (Filter.Eventually.of_forall fun _ => hM_bd _ I J) (formToTorusLp ω J)),
        coeFn_mulLp2CLM (periodicToTorusFun (fun x => M x I a))
          (measurable_periodicToTorusFun (hM_m I a)).aestronglyMeasurable B hB
          (Filter.Eventually.of_forall fun _ => hM_bd _ I a) (formToTorusLp ω a), ih]
        with t hadd ha' ih'
      rw [hadd, Pi.add_apply, ha', ih', Finset.sum_insert ha]
  exact hsum Finset.univ

theorem matMulL2FormCLM_inner_eq_integral {n k : ℕ}
    (M : (Fin n → ℝ) → Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (hM_m : ∀ I J, Measurable (fun x => M x I J))
    (B : ℝ) (hB : 0 ≤ B) (hM_bd : ∀ x I J, |M x I J| ≤ B)
    (ω η : L2Form n k) :
    ⟪matMulL2FormCLM M hM_m B hB hM_bd ω, η⟫ =
      ∫ t, dotProduct (fun I => formToTorusLp η I t)
        ((Matrix.of fun I J => periodicToTorusFun (fun x => M x I J) t).mulVec
          (fun J => formToTorusLp ω J t)) ∂(torusMeasure n) := by
  rw [formToTorusLp_inner]
  have hterm : ∀ I : FormIdx n k,
      ∫ t, formToTorusLp (matMulL2FormCLM M hM_m B hB hM_bd ω) I t * formToTorusLp η I t
          ∂(torusMeasure n) =
        ∫ t, formToTorusLp η I t *
          ∑ J : FormIdx n k, periodicToTorusFun (fun x => M x I J) t * formToTorusLp ω J t
          ∂(torusMeasure n) := fun I => by
    refine integral_congr_ae ?_
    filter_upwards [formToTorusLp_matMul M hM_m B hB hM_bd ω I] with t ht
    rw [ht, mul_comm]
  simp_rw [hterm]
  rw [← integral_finset_sum_aux Finset.univ fun I _ => by
    have hmul : ∀ J : FormIdx n k, Integrable
        (fun t => formToTorusLp η I t *
          (periodicToTorusFun (fun x => M x I J) t * formToTorusLp ω J t)) (torusMeasure n) :=
      fun J => (Lp.memLp (formToTorusLp η I)).integrable_mul
        (((Lp.memLp (formToTorusLp ω J)).const_mul B).mono
          ((measurable_periodicToTorusFun (hM_m I J)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable _))
          (Filter.Eventually.of_forall fun _ => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB]
            exact mul_le_mul_of_nonneg_right (hM_bd _ I J) (abs_nonneg _)))
    exact (integrable_finset_sum_aux Finset.univ fun J _ => hmul J).congr
      (Filter.Eventually.of_forall fun _ => by simp [Finset.mul_sum])]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by
    simp [dotProduct, Matrix.mulVec, Matrix.of_apply])

theorem matMulL2FormCLM_isSymmetric {n k : ℕ}
    (M : (Fin n → ℝ) → Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (hM_m : ∀ I J, Measurable (fun x => M x I J))
    (B : ℝ) (hB : 0 ≤ B) (hM_bd : ∀ x I J, |M x I J| ≤ B)
    (hM_symm : ∀ x, (M x).IsHermitian) :
    (matMulL2FormCLM M hM_m B hB hM_bd).IsSymmetric := fun ω η => by
  change ⟪matMulL2FormCLM M hM_m B hB hM_bd ω, η⟫ =
    ⟪ω, matMulL2FormCLM M hM_m B hB hM_bd η⟫
  have hsym_eq : ⟪ω, matMulL2FormCLM M hM_m B hB hM_bd η⟫ =
      ⟪matMulL2FormCLM M hM_m B hB hM_bd η, ω⟫ := real_inner_comm _ _
  rw [matMulL2FormCLM_inner_eq_integral, hsym_eq,
    matMulL2FormCLM_inner_eq_integral M hM_m B hB hM_bd η ω]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  have hs : ∀ x, M x J I = M x I J := fun x => by
    have := congrFun (congrFun (hM_symm x).eq I) J
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hp : periodicToTorusFun (fun x => M x J I) t = periodicToTorusFun (fun x => M x I J) t :=
    hs _
  rw [hp]; ring

theorem matMulL2FormCLM_quad_bounds {n k : ℕ}
    (M : (Fin n → ℝ) → Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (hM_m : ∀ I J, Measurable (fun x => M x I J))
    (B : ℝ) (hB : 0 ≤ B) (hM_bd : ∀ x I J, |M x I J| ≤ B)
    {lo hi : ℝ}
    (hlo : ∀ x (v : FormIdx n k → ℝ),
      lo * ∑ I, (v I) ^ 2 ≤ dotProduct v ((M x).mulVec v))
    (hhi : ∀ x (v : FormIdx n k → ℝ),
      dotProduct v ((M x).mulVec v) ≤ hi * ∑ I, (v I) ^ 2)
    (ω : L2Form n k) :
    lo * ‖ω‖ ^ 2 ≤ ⟪matMulL2FormCLM M hM_m B hB hM_bd ω, ω⟫ ∧
      ⟪matMulL2FormCLM M hM_m B hB hM_bd ω, ω⟫ ≤ hi * ‖ω‖ ^ 2 := by
  rw [matMulL2FormCLM_inner_eq_integral, formToTorusLp_norm_sq, ← integral_const_mul,
    ← integral_const_mul]
  have hint_norm : Integrable (fun t => ∑ I : FormIdx n k, (formToTorusLp ω I t) ^ 2)
      (torusMeasure n) :=
    integrable_finset_sum_aux Finset.univ fun I _ =>
      (Lp.memLp (formToTorusLp ω I)).integrable_sq
  have hint_q : Integrable (fun t => dotProduct (fun I => formToTorusLp ω I t)
      ((Matrix.of fun I J => periodicToTorusFun (fun x => M x I J) t).mulVec
        (fun J => formToTorusLp ω J t))) (torusMeasure n) := by
    have := integrable_finset_sum_aux Finset.univ fun I _ =>
      integrable_finset_sum_aux Finset.univ fun J _ =>
        (Lp.memLp (formToTorusLp ω I)).integrable_mul
          (((Lp.memLp (formToTorusLp ω J)).const_mul B).mono
            ((measurable_periodicToTorusFun (hM_m I J)).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _))
            (Filter.Eventually.of_forall fun _ => by
              simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB]
              exact mul_le_mul_of_nonneg_right (hM_bd _ I J) (abs_nonneg _)))
    exact this.congr (Filter.Eventually.of_forall fun _ => by
      simp [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum])
  exact ⟨integral_mono (hint_norm.const_mul lo) hint_q fun _ => hlo _ _,
         integral_mono hint_q (hint_norm.const_mul hi) fun _ => hhi _ _⟩

theorem matMulL2FormCLM_comp_eq_id {n k : ℕ}
    (M₁ M₂ : (Fin n → ℝ) → Matrix (FormIdx n k) (FormIdx n k) ℝ)
    (h1_m : ∀ I J, Measurable (fun x => M₁ x I J))
    (B₁ : ℝ) (hB₁ : 0 ≤ B₁) (h1_bd : ∀ x I J, |M₁ x I J| ≤ B₁)
    (h2_m : ∀ I J, Measurable (fun x => M₂ x I J))
    (B₂ : ℝ) (hB₂ : 0 ≤ B₂) (h2_bd : ∀ x I J, |M₂ x I J| ≤ B₂)
    (hmul : ∀ x, M₁ x * M₂ x = 1) (ω : L2Form n k) :
    matMulL2FormCLM M₁ h1_m B₁ hB₁ h1_bd (matMulL2FormCLM M₂ h2_m B₂ hB₂ h2_bd ω) = ω := by
  apply WithLp.ofLp_injective 2; funext I
  apply (torusL2Equiv n).symm.injective
  apply Lp.ext
  have hae2 : ∀ J : FormIdx n k,
      (formToTorusLp (matMulL2FormCLM M₂ h2_m B₂ hB₂ h2_bd ω) J : UnitAddTorus (Fin n) → ℝ)
        =ᵐ[torusMeasure n]
      fun t => ∑ L, periodicToTorusFun (fun x => M₂ x J L) t * formToTorusLp ω L t :=
    fun J => formToTorusLp_matMul M₂ h2_m B₂ hB₂ h2_bd ω J
  filter_upwards [formToTorusLp_matMul M₁ h1_m B₁ hB₁ h1_bd
      (matMulL2FormCLM M₂ h2_m B₂ hB₂ h2_bd ω) I, ae_all_iff.mpr hae2] with t ht1 ht2
  change formToTorusLp (matMulL2FormCLM M₁ h1_m B₁ hB₁ h1_bd
      (matMulL2FormCLM M₂ h2_m B₂ hB₂ h2_bd ω)) I t = formToTorusLp ω I t
  rw [ht1]
  simp_rw [ht2, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ L : FormIdx n k,
      ∑ J, periodicToTorusFun (fun x => M₁ x I J) t *
          (periodicToTorusFun (fun x => M₂ x J L) t * formToTorusLp ω L t) =
        (M₁ (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1) *
          M₂ (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1)) I L * formToTorusLp ω L t :=
    fun L => by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by dsimp only [periodicToTorusFun]; ring
  simp_rw [hterm, hmul, Matrix.one_apply]
  simp

end MatMul

/-! ### Part 3: Metric operators `metricOp` / `metricInvOp` and `CurvedL2Form` -/

/-- Bounded symmetric positive `L²` weight operator `M_k(g) : L2Form n k →L[ℝ] L2Form n k`. -/
def metricOp {n : ℕ} (g : RoughMetric n) (k : ℕ) : L2Form n k →L[ℝ] L2Form n k :=
  matMulL2FormCLM (fun x => metricWeightMatrix k (g.g x)) (g.weight_measurable k)
    (metricHi g.c₀ g.C₀ n k) (metricHi_pos g.hc₀ g.hle n k).le
    (fun x I J => metricWeightMatrix_entry_bound (g.isSpectralBounded x) I J)

/-- Inverse bounded symmetric positive `L²` weight operator `M_k(g)⁻¹`. -/
def metricInvOp {n : ℕ} (g : RoughMetric n) (k : ℕ) : L2Form n k →L[ℝ] L2Form n k :=
  matMulL2FormCLM (fun x => metricWeightInvMatrix k (g.g x)) (g.weightInv_measurable k)
    (metricLo g.c₀ g.C₀ n k)⁻¹ (inv_nonneg.mpr (metricLo_pos g.hc₀ g.hle n k).le)
    (fun x I J => metricWeightInvMatrix_entry_bound (g.isSpectralBounded x) I J)

theorem metricOp_isSymmetric {n : ℕ} (g : RoughMetric n) (k : ℕ) :
    (metricOp g k).IsSymmetric :=
  matMulL2FormCLM_isSymmetric _ _ _ _ _ fun x =>
    metricWeightMatrix_isHermitian (g.isSpectralBounded x)

theorem metricInvOp_isSymmetric {n : ℕ} (g : RoughMetric n) (k : ℕ) :
    (metricInvOp g k).IsSymmetric :=
  matMulL2FormCLM_isSymmetric _ _ _ _ _ fun x =>
    metricWeightInvMatrix_isHermitian (g.isSpectralBounded x)

theorem metricInvOp_metricOp {n : ℕ} (g : RoughMetric n) (k : ℕ) (ω : L2Form n k) :
    metricInvOp g k (metricOp g k ω) = ω :=
  matMulL2FormCLM_comp_eq_id _ _ _ _ _ _ _ _ _ _
    (fun x => metricWeightInvMatrix_mul (g.isSpectralBounded x)) ω

theorem metricOp_metricInvOp {n : ℕ} (g : RoughMetric n) (k : ℕ) (ω : L2Form n k) :
    metricOp g k (metricInvOp g k ω) = ω :=
  matMulL2FormCLM_comp_eq_id _ _ _ _ _ _ _ _ _ _
    (fun x => metricWeightMatrix_mul_inv (g.isSpectralBounded x)) ω

theorem metricOp_quad_bounds {n : ℕ} (g : RoughMetric n) (k : ℕ) (ω : L2Form n k) :
    metricLo g.c₀ g.C₀ n k * ‖ω‖ ^ 2 ≤ ⟪metricOp g k ω, ω⟫ ∧
      ⟪metricOp g k ω, ω⟫ ≤ metricHi g.c₀ g.C₀ n k * ‖ω‖ ^ 2 :=
  matMulL2FormCLM_quad_bounds _ _ _ _ _
    (fun x v => (metricWeightMatrix_spectral_bounds (g.isSpectralBounded x) v).1)
    (fun x v => (metricWeightMatrix_spectral_bounds (g.isSpectralBounded x) v).2) ω

theorem metricOp_hodgeStar_duality {n k : ℕ} (g : RoughMetric n) (hk : k ≤ n) (ω : L2Form n k) :
    metricOp g (n - k) (flatHodgeStar hk 0 (metricOp g k ω)) = flatHodgeStar hk 0 ω := by
  have hstar_ae : ∀ (η : L2Form n k) (I : FormIdx n (n - k)),
      (formToTorusLp (flatHodgeStar hk 0 η) I : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
        fun t => hodgeSign ((complIdx (Nat.add_sub_cancel' hk)).symm I).val *
          formToTorusLp η ((complIdx (Nat.add_sub_cancel' hk)).symm I) t := fun η I => by
    let J := (complIdx (Nat.add_sub_cancel' hk)).symm I
    have heq : (flatHodgeStar hk 0 η).ofLp I = hodgeSign J.val • η.ofLp J := by
      ext m
      change ((flatHodgeStarPair (Nat.add_sub_cancel' hk) 0 η).ofLp I).coeff m = _
      rw [flatHodgeStarPair_apply]
      have hJ : I.valᶜ = J.val := rfl
      simp [J, hJ]
    change ((torusL2Equiv n).symm ((flatHodgeStar hk 0 η).ofLp I) :
      UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n] _
    rw [heq, map_smul]
    filter_upwards [Lp.coeFn_smul (hodgeSign J.val) (formToTorusLp η J)] with t ht
    simpa [formToTorusLp, J, Pi.smul_apply, smul_eq_mul] using ht
  apply WithLp.ofLp_injective 2; funext I
  apply (torusL2Equiv n).symm.injective
  apply Lp.ext
  have hae_k := fun J => formToTorusLp_matMul (fun x => metricWeightMatrix k (g.g x))
    (g.weight_measurable k) (metricHi g.c₀ g.C₀ n k) (metricHi_pos g.hc₀ g.hle n k).le
    (fun x P Q => metricWeightMatrix_entry_bound (g.isSpectralBounded x) P Q) ω J
  have hae_s := fun L => hstar_ae (metricOp g k ω) L
  have haux := formToTorusLp_matMul (fun x => metricWeightMatrix (n - k) (g.g x))
    (g.weight_measurable (n - k)) (metricHi g.c₀ g.C₀ n (n - k))
    (metricHi_pos g.hc₀ g.hle n (n - k)).le
    (fun x P Q => metricWeightMatrix_entry_bound (g.isSpectralBounded x) P Q)
    (flatHodgeStar hk 0 (metricOp g k ω)) I
  filter_upwards [haux, ae_all_iff.mpr hae_s, ae_all_iff.mpr hae_k, hstar_ae ω I]
    with t ht_nk ht_s ht_k ht_s2
  change formToTorusLp (matMulL2FormCLM (fun x => metricWeightMatrix (n - k) (g.g x))
    (g.weight_measurable (n - k)) (metricHi g.c₀ g.C₀ n (n - k))
    (metricHi_pos g.hc₀ g.hle n (n - k)).le
    (fun x P Q => metricWeightMatrix_entry_bound (g.isSpectralBounded x) P Q)
    (flatHodgeStar hk 0 (metricOp g k ω))) I t =
    formToTorusLp (flatHodgeStar hk 0 ω) I t
  rw [ht_nk, ht_s2]
  simp_rw [ht_s]
  have ht_k' : ∀ L : FormIdx n (n - k),
      formToTorusLp (metricOp g k ω) ((complIdx (Nat.add_sub_cancel' hk)).symm L) t =
        ∑ Q : FormIdx n k,
          periodicToTorusFun
            (fun x => metricWeightMatrix k (g.g x) ((complIdx (Nat.add_sub_cancel' hk)).symm L) Q) t
            * formToTorusLp ω Q t := fun L => ht_k _
  simp_rw [ht_k']
  let x := fun i => (AddCircle.equivIoc (1 : ℝ) 0 (t i)).1
  have hmat_eq : ∀ Q : FormIdx n k,
      (metricWeightMatrix (n - k) (g.g x) * hodgeStarMatrix n k hk *
          metricWeightMatrix k (g.g x)) I Q = hodgeStarMatrix n k hk I Q := fun Q =>
    congrFun (congrFun (metricWeight_hodgeStar_duality hk (g.isSpectralBounded x)) I) Q
  have hexpand :
      ∑ L : FormIdx n (n - k),
        metricWeightMatrix (n - k) (g.g x) I L *
          (hodgeSign ((complIdx (Nat.add_sub_cancel' hk)).symm L).val *
            ∑ Q : FormIdx n k,
              metricWeightMatrix k (g.g x) ((complIdx (Nat.add_sub_cancel' hk)).symm L) Q *
                formToTorusLp ω Q t) =
      ∑ Q : FormIdx n k,
        (metricWeightMatrix (n - k) (g.g x) * hodgeStarMatrix n k hk *
          metricWeightMatrix k (g.g x)) I Q * formToTorusLp ω Q t := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [Matrix.mul_apply, hodgeStarMatrix, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.sum_eq_single ((complIdx (Nat.add_sub_cancel' hk)).symm L)]
    · rw [ite_eq_left ((complIdx (Nat.add_sub_cancel' hk)).apply_symm_apply L).symm]; ring
    · intro P _ hP
      rw [ite_eq_right (fun hEq => hP (by
        rw [hEq, (complIdx (Nat.add_sub_cancel' hk)).symm_apply_apply]))]; ring
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  change ∑ L, metricWeightMatrix (n - k) (g.g x) I L *
      (hodgeSign ((complIdx (Nat.add_sub_cancel' hk)).symm L).val *
        ∑ Q, metricWeightMatrix k (g.g x) ((complIdx (Nat.add_sub_cancel' hk)).symm L) Q *
          formToTorusLp ω Q t) = _
  rw [hexpand]
  simp_rw [hmat_eq, hodgeStarMatrix]
  rw [Finset.sum_eq_single ((complIdx (Nat.add_sub_cancel' hk)).symm I)]
  · rw [ite_eq_left ((complIdx (Nat.add_sub_cancel' hk)).apply_symm_apply I).symm]
  · intro Q _ hQ
    rw [ite_eq_right (fun heq => hQ (by rw [heq, Equiv.symm_apply_apply])), zero_mul]
  · intro h'; exact (h' (Finset.mem_univ _)).elim

/-- Curved `L²` form space `L²_g(𝕋ⁿ; Λ^k)` with inner product `⟪ω, η⟫_g := ⟪M_k ω, η⟫_{L²}`. -/
structure CurvedL2Form {n : ℕ} (g : RoughMetric n) (k : ℕ) where
  /-- Underlying flat `L²` differential form. -/
  ofFlat : L2Form n k

namespace CurvedL2Form

variable {n k : ℕ} {g : RoughMetric n}

@[ext]
theorem ext {ω η : CurvedL2Form g k} (h : ω.ofFlat = η.ofFlat) : ω = η := by
  cases ω; cases η; congr

instance : AddCommGroup (CurvedL2Form g k) where
  zero := ⟨0⟩
  add a b := ⟨a.ofFlat + b.ofFlat⟩
  neg a := ⟨-a.ofFlat⟩
  sub a b := ⟨a.ofFlat - b.ofFlat⟩
  nsmul m a := ⟨m • a.ofFlat⟩
  zsmul m a := ⟨m • a.ofFlat⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' m a := ext (SubNegMonoid.zsmul_succ' m a.ofFlat)
  zsmul_neg' m a := ext (SubNegMonoid.zsmul_neg' m a.ofFlat)

instance : Module ℝ (CurvedL2Form g k) where
  smul r a := ⟨r • a.ofFlat⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Inner-product space core on `CurvedL2Form g k` induced by `metricOp g k`. -/
abbrev core (g : RoughMetric n) (k : ℕ) : InnerProductSpace.Core ℝ (CurvedL2Form g k) where
  inner ω η := ⟪metricOp g k ω.ofFlat, η.ofFlat⟫
  conj_inner_symm ω η := by
    simp only [conj_trivial]
    rw [real_inner_comm]
    exact (metricOp_isSymmetric g k ω.ofFlat η.ofFlat).symm
  re_inner_nonneg ω := by
    have hlo := (metricOp_quad_bounds g k ω.ofFlat).1
    have hpos := (metricLo_pos g.hc₀ g.hle n k).le
    simpa only [RCLike.re_to_real] using (mul_nonneg hpos (sq_nonneg ‖ω.ofFlat‖)).trans hlo
  definite ω h := by
    have hlo := (metricOp_quad_bounds g k ω.ofFlat).1
    have hpos := metricLo_pos g.hc₀ g.hle n k
    have h0 : ‖ω.ofFlat‖ ^ 2 ≤ 0 := by nlinarith
    exact ext (norm_eq_zero.mp (by nlinarith [norm_nonneg ω.ofFlat]))
  add_left ω₁ ω₂ η := by
    change ⟪metricOp g k (ω₁.ofFlat + ω₂.ofFlat), η.ofFlat⟫ = _
    rw [map_add, inner_add_left]
  smul_left ω η r := by
    change ⟪metricOp g k (r • ω.ofFlat), η.ofFlat⟫ = _
    simp only [map_smul, inner_smul_left, conj_trivial]

instance : NormedAddCommGroup (CurvedL2Form g k) :=
  (core g k).toNormedAddCommGroup

instance : InnerProductSpace ℝ (CurvedL2Form g k) :=
  InnerProductSpace.ofCore (core g k).toCore

theorem inner_def (ω η : CurvedL2Form g k) :
    ⟪ω, η⟫ = ⟪metricOp g k ω.ofFlat, η.ofFlat⟫ := rfl

theorem norm_sq_def (ω : CurvedL2Form g k) :
    ‖ω‖ ^ 2 = ⟪metricOp g k ω.ofFlat, ω.ofFlat⟫ :=
  (real_inner_self_eq_norm_sq ω).symm

theorem norm_equiv_lo (ω : CurvedL2Form g k) :
    Real.sqrt (metricLo g.c₀ g.C₀ n k) * ‖ω.ofFlat‖ ≤ ‖ω‖ := by
  have hsq : (Real.sqrt (metricLo g.c₀ g.C₀ n k) * ‖ω.ofFlat‖) ^ 2 ≤ ‖ω‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (metricLo_pos g.hc₀ g.hle n k).le, norm_sq_def]
    exact (metricOp_quad_bounds g k ω.ofFlat).1
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem norm_equiv_hi (ω : CurvedL2Form g k) :
    ‖ω‖ ≤ Real.sqrt (metricHi g.c₀ g.C₀ n k) * ‖ω.ofFlat‖ := by
  have hsq : ‖ω‖ ^ 2 ≤ (Real.sqrt (metricHi g.c₀ g.C₀ n k) * ‖ω.ofFlat‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (metricHi_pos g.hc₀ g.hle n k).le, norm_sq_def]
    exact (metricOp_quad_bounds g k ω.ofFlat).2
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Topological linear equivalence `CurvedL2Form g k ≃L[ℝ] L2Form n k`. -/
def toFlatEquiv (g : RoughMetric n) (k : ℕ) : CurvedL2Form g k ≃L[ℝ] L2Form n k :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := CurvedL2Form.ofFlat
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt (metricLo g.c₀ g.C₀ n k))⁻¹
      fun ω => by
        have hpos : 0 < Real.sqrt (metricLo g.c₀ g.C₀ n k) :=
          Real.sqrt_pos.mpr (metricLo_pos g.hc₀ g.hle n k)
        have hlo := norm_equiv_lo ω
        have h1 := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hpos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h1)
    (LinearMap.mkContinuous
      { toFun := CurvedL2Form.mk
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt (metricHi g.c₀ g.C₀ n k))
      fun ω => norm_equiv_hi ⟨ω⟩)
    (fun _ => rfl) (fun _ => rfl)

instance : CompleteSpace (CurvedL2Form g k) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hflat : CauchySeq (fun m => (toFlatEquiv g k) (u m)) :=
      (toFlatEquiv g k).toContinuousLinearMap.lipschitzWith.uniformContinuous.comp_cauchySeq hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hflat
    refine ⟨(toFlatEquiv g k).symm x, ?_⟩
    have h := (toFlatEquiv g k).symm.continuous.continuousAt.tendsto.comp hx
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using h

end CurvedL2Form

/-! ### Part 4: Curved exterior derivative, segment, graded complex, and exact adjoint -/

/-- Curved exterior derivative `d_k : CurvedL2Form g k →ₗ.[ℝ] CurvedL2Form g (k + 1)`. -/
def curvedDOp {n : ℕ} (g : RoughMetric n) (k : ℕ) :
    CurvedL2Form g k →ₗ.[ℝ] CurvedL2Form g (k + 1) where
  domain := (flatDOp n k).domain.comap
    { toFun := CurvedL2Form.ofFlat
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl : CurvedL2Form g k →ₗ[ℝ] L2Form n k }
  toFun :=
    { toFun := fun ω => ⟨flatDOp n k ⟨ω.1.ofFlat, ω.2⟩⟩
      map_add' := fun a b =>
        CurvedL2Form.ext ((flatDOp n k).toFun.map_add ⟨a.1.ofFlat, a.2⟩ ⟨b.1.ofFlat, b.2⟩)
      map_smul' := fun r a =>
        CurvedL2Form.ext ((flatDOp n k).toFun.map_smul r ⟨a.1.ofFlat, a.2⟩) }

theorem curvedDOp_dense {n : ℕ} (g : RoughMetric n) (k : ℕ) :
    Dense ((curvedDOp g k).domain : Set (CurvedL2Form g k)) := fun ω => by
  rw [_root_.mem_closure_iff]
  intro U hU hωU
  have hopen := (CurvedL2Form.toFlatEquiv g k).toHomeomorph.isOpenMap U hU
  obtain ⟨y, hyU, hyd⟩ :=
    (flatDOp_dense n k).inter_open_nonempty _ hopen ⟨_, ω, hωU, rfl⟩
  rcases hyU with ⟨x, hxU, rfl⟩
  exact ⟨x, hxU, hyd⟩

theorem curvedDOp_isClosed {n : ℕ} (g : RoughMetric n) (k : ℕ) : (curvedDOp g k).IsClosed := by
  have heq : (curvedDOp g k).graph =
      (fun p : CurvedL2Form g k × CurvedL2Form g (k + 1) => (p.1.ofFlat, p.2.ofFlat)) ⁻¹'
        (flatDOp n k).graph := by
    ext ⟨a, b⟩; constructor
    · rintro ⟨⟨⟨x, hx⟩, y⟩, hxy, hpeq⟩
      simp only [LinearMap.prodMap_apply, Submodule.coe_subtype, LinearMap.id_coe, id_eq,
        Prod.mk.injEq] at hpeq
      obtain ⟨rfl, rfl⟩ := hpeq
      have hx' : x.ofFlat ∈ (flatDOp n k).domain := hx
      refine ⟨⟨⟨x.ofFlat, hx'⟩, y.ofFlat⟩, ?_, rfl⟩
      exact congrArg CurvedL2Form.ofFlat hxy
    · rintro ⟨⟨⟨x, hx⟩, y⟩, hxy, hpeq⟩
      simp only [LinearMap.prodMap_apply, Submodule.coe_subtype, LinearMap.id_coe, id_eq,
        Prod.mk.injEq] at hpeq
      obtain ⟨ha, hb⟩ := hpeq
      have hx' : a ∈ (curvedDOp g k).domain := by
        change a.ofFlat ∈ (flatDOp n k).domain; rwa [← ha]
      refine ⟨⟨⟨a, hx'⟩, b⟩, ?_, rfl⟩
      apply CurvedL2Form.ext
      change b.ofFlat = flatDOp n k ⟨a.ofFlat, hx'⟩
      rw [← hb]
      have hsub : (⟨a.ofFlat, hx'⟩ : (flatDOp n k).domain) = ⟨x, hx⟩ := Subtype.ext ha.symm
      rw [hsub]; exact hxy
  rw [LinearPMap.IsClosed, heq]
  exact (flatDOp_isClosed n k).preimage
    (((CurvedL2Form.toFlatEquiv g k).continuous.comp continuous_fst).prodMk
      ((CurvedL2Form.toFlatEquiv g (k + 1)).continuous.comp continuous_snd))

theorem curvedDOp_comp_zero {n : ℕ} (g : RoughMetric n) (k : ℕ) (ω : (curvedDOp g k).domain) :
    ∃ h : curvedDOp g k ω ∈ (curvedDOp g (k + 1)).domain,
      curvedDOp g (k + 1) ⟨curvedDOp g k ω, h⟩ = 0 := by
  have hdom : ω.1.ofFlat ∈ (flatDOp n k).domain := ω.2
  rcases flatDOp_comp_zero n k ⟨ω.1.ofFlat, hdom⟩ with ⟨h, h0⟩
  exact ⟨h, CurvedL2Form.ext h0⟩

/-- Exact curved adjoint characterization:
`η ∈ (curvedDOp g k)†.domain ↔ M_{k+1} η ∈ (flatDOp n k)†.domain`, and
`(curvedDOp g k)† η = M_k⁻¹ (flatDOp n k)† (M_{k+1} η)`. -/
theorem curvedDOp_adjoint_iff {n : ℕ} (g : RoughMetric n) (k : ℕ)
    (η : CurvedL2Form g (k + 1)) :
    η ∈ (curvedDOp g k)†.domain ↔ metricOp g (k + 1) η.ofFlat ∈ (flatDOp n k)†.domain := by
  constructor
  · intro hη
    let ζ : CurvedL2Form g k := (curvedDOp g k)† ⟨η, hη⟩
    refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨metricOp g k ζ.ofFlat, fun x => ?_⟩
    have hx' : (⟨x.1⟩ : CurvedL2Form g k) ∈ (curvedDOp g k).domain := x.2
    have hfa := LinearPMap.adjoint_isFormalAdjoint (curvedDOp_dense g k) ⟨η, hη⟩ ⟨⟨x.1⟩, hx'⟩
    change ⟪ζ, (⟨x.1⟩ : CurvedL2Form g k)⟫ = ⟪η, (⟨flatDOp n k x⟩ : CurvedL2Form g (k + 1))⟫ at hfa
    rw [CurvedL2Form.inner_def, CurvedL2Form.inner_def] at hfa
    exact hfa
  · intro hη
    let w : L2Form n k := (flatDOp n k)† ⟨metricOp g (k + 1) η.ofFlat, hη⟩
    refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨⟨metricInvOp g k w⟩, fun x => ?_⟩
    have hdom : x.1.ofFlat ∈ (flatDOp n k).domain := x.2
    have hfa := LinearPMap.adjoint_isFormalAdjoint (flatDOp_dense n k)
      ⟨metricOp g (k + 1) η.ofFlat, hη⟩ ⟨x.1.ofFlat, hdom⟩
    change ⟪w, x.1.ofFlat⟫ = ⟪metricOp g (k + 1) η.ofFlat, flatDOp n k ⟨x.1.ofFlat, hdom⟩⟫ at hfa
    rw [CurvedL2Form.inner_def, CurvedL2Form.inner_def, metricOp_metricInvOp]
    exact hfa

theorem curvedDOp_adjoint_apply {n : ℕ} (g : RoughMetric n) (k : ℕ)
    (η : (curvedDOp g k)†.domain) :
    ((curvedDOp g k)† η).ofFlat =
      metricInvOp g k ((flatDOp n k)†
        ⟨metricOp g (k + 1) η.1.ofFlat, (curvedDOp_adjoint_iff g k η.1).mp η.2⟩) := by
  have h1 : metricOp g k ((curvedDOp g k)† η).ofFlat =
      (flatDOp n k)† ⟨metricOp g (k + 1) η.1.ofFlat, (curvedDOp_adjoint_iff g k η.1).mp η.2⟩ := by
    have horth : metricOp g k ((curvedDOp g k)† η).ofFlat -
        (flatDOp n k)† ⟨metricOp g (k + 1) η.1.ofFlat, (curvedDOp_adjoint_iff g k η.1).mp η.2⟩ ∈
        (flatDOp n k).domainᗮ := fun x hx => by
      have hx' : (⟨x⟩ : CurvedL2Form g k) ∈ (curvedDOp g k).domain := hx
      have hfa1 := LinearPMap.adjoint_isFormalAdjoint (curvedDOp_dense g k) η ⟨⟨x⟩, hx'⟩
      have hfa2 := LinearPMap.adjoint_isFormalAdjoint (flatDOp_dense n k)
        ⟨metricOp g (k + 1) η.1.ofFlat, (curvedDOp_adjoint_iff g k η.1).mp η.2⟩ ⟨x, hx⟩
      change ⟪metricOp g k ((curvedDOp g k)† η).ofFlat, x⟫ =
        ⟪metricOp g (k + 1) η.1.ofFlat, flatDOp n k ⟨x, hx⟩⟫ at hfa1
      rw [inner_sub_right, real_inner_comm _ x, real_inner_comm _ x, hfa1, hfa2, sub_self]
    have hbot : (flatDOp n k).domainᗮ = ⊥ :=
      eq_bot_iff.mpr fun v hv => by
        have hcl : IsClosed {w : L2Form n k | ⟪v, w⟫ = 0} :=
          isClosed_eq (continuous_const.inner continuous_id) continuous_const
        have hsub : ((flatDOp n k).domain : Set (L2Form n k)) ⊆ {w | ⟪v, w⟫ = 0} :=
          fun w hw => by change ⟪v, w⟫ = 0; rw [real_inner_comm]; exact hv w hw
        have hv0 : ⟪v, v⟫ = 0 :=
          hcl.closure_subset_iff.mpr hsub (by rw [(flatDOp_dense n k).closure_eq]; trivial)
        exact inner_self_eq_zero.mp hv0
    rw [hbot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
  rw [← h1, metricInvOp_metricOp]

/-- Optional degree-indexed curved `L²` form space (`none ↦ FlatZeroSpace`). -/
def curvedOptSpace {n : ℕ} (g : RoughMetric n) : Option (Fin (n + 1)) → Type
  | none => FlatZeroSpace
  | some k => CurvedL2Form g k.1

instance instNormCurvedOptSpace {n : ℕ} (g : RoughMetric n) (o : Option (Fin (n + 1))) :
    NormedAddCommGroup (curvedOptSpace g o) :=
  match o with
  | none => inferInstanceAs (NormedAddCommGroup FlatZeroSpace)
  | some k => inferInstanceAs (NormedAddCommGroup (CurvedL2Form g k.1))

instance instInnerCurvedOptSpace {n : ℕ} (g : RoughMetric n) (o : Option (Fin (n + 1))) :
    InnerProductSpace ℝ (curvedOptSpace g o) :=
  match o with
  | none => inferInstanceAs (InnerProductSpace ℝ FlatZeroSpace)
  | some k => inferInstanceAs (InnerProductSpace ℝ (CurvedL2Form g k.1))

instance instCompleteCurvedOptSpace {n : ℕ} (g : RoughMetric n) (o : Option (Fin (n + 1))) :
    CompleteSpace (curvedOptSpace g o) :=
  match o with
  | none => inferInstanceAs (CompleteSpace FlatZeroSpace)
  | some k => inferInstanceAs (CompleteSpace (CurvedL2Form g k.1))

/-- Predecessor curved `L²` form space (`FlatZeroSpace` at `k = 0`). -/
abbrev curvedDegPred {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) : Type :=
  curvedOptSpace g (flatPredIdx k)

/-- Incoming curved differential `d_{k-1}` (`0` at `k = 0`). -/
def curvedDIn {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) :
    curvedDegPred g k →ₗ.[ℝ] CurvedL2Form g k.1 :=
  match k with
  | ⟨0, _⟩ => (0 : FlatZeroSpace →ₗ[ℝ] CurvedL2Form g 0).toPMap ⊤
  | ⟨i + 1, _⟩ => curvedDOp g i

/-- Outgoing curved differential `d_k`. -/
def curvedDOut {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) :
    CurvedL2Form g k.1 →ₗ.[ℝ] CurvedL2Form g (k.1 + 1) :=
  curvedDOp g k.1

theorem curvedDIn_dense {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) :
    Dense ((curvedDIn g k).domain : Set (curvedDegPred g k)) :=
  match k with
  | ⟨0, _⟩ => by change Dense ((⊤ : Submodule ℝ FlatZeroSpace) : Set FlatZeroSpace); simp
  | ⟨i + 1, _⟩ => curvedDOp_dense g i

theorem curvedDIn_closed {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) :
    (curvedDIn g k).IsClosed :=
  match k with
  | ⟨0, _⟩ => by
    change IsClosed (((0 : FlatZeroSpace →ₗ[ℝ] CurvedL2Form g 0).toPMap ⊤).graph :
      Set (FlatZeroSpace × CurvedL2Form g 0))
    have heq : ((0 : FlatZeroSpace →ₗ[ℝ] CurvedL2Form g 0).toPMap ⊤).graph =
        {p : FlatZeroSpace × CurvedL2Form g 0 | p.2 = 0} := by
      ext p; simp [LinearPMap.mem_graph_iff, eq_comm]
    rw [heq]; exact isClosed_eq continuous_snd continuous_const
  | ⟨i + 1, _⟩ => curvedDOp_isClosed g i

/-- Two-step curved `Core.HilbertComplexAt` segment centered at degree `k`. -/
def curvedSegment {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) :
    HilbertComplexAt (curvedDegPred g k) (CurvedL2Form g k.1) (CurvedL2Form g (k.1 + 1)) where
  d₀ := curvedDIn g k
  d₁ := curvedDOut g k
  d₀_dense := curvedDIn_dense g k
  d₀_closed := curvedDIn_closed g k
  d₁_dense := curvedDOp_dense g k.1
  d₁_closed := curvedDOp_isClosed g k.1
  comp_zero x :=
    match k with
    | ⟨0, _⟩ => ⟨(curvedDOp g 0).domain.zero_mem, (curvedDOp g 0).toFun.map_zero⟩
    | ⟨i + 1, _⟩ => curvedDOp_comp_zero g i x

/-- Full graded curved Hilbert complex (kept as `abbrev` for transparency). -/
abbrev curvedGradedComplex {n : ℕ} (g : RoughMetric n) : GradedHilbertComplex n where
  W k := CurvedL2Form g k.1
  d k := curvedDOp g k.1
  d_dense k := curvedDOp_dense g k.1
  d_closed k := curvedDOp_isClosed g k.1
  comp_zero k _ x := curvedDOp_comp_zero g k x

theorem curvedGradedComplex_extDeriv_dense {n : ℕ} (g : RoughMetric n) :
    Dense ((curvedGradedComplex g).extDeriv.domain : Set (curvedGradedComplex g).TotalSpace) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := ε / Real.sqrt ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr (by positivity))
  have happrox : ∀ k : Fin (n + 1), ∃ v : CurvedL2Form g k.1,
      v ∈ (curvedDOp g k.1).domain ∧ dist (u.ofLp k) v < δ := fun k =>
    Metric.mem_closure_iff.mp (curvedDOp_dense g k.1 (u.ofLp k)) δ hδ
  choose v hv_dom hv_dist using happrox
  let w : (curvedGradedComplex g).TotalSpace := WithLp.toLp 2 v
  refine ⟨w, fun k => hv_dom k.castSucc, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖u - w‖ ^ 2 < ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := fun k : Fin (n + 1) => CurvedL2Form g k.1)]
    calc ∑ k : Fin (n + 1), ‖(u - w).ofLp k‖ ^ 2
        < ∑ _k : Fin (n + 1), δ ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
          have h1 := hv_dist k; rw [dist_eq_norm] at h1
          exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num : 2 ≠ 0)
      _ = ((n : ℝ) + 1) * δ ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
      _ = ε ^ 2 := by dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  nlinarith [norm_nonneg (u - w)]

/-- Closed ranges of `curvedSegment g k`, inherited directly from `flatSegment n k`. -/
theorem curvedSegment_closed_ranges {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) :
    IsClosed ((curvedSegment g k).im₀ : Set (CurvedL2Form g k.1)) ∧
    IsClosed (rangeSub (curvedSegment g k).d₁ : Set (CurvedL2Form g (k.1 + 1))) := by
  have hflat := (thm_flat_hodge_dirac_cohomology n).1 k
  have h0_flat : IsClosed ((flatSegment n k).im₀ : Set (L2Form n k.1)) := hflat.2.2.2.1
  have h1_flat : IsClosed (rangeSub (flatSegment n k).d₁ : Set (L2Form n (k.1 + 1))) :=
    hflat.2.2.2.2.1
  constructor
  · have heq : ((curvedSegment g k).im₀ : Set (CurvedL2Form g k.1)) =
        (CurvedL2Form.toFlatEquiv g k.1) ⁻¹' ((flatSegment n k).im₀ : Set (L2Form n k.1)) := by
      cases k with
      | mk i hi =>
        cases i with
        | zero =>
          have hbotC : (curvedSegment g ⟨0, hi⟩).im₀ = ⊥ := by
            refine eq_bot_iff.mpr fun z hz => ?_
            rcases mem_rangeSub_iff.mp hz with ⟨y, rfl⟩; rfl
          have hbotF : (flatSegment n ⟨0, hi⟩).im₀ = ⊥ := by
            refine eq_bot_iff.mpr fun z hz => ?_
            rcases mem_rangeSub_iff.mp hz with ⟨y, rfl⟩; rfl
          rw [hbotC, hbotF]
          ext ω; simp [CurvedL2Form.toFlatEquiv]
        | succ i' =>
          ext ω; simp only [Set.mem_preimage, SetLike.mem_coe, HilbertComplexAt.im₀,
            curvedSegment, flatSegment, curvedDIn, flatDIn]
          constructor
          · rintro ⟨⟨x, hx⟩, hEq⟩
            have hx' : x.ofFlat ∈ (flatDOp n i').domain := hx
            exact ⟨⟨x.ofFlat, hx'⟩, congrArg CurvedL2Form.ofFlat hEq⟩
          · rintro ⟨⟨x, hx⟩, hEq⟩
            have hx' : (⟨x⟩ : CurvedL2Form g i') ∈ (curvedDOp g i').domain := hx
            exact ⟨⟨⟨x⟩, hx'⟩, CurvedL2Form.ext hEq⟩
    rw [heq]; exact h0_flat.preimage (CurvedL2Form.toFlatEquiv g k.1).continuous
  · have heq : (rangeSub (curvedSegment g k).d₁ : Set (CurvedL2Form g (k.1 + 1))) =
        (CurvedL2Form.toFlatEquiv g (k.1 + 1)) ⁻¹'
          (rangeSub (flatSegment n k).d₁ : Set (L2Form n (k.1 + 1))) := by
      ext ω; simp only [Set.mem_preimage, SetLike.mem_coe, mem_rangeSub_iff,
        curvedSegment, flatSegment, curvedDOut, flatDOut]
      constructor
      · rintro ⟨⟨x, hx⟩, hEq⟩
        have hx' : x.ofFlat ∈ (flatDOp n k.1).domain := hx
        exact ⟨⟨x.ofFlat, hx'⟩, congrArg CurvedL2Form.ofFlat hEq⟩
      · rintro ⟨⟨x, hx⟩, hEq⟩
        have hx' : (⟨x⟩ : CurvedL2Form g k.1) ∈ (curvedDOp g k.1).domain := hx
        exact ⟨⟨⟨x⟩, hx'⟩, CurvedL2Form.ext hEq⟩
    rw [heq]; exact h1_flat.preimage (CurvedL2Form.toFlatEquiv g (k.1 + 1)).continuous

/-! ### Part 5: Curved Hodge star and Poincaré duality (zero derivatives on `g`) -/

/-- Exact symbol identity intertwining `flatHodgeStarPair` between `d*` and `d`. -/
private theorem flatDSymbol_hodgeStarPair {n k m : ℕ} (h : (k + 1) + m = n)
    (ξ : Freq n) (η : L2Form n (k + 1)) (J : FormIdx n (m + 1)) :
    flatDSymbol n m ξ (fun I => ((flatHodgeStarPair h 0 η).ofLp I).coeff ξ) J =
      ((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J.val : ℂ) *
      flatCodiffSymbol n k ξ (fun P => (η.ofLp P).coeff ξ)
        ((complIdx (by omega : k + (m + 1) = n)).symm J) := by
  let I0 : FormIdx n k := (complIdx (by omega : k + (m + 1) = n)).symm J
  have hI0_val : I0.val = J.valᶜ := rfl
  simp only [flatDSymbol, flatCodiffSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ J.val
  · have hrA : r ∉ I0.val := by simp [hI0_val, hr]
    rw [dite_eq_left hr, dite_eq_left hrA]
    have heq_idx : (complIdx h).symm (eraseIdx J r hr) = insertIdx I0 r hrA := by
      apply Subtype.ext; ext x
      simp [complIdx, eraseIdx, insertIdx, hI0_val]
    have hcoeff : ((flatHodgeStarPair h 0 η).ofLp (eraseIdx J r hr)).coeff ξ =
        (hodgeSign (insertIdx I0 r hrA).val : ℂ) * (η.ofLp (insertIdx I0 r hrA)).coeff ξ := by
      rw [flatHodgeStarPair_apply, heq_idx]
      have hval : (eraseIdx J r hr).valᶜ = (insertIdx I0 r hrA).val :=
        congrArg Subtype.val heq_idx
      rw [SobolevScalar.smul_coeff, hval]
    rw [hcoeff]
    have hsign := hodgeSign_codiff (n := n) (k := k) (J := (insertIdx I0 r hrA).val) (j := r)
      (insertIdx I0 r hrA).prop (Finset.mem_insert_self r I0.val)
    have hcomp1 : (insertIdx I0 r hrA).valᶜ = J.val.erase r := by
      ext x; simp [insertIdx, hI0_val]
    have hcomp2 : insert r (J.val.erase r) = J.val := Finset.insert_erase hr
    have herase : (insertIdx I0 r hrA).val.erase r = I0.val := by
      rw [insertIdx_val, Finset.erase_insert hrA]
    rw [hcomp1, hcomp2, herase] at hsign
    have hsign_mul : wedgeSign r (J.val.erase r) * hodgeSign (insertIdx I0 r hrA).val =
        ((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J.val) * (-wedgeSign r I0.val) := by
      have hsq1 : ((-1 : ℝ) ^ (n * (k + 2) + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h1 := congrArg (fun x => x * ((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J.val)) hsign
      have hL : (-1 : ℝ) ^ (n * (k + 2) + 1) *
            (hodgeSign (insertIdx I0 r hrA).val * wedgeSign r (J.val.erase r) * hodgeSign J.val) *
            ((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J.val) =
          wedgeSign r (J.val.erase r) * hodgeSign (insertIdx I0 r hrA).val := by
        calc (-1 : ℝ) ^ (n * (k + 2) + 1) *
              (hodgeSign (insertIdx I0 r hrA).val * wedgeSign r (J.val.erase r) * hodgeSign J.val) *
              ((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J.val)
            = ((-1 : ℝ) ^ (n * (k + 2) + 1)) ^ 2 * (hodgeSign J.val) ^ 2 *
                (wedgeSign r (J.val.erase r) * hodgeSign (insertIdx I0 r hrA).val) := by ring
          _ = wedgeSign r (J.val.erase r) * hodgeSign (insertIdx I0 r hrA).val := by
                have hJ2 : (hodgeSign J.val) ^ 2 = 1 := by rw [pow_two]; exact hodgeSign_sq J.val
                rw [hsq1, hJ2]; ring
      rw [hL] at h1
      linarith
    have hcast : (wedgeSign r (J.val.erase r) * hodgeSign (insertIdx I0 r hrA).val : ℂ) =
        (((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J.val) * (-wedgeSign r I0.val) : ℂ) := by
      exact_mod_cast hsign_mul
    change ((wedgeSign r (J.val.erase r) * (2 * Real.pi * (ξ r : ℝ)) : ℝ) : ℂ) * Complex.I *
        ((hodgeSign (insertIdx I0 r hrA).val : ℂ) * (η.ofLp (insertIdx I0 r hrA)).coeff ξ) =
      ((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J.val : ℂ) *
        (((-wedgeSign r I0.val * (2 * Real.pi * (ξ r : ℝ)) : ℝ) : ℂ) * Complex.I *
          (η.ofLp (insertIdx I0 r hrA)).coeff ξ)
    push_cast at hcast ⊢
    linear_combination (2 * Real.pi * (ξ r : ℝ) : ℂ) * Complex.I *
      (η.ofLp (insertIdx I0 r hrA)).coeff ξ * hcast
  · have hrA : r ∈ I0.val := by simp [hI0_val, hr]
    rw [dite_eq_right hr, dite_eq_right (not_not.mpr hrA), mul_zero]

/-- Exact symbol identity intertwining `flatHodgeStarPair` between `d` and `d*`. -/
private theorem flatCodiffSymbol_hodgeStarPair {n k m : ℕ} (h : k + (m + 1) = n)
    (ξ : Freq n) (ω : L2Form n k) (I : FormIdx n m) :
    flatCodiffSymbol n m ξ (fun P => ((flatHodgeStarPair h 0 ω).ofLp P).coeff ξ) I =
      ((-1 : ℝ) ^ (n * (k + 2) + 1 + (k + 1) * m + (m + 1) * k) * hodgeSign I.val : ℂ) *
      flatDSymbol n k ξ (fun Q => (ω.ofLp Q).coeff ξ)
        ((complIdx (by omega : (k + 1) + m = n)).symm I) := by
  let J0 : FormIdx n (k + 1) := (complIdx (by omega : (k + 1) + m = n)).symm I
  have hJ0_val : J0.val = I.valᶜ := rfl
  simp only [flatCodiffSymbol, flatDSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∉ I.val
  · have hrJ : r ∈ J0.val := by simp [hJ0_val, hr]
    rw [dite_eq_left hr, dite_eq_left hrJ]
    have heq_idx : (complIdx h).symm (insertIdx I r hr) = eraseIdx J0 r hrJ := by
      apply Subtype.ext; ext x; simp [complIdx, eraseIdx, insertIdx, hJ0_val]
    have hcoeff : ((flatHodgeStarPair h 0 ω).ofLp (insertIdx I r hr)).coeff ξ =
        (hodgeSign (eraseIdx J0 r hrJ).val : ℂ) * (ω.ofLp (eraseIdx J0 r hrJ)).coeff ξ := by
      rw [flatHodgeStarPair_apply, heq_idx]
      have hval : (insertIdx I r hr).valᶜ = (eraseIdx J0 r hrJ).val :=
        congrArg Subtype.val heq_idx
      rw [SobolevScalar.smul_coeff, hval]
    rw [hcoeff]
    have hsign := hodgeSign_codiff (n := n) (k := k) (J := J0.val) (j := r) J0.prop hrJ
    have hcomp : J0.valᶜ = I.val := compl_compl I.val
    rw [hcomp] at hsign
    have hI_compl : hodgeSign J0.val * hodgeSign I.val = (-1 : ℝ) ^ ((k + 1) * m) := by
      have hc := hodgeSign_compl J0.val
      have hcardJ : J0.val.card = k + 1 := J0.prop
      rw [hcomp, hcardJ, show n - (k + 1) = m by omega] at hc; exact hc
    have hE_compl : hodgeSign (insert r I.val) * hodgeSign (eraseIdx J0 r hrJ).val =
        (-1 : ℝ) ^ ((m + 1) * k) := by
      have hc := hodgeSign_compl (insert r I.val)
      have hce : (insert r I.val)ᶜ = (eraseIdx J0 r hrJ).val := congrArg Subtype.val heq_idx
      have hci : (insert r I.val).card = m + 1 := (insertIdx I r hr).prop
      rw [hce, hci, show n - (m + 1) = k by omega] at hc; exact hc
    have hsign_mul : -wedgeSign r I.val * hodgeSign (eraseIdx J0 r hrJ).val =
        ((-1 : ℝ) ^ (n * (k + 2) + 1 + (k + 1) * m + (m + 1) * k) * hodgeSign I.val) *
          wedgeSign r (J0.val.erase r) := by
      have hsq1 : ((-1 : ℝ) ^ (n * (k + 2) + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hJ0_eq : hodgeSign J0.val = (-1 : ℝ) ^ ((k + 1) * m) * hodgeSign I.val := by
        calc hodgeSign J0.val
            = hodgeSign J0.val * (hodgeSign I.val * hodgeSign I.val) := by
              rw [hodgeSign_sq I.val, mul_one]
          _ = (hodgeSign J0.val * hodgeSign I.val) * hodgeSign I.val := by ring
          _ = (-1 : ℝ) ^ ((k + 1) * m) * hodgeSign I.val := by rw [hI_compl]
      have hprod := congrArg (fun x =>
        x * ((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J0.val *
          hodgeSign (insert r I.val) * hodgeSign (eraseIdx J0 r hrJ).val)) hsign
      have hL : (-1 : ℝ) ^ (n * (k + 2) + 1) *
            (hodgeSign J0.val * wedgeSign r I.val * hodgeSign (insert r I.val)) *
            ((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J0.val *
              hodgeSign (insert r I.val) * hodgeSign (eraseIdx J0 r hrJ).val) =
          wedgeSign r I.val * hodgeSign (eraseIdx J0 r hrJ).val := by
        calc _ = ((-1 : ℝ) ^ (n * (k + 2) + 1)) ^ 2 *
              (hodgeSign J0.val * hodgeSign J0.val) *
              (hodgeSign (insert r I.val) * hodgeSign (insert r I.val)) *
              (wedgeSign r I.val * hodgeSign (eraseIdx J0 r hrJ).val) := by ring
          _ = wedgeSign r I.val * hodgeSign (eraseIdx J0 r hrJ).val := by
                rw [hsq1, hodgeSign_sq, hodgeSign_sq]; ring
      have hR : -wedgeSign r (J0.val.erase r) *
            ((-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J0.val *
              hodgeSign (insert r I.val) * hodgeSign (eraseIdx J0 r hrJ).val) =
          -((-1 : ℝ) ^ (n * (k + 2) + 1 + (k + 1) * m + (m + 1) * k) * hodgeSign I.val *
              wedgeSign r (J0.val.erase r)) := by
        have hassoc : (-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J0.val *
            hodgeSign (insert r I.val) * hodgeSign (eraseIdx J0 r hrJ).val =
          (-1 : ℝ) ^ (n * (k + 2) + 1) * hodgeSign J0.val *
            (hodgeSign (insert r I.val) * hodgeSign (eraseIdx J0 r hrJ).val) := by ring
        rw [hassoc, hE_compl, hJ0_eq, pow_add, pow_add]
        ring
      rw [hL, hR] at hprod
      linarith
    have hcast : (-wedgeSign r I.val * hodgeSign (eraseIdx J0 r hrJ).val : ℂ) =
        (((-1 : ℝ) ^ (n * (k + 2) + 1 + (k + 1) * m + (m + 1) * k) * hodgeSign I.val) *
          wedgeSign r (J0.val.erase r) : ℂ) :=
      by exact_mod_cast hsign_mul
    change ((-wedgeSign r I.val * (2 * Real.pi * (ξ r : ℝ)) : ℝ) : ℂ) * Complex.I *
        ((hodgeSign (eraseIdx J0 r hrJ).val : ℂ) * (ω.ofLp (eraseIdx J0 r hrJ)).coeff ξ) =
      ((-1 : ℝ) ^ (n * (k + 2) + 1 + (k + 1) * m + (m + 1) * k) * hodgeSign I.val : ℂ) *
        (((wedgeSign r (J0.val.erase r) * (2 * Real.pi * (ξ r : ℝ)) : ℝ) : ℂ) * Complex.I *
          (ω.ofLp (eraseIdx J0 r hrJ)).coeff ξ)
    push_cast at hcast ⊢
    linear_combination (2 * Real.pi * (ξ r : ℝ) : ℂ) * Complex.I *
      (ω.ofLp (eraseIdx J0 r hrJ)).coeff ξ * hcast
  · have hrJ : r ∉ J0.val := by simp [hJ0_val, hr]
    rw [dite_eq_right hr, dite_eq_right hrJ, mul_zero]

private theorem flatHodgeStarPair_ker_adj_to_ker_d {n k m : ℕ} (h : (k + 1) + m = n)
    (η : L2Form n (k + 1)) (hη : η ∈ kerSub (flatDOp n k)†) :
    flatHodgeStarPair h 0 η ∈ kerSub (flatDOp n m) := by
  rcases mem_kerSub_iff.mp hη with ⟨hdom, hzero⟩
  have hsym : ∀ (J : FormIdx n (m + 1)) (ξ : Freq n),
      flatDSymbol n m ξ (fun I => ((flatHodgeStarPair h 0 η).ofLp I).coeff ξ) J = 0 :=
    fun J ξ => by
      rw [flatDSymbol_hodgeStarPair h ξ η J]
      have h1 := flatDOp_adjoint_apply_coeff ⟨η, hdom⟩
        ((complIdx (by omega : k + (m + 1) = n)).symm J) ξ
      rw [hzero] at h1
      change (0 : ℂ) = _ at h1
      rw [← h1, mul_zero]
  have hmem : flatHodgeStarPair h 0 η ∈ (flatDOp n m).domain := fun J => by
    simp_rw [hsym J]; exact zero_memℓp
  refine mem_kerSub_iff.mpr ⟨hmem, WithLp.ofLp_injective 2 (funext fun J => ?_)⟩
  ext ξ
  rw [flatDOp_apply_coeff ⟨flatHodgeStarPair h 0 η, hmem⟩ J ξ, hsym J ξ]; rfl

private theorem flatHodgeStarPair_ker_d_to_ker_adj {n k m : ℕ} (h : k + (m + 1) = n)
    (ω : L2Form n k) (hω : ω ∈ kerSub (flatDOp n k)) :
    flatHodgeStarPair h 0 ω ∈ kerSub (flatDOp n m)† := by
  rcases mem_kerSub_iff.mp hω with ⟨hdom, hzero⟩
  have hsym : ∀ (I : FormIdx n m) (ξ : Freq n),
      flatCodiffSymbol n m ξ (fun P => ((flatHodgeStarPair h 0 ω).ofLp P).coeff ξ) I = 0 :=
    fun I ξ => by
      rw [flatCodiffSymbol_hodgeStarPair h ξ ω I]
      have h1 := flatDOp_apply_coeff ⟨ω, hdom⟩
        ((complIdx (by omega : (k + 1) + m = n)).symm I) ξ
      rw [hzero] at h1
      change (0 : ℂ) = _ at h1
      rw [← h1, mul_zero]
  have hmem : flatHodgeStarPair h 0 ω ∈ (flatDOp n m)†.domain :=
    (flatDOp_adjoint_mem_of_symbol (flatHodgeStarPair h 0 ω) fun I => by
      have hzero_fn : (fun ξ : Freq n =>
          flatCodiffSymbol n m ξ (fun P => ((flatHodgeStarPair h 0 ω).ofLp P).coeff ξ) I) =
          (0 : Freq n → ℂ) := funext fun ξ => hsym I ξ
      rw [hzero_fn]
      exact zero_memℓp).1
  refine mem_kerSub_iff.mpr ⟨hmem, WithLp.ofLp_injective 2 (funext fun I => ?_)⟩
  ext ξ
  rw [flatDOp_adjoint_apply_coeff ⟨flatHodgeStarPair h 0 ω, hmem⟩ I ξ, hsym I ξ]; rfl

/-- The curved Hodge star `⋆_g = ⋆_flat ∘ M_k : L²_g(Λ^k) ≃ₗᵢ[ℝ] L²_g(Λ^{n-k})`. -/
def curvedHodgeStar {n k : ℕ} (g : RoughMetric n) (hk : k ≤ n) :
    CurvedL2Form g k ≃ₗᵢ[ℝ] CurvedL2Form g (n - k) where
  toFun ω := ⟨flatHodgeStar hk 0 (metricOp g k ω.ofFlat)⟩
  invFun η := ⟨metricInvOp g k ((flatHodgeStar hk 0).symm η.ofFlat)⟩
  map_add' a b := CurvedL2Form.ext (by
    change flatHodgeStar hk 0 (metricOp g k (a.ofFlat + b.ofFlat)) =
      flatHodgeStar hk 0 (metricOp g k a.ofFlat) + flatHodgeStar hk 0 (metricOp g k b.ofFlat)
    rw [map_add, map_add])
  map_smul' r a := CurvedL2Form.ext (by
    change flatHodgeStar hk 0 (metricOp g k (r • a.ofFlat)) = _
    rw [map_smul, map_smul]; rfl)
  left_inv ω := CurvedL2Form.ext (by
    dsimp only
    rw [(flatHodgeStar hk 0).symm_apply_apply, metricInvOp_metricOp])
  right_inv η := CurvedL2Form.ext (by
    dsimp only
    rw [metricOp_metricInvOp, (flatHodgeStar hk 0).apply_symm_apply])
  norm_map' ω := by
    have hsq : ‖(⟨flatHodgeStar hk 0 (metricOp g k ω.ofFlat)⟩ : CurvedL2Form g (n - k))‖ ^ 2 =
        ‖ω‖ ^ 2 := by
      rw [CurvedL2Form.norm_sq_def, CurvedL2Form.norm_sq_def, metricOp_hodgeStar_duality g hk]
      change ⟪flatHodgeStar hk 0 ω.ofFlat, flatHodgeStar hk 0 (metricOp g k ω.ofFlat)⟫ =
        ⟪metricOp g k ω.ofFlat, ω.ofFlat⟫
      rw [(flatHodgeStar hk 0).inner_map_map, real_inner_comm]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))

theorem curvedHodgeStar_symm_eq_pair {n k : ℕ} (g : RoughMetric n) (hk : k ≤ n)
    (η : CurvedL2Form g (n - k)) :
    ((curvedHodgeStar g hk).symm η).ofFlat =
      ((-1 : ℝ) ^ (k * (n - k))) •
        flatHodgeStarPair (show (n - k) + k = n by omega) 0 (metricOp g (n - k) η.ofFlat) := by
  have h1 : (flatHodgeStar hk 0).symm η.ofFlat =
      ((-1 : ℝ) ^ (k * (n - k))) •
        flatHodgeStarPair (show (n - k) + k = n by omega) 0 η.ofFlat := by
    apply (flatHodgeStar hk 0).injective
    rw [(flatHodgeStar hk 0).apply_symm_apply, map_smul]
    change η.ofFlat = ((-1 : ℝ) ^ (k * (n - k))) •
      flatHodgeStarPair (Nat.add_sub_cancel' hk) 0
        (flatHodgeStarPair (show (n - k) + k = n by omega) 0 η.ofFlat)
    ext I ξ
    change (η.ofFlat.ofLp I).coeff ξ =
      ((((-1 : ℝ) ^ (k * (n - k))) • flatHodgeStarPair (Nat.add_sub_cancel' hk) 0
        (flatHodgeStarPair (show (n - k) + k = n by omega) 0 η.ofFlat)).ofLp I).coeff ξ
    rw [WithLp.ofLp_smul, Pi.smul_apply, SobolevScalar.smul_coeff,
      flatHodgeStarPair_apply, SobolevScalar.smul_coeff, flatHodgeStarPair_apply,
      SobolevScalar.smul_coeff]
    have hcard : I.valᶜ.card = k := by
      have hc := Finset.card_compl I.val
      have hI : I.val.card = n - k := I.prop
      rw [Fintype.card_fin] at hc; omega
    have hcompl := hodgeSign_compl I.valᶜ
    rw [compl_compl, hcard] at hcompl
    have hmul : ((-1 : ℝ) ^ (k * (n - k))) * (hodgeSign I.val * hodgeSign I.valᶜ) = 1 := by
      rw [mul_comm (hodgeSign I.val), hcompl, ← pow_add,
        show k * (n - k) + k * (n - k) = 2 * (k * (n - k)) by ring, pow_mul]
      norm_num
    have hcast : (((-1 : ℝ) ^ (k * (n - k))) * (hodgeSign I.val * hodgeSign I.valᶜ) : ℂ) = 1 := by
      exact_mod_cast hmul
    rw [show (((complIdx (show (n - k) + k = n by omega)).symm
          ((complIdx (Nat.add_sub_cancel' hk)).symm I)) : FormIdx n (n - k)) = I from by
        apply Subtype.ext; simp [complIdx]]
    have hcomp_val : (((complIdx (Nat.add_sub_cancel' hk)).symm I).valᶜ) = I.val := by
      change (I.valᶜ)ᶜ = I.val; exact compl_compl I.val
    rw [hcomp_val]
    have hsm : ((hodgeSign I.valᶜ : ℝ) : ℂ) *
        (((hodgeSign I.val : ℝ) : ℂ) * (η.ofFlat.ofLp I).coeff ξ) =
        ((hodgeSign I.valᶜ * hodgeSign I.val : ℝ) : ℂ) * (η.ofFlat.ofLp I).coeff ξ := by
      push_cast; ring
    have hmul' : ((-1 : ℝ) ^ (k * (n - k))) * (hodgeSign I.valᶜ * hodgeSign I.val) = 1 := by
      rw [mul_comm (hodgeSign I.valᶜ)]; exact hmul
    have hcast' : (((-1 : ℝ) ^ (k * (n - k))) * (hodgeSign I.valᶜ * hodgeSign I.val) : ℂ) = 1 := by
      exact_mod_cast hmul'
    change (η.ofFlat.ofLp I).coeff ξ = (((-1 : ℝ) ^ (k * (n - k)) : ℝ) : ℂ) *
      ((hodgeSign I.valᶜ : ℂ) * ((hodgeSign I.val : ℂ) * (η.ofFlat.ofLp I).coeff ξ))
    rw [hsm, ← mul_assoc, ← Complex.ofReal_mul, hmul', Complex.ofReal_one, one_mul]
  change metricInvOp g k ((flatHodgeStar hk 0).symm η.ofFlat) = _
  rw [h1, map_smul]
  congr 1
  have hinj : Function.Injective (metricOp g k) := fun a b hab => by
    have := congrArg (metricInvOp g k) hab
    simpa [metricInvOp_metricOp] using this
  apply hinj
  rw [metricOp_metricInvOp]
  have hstar : ∀ (u : L2Form n (n - k)),
      metricOp g k (flatHodgeStarPair (show (n - k) + k = n by omega) 0 (metricOp g (n - k) u)) =
      flatHodgeStarPair (show (n - k) + k = n by omega) 0 u := fun u => by
    have hcast_d : ∀ (a b : ℕ) (ha : a ≤ n) (h : a + b = n) (v : L2Form n a),
        metricOp g b (flatHodgeStarPair h 0 (metricOp g a v)) = flatHodgeStarPair h 0 v := by
      intro a b ha h v
      have hb : b = n - a := by omega
      subst hb
      exact metricOp_hodgeStar_duality g ha v
    exact hcast_d (n - k) k (Nat.sub_le n k) (by omega) u
  exact (hstar η.ofFlat).symm

/-- Curved Hodge star intertwines `ker d_k` and `ker d*_{g, n-k-1}`, giving **curved Poincaré
duality** `H^k_g ≃ₗᵢ[ℝ] H^{n-k}_g` with zero derivatives on `g`. -/
def curvedHarmonicStar {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) :
    (curvedSegment g k).harmonic ≃ₗᵢ[ℝ]
      (curvedSegment g ⟨n - k.1, by omega⟩).harmonic :=
  have hmap_pair : ∀ (j r : Fin (n + 1)) (hjr : j.1 + r.1 = n) (ω : CurvedL2Form g j.1),
      ω ∈ (curvedSegment g j).harmonic →
      (⟨flatHodgeStarPair hjr 0 (metricOp g j.1 ω.ofFlat)⟩ : CurvedL2Form g r.1) ∈
        (curvedSegment g r).harmonic := fun j r hjr ω hω => by
    have hω_k1 : ω.ofFlat ∈ kerSub (flatDOp n j.1) := by
      rcases mem_kerSub_iff.mp hω.1 with ⟨hd, hz⟩
      have hd' : ω.ofFlat ∈ (flatDOp n j.1).domain := hd
      exact mem_kerSub_iff.mpr ⟨hd', congrArg CurvedL2Form.ofFlat hz⟩
    constructor
    · -- `⋆_g ω ∈ ker d_r`
      cases j with
      | mk jv hjv =>
        cases jv with
        | zero =>
          have hr_eq : r.1 = n := by dsimp at hjr; omega
          have hsub : Subsingleton (L2Form n (r.1 + 1)) :=
            ⟨fun a b => WithLp.ofLp_injective 2 (funext fun (I : FormIdx n (r.1 + 1)) => by
              have hcard := Finset.card_le_univ I.val
              rw [I.prop, Fintype.card_fin] at hcard; omega)⟩
          have hd' : flatHodgeStarPair hjr 0 (metricOp g 0 ω.ofFlat) ∈
              (flatDOp n r.1).domain := fun (I : FormIdx n (r.1 + 1)) => by
            have hcard := Finset.card_le_univ I.val
            rw [I.prop, Fintype.card_fin] at hcard; omega
          exact mem_kerSub_iff.mpr ⟨hd', CurvedL2Form.ext (hsub.elim _ _)⟩
        | succ j' =>
          have h0 := hω.2
          have hadj_mem := (mem_kerSub_iff.mp h0).1
          have hflat_mem := (curvedDOp_adjoint_iff g j' ω).mp hadj_mem
          have hflat_zero : (flatDOp n j')† ⟨metricOp g (j' + 1) ω.ofFlat, hflat_mem⟩ = 0 := by
            have hz := congrArg CurvedL2Form.ofFlat (mem_kerSub_iff.mp h0).2
            change ((curvedDOp g j')† ⟨ω, hadj_mem⟩).ofFlat = 0 at hz
            rw [curvedDOp_adjoint_apply g j' ⟨ω, hadj_mem⟩] at hz
            have h1 := congrArg (metricOp g j') hz
            simpa [metricOp_metricInvOp] using h1
          have hm := flatHodgeStarPair_ker_adj_to_ker_d hjr
            (metricOp g (j' + 1) ω.ofFlat) (mem_kerSub_iff.mpr ⟨hflat_mem, hflat_zero⟩)
          have hmd : flatHodgeStarPair hjr 0 (metricOp g (j' + 1) ω.ofFlat) ∈
              (flatDOp n r.1).domain := (mem_kerSub_iff.mp hm).1
          exact mem_kerSub_iff.mpr ⟨hmd, CurvedL2Form.ext (mem_kerSub_iff.mp hm).2⟩
    · -- `⋆_g ω ∈ ker d*_{g, r - 1}`
      rw [HilbertComplexAt.ker₀Star,
        ← rangeSub_orthogonal_eq_kerSub_adjoint (curvedSegment g r).d₀_dense]
      intro y hy
      rcases mem_rangeSub_iff.mp hy with ⟨x, rfl⟩
      cases r with
      | mk rv hrv =>
        cases rv with
        | zero => change ⟪(0 : CurvedL2Form g 0), _⟫ = 0; exact inner_zero_left _
        | succ m =>
          have hdual : metricOp g (m + 1) (flatHodgeStarPair hjr 0 (metricOp g j.1 ω.ofFlat)) =
              flatHodgeStarPair hjr 0 ω.ofFlat := by
            have hcast_d : ∀ (a b : ℕ) (ha : a ≤ n) (h : a + b = n) (v : L2Form n a),
                metricOp g b (flatHodgeStarPair h 0 (metricOp g a v)) = flatHodgeStarPair h 0 v :=
              by
              intro a b ha h v
              have hb : b = n - a := by omega
              subst hb
              exact metricOp_hodgeStar_duality g ha v
            exact hcast_d j.1 (m + 1) (by omega) hjr ω.ofFlat
          have hker := flatHodgeStarPair_ker_d_to_ker_adj hjr ω.ofFlat hω_k1
          rcases mem_kerSub_iff.mp hker with ⟨hdom', hzero'⟩
          have hxdom : x.1.ofFlat ∈ (flatDOp n m).domain := x.2
          rw [real_inner_comm, CurvedL2Form.inner_def, hdual]
          change ⟪flatHodgeStarPair hjr 0 ω.ofFlat, flatDOp n m ⟨x.1.ofFlat, hxdom⟩⟫ = 0
          rw [← LinearPMap.adjoint_isFormalAdjoint (flatDOp_dense n m)
            ⟨flatHodgeStarPair hjr 0 ω.ofFlat, hdom'⟩ ⟨x.1.ofFlat, hxdom⟩, hzero', inner_zero_left]
  have hk : k.1 ≤ n := by omega
  { toFun := fun ω => ⟨curvedHodgeStar g hk ω.1,
      hmap_pair k ⟨n - k.1, by omega⟩ (Nat.add_sub_cancel' hk) ω.1 ω.2⟩
    invFun := fun η => ⟨(curvedHodgeStar g hk).symm η.1, by
      have hmem := hmap_pair ⟨n - k.1, by omega⟩ k (by dsimp; omega) η.1 η.2
      have heq : (curvedHodgeStar g hk).symm η.1 =
          ((-1 : ℝ) ^ (k.1 * (n - k.1))) •
            ⟨flatHodgeStarPair (show (n - k.1) + k.1 = n by omega) 0
              (metricOp g (n - k.1) η.1.ofFlat)⟩ :=
        CurvedL2Form.ext (curvedHodgeStar_symm_eq_pair g hk η.1)
      rw [heq]
      exact Submodule.smul_mem _ _ hmem⟩
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
    left_inv := fun ω => Subtype.ext ((curvedHodgeStar g hk).symm_apply_apply ω.1)
    right_inv := fun η => Subtype.ext ((curvedHodgeStar g hk).apply_symm_apply η.1)
    norm_map' := fun ω => (curvedHodgeStar g hk).norm_map ω.1 }

/-! ### Part 6: Metric-independent cohomology invariance and Theorem 3.1 -/

/-- Canonical linear equivalence between curved and flat `L²` cohomology (induced by identity). -/
def curvedCohomologyEquivFlat {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) :
    (curvedSegment g k).Cohomology ≃ₗ[ℝ] (flatSegment n k).Cohomology :=
  let toKer : (curvedSegment g k).ker₁ →ₗ[ℝ] (flatSegment n k).ker₁ :=
    { toFun := fun x =>
        let hd : x.1.ofFlat ∈ (flatSegment n k).d₁.domain := (mem_kerSub_iff.mp x.2).1
        ⟨x.1.ofFlat, mem_kerSub_iff.mpr
          ⟨hd, congrArg CurvedL2Form.ofFlat (mem_kerSub_iff.mp x.2).2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invKer : (flatSegment n k).ker₁ →ₗ[ℝ] (curvedSegment g k).ker₁ :=
    { toFun := fun x =>
        let hd : (⟨x.1⟩ : CurvedL2Form g k.1) ∈ (curvedSegment g k).d₁.domain :=
          (mem_kerSub_iff.mp x.2).1
        ⟨⟨x.1⟩, mem_kerSub_iff.mpr ⟨hd, CurvedL2Form.ext (mem_kerSub_iff.mp x.2).2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let imCurved := (curvedSegment g k).im₀.comap (curvedSegment g k).ker₁.subtype
  let imFlat := (flatSegment n k).im₀.comap (flatSegment n k).ker₁.subtype
  LinearEquiv.ofLinearMap
    (Submodule.mapQ imCurved imFlat toKer fun x hx => by
      cases k with
      | mk i hi =>
        cases i with
        | zero =>
          have hbotC : (curvedSegment g ⟨0, hi⟩).im₀ = ⊥ := by
            refine eq_bot_iff.mpr fun z hz => ?_
            rcases mem_rangeSub_iff.mp hz with ⟨y, rfl⟩; rfl
          have hbotF : (flatSegment n ⟨0, hi⟩).im₀ = ⊥ := by
            refine eq_bot_iff.mpr fun z hz => ?_
            rcases mem_rangeSub_iff.mp hz with ⟨y, rfl⟩; rfl
          change x.1 ∈ (curvedSegment g ⟨0, hi⟩).im₀ at hx
          change (toKer x).1 ∈ (flatSegment n ⟨0, hi⟩).im₀
          rw [hbotC, Submodule.mem_bot] at hx
          rw [hbotF, Submodule.mem_bot]
          exact congrArg CurvedL2Form.ofFlat hx
        | succ i' =>
          rcases mem_rangeSub_iff.mp hx with ⟨y, hy⟩
          have hd : y.1.ofFlat ∈ (flatDOp n i').domain := y.2
          exact mem_rangeSub_iff.mpr ⟨⟨y.1.ofFlat, hd⟩, congrArg CurvedL2Form.ofFlat hy⟩)
    (Submodule.mapQ imFlat imCurved invKer fun x hx => by
      cases k with
      | mk i hi =>
        cases i with
        | zero =>
          have hbotC : (curvedSegment g ⟨0, hi⟩).im₀ = ⊥ := by
            refine eq_bot_iff.mpr fun z hz => ?_
            rcases mem_rangeSub_iff.mp hz with ⟨y, rfl⟩; rfl
          have hbotF : (flatSegment n ⟨0, hi⟩).im₀ = ⊥ := by
            refine eq_bot_iff.mpr fun z hz => ?_
            rcases mem_rangeSub_iff.mp hz with ⟨y, rfl⟩; rfl
          change x.1 ∈ (flatSegment n ⟨0, hi⟩).im₀ at hx
          change (invKer x).1 ∈ (curvedSegment g ⟨0, hi⟩).im₀
          rw [hbotF, Submodule.mem_bot] at hx
          rw [hbotC, Submodule.mem_bot]
          exact CurvedL2Form.ext hx
        | succ i' =>
          rcases mem_rangeSub_iff.mp hx with ⟨y, hy⟩
          have hd : (⟨y.1⟩ : CurvedL2Form g i') ∈ (curvedDOp g i').domain := y.2
          exact mem_rangeSub_iff.mpr ⟨⟨⟨y.1⟩, hd⟩, CurvedL2Form.ext hy⟩)
    (LinearMap.ext fun q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)
    (LinearMap.ext fun q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)

theorem finrank_curvedHarmonic {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1)) :
    Module.finrank ℝ (curvedSegment g k).harmonic = n.choose k.1 := by
  obtain ⟨hc0, hc1⟩ := curvedSegment_closed_ranges g k
  obtain ⟨ec⟩ := ((curvedSegment g k).thm_closed_range_hodge hc0 hc1).2.2.2.1
  have hflat := (thm_flat_hodge_dirac_cohomology n).1 k
  obtain ⟨ef⟩ := hflat.2.2.2.2.2.2.2.1
  rw [ec.finrank_eq, (curvedCohomologyEquivFlat g k).finrank_eq,
    ef.finrank_eq, finrank_flatHarmonic]

theorem euler_curvedComplex {n : ℕ} (g : RoughMetric n) (hn : 1 ≤ n) :
    ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (curvedSegment g k).harmonic : ℤ) = 0 := by
  have h1 : ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (curvedSegment g k).harmonic : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k * (n.choose k : ℤ)) (n + 1)]
    exact Finset.sum_congr rfl fun k _ => by rw [finrank_curvedHarmonic]
  rw [h1]; exact Int.alternating_sum_range_choose_of_ne (by omega : n ≠ 0)

/-- **Theorem 3.1 (Tier A — Arbitrary Rough `L^∞` Metrics)**:
For every uniformly elliptic measurable `ℤⁿ`-periodic metric `g` (zero derivatives assumed):
1. Closed-range `L²_g` Hodge decomposition and mixed Hodge well-posedness at every degree `k`;
2. Metric-independent cohomology chain
   `SmoothDeRham n k ≃ₗ[ℝ] Cohomology_g ≃ₗ[ℝ] H^k_g ≃ₗ[ℝ] ExtForm n k`,
   Betti numbers `dim H^k_g = n.choose k`, and vanishing Euler characteristic (`n ≥ 1`);
3. Curved Hodge star Poincaré duality `H^k_g ≃ₗᵢ[ℝ] H^{n-k}_g` with zero derivatives on `g`;
4. Universal self-adjointness of `D_g = d_g + d_g*` on `⨁_k L²_g(𝕋ⁿ; Λ^k)`. -/
theorem thm_rough_curved_hodge_dirac {n : ℕ} (g : RoughMetric n) :
    (∀ k : Fin (n + 1),
      IsClosed ((curvedSegment g k).im₀ : Set (CurvedL2Form g k.1)) ∧
      IsClosed (rangeSub (curvedSegment g k).d₁ : Set (CurvedL2Form g (k.1 + 1))) ∧
      (∃ C_stab : ℝ, 0 < C_stab ∧ ∀ f : CurvedL2Form g k.1,
        ∃! sol : GraphSpace (curvedSegment g k).d₀ ×
            GraphSpace (curvedSegment g k).d₁ × (curvedSegment g k).harmonic,
          (curvedSegment g k).IsMixedHodgeSolution f sol.1 sol.2.1 sol.2.2 ∧
          ‖sol.1‖ + ‖sol.2.1‖ + ‖sol.2.2.1‖ ≤ C_stab * ‖f‖) ∧
      Nonempty (SmoothDeRham n k ≃ₗ[ℝ] (curvedSegment g k).Cohomology) ∧
      Nonempty ((curvedSegment g k).Cohomology ≃ₗ[ℝ] (curvedSegment g k).harmonic) ∧
      Nonempty ((curvedSegment g k).harmonic ≃ₗ[ℝ] ExtForm n k.1) ∧
      Module.finrank ℝ (curvedSegment g k).harmonic = n.choose k.1 ∧
      Nonempty ((curvedSegment g k).harmonic ≃ₗᵢ[ℝ]
        (curvedSegment g ⟨n - k.1, by omega⟩).harmonic)) ∧
    (1 ≤ n → ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (curvedSegment g k).harmonic : ℤ) = 0) ∧
    IsSelfAdjoint (diracOp (curvedGradedComplex g).extDeriv) ∧
    (∀ u ∈ (kerSub (diracOp (curvedGradedComplex g).extDeriv))ᗮ,
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
        (‖diracResDeriv (curvedGradedComplex g).extDeriv (curvedGradedComplex_extDeriv_dense g)
          (curvedGradedComplex g).extDeriv_closed
          (curvedGradedComplex g).extDeriv_nilpotent t u‖ ^ 2 / t) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖u‖ ^ 2)) := by
  have hd := curvedGradedComplex_extDeriv_dense g
  refine ⟨fun k => ?_, fun hn => euler_curvedComplex g hn,
    diracOp_isSelfAdjoint hd (curvedGradedComplex g).extDeriv_closed
      (curvedGradedComplex g).extDeriv_nilpotent,
    fun u hu => diracOp_universal_quadratic hd (curvedGradedComplex g).extDeriv_closed
      (curvedGradedComplex g).extDeriv_nilpotent hu⟩
  · obtain ⟨hc0, hc1⟩ := curvedSegment_closed_ranges g k
    have h01a := (curvedSegment g k).thm_closed_range_hodge hc0 hc1
    obtain ⟨ec⟩ := h01a.2.2.2.1
    have hflat := (thm_flat_hodge_dirac_cohomology n).1 k
    obtain ⟨edR⟩ := hflat.2.2.2.2.2.2.1; obtain ⟨ef⟩ := hflat.2.2.2.2.2.2.2.1
    obtain ⟨ee⟩ := hflat.2.2.2.2.2.2.2.2.1
    exact ⟨hc0, hc1, (curvedSegment g k).thm_mixed_hodge_well_posed hc0 hc1,
      ⟨edR.trans (curvedCohomologyEquivFlat g k).symm⟩, ⟨ec.symm⟩,
      ⟨ec.trans ((curvedCohomologyEquivFlat g k).trans (ef.trans ee.toLinearEquiv))⟩,
      finrank_curvedHarmonic g k, ⟨curvedHarmonicStar g k⟩⟩

end BotgeAnalysis2Lean.Curved
