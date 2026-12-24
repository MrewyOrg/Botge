/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.LipschitzMetric
public import BotgeAnalysis2Lean.Flat.SobolevMultipliers

/-!
# Tier C (Part 1): Smooth metrics, difference quotients, and exact commutators

For any uniformly elliptic `ℤⁿ`-periodic smooth (`C^∞`) Riemannian metric `g`, this module builds:

* `SmoothMetric n extends LipschitzMetric n` and smart constructor `SmoothMetric.ofSmooth`.
* Smoothness of `metricWeightMatrix k (g.g x)` and `metricWeightInvMatrix k (g.g x)`, yielding
  `metricWeightSmooth` and `metricWeightInvSmooth` in `SmoothPeriodic n`.
* Bounded matrix-weight operators `metricSmoothOp g k s` and `metricSmoothInvOp g k s` on
  `SobolevForm n k (s : ℝ)` for every `s : ℕ`, with mutual-inverse, embedding, and Leibniz rules.
* Global periodic Nirenberg difference quotients `shiftFormCLM`, `diffQuotFormCLM`, and
  `diffQuotSmooth` with uniform-in-`h` `H^s` multiplier bounds, exact discrete Leibniz rule, and
  the discrete-to-Sobolev limit lemma `sobolev_succ_of_diffQuot_bound`.
* See `SmoothCommutators` for `curvedSmoothCodiff`, `curvedSmoothLaplacian`, and their
  exact commutator bounds.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace ComplexConjugate BigOperators ENNReal
open Filter Topology MeasureTheory

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Part 1: `SmoothMetric` and smoothness of metric weight matrices -/

section SmoothMetricDefs

open scoped ContDiff

/-- A uniformly elliptic `ℤⁿ`-periodic smooth (`C^∞`) Riemannian metric on `𝕋ⁿ`. -/
structure SmoothMetric (n : ℕ) extends LipschitzMetric n where
  /-- Smoothness (`C^∞`) of every matrix entry `g_{ij}`. -/
  smooth : ∀ i j : Fin n, ContDiff ℝ (∞ : ℕ∞ω) (fun x => g x i j)

theorem lip_of_smoothPeriodic {n : ℕ} (a : SmoothPeriodic n) :
    ∃ K : NNReal, LipschitzWith K a.toFun := by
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
    have h := congrArg (fun f => fderiv ℝ f x) hshift
    rw [fderiv_comp_add_right] at h; exact h.symm
  have hmem : (x + fun i => ((-k i : ℤ) : ℝ)) ∈ Kset := fun i _ => by
    simp only [Pi.add_apply, Int.cast_neg, k]
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
  have hle : ‖fderiv ℝ a.toFun x‖ ≤ max B 0 := by
    rw [hfd_eq]; exact (hB _ hmem).trans (le_max_left _ _)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
  exact hle

/-- Construct a `SmoothMetric n` from a `RoughMetric n` whose entries are `C^∞`. -/
def SmoothMetric.ofSmooth {n : ℕ} (g : RoughMetric n)
    (hsmooth : ∀ i j : Fin n, ContDiff ℝ (∞ : ℕ∞ω) (fun x => g.g x i j)) : SmoothMetric n :=
  let hK := LipschitzMetric.uniform_lip_of_forall
    (f := fun p : Fin n × Fin n => fun x => g.g x p.1 p.2)
    fun p => lip_of_smoothPeriodic ⟨fun x => g.g x p.1 p.2, hsmooth p.1 p.2, g.periodic p.1 p.2⟩
  { toLipschitzMetric :=
      { toRoughMetric := g
        K := Classical.choose hK
        lip := fun i j => Classical.choose_spec hK (i, j) }
    smooth := hsmooth }

private theorem contDiff_finset_sum_sp {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (∞ : ℕ∞ω) (f i)) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_finset_prod_sp {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (∞ : ℕ∞ω) (f i)) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

namespace SmoothMetric

variable {n : ℕ} (g : SmoothMetric n)

theorem det_smooth : ContDiff ℝ (∞ : ℕ∞ω) (fun x => (g.g x).det) := by
  have heq : (fun x => (g.g x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ i : Fin n, g.g x (σ i) i :=
    funext fun x => Matrix.det_apply' (g.g x)
  rw [heq]
  exact contDiff_finset_sum_sp Finset.univ _ fun σ _ =>
    contDiff_const.mul (contDiff_finset_prod_sp Finset.univ _ fun i _ => g.smooth (σ i) i)

theorem det_pos (x : Fin n → ℝ) : 0 < (g.g x).det :=
  lt_of_lt_of_le (pow_pos g.hc₀ n) (det_bounds (g.isSpectralBounded x)).1

theorem sqrt_det_smooth : ContDiff ℝ (∞ : ℕ∞ω) (fun x => Real.sqrt (g.g x).det) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (g.det_smooth.contDiffAt).sqrt (g.det_pos x).ne'

theorem inv_sqrt_det_smooth : ContDiff ℝ (∞ : ℕ∞ω) (fun x => (Real.sqrt (g.g x).det)⁻¹) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (g.sqrt_det_smooth.contDiffAt).inv (Real.sqrt_pos.mpr (g.det_pos x)).ne'

theorem inv_entry_smooth (i j : Fin n) : ContDiff ℝ (∞ : ℕ∞ω) (fun x => (g.g x)⁻¹ i j) := by
  have heq : (fun x => (g.g x)⁻¹ i j) =
      fun x => (g.g x).det⁻¹ * (g.g x).adjugate i j := funext fun x => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  refine (contDiff_iff_contDiffAt.mpr fun x =>
    (g.det_smooth.contDiffAt).inv (g.det_pos x).ne').mul ?_
  have hadj : (fun x => (g.g x).adjugate i j) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ) *
          ∏ a : Fin n, (Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ))) (σ a) a :=
    funext fun x => by rw [Matrix.adjugate_apply, Matrix.det_apply']
  rw [hadj]
  refine contDiff_finset_sum_sp Finset.univ _ fun σ _ =>
    contDiff_const.mul (contDiff_finset_prod_sp Finset.univ _ fun a _ => ?_)
  by_cases h : σ a = j
  · have hfn : (fun x => Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ)) (σ a) a) =
        fun _ => ((Pi.single i (1 : ℝ) : Fin n → ℝ) a) := funext fun x => by
      rw [h, Matrix.updateRow_self]
    rw [hfn]; exact contDiff_const
  · have hfn : (fun x => Matrix.updateRow (g.g x) j (Pi.single i (1 : ℝ)) (σ a) a) =
        fun x => g.g x (σ a) a := funext fun x => by rw [Matrix.updateRow_ne h]
    rw [hfn]; exact g.smooth (σ a) a

theorem compound_smooth {k : ℕ} {B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, ContDiff ℝ (∞ : ℕ∞ω) (fun x => B x i j)) (I J : FormIdx n k) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x => compoundMatrix k (B x) I J) := by
  have heq : (fun x => compoundMatrix k (B x) I J) =
      fun x => ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * ∏ a : Fin k, B x (formEmb I (σ a)) (formEmb J a) :=
    funext fun x => by
      change ((B x).submatrix (formEmb I) (formEmb J)).det = _
      rw [Matrix.det_apply']; simp [Matrix.submatrix_apply]
  rw [heq]
  exact contDiff_finset_sum_sp Finset.univ _ fun σ _ =>
    contDiff_const.mul (contDiff_finset_prod_sp Finset.univ _ fun a _ =>
      hB (formEmb I (σ a)) (formEmb J a))

/-- Smooth periodic `(I, J)` entry of `M_k(g) = √(det g) Λ^k(g⁻¹)`. -/
def metricWeightSmooth (k : ℕ) (I J : FormIdx n k) : SmoothPeriodic n where
  toFun x := metricWeightMatrix k (g.g x) I J
  smooth := g.sqrt_det_smooth.mul (compound_smooth g.inv_entry_smooth I J)
  periodic := g.toRoughMetric.weight_periodic k I J

/-- Smooth periodic `(I, J)` entry of `M_k(g)⁻¹ = (√(det g))⁻¹ Λ^k(g)`. -/
def metricWeightInvSmooth (k : ℕ) (I J : FormIdx n k) : SmoothPeriodic n where
  toFun x := metricWeightInvMatrix k (g.g x) I J
  smooth := g.inv_sqrt_det_smooth.mul (compound_smooth g.smooth I J)
  periodic := g.toRoughMetric.weightInv_periodic k I J

end SmoothMetric

end SmoothMetricDefs

/-! ### Part 2: Smooth matrix-weight operators on `SobolevForm n k s` for every `s : ℕ` -/

/-- Coordinate projection `SobolevForm n k s →L[ℝ] SobolevScalar n s`. -/
def formCoordProj (n k : ℕ) (s : ℝ) (J : FormIdx n k) :
    SobolevForm n k s →L[ℝ] SobolevScalar n s :=
  LinearMap.mkContinuous
    { toFun := fun ω => ω.ofLp J
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun ω => by rw [one_mul]; exact sobolevForm_coord_norm_le ω J

/-- Coordinate embedding `SobolevScalar n s →L[ℝ] SobolevForm n k s`. -/
def formCoordEmb (n k : ℕ) (s : ℝ) (I : FormIdx n k) :
    SobolevScalar n s →L[ℝ] SobolevForm n k s :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (Pi.single I u)
      map_add' := fun u v => WithLp.ofLp_injective 2 (funext fun L => by
        by_cases hL : L = I
        · subst hL; simp [Pi.single_eq_same]
        · change (Pi.single I (u + v) : FormIdx n k → SobolevScalar n s) L =
            (Pi.single I u : FormIdx n k → SobolevScalar n s) L +
            (Pi.single I v : FormIdx n k → SobolevScalar n s) L
          simp [Pi.single_eq_of_ne hL])
      map_smul' := fun r u => WithLp.ofLp_injective 2 (funext fun L => by
        by_cases hL : L = I
        · subst hL; simp [Pi.single_eq_same]
        · change (Pi.single I (r • u) : FormIdx n k → SobolevScalar n s) L =
            r • (Pi.single I u : FormIdx n k → SobolevScalar n s) L
          simp [Pi.single_eq_of_ne hL]) }
    1 fun u => by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg u)
      rw [sobolevForm_norm_sq_eq_sum, Finset.sum_eq_single I]
      · simp
      · intro L _ hL
        change ‖(Pi.single I u : FormIdx n k → SobolevScalar n s) L‖ ^ 2 = 0
        rw [Pi.single_eq_of_ne hL, norm_zero, zero_pow (by norm_num)]
      · intro h; exact absurd (Finset.mem_univ I) h

theorem formCoordEmb_norm_le (n k : ℕ) (s : ℝ) (I : FormIdx n k) :
    ‖formCoordEmb n k s I‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
    rw [sobolevForm_norm_sq_eq_sum, Finset.sum_eq_single I]
    · simp [formCoordEmb]
    · intro L _ hL
      change ‖(Pi.single I u : FormIdx n k → SobolevScalar n s) L‖ ^ 2 = 0
      rw [Pi.single_eq_of_ne hL, norm_zero, zero_pow (by norm_num)]
    · intro h; exact absurd (Finset.mem_univ I) h

/-- Continuous cast `SobolevForm n k s →L[ℝ] SobolevForm n k t` for `s = t`. -/
def sobolevFormCast {n k : ℕ} {s t : ℝ} (h : s = t) :
    SobolevForm n k s →L[ℝ] SobolevForm n k t :=
  sobolevFormMap (sobolevCast h)

theorem sobolevFormCast_coeff {n k : ℕ} {s t : ℝ} (h : s = t)
    (ω : SobolevForm n k s) (I : FormIdx n k) (m : Freq n) :
    ((sobolevFormCast h ω).ofLp I).coeff m = (ω.ofLp I).coeff m := rfl

theorem sobolevFormCast_norm {n k : ℕ} {s t : ℝ} (h : s = t) (ω : SobolevForm n k s) :
    ‖sobolevFormCast h ω‖ = ‖ω‖ := by
  subst h
  refine le_antisymm ?_ ?_ <;> exact le_of_sq_le_sq (by
    simp only [sobolevForm_norm_sq_eq_sum]
    refine le_of_eq (Finset.sum_congr rfl fun I _ => ?_)
    simp [SobolevScalar.norm_sq_eq_tsum, sobolevFormCast_coeff]) (norm_nonneg _)

/-- Componentwise partial derivative `∂_j : H^t(Λ^k) →L[ℝ] H^s(Λ^k)` for `s + 1 ≤ t`. -/
def partialDerivForm (n k : ℕ) (j : Fin n) (s t : ℝ) (h : s + 1 ≤ t) :
    SobolevForm n k t →L[ℝ] SobolevForm n k s :=
  sobolevFormMap (partialDeriv n j s t h)

theorem partialDerivForm_coeff {n k : ℕ} (j : Fin n) (s t : ℝ) (h : s + 1 ≤ t)
    (ω : SobolevForm n k t) (I : FormIdx n k) (m : Freq n) :
    ((partialDerivForm n k j s t h ω).ofLp I).coeff m =
      ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff m :=
  partialDeriv_coeff n j s t h (ω.ofLp I) m

theorem partialDerivForm_norm_le {n k : ℕ} (j : Fin n) (s t : ℝ) (h : s + 1 ≤ t)
    (ω : SobolevForm n k t) :
    ‖partialDerivForm n k j s t h ω‖ ≤ ‖ω‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg ω)
  rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  have hb := (partialDeriv n j s t h).le_opNorm (ω.ofLp I)
  have h1 : ‖partialDeriv n j s t h‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
    rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
    refine (SobolevScalar.summable_weighted_norm_sq _).tsum_le_tsum (fun m => ?_)
      (SobolevScalar.summable_weighted_norm_sq _)
    rw [partialDeriv_coeff, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
    have hjm : (2 * Real.pi * (m j : ℝ)) ^ 2 ≤ freqBracketSq m := by
      rw [freqBracketSq, freqNormSq]
      have hle : (m j : ℝ) ^ 2 ≤ ∑ i : Fin n, (m i : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_nonneg (2 * Real.pi)]
    have hwt : (sobolevWeight s m) ^ 2 * freqBracketSq m ≤ (sobolevWeight t m) ^ 2 := by
      rw [sobolevWeight_sq, sobolevWeight_sq,
        show (freqBracketSq m) ^ s * freqBracketSq m = (freqBracketSq m) ^ (s + 1) by
          rw [Real.rpow_add (freqBracketSq_pos m), Real.rpow_one]]
      have hge1 : 1 ≤ freqBracketSq m := by
        rw [freqBracketSq]; linarith [mul_nonneg (sq_nonneg (2 * Real.pi)) (freqNormSq_nonneg m)]
      exact Real.rpow_le_rpow_of_exponent_le hge1 h
    have hstep1 : (sobolevWeight s m) ^ 2 * (2 * Real.pi * (m j : ℝ)) ^ 2 * ‖u.coeff m‖ ^ 2 ≤
        (sobolevWeight s m) ^ 2 * freqBracketSq m * ‖u.coeff m‖ ^ 2 := by gcongr
    have hstep2 : (sobolevWeight s m) ^ 2 * freqBracketSq m * ‖u.coeff m‖ ^ 2 ≤
        (sobolevWeight t m) ^ 2 * ‖u.coeff m‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hwt (sq_nonneg _)
    exact hstep1.trans hstep2
  have hle : ‖partialDeriv n j s t h (ω.ofLp I)‖ ≤ ‖ω.ofLp I‖ :=
    hb.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

theorem form_norm_succ_sq_eq {n k : ℕ} (s : ℝ) (ω : SobolevForm n k (s + 1)) :
    ‖ω‖ ^ 2 = ‖flatFormEmbed n k (by linarith : s ≤ s + 1) ω‖ ^ 2 +
      ∑ j : Fin n, ‖partialDerivForm n k j s (s + 1) (le_refl _) ω‖ ^ 2 := by
  rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
  simp_rw [sobolevForm_norm_sq_eq_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => norm_succ_sq_eq n s (ω.ofLp I)

/-- Bounded matrix multiplier on `SobolevForm n k (s : ℝ)` from smooth periodic entries. -/
def matMulSmoothFormCLM {n k : ℕ}
    (A : FormIdx n k → FormIdx n k → SmoothPeriodic n) (s : ℕ) :
    SobolevForm n k (s : ℝ) →L[ℝ] SobolevForm n k (s : ℝ) :=
  ∑ I : FormIdx n k, ∑ J : FormIdx n k,
    (formCoordEmb n k (s : ℝ) I).comp ((mulSmoothCLM (A I J) s).comp (formCoordProj n k (s : ℝ) J))

theorem matMulSmoothFormCLM_coord {n k : ℕ}
    (A : FormIdx n k → FormIdx n k → SmoothPeriodic n) (s : ℕ)
    (ω : SobolevForm n k (s : ℝ)) (I : FormIdx n k) :
    (matMulSmoothFormCLM A s ω).ofLp I =
      ∑ J : FormIdx n k, mulSmoothCLM (A I J) s (ω.ofLp J) := by
  unfold matMulSmoothFormCLM
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  have h1 : ∀ (T : Finset (FormIdx n k)) (f : FormIdx n k → SobolevForm n k (s : ℝ)),
      (∑ L ∈ T, f L).ofLp I = ∑ L ∈ T, (f L).ofLp I := fun T f => by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.ofLp_add,
        Pi.add_apply, ih]
  rw [h1, Finset.sum_eq_single I]
  · rw [h1]; refine Finset.sum_congr rfl fun J _ => ?_
    change (Pi.single I (mulSmoothCLM (A I J) s (ω.ofLp J)) :
      FormIdx n k → SobolevScalar n (s : ℝ)) I = _
    exact Pi.single_eq_same _ _
  · intro L _ hL; rw [h1]; refine Finset.sum_eq_zero fun J _ => ?_
    change (Pi.single L (mulSmoothCLM (A L J) s (ω.ofLp J)) :
      FormIdx n k → SobolevScalar n (s : ℝ)) I = 0
    exact Pi.single_eq_of_ne hL.symm _
  · intro h; exact absurd (Finset.mem_univ I) h

theorem flatFormEmbed_matMulSmoothFormCLM {n k : ℕ}
    (A : FormIdx n k → FormIdx n k → SmoothPeriodic n) (s t : ℕ) (hst : s ≤ t)
    (ω : SobolevForm n k (t : ℝ)) :
    flatFormEmbed n k (Nat.cast_le.mpr hst) (matMulSmoothFormCLM A t ω) =
      matMulSmoothFormCLM A s (flatFormEmbed n k (Nat.cast_le.mpr hst) ω) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, matMulSmoothFormCLM_coord,
    matMulSmoothFormCLM_coord, coeff_finset_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 := congrArg (fun u => u.coeff m) (mulSmoothCLM_embedL2 (A I J) t (ω.ofLp J))
  have h2 := congrArg (fun u => u.coeff m)
    (mulSmoothCLM_embedL2 (A I J) s (sobolevEmbed (Nat.cast_le.mpr hst) (ω.ofLp J)))
  rw [sobolevEmbed_coeff] at h1 h2
  have he : sobolevEmbed (Nat.cast_nonneg t) (ω.ofLp J) =
      sobolevEmbed (Nat.cast_nonneg s) (sobolevEmbed (Nat.cast_le.mpr hst) (ω.ofLp J)) := by
    ext r; simp [sobolevEmbed_coeff]
  change (mulSmoothCLM (A I J) t (ω.ofLp J)).coeff m =
    (mulSmoothCLM (A I J) s (sobolevEmbed (Nat.cast_le.mpr hst) (ω.ofLp J))).coeff m
  rw [h1, h2, he]

theorem partialDerivForm_matMulSmoothFormCLM {n k : ℕ}
    (A : FormIdx n k → FormIdx n k → SmoothPeriodic n) (j : Fin n) (s : ℕ)
    (ω : SobolevForm n k ((s + 1 : ℕ) : ℝ)) :
    partialDerivForm n k j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (matMulSmoothFormCLM A (s + 1) ω) =
      matMulSmoothFormCLM (fun I J => SmoothPeriodic.partialDeriv n j (A I J)) s
        (flatFormEmbed n k (by push_cast; linarith : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω) +
      matMulSmoothFormCLM A s
        (partialDerivForm n k j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith) ω) := by
  apply WithLp.ofLp_injective 2; funext I
  rw [WithLp.ofLp_add, Pi.add_apply, matMulSmoothFormCLM_coord, matMulSmoothFormCLM_coord]
  change partialDeriv n j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
      ((matMulSmoothFormCLM A (s + 1) ω).ofLp I) = _
  rw [matMulSmoothFormCLM_coord, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  exact mulSmoothCLM_leibniz (A I J) s j (ω.ofLp J)

/-- Smooth periodic metric weight operator `M_k(g) : H^s(𝕋ⁿ; Λ^k) →L[ℝ] H^s(𝕋ⁿ; Λ^k)`. -/
def metricSmoothOp {n : ℕ} (g : SmoothMetric n) (k s : ℕ) :
    SobolevForm n k (s : ℝ) →L[ℝ] SobolevForm n k (s : ℝ) :=
  matMulSmoothFormCLM (g.metricWeightSmooth k) s

/-- Smooth periodic inverse metric operator `M_k(g)⁻¹ : H^s(𝕋ⁿ; Λ^k) →L[ℝ] H^s(𝕋ⁿ; Λ^k)`. -/
def metricSmoothInvOp {n : ℕ} (g : SmoothMetric n) (k s : ℕ) :
    SobolevForm n k (s : ℝ) →L[ℝ] SobolevForm n k (s : ℝ) :=
  matMulSmoothFormCLM (g.metricWeightInvSmooth k) s

theorem flatFormEmbed_metricSmoothOp_L2 {n : ℕ} (g : SmoothMetric n) (k s : ℕ)
    (ω : SobolevForm n k (s : ℝ)) :
    flatFormEmbed n k (Nat.cast_nonneg s) (metricSmoothOp g k s ω) =
      metricOp g.toRoughMetric k (flatFormEmbed n k (Nat.cast_nonneg s) ω) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, metricSmoothOp, matMulSmoothFormCLM_coord,
    coeff_finset_sum]
  change _ = (∑ J : FormIdx n k,
    mulL2PeriodicCLM (fun x => metricWeightMatrix k (g.g x) I J)
      (g.toRoughMetric.weight_measurable k I J) (metricHi g.c₀ g.C₀ n k)
      (metricHi_pos g.hc₀ g.hle n k).le
      (fun x => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) I J)
      ((flatFormEmbed n k (Nat.cast_nonneg s) ω).ofLp J)).coeff m
  rw [coeff_finset_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 := congrArg (fun u => u.coeff m)
    (mulSmoothCLM_embedL2 (g.metricWeightSmooth k I J) s (ω.ofLp J))
  rw [sobolevEmbed_coeff] at h1
  rw [h1, mulSmoothL2_eq (g.metricWeightSmooth k I J) (metricHi g.c₀ g.C₀ n k)
    (metricHi_pos g.hc₀ g.hle n k).le
    (fun x => metricWeightMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) I J)]
  rfl

theorem flatFormEmbed_metricSmoothInvOp_L2 {n : ℕ} (g : SmoothMetric n) (k s : ℕ)
    (ω : SobolevForm n k (s : ℝ)) :
    flatFormEmbed n k (Nat.cast_nonneg s) (metricSmoothInvOp g k s ω) =
      metricInvOp g.toRoughMetric k (flatFormEmbed n k (Nat.cast_nonneg s) ω) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, metricSmoothInvOp, matMulSmoothFormCLM_coord,
    coeff_finset_sum]
  change _ = (∑ J : FormIdx n k,
    mulL2PeriodicCLM (fun x => metricWeightInvMatrix k (g.g x) I J)
      (g.toRoughMetric.weightInv_measurable k I J) (metricLo g.c₀ g.C₀ n k)⁻¹
      (inv_nonneg.mpr (metricLo_pos g.hc₀ g.hle n k).le)
      (fun x => metricWeightInvMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) I J)
      ((flatFormEmbed n k (Nat.cast_nonneg s) ω).ofLp J)).coeff m
  rw [coeff_finset_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 := congrArg (fun u => u.coeff m)
    (mulSmoothCLM_embedL2 (g.metricWeightInvSmooth k I J) s (ω.ofLp J))
  rw [sobolevEmbed_coeff] at h1
  rw [h1, mulSmoothL2_eq (g.metricWeightInvSmooth k I J) (metricLo g.c₀ g.C₀ n k)⁻¹
    (inv_nonneg.mpr (metricLo_pos g.hc₀ g.hle n k).le)
    (fun x => metricWeightInvMatrix_entry_bound (g.toRoughMetric.isSpectralBounded x) I J)]
  rfl

theorem metricSmoothInvOp_op {n : ℕ} (g : SmoothMetric n) (k s : ℕ)
    (ω : SobolevForm n k (s : ℝ)) :
    metricSmoothInvOp g k s (metricSmoothOp g k s ω) = ω :=
  flatFormEmbed_injective (Nat.cast_nonneg s) (by
    rw [flatFormEmbed_metricSmoothInvOp_L2, flatFormEmbed_metricSmoothOp_L2,
      metricInvOp_metricOp])

theorem metricSmoothOp_inv {n : ℕ} (g : SmoothMetric n) (k s : ℕ)
    (ω : SobolevForm n k (s : ℝ)) :
    metricSmoothOp g k s (metricSmoothInvOp g k s ω) = ω :=
  flatFormEmbed_injective (Nat.cast_nonneg s) (by
    rw [flatFormEmbed_metricSmoothOp_L2, flatFormEmbed_metricSmoothInvOp_L2,
      metricOp_metricInvOp])

/-! ### Part 3: Global periodic Nirenberg difference quotients on `𝕋ⁿ` -/

/-- Translation by `h e_j` on `UnitAddTorus (Fin n)`. -/
def torusShift (n : ℕ) (j : Fin n) (h : ℝ) : UnitAddTorus (Fin n) :=
  torusProj n (h • Pi.single j (1 : ℝ))

/-- Translation isometry `τ_j^h : Lp ℝ 2 (torusMeasure n) →L[ℝ] Lp ℝ 2 (torusMeasure n)`. -/
def shiftLp2CLM (n : ℕ) (j : Fin n) (h : ℝ) :
    Lp ℝ 2 (torusMeasure n) →L[ℝ] Lp ℝ 2 (torusMeasure n) :=
  let mp : MeasurePreserving (fun t : UnitAddTorus (Fin n) => t + torusShift n j h)
      (torusMeasure n) (torusMeasure n) :=
    measurePreserving_add_right (torusMeasure n) (torusShift n j h)
  (Lp.compMeasurePreservingₗ ℝ (fun t : UnitAddTorus (Fin n) => t + torusShift n j h) mp)
    |>.mkContinuous 1 fun f => by
      rw [one_mul]
      exact le_of_eq (Lp.norm_compMeasurePreserving f mp)

theorem coeFn_shiftLp2CLM (n : ℕ) (j : Fin n) (h : ℝ) (f : Lp ℝ 2 (torusMeasure n)) :
    (shiftLp2CLM n j h f : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
      fun t => f (t + torusShift n j h) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right (torusMeasure n) (torusShift n j h))

theorem mFourier_torusShift (n : ℕ) (m : Freq n) (j : Fin n) (h : ℝ) :
    UnitAddTorus.mFourier m (torusShift n j h) =
      Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) := by
  rw [torusShift, mFourier_torusProj, torusChar, torusCharLin_apply]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]; ring
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h'; exact absurd (Finset.mem_univ j) h'

theorem shiftScalar_phase_herm (n : ℕ) (j : Fin n) (h : ℝ) (m : Freq n) :
    conj (Complex.exp (((2 * Real.pi * ((-m) j : ℝ) * h : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem norm_shiftScalar_phase (n : ℕ) (j : Fin n) (h : ℝ) (m : Freq n) :
    ‖Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Translation isometry `τ_j^h : H^s(𝕋ⁿ) →L[ℝ] H^s(𝕋ⁿ)`. -/
def shiftScalarCLM (n : ℕ) (s : ℝ) (j : Fin n) (h : ℝ) :
    SobolevScalar n s →L[ℝ] SobolevScalar n s :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        { coeff := fun m =>
            Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) * u.coeff m
          herm := fun m => by
            have hphase :
                conj (Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I)) =
                  Complex.exp (((2 * Real.pi * ((-m) j : ℝ) * h : ℝ) : ℂ) * Complex.I) := by
              simpa only [neg_neg] using shiftScalar_phase_herm n j h (-m)
            rw [map_mul, hphase, u.herm m]
          memℓp := by
            have hmem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.memℓp
            refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
            refine hmem.congr fun m => ?_
            have hneq : ‖(sobolevWeight s m : ℂ) *
                (Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) * u.coeff m)‖ =
                ‖(sobolevWeight s m : ℂ) * u.coeff m‖ := by
              rw [norm_mul, norm_mul, norm_mul, norm_shiftScalar_phase, one_mul]
            exact congrArg (fun x : ℝ => x ^ (2 : ℝ≥0∞).toReal) hneq.symm }
      map_add' := fun u v => by ext m; simp [mul_add]
      map_smul' := fun r u => by ext m; simp [mul_left_comm] }
    1 fun u => by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg u)
      rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
      refine le_of_eq (tsum_congr fun m => ?_)
      change (sobolevWeight s m) ^ 2 *
          ‖Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) * u.coeff m‖ ^ 2 =
        (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2
      rw [norm_mul, norm_shiftScalar_phase, one_mul]

theorem shiftScalarCLM_coeff (n : ℕ) (s : ℝ) (j : Fin n) (h : ℝ)
    (u : SobolevScalar n s) (m : Freq n) :
    (shiftScalarCLM n s j h u).coeff m =
      Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) * u.coeff m := rfl

theorem shiftScalarCLM_L2_eq_torus {n : ℕ} (j : Fin n) (h : ℝ) (u : SobolevScalar n 0) :
    shiftScalarCLM n 0 j h u = torusL2Equiv n (shiftLp2CLM n j h ((torusL2Equiv n).symm u)) := by
  ext m
  let f : Lp ℝ 2 (torusMeasure n) := (torusL2Equiv n).symm u
  have hl : (torusL2Equiv n (shiftLp2CLM n j h f)).coeff m =
      ∫ t, UnitAddTorus.mFourier (-m) t • ((shiftLp2CLM n j h f t : ℝ) : ℂ) ∂(torusMeasure n) := by
    rw [torusL2Equiv_coeff, torusFourierCoeff]
    refine integral_congr_ae
      (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).coeFn_compLp (shiftLp2CLM n j h f)).mono fun t ht => ?_)
    dsimp only; rw [ht]; rfl
  have hr : u.coeff m =
      ∫ t, UnitAddTorus.mFourier (-m) t • ((f t : ℝ) : ℂ) ∂(torusMeasure n) := by
    have h1 := congrArg (fun v => v.coeff m) ((torusL2Equiv n).apply_symm_apply u)
    rw [torusL2Equiv_coeff, torusFourierCoeff] at h1
    rw [← h1]
    refine integral_congr_ae (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).coeFn_compLp f).mono fun t ht => ?_)
    dsimp only; rw [show (torusL2Equiv n).symm u = f from rfl, ht]; rfl
  rw [shiftScalarCLM_coeff, hl, hr]
  have hcongr :
      ∫ t, UnitAddTorus.mFourier (-m) t • ((shiftLp2CLM n j h f t : ℝ) : ℂ) ∂(torusMeasure n) =
      ∫ t, UnitAddTorus.mFourier (-m) t • ((f (t + torusShift n j h) : ℝ) : ℂ)
        ∂(torusMeasure n) := by
    refine integral_congr_ae ((coeFn_shiftLp2CLM n j h f).mono fun t ht => ?_)
    dsimp only; rw [ht]
  rw [hcongr]
  have hsh := MeasureTheory.integral_add_right_eq_self
    (μ := torusMeasure n)
    (f := fun t : UnitAddTorus (Fin n) =>
      UnitAddTorus.mFourier (-m) (t - torusShift n j h) • ((f t : ℝ) : ℂ))
    (torusShift n j h)
  have hrew :
      ∫ t, UnitAddTorus.mFourier (-m) t • ((f (t + torusShift n j h) : ℝ) : ℂ)
        ∂(torusMeasure n) =
      ∫ t, UnitAddTorus.mFourier (-m) (t - torusShift n j h) • ((f t : ℝ) : ℂ)
        ∂(torusMeasure n) := by
    simpa only [add_sub_cancel_right] using hsh
  rw [hrew, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hmf : UnitAddTorus.mFourier (-m) (t - torusShift n j h) =
      UnitAddTorus.mFourier (-m) t * UnitAddTorus.mFourier m (torusShift n j h) := by
    obtain ⟨x, rfl⟩ := torusProj_surjective n t
    change UnitAddTorus.mFourier (-m) (torusProj n (x - h • Pi.single j 1)) = _
    rw [mFourier_torusProj, mFourier_torusProj, torusShift, mFourier_torusProj,
      torusChar, torusChar, torusChar, ← Complex.exp_add]
    congr 1
    simp only [torusCharLin_apply, Pi.neg_apply, Pi.sub_apply, Int.cast_neg,
      Complex.ofReal_sub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [smul_eq_mul, hmf, mFourier_torusShift]
  ring

/-- Translation isometry `τ_j^h : H^s(𝕋ⁿ; Λ^k) →L[ℝ] H^s(𝕋ⁿ; Λ^k)`. -/
def shiftFormCLM (n k : ℕ) (s : ℝ) (j : Fin n) (h : ℝ) :
    SobolevForm n k s →L[ℝ] SobolevForm n k s :=
  sobolevFormMap (shiftScalarCLM n s j h)

theorem shiftFormCLM_coeff {n k : ℕ} (s : ℝ) (j : Fin n) (h : ℝ)
    (ω : SobolevForm n k s) (I : FormIdx n k) (m : Freq n) :
    ((shiftFormCLM n k s j h ω).ofLp I).coeff m =
      Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) * (ω.ofLp I).coeff m := rfl

theorem shiftFormCLM_norm {n k : ℕ} (s : ℝ) (j : Fin n) (h : ℝ) (ω : SobolevForm n k s) :
    ‖shiftFormCLM n k s j h ω‖ = ‖ω‖ := by
  refine le_antisymm ?_ ?_ <;> exact le_of_sq_le_sq (by
    rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
    refine le_of_eq (Finset.sum_congr rfl fun I _ => ?_)
    rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
    refine tsum_congr fun m => ?_
    simp only [shiftFormCLM_coeff, norm_mul, norm_shiftScalar_phase, one_mul]) (norm_nonneg _)

/-- Forward difference quotient `D_j^h = h⁻¹ (τ_j^h - I)` on `SobolevScalar n s`. -/
def diffQuotScalarCLM (n : ℕ) (s : ℝ) (j : Fin n) (h : ℝ) :
    SobolevScalar n s →L[ℝ] SobolevScalar n s :=
  h⁻¹ • (shiftScalarCLM n s j h - ContinuousLinearMap.id ℝ _)

theorem diffQuotScalarCLM_coeff (n : ℕ) (s : ℝ) (j : Fin n) (h : ℝ)
    (u : SobolevScalar n s) (m : Freq n) :
    (diffQuotScalarCLM n s j h u).coeff m =
      ((h⁻¹ : ℝ) : ℂ) *
        (Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) - 1) * u.coeff m := by
  rw [diffQuotScalarCLM, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    SobolevScalar.smul_coeff, SobolevScalar.sub_coeff, shiftScalarCLM_coeff]
  ring

/-- Forward difference quotient `D_j^h = h⁻¹ (τ_j^h - I)` on `SobolevForm n k s`. -/
def diffQuotFormCLM (n k : ℕ) (s : ℝ) (j : Fin n) (h : ℝ) :
    SobolevForm n k s →L[ℝ] SobolevForm n k s :=
  sobolevFormMap (diffQuotScalarCLM n s j h)

theorem diffQuotFormCLM_coeff {n k : ℕ} (s : ℝ) (j : Fin n) (h : ℝ)
    (ω : SobolevForm n k s) (I : FormIdx n k) (m : Freq n) :
    ((diffQuotFormCLM n k s j h ω).ofLp I).coeff m =
      ((h⁻¹ : ℝ) : ℂ) *
        (Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) - 1) *
          (ω.ofLp I).coeff m :=
  diffQuotScalarCLM_coeff n s j h (ω.ofLp I) m

private theorem norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hd : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t _ => by
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I t := by
      simpa only [id_eq, Complex.ofReal_one, one_mul] using
        ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I)
    have h1 := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t hlin
    exact h1.congr_deriv (by ring)
  have hbd : ∀ t ∈ (Set.univ : Set ℝ),
      ‖deriv (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) t‖ ≤ 1 := fun t _ => by
    rw [(hd t trivial).deriv, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
    (fun t ht => (hd t ht).differentiableAt) hbd convex_univ (Set.mem_univ 0) (Set.mem_univ θ)
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, Real.norm_eq_abs,
    one_mul] using hmv

theorem diffQuotScalarCLM_norm_le_partialDeriv {n : ℕ} (s : ℝ) (j : Fin n) {h : ℝ} (hh : h ≠ 0)
    (u : SobolevScalar n (s + 1)) :
    ‖diffQuotScalarCLM n s j h (sobolevEmbed (by linarith : s ≤ s + 1) u)‖ ≤
      ‖partialDeriv n j s (s + 1) (le_refl _) u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
  refine (SobolevScalar.summable_weighted_norm_sq _).tsum_le_tsum (fun m => ?_)
    (SobolevScalar.summable_weighted_norm_sq _)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
  rw [diffQuotScalarCLM_coeff, sobolevEmbed_coeff, partialDeriv_coeff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_inv]
  have hle := norm_exp_I_sub_one_le (2 * Real.pi * (m j : ℝ) * h)
  have hstep : |h|⁻¹ * ‖Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) - 1‖ ≤
      |2 * Real.pi * (m j : ℝ)| := by
    have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg h))
    rw [abs_mul (2 * Real.pi * (m j : ℝ)) h] at h1
    have hne : |h| ≠ 0 := abs_ne_zero.mpr hh
    have hcan : |h|⁻¹ * (|2 * Real.pi * (m j : ℝ)| * |h|) = |2 * Real.pi * (m j : ℝ)| := by
      field_simp [hne]
    rwa [hcan] at h1
  rw [mul_assoc]
  have hle' := mul_le_mul_of_nonneg_right hstep (norm_nonneg (u.coeff m))
  have hmul : |h|⁻¹ * (‖Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) - 1‖ *
      ‖u.coeff m‖) =
      |h|⁻¹ * ‖Complex.exp (((2 * Real.pi * (m j : ℝ) * h : ℝ) : ℂ) * Complex.I) - 1‖ *
      ‖u.coeff m‖ := by ring
  rw [← hmul] at hle'
  simpa only [abs_mul] using hle'

theorem diffQuotFormCLM_norm_le_succ {n k : ℕ} (s : ℝ) (j : Fin n) {h : ℝ} (hh : h ≠ 0)
    (ω : SobolevForm n k (s + 1)) :
    ‖diffQuotFormCLM n k s j h (flatFormEmbed n k (by linarith : s ≤ s + 1) ω)‖ ≤ ‖ω‖ := by
  have h1 : ‖diffQuotFormCLM n k s j h (flatFormEmbed n k (by linarith : s ≤ s + 1) ω)‖ ≤
      ‖partialDerivForm n k j s (s + 1) (le_refl _) ω‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
    exact Finset.sum_le_sum fun I _ =>
      pow_le_pow_left₀ (norm_nonneg _) (diffQuotScalarCLM_norm_le_partialDeriv s j hh (ω.ofLp I)) 2
  exact h1.trans (partialDerivForm_norm_le j s (s + 1) (le_refl _) ω)

theorem diffQuotFormCLM_embed {n k : ℕ} {s t : ℝ} (hst : s ≤ t) (j : Fin n) (h : ℝ)
    (ω : SobolevForm n k t) :
    flatFormEmbed n k hst (diffQuotFormCLM n k t j h ω) =
      diffQuotFormCLM n k s j h (flatFormEmbed n k hst ω) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  simp [flatFormEmbed_apply, sobolevEmbed_coeff, diffQuotFormCLM_coeff]

theorem shiftFormCLM_embed {n k : ℕ} {s t : ℝ} (hst : s ≤ t) (j : Fin n) (h : ℝ)
    (ω : SobolevForm n k t) :
    flatFormEmbed n k hst (shiftFormCLM n k t j h ω) =
      shiftFormCLM n k s j h (flatFormEmbed n k hst ω) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  simp [flatFormEmbed_apply, sobolevEmbed_coeff, shiftFormCLM_coeff]

theorem flatD_diffQuotForm {n k : ℕ} (s t : ℝ) (hst : s + 1 ≤ t) (j : Fin n) (h : ℝ)
    (ω : SobolevForm n k t) :
    flatD n k s t hst (diffQuotFormCLM n k t j h ω) =
      diffQuotFormCLM n (k + 1) s j h (flatD n k s t hst ω) := by
  apply WithLp.ofLp_injective 2; funext J; ext m
  rw [flatD_apply, scalarSumCoeff, diffQuotFormCLM_coeff, flatD_apply, scalarSumCoeff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ J.val
  · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff, diffQuotFormCLM_coeff]; ring
  · rw [dite_eq_right hr, dite_eq_right hr]; simp

theorem flatCodiff_diffQuotForm {n k : ℕ} (s t : ℝ) (hst : s + 1 ≤ t) (j : Fin n) (h : ℝ)
    (η : SobolevForm n (k + 1) t) :
    flatCodiff n k s t hst (diffQuotFormCLM n (k + 1) t j h η) =
      diffQuotFormCLM n k s j h (flatCodiff n k s t hst η) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatCodiff_apply, scalarSumCoeff, diffQuotFormCLM_coeff, flatCodiff_apply, scalarSumCoeff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∉ I.val
  · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff, diffQuotFormCLM_coeff]; ring
  · rw [dite_eq_right hr, dite_eq_right hr]; simp

theorem flatCodiff_shiftForm {n k : ℕ} (s t : ℝ) (hst : s + 1 ≤ t) (j : Fin n) (h : ℝ)
    (η : SobolevForm n (k + 1) t) :
    flatCodiff n k s t hst (shiftFormCLM n (k + 1) t j h η) =
      shiftFormCLM n k s j h (flatCodiff n k s t hst η) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatCodiff_apply, scalarSumCoeff, shiftFormCLM_coeff, flatCodiff_apply, scalarSumCoeff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∉ I.val
  · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff, shiftFormCLM_coeff]; ring
  · rw [dite_eq_right hr, dite_eq_right hr]; simp

theorem flatD_partialDerivForm {n k : ℕ} (s t : ℝ) (hst : s + 2 ≤ t) (j : Fin n)
    (ω : SobolevForm n k t) :
    flatD n k s (s + 1) (le_refl _)
        (partialDerivForm n k j (s + 1) t (by linarith) ω) =
      partialDerivForm n (k + 1) j s (s + 1) (le_refl _)
        (flatD n k (s + 1) t (by linarith) ω) := by
  apply WithLp.ofLp_injective 2; funext J; ext m
  rw [flatD_apply, scalarSumCoeff, partialDerivForm_coeff, flatD_apply, scalarSumCoeff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ J.val
  · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff, partialDerivForm_coeff]; ring
  · rw [dite_eq_right hr, dite_eq_right hr]; simp

theorem flatCodiff_partialDerivForm {n k : ℕ} (s t : ℝ) (hst : s + 2 ≤ t) (j : Fin n)
    (η : SobolevForm n (k + 1) t) :
    flatCodiff n k s (s + 1) (le_refl _)
        (partialDerivForm n (k + 1) j (s + 1) t (by linarith) η) =
      partialDerivForm n k j s (s + 1) (le_refl _)
        (flatCodiff n k (s + 1) t (by linarith) η) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatCodiff_apply, scalarSumCoeff, partialDerivForm_coeff, flatCodiff_apply, scalarSumCoeff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∉ I.val
  · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff, partialDerivForm_coeff]; ring
  · rw [dite_eq_right hr, dite_eq_right hr]; simp

/-! ### Part 4: Smooth periodic difference quotients, uniform `H^s` bound, discrete Leibniz -/

/-- Translated smooth periodic function `x ↦ a (x + h e_j)`. -/
def shiftSmooth {n : ℕ} (a : SmoothPeriodic n) (j : Fin n) (h : ℝ) : SmoothPeriodic n where
  toFun x := a.toFun (x + h • Pi.single j (1 : ℝ))
  smooth := a.smooth.comp (contDiff_id.add contDiff_const)
  periodic x k := by
    dsimp only
    have h1 : x + (fun i => (k i : ℝ)) + h • Pi.single j (1 : ℝ) =
        (x + h • Pi.single j (1 : ℝ)) + fun i => (k i : ℝ) := by abel
    rw [h1, a.periodic]

/-- Smooth periodic forward difference quotient `D_j^h a = h⁻¹ (τ_j^h a - a)`. -/
def diffQuotSmooth {n : ℕ} (a : SmoothPeriodic n) (j : Fin n) (h : ℝ) : SmoothPeriodic n :=
  h⁻¹ • (shiftSmooth a j h - a)

theorem partialDeriv_shiftSmooth {n : ℕ} (a : SmoothPeriodic n) (r j : Fin n) (h : ℝ) :
    SmoothPeriodic.partialDeriv n r (shiftSmooth a j h) =
      shiftSmooth (SmoothPeriodic.partialDeriv n r a) j h := by
  ext x
  change fderiv ℝ (fun y => a.toFun (y + h • Pi.single j (1 : ℝ))) x (Pi.single r 1) =
    fderiv ℝ a.toFun (x + h • Pi.single j (1 : ℝ)) (Pi.single r 1)
  have hf := fderiv_comp_add_right (𝕜 := ℝ) (f := a.toFun) (x := x) (h • Pi.single j (1 : ℝ))
  exact congrArg (fun L => L (Pi.single r 1)) hf

theorem partialDeriv_diffQuotSmooth {n : ℕ} (a : SmoothPeriodic n) (r j : Fin n) (h : ℝ) :
    SmoothPeriodic.partialDeriv n r (diffQuotSmooth a j h) =
      diffQuotSmooth (SmoothPeriodic.partialDeriv n r a) j h := by
  ext x
  have hsd : DifferentiableAt ℝ (fun y => a.toFun (y + h • Pi.single j (1 : ℝ))) x :=
    (a.smooth.comp (contDiff_id.add contDiff_const)).differentiable (by simp) x
  have had : DifferentiableAt ℝ a.toFun x := a.smooth.differentiable (by simp) x
  have h1 : fderiv ℝ (fun y => h⁻¹ * (a.toFun (y + h • Pi.single j (1 : ℝ)) - a.toFun y)) x =
      h⁻¹ • (fderiv ℝ (fun y => a.toFun (y + h • Pi.single j (1 : ℝ))) x -
        fderiv ℝ a.toFun x) :=
    ((hsd.hasFDerivAt.sub had.hasFDerivAt).const_smul h⁻¹).fderiv
  change fderiv ℝ (fun y => h⁻¹ * (a.toFun (y + h • Pi.single j (1 : ℝ)) - a.toFun y)) x
      (Pi.single r 1) =
    h⁻¹ * (fderiv ℝ a.toFun (x + h • Pi.single j (1 : ℝ)) (Pi.single r 1) -
      fderiv ℝ a.toFun x (Pi.single r 1))
  have hf := fderiv_comp_add_right (𝕜 := ℝ) (f := a.toFun) (x := x) (h • Pi.single j (1 : ℝ))
  rw [h1, smul_apply, sub_apply, hf, smul_eq_mul]

theorem abs_diffQuotSmooth_le {n : ℕ} (a : SmoothPeriodic n) (j : Fin n) (h : ℝ) (hh : h ≠ 0)
    (B : ℝ) (hB : ∀ x, |SmoothPeriodic.partialDeriv n j a x| ≤ B) (x : Fin n → ℝ) :
    |diffQuotSmooth a j h x| ≤ B := by
  let f : ℝ → ℝ := fun t => a.toFun (x + t • Pi.single j (1 : ℝ))
  have hdf : ∀ t : ℝ, HasDerivAt f (SmoothPeriodic.partialDeriv n j a (x + t • Pi.single j 1)) t :=
    fun t => by
      have hlin : HasDerivAt (fun s : ℝ => x + s • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) t :=
        by simpa using ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ))).const_add x
      have hc := (a.smooth.differentiable (by simp)
        (x + t • Pi.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hlin
      exact hc
  have hmv : ∀ (p q : ℝ), p < q → ∃ c ∈ Set.Ioo p q,
      (f q - f p) / (q - p) = SmoothPeriodic.partialDeriv n j a (x + c • Pi.single j 1) :=
    fun p q hpq => by
      obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope f hpq
        (fun t _ => (hdf t).continuousAt.continuousWithinAt)
        (fun t _ => (hdf t).differentiableAt.differentiableWithinAt)
      exact ⟨c, hc, by rw [← (hdf c).deriv, heq]⟩
  have hgoal : |h⁻¹ * (f h - f 0)| ≤ B := by
    rcases lt_or_gt_of_ne hh with hlt | hgt
    · obtain ⟨c, _, heq⟩ := hmv h 0 hlt
      have heq' : h⁻¹ * (f h - f 0) = SmoothPeriodic.partialDeriv n j a (x + c • Pi.single j 1) :=
        by
        have : (f 0 - f h) / (0 - h) = h⁻¹ * (f h - f 0) := by field_simp [hh]; ring
        linarith
      rw [heq']; exact hB _
    · obtain ⟨c, _, heq⟩ := hmv 0 h hgt
      have heq' : h⁻¹ * (f h - f 0) = SmoothPeriodic.partialDeriv n j a (x + c • Pi.single j 1) :=
        by
        have h1 : (f h - f 0) / (h - 0) = h⁻¹ * (f h - f 0) := by
          rw [sub_zero, div_eq_inv_mul]
        linarith
      rw [heq']; exact hB _
  simpa only [diffQuotSmooth, SmoothPeriodic.smul_apply, SmoothPeriodic.sub_apply,
    shiftSmooth, f, zero_smul, add_zero] using hgoal

/-- Uniform-in-`h` `H^s` multiplier bound for `diffQuotSmooth a j h` (`h ≠ 0`). -/
theorem mulSmoothCLM_diffQuotSmooth_bound {n : ℕ} (s : ℕ) (a : SmoothPeriodic n) (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), h ≠ 0 → ∀ u : SobolevScalar n (s : ℝ),
      ‖mulSmoothCLM (diffQuotSmooth a j h) s u‖ ≤ C * ‖u‖ := by
  induction s generalizing a with
  | zero =>
    obtain ⟨B, hB_nn, hB⟩ := (SmoothPeriodic.partialDeriv n j a).exists_bound
    refine ⟨B, hB_nn, fun h hh u => ?_⟩
    have hnorm : ‖mulSmoothCLM (diffQuotSmooth a j h) 0 u‖ =
        ‖mulSmoothL2 (diffQuotSmooth a j h) (sobolevEmbed (Nat.cast_nonneg 0) u)‖ := by
      refine le_antisymm ?_ ?_ <;> exact le_of_sq_le_sq (by
        rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
        refine le_of_eq (tsum_congr fun m => ?_)
        have h1 := congrArg (fun v => v.coeff m)
          (mulSmoothCLM_embedL2 (diffQuotSmooth a j h) 0 u)
        rw [sobolevEmbed_coeff] at h1
        simp only [Nat.cast_zero, sobolevWeight_zero, one_pow, one_mul, h1]) (norm_nonneg _)
    have hu_norm : ‖sobolevEmbed (Nat.cast_nonneg 0) u‖ = ‖u‖ := by
      refine le_antisymm ?_ ?_ <;> exact le_of_sq_le_sq (by
        rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
        refine le_of_eq (tsum_congr fun m => ?_)
        simp [sobolevEmbed_coeff]) (norm_nonneg _)
    rw [hnorm, ← hu_norm, mulSmoothL2_eq (diffQuotSmooth a j h) B hB_nn
      (abs_diffQuotSmooth_le a j h hh B hB)]
    exact ((mulL2PeriodicCLM _ _ B hB_nn _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (opNorm_mulL2PeriodicCLM_le _ _ B hB_nn _) (norm_nonneg _))
  | succ s ih =>
    obtain ⟨Ca, hCa_nn, hCa⟩ := ih a
    have hih_r : ∀ r : Fin n, ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ (h : ℝ), h ≠ 0 → ∀ u : SobolevScalar n (s : ℝ),
        ‖mulSmoothCLM (diffQuotSmooth (SmoothPeriodic.partialDeriv n r a) j h) s u‖ ≤ Cr * ‖u‖ :=
      fun r => ih (SmoothPeriodic.partialDeriv n r a)
    choose Cd hCd_nn hCd using hih_r
    let C : ℝ := Real.sqrt (Ca ^ 2 + 2 * (∑ r : Fin n, (Cd r) ^ 2) + 2 * Ca ^ 2)
    refine ⟨C, Real.sqrt_nonneg _, fun h hh u => ?_⟩
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := Nat.cast_succ s
    let v : SobolevScalar n ((s : ℝ) + 1) :=
      sobolevCast hcast (mulSmoothCLM (diffQuotSmooth a j h) (s + 1) u)
    have hv_norm : ‖mulSmoothCLM (diffQuotSmooth a j h) (s + 1) u‖ = ‖v‖ := by
      refine le_antisymm ?_ ?_ <;> exact le_of_sq_le_sq (by
        rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
        refine le_of_eq (tsum_congr fun m => ?_)
        simp [v, sobolevCast_coeff, hcast]) (norm_nonneg _)
    rw [hv_norm]
    let uk : SobolevScalar n (s : ℝ) :=
      sobolevEmbed (by push_cast; linarith : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) u
    have h0 : ‖sobolevEmbed (by linarith : (s : ℝ) ≤ (s : ℝ) + 1) v‖ ≤ Ca * ‖uk‖ := by
      have heq : sobolevEmbed (by linarith : (s : ℝ) ≤ (s : ℝ) + 1) v =
          mulSmoothCLM (diffQuotSmooth a j h) s uk := by
        ext m
        have h1 := congrArg (fun w => w.coeff m)
          (mulSmoothCLM_embedL2 (diffQuotSmooth a j h) (s + 1) u)
        have h2 := congrArg (fun w => w.coeff m)
          (mulSmoothCLM_embedL2 (diffQuotSmooth a j h) s uk)
        rw [sobolevEmbed_coeff] at h1 h2
        rw [sobolevEmbed_coeff, sobolevCast_coeff, h1, h2]
        congr 2; ext r; simp [uk, sobolevEmbed_coeff]
      rw [heq]; exact hCa h hh uk
    have hr_bd : ∀ r : Fin n,
        ‖partialDeriv n r (s : ℝ) ((s : ℝ) + 1) (le_refl _) v‖ ^ 2 ≤
          2 * (Cd r) ^ 2 * ‖uk‖ ^ 2 +
            2 * Ca ^ 2 * ‖partialDeriv n r (s : ℝ) ((s + 1 : ℕ) : ℝ)
              (by push_cast; linarith) u‖ ^ 2 := fun r => by
      let dru := partialDeriv n r (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith) u
      have hleib : partialDeriv n r (s : ℝ) ((s : ℝ) + 1) (le_refl _) v =
          mulSmoothCLM (diffQuotSmooth (SmoothPeriodic.partialDeriv n r a) j h) s uk +
            mulSmoothCLM (diffQuotSmooth a j h) s dru := by
        have h := mulSmoothCLM_leibniz (diffQuotSmooth a j h) s r u
        rw [partialDeriv_diffQuotSmooth] at h
        ext m; rw [partialDeriv_coeff, sobolevCast_coeff]
        simpa [partialDeriv_coeff, uk, dru] using congrArg (fun w => w.coeff m) h
      rw [hleib]
      have h1 := hCd r h hh uk
      have h2 := hCa h hh dru
      have h1sq : ‖mulSmoothCLM (diffQuotSmooth (SmoothPeriodic.partialDeriv n r a) j h) s uk‖ ^ 2 ≤
          (Cd r) ^ 2 * ‖uk‖ ^ 2 := by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2sq : ‖mulSmoothCLM (diffQuotSmooth a j h) s dru‖ ^ 2 ≤ Ca ^ 2 * ‖dru‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith [norm_add_sq_le_two
        (mulSmoothCLM (diffQuotSmooth (SmoothPeriodic.partialDeriv n r a) j h) s uk)
        (mulSmoothCLM (diffQuotSmooth a j h) s dru)]
    have hsum_r := Finset.sum_le_sum (s := Finset.univ) fun r _ => hr_bd r
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_r
    have h0sq : ‖sobolevEmbed (by linarith : (s : ℝ) ≤ (s : ℝ) + 1) v‖ ^ 2 ≤
        Ca ^ 2 * ‖uk‖ ^ 2 := by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hnorm_u : ‖u‖ ^ 2 = ‖uk‖ ^ 2 +
        ∑ r : Fin n, ‖partialDeriv n r (s : ℝ) ((s + 1 : ℕ) : ℝ)
          (by push_cast; linarith) u‖ ^ 2 := by
      have heq_u : ‖u‖ ^ 2 = ‖sobolevCast hcast u‖ ^ 2 := by
        rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
        congr 1; ext m; simp [sobolevCast_coeff, hcast]
      rw [heq_u, norm_succ_sq_eq n (s : ℝ) (sobolevCast hcast u)]; rfl
    have hsnn : 0 ≤ ∑ r : Fin n,
        ‖partialDeriv n r (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith) u‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcd_nn : 0 ≤ ∑ r : Fin n, (Cd r) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
    rw [norm_succ_sq_eq n (s : ℝ) v, mul_pow, Real.sq_sqrt (by positivity)]
    calc ‖sobolevEmbed (by linarith : (s : ℝ) ≤ (s : ℝ) + 1) v‖ ^ 2 +
          ∑ r : Fin n, ‖partialDeriv n r (s : ℝ) ((s : ℝ) + 1) (le_refl _) v‖ ^ 2
        ≤ Ca ^ 2 * ‖uk‖ ^ 2 + (2 * (∑ r : Fin n, (Cd r) ^ 2) * ‖uk‖ ^ 2 +
            2 * Ca ^ 2 * ∑ r : Fin n, ‖partialDeriv n r (s : ℝ) ((s + 1 : ℕ) : ℝ)
              (by push_cast; linarith) u‖ ^ 2) := add_le_add h0sq hsum_r
      _ = (Ca ^ 2 + 2 * ∑ r : Fin n, (Cd r) ^ 2) * ‖uk‖ ^ 2 +
            2 * Ca ^ 2 * ∑ r : Fin n, ‖partialDeriv n r (s : ℝ) ((s + 1 : ℕ) : ℝ)
              (by push_cast; linarith) u‖ ^ 2 := by ring
      _ ≤ (Ca ^ 2 + 2 * (∑ r : Fin n, (Cd r) ^ 2) + 2 * Ca ^ 2) * ‖uk‖ ^ 2 +
            (Ca ^ 2 + 2 * (∑ r : Fin n, (Cd r) ^ 2) + 2 * Ca ^ 2) *
              ∑ r : Fin n, ‖partialDeriv n r (s : ℝ) ((s + 1 : ℕ) : ℝ)
                (by push_cast; linarith) u‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Ca]) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Ca]) hsnn)
      _ = (Ca ^ 2 + 2 * (∑ r : Fin n, (Cd r) ^ 2) + 2 * Ca ^ 2) * ‖u‖ ^ 2 := by
            rw [← mul_add, ← hnorm_u]

/-- Exact shift equivariance `τ_j^h (M_a u) = M_{τ_j^h a} (τ_j^h u)` on `H^s(𝕋ⁿ)`. -/
theorem shiftScalarCLM_mulSmoothCLM {n : ℕ} (a : SmoothPeriodic n) (s : ℕ) (j : Fin n) (h : ℝ)
    (u : SobolevScalar n (s : ℝ)) :
    shiftScalarCLM n (s : ℝ) j h (mulSmoothCLM a s u) =
      mulSmoothCLM (shiftSmooth a j h) s (shiftScalarCLM n (s : ℝ) j h u) := by
  ext m
  have hL : (shiftScalarCLM n (s : ℝ) j h (mulSmoothCLM a s u)).coeff m =
      (shiftScalarCLM n 0 j h (mulSmoothL2 a (sobolevEmbed (Nat.cast_nonneg s) u))).coeff m := by
    rw [shiftScalarCLM_coeff, shiftScalarCLM_coeff]
    have h1 := congrArg (fun v => v.coeff m) (mulSmoothCLM_embedL2 a s u)
    rw [sobolevEmbed_coeff] at h1; rw [h1]
  have hR : (mulSmoothCLM (shiftSmooth a j h) s (shiftScalarCLM n (s : ℝ) j h u)).coeff m =
      (mulSmoothL2 (shiftSmooth a j h)
        (shiftScalarCLM n 0 j h (sobolevEmbed (Nat.cast_nonneg s) u))).coeff m := by
    have h1 := congrArg (fun v => v.coeff m)
      (mulSmoothCLM_embedL2 (shiftSmooth a j h) s (shiftScalarCLM n (s : ℝ) j h u))
    rw [sobolevEmbed_coeff] at h1; rw [h1]
    congr 2; ext r; simp [sobolevEmbed_coeff, shiftScalarCLM_coeff]
  rw [hL, hR]
  obtain ⟨M, hM, ha_bd⟩ := a.exists_bound
  have hshift_bd : ∀ x, |shiftSmooth a j h x| ≤ M := fun x => ha_bd _
  rw [mulSmoothL2_eq a M hM ha_bd, mulSmoothL2_eq (shiftSmooth a j h) M hM hshift_bd]
  let f : Lp ℝ 2 (torusMeasure n) := (torusL2Equiv n).symm (sobolevEmbed (Nat.cast_nonneg s) u)
  rw [shiftScalarCLM_L2_eq_torus j h, shiftScalarCLM_L2_eq_torus j h]
  apply congrArg (fun v => (torusL2Equiv n v).coeff m)
  apply Lp.ext
  have hm1 : AEStronglyMeasurable (periodicToTorusFun a.toFun) (torusMeasure n) :=
    (measurable_periodicToTorusFun a.continuous.measurable).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (periodicToTorusFun (shiftSmooth a j h).toFun) (torusMeasure n) :=
    (measurable_periodicToTorusFun (shiftSmooth a j h).continuous.measurable).aestronglyMeasurable
  have hpt : ∀ t : UnitAddTorus (Fin n),
      periodicToTorusFun a.toFun (t + torusShift n j h) =
        periodicToTorusFun (shiftSmooth a j h).toFun t := fun t => by
    obtain ⟨x, rfl⟩ := torusProj_surjective n t
    change periodicToTorusFun a.toFun (torusProj n (x + h • Pi.single j 1)) =
      periodicToTorusFun (shiftSmooth a j h).toFun (torusProj n x)
    rw [show periodicToTorusFun a.toFun (torusProj n (x + h • Pi.single j 1)) =
      a.toFun (x + h • Pi.single j 1) from periodicToTorusFun_apply a.periodic _,
      show periodicToTorusFun (shiftSmooth a j h).toFun (torusProj n x) =
      (shiftSmooth a j h).toFun x from periodicToTorusFun_apply (shiftSmooth a j h).periodic _]
    rfl
  have hmp := measurePreserving_add_right (torusMeasure n) (torusShift n j h)
  have hcoe1 := coeFn_shiftLp2CLM n j h (mulLp2CLM (periodicToTorusFun a.toFun) hm1 M hM
    (Filter.Eventually.of_forall fun _ => ha_bd _) f)
  have hcoe2 := hmp.quasiMeasurePreserving.ae (coeFn_mulLp2CLM (periodicToTorusFun a.toFun) hm1 M hM
    (Filter.Eventually.of_forall fun _ => ha_bd _) f)
  have hcoe3 := coeFn_mulLp2CLM (periodicToTorusFun (shiftSmooth a j h).toFun) hm2 M hM
    (Filter.Eventually.of_forall fun _ => hshift_bd _) (shiftLp2CLM n j h f)
  have hcoe4 := coeFn_shiftLp2CLM n j h f
  have hL_eq : (torusL2Equiv n).symm
      (mulL2PeriodicCLM a.toFun a.continuous.measurable M hM ha_bd
        (sobolevEmbed (Nat.cast_nonneg s) u)) =
      mulLp2CLM (periodicToTorusFun a.toFun) hm1 M hM
        (Filter.Eventually.of_forall fun _ => ha_bd _) f := by
    change (torusL2Equiv n).symm (torusL2Equiv n _) = _
    exact (torusL2Equiv n).symm_apply_apply _
  rw [hL_eq]
  filter_upwards [hcoe1, hcoe2, hcoe3, hcoe4] with t ht1 ht2 ht3 ht4
  have hsub_r : ((torusL2Equiv n).symm (torusL2Equiv n (shiftLp2CLM n j h f))) =
      shiftLp2CLM n j h f := (torusL2Equiv n).symm_apply_apply _
  change (shiftLp2CLM n j h
      (mulLp2CLM (periodicToTorusFun a.toFun) hm1 M hM
        (Filter.Eventually.of_forall fun _ => ha_bd _) f) : UnitAddTorus (Fin n) → ℝ) t =
    (mulLp2CLM (periodicToTorusFun (shiftSmooth a j h).toFun) hm2 M hM
      (Filter.Eventually.of_forall fun _ => hshift_bd _)
      ((torusL2Equiv n).symm (torusL2Equiv n (shiftLp2CLM n j h f))) :
      UnitAddTorus (Fin n) → ℝ) t
  rw [hsub_r, ht1, ht2, ht3, ht4, hpt t]

/-- Exact discrete Leibniz rule on `H^s(𝕋ⁿ)`:
`D_j^h(a · u) = a · (D_j^h u) + (D_j^h a) · (τ_j^h u)`. -/
theorem diffQuotScalarCLM_mulSmoothCLM {n : ℕ} (a : SmoothPeriodic n) (s : ℕ) (j : Fin n) (h : ℝ)
    (u : SobolevScalar n (s : ℝ)) :
    diffQuotScalarCLM n (s : ℝ) j h (mulSmoothCLM a s u) =
      mulSmoothCLM a s (diffQuotScalarCLM n (s : ℝ) j h u) +
      mulSmoothCLM (diffQuotSmooth a j h) s (shiftScalarCLM n (s : ℝ) j h u) := by
  have hsub : mulSmoothCLM (diffQuotSmooth a j h) s =
      h⁻¹ • (mulSmoothCLM (shiftSmooth a j h) s - mulSmoothCLM a s) := by
    ext v m
    have h1 := congrArg (fun w => w.coeff m) (mulSmoothCLM_embedL2 (diffQuotSmooth a j h) s v)
    have h2 := congrArg (fun w => w.coeff m) (mulSmoothCLM_embedL2 (shiftSmooth a j h) s v)
    have h3 := congrArg (fun w => w.coeff m) (mulSmoothCLM_embedL2 a s v)
    rw [sobolevEmbed_coeff] at h1 h2 h3
    rw [smul_apply, sub_apply, SobolevScalar.smul_coeff, SobolevScalar.sub_coeff, h1, h2, h3]
    obtain ⟨M, hM, ha_bd⟩ := a.exists_bound
    have hsh_bd : ∀ x, |(shiftSmooth a j h).toFun x| ≤ M := fun x => ha_bd _
    have hd_bd : ∀ x, |(diffQuotSmooth a j h).toFun x| ≤ |h|⁻¹ * (2 * M) := fun x => by
      change |h⁻¹ * ((shiftSmooth a j h).toFun x - a.toFun x)| ≤ _
      rw [abs_mul, abs_inv]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg h))
      calc |(shiftSmooth a j h).toFun x - a.toFun x|
          ≤ |(shiftSmooth a j h).toFun x| + |a.toFun x| := abs_sub _ _
        _ ≤ M + M := add_le_add (hsh_bd x) (ha_bd x)
        _ = 2 * M := by ring
    rw [mulSmoothL2_eq a M hM ha_bd, mulSmoothL2_eq (shiftSmooth a j h) M hM hsh_bd,
      mulSmoothL2_eq (diffQuotSmooth a j h) (|h|⁻¹ * (2 * M)) (by positivity) hd_bd]
    let f := (torusL2Equiv n).symm (sobolevEmbed (Nat.cast_nonneg s) v)
    have heq : mulL2PeriodicCLM (diffQuotSmooth a j h).toFun
        (diffQuotSmooth a j h).continuous.measurable
        (|h|⁻¹ * (2 * M)) (by positivity) hd_bd (sobolevEmbed (Nat.cast_nonneg s) v) =
      h⁻¹ • (mulL2PeriodicCLM (shiftSmooth a j h).toFun
          (shiftSmooth a j h).continuous.measurable
          M hM hsh_bd (sobolevEmbed (Nat.cast_nonneg s) v) -
        mulL2PeriodicCLM a.toFun a.continuous.measurable M hM ha_bd
          (sobolevEmbed (Nat.cast_nonneg s) v)) := by
      have hm_d : AEStronglyMeasurable (periodicToTorusFun (diffQuotSmooth a j h).toFun)
          (torusMeasure n) :=
        (measurable_periodicToTorusFun
          (diffQuotSmooth a j h).continuous.measurable).aestronglyMeasurable
      have hm_s : AEStronglyMeasurable (periodicToTorusFun (shiftSmooth a j h).toFun)
          (torusMeasure n) :=
        (measurable_periodicToTorusFun
          (shiftSmooth a j h).continuous.measurable).aestronglyMeasurable
      have hm_a : AEStronglyMeasurable (periodicToTorusFun a.toFun) (torusMeasure n) :=
        (measurable_periodicToTorusFun a.continuous.measurable).aestronglyMeasurable
      let Md := mulLp2CLM (periodicToTorusFun (diffQuotSmooth a j h).toFun) hm_d
        (|h|⁻¹ * (2 * M)) (by positivity) (Filter.Eventually.of_forall fun _ => hd_bd _)
      let Ms := mulLp2CLM (periodicToTorusFun (shiftSmooth a j h).toFun) hm_s
        M hM (Filter.Eventually.of_forall fun _ => hsh_bd _)
      let Ma := mulLp2CLM (periodicToTorusFun a.toFun) hm_a
        M hM (Filter.Eventually.of_forall fun _ => ha_bd _)
      change torusL2Equiv n (Md f) = h⁻¹ • (torusL2Equiv n (Ms f) - torusL2Equiv n (Ma f))
      rw [← map_sub, ← map_smul]; congr 1
      apply Lp.ext
      filter_upwards [coeFn_mulLp2CLM (periodicToTorusFun (diffQuotSmooth a j h).toFun) hm_d
          (|h|⁻¹ * (2 * M)) (by positivity) (Filter.Eventually.of_forall fun _ => hd_bd _) f,
        coeFn_mulLp2CLM (periodicToTorusFun (shiftSmooth a j h).toFun) hm_s
          M hM (Filter.Eventually.of_forall fun _ => hsh_bd _) f,
        coeFn_mulLp2CLM (periodicToTorusFun a.toFun) hm_a
          M hM (Filter.Eventually.of_forall fun _ => ha_bd _) f,
        Lp.coeFn_sub (Ms f) (Ma f),
        Lp.coeFn_smul h⁻¹ (Ms f - Ma f)]
        with t h1 h2 h3 h4 h5
      change (Md f : UnitAddTorus (Fin n) → ℝ) t =
        (h⁻¹ • (Ms f - Ma f) : Lp ℝ 2 (torusMeasure n)) t
      rw [h5, Pi.smul_apply, h4, Pi.sub_apply, h1, h2, h3, smul_eq_mul]
      dsimp only [periodicToTorusFun, diffQuotSmooth, SmoothPeriodic.smul_apply,
        SmoothPeriodic.sub_apply]
      ring
    have hc := congrArg (fun w => w.coeff m) heq
    simpa only [SobolevScalar.smul_coeff, SobolevScalar.sub_coeff] using hc
  rw [hsub, smul_apply, sub_apply, diffQuotScalarCLM, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    map_smul, map_sub, shiftScalarCLM_mulSmoothCLM, smul_sub, ← smul_add,
    show (mulSmoothCLM a s (shiftScalarCLM n (s : ℝ) j h u) - mulSmoothCLM a s u) +
      (mulSmoothCLM (shiftSmooth a j h) s (shiftScalarCLM n (s : ℝ) j h u) -
        mulSmoothCLM a s (shiftScalarCLM n (s : ℝ) j h u)) =
      mulSmoothCLM (shiftSmooth a j h) s (shiftScalarCLM n (s : ℝ) j h u) - mulSmoothCLM a s u
      by abel,
    smul_sub]

/-- Uniform-in-`h` `H^s` operator-norm bound for a smooth matrix difference quotient. -/
theorem matMulSmoothDiffQuot_bound {n k : ℕ}
    (A : FormIdx n k → FormIdx n k → SmoothPeriodic n) (j : Fin n) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), h ≠ 0 → ∀ ω : SobolevForm n k (s : ℝ),
      ‖matMulSmoothFormCLM (fun I J => diffQuotSmooth (A I J) j h) s ω‖ ≤ C * ‖ω‖ := by
  have hentry : ∀ p : FormIdx n k × FormIdx n k, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : ℝ), h ≠ 0 → ∀ u : SobolevScalar n (s : ℝ),
        ‖mulSmoothCLM (diffQuotSmooth (A p.1 p.2) j h) s u‖ ≤ C * ‖u‖ :=
    fun p => mulSmoothCLM_diffQuotSmooth_bound s (A p.1 p.2) j
  choose Cij hCij_nn hCij using hentry
  let C : ℝ := ∑ I : FormIdx n k, ∑ J : FormIdx n k, Cij (I, J)
  refine ⟨C, Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => hCij_nn (I, J),
    fun h hh ω => ?_⟩
  unfold matMulSmoothFormCLM
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  calc ‖∑ I : FormIdx n k, ∑ J : FormIdx n k,
          formCoordEmb n k (s : ℝ) I
            (mulSmoothCLM (diffQuotSmooth (A I J) j h) s (formCoordProj n k (s : ℝ) J ω))‖
      ≤ ∑ I : FormIdx n k, ∑ J : FormIdx n k,
          ‖formCoordEmb n k (s : ℝ) I
            (mulSmoothCLM (diffQuotSmooth (A I J) j h) s (formCoordProj n k (s : ℝ) J ω))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ I : FormIdx n k, ∑ J : FormIdx n k, Cij (I, J) * ‖ω‖ :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => by
          have he : ‖formCoordEmb n k (s : ℝ) I
              (mulSmoothCLM (diffQuotSmooth (A I J) j h) s (formCoordProj n k (s : ℝ) J ω))‖ ≤
              ‖mulSmoothCLM (diffQuotSmooth (A I J) j h) s (ω.ofLp J)‖ :=
            ((formCoordEmb n k (s : ℝ) I).le_opNorm _).trans (by
              have h1 := formCoordEmb_norm_le n k (s : ℝ) I
              have hp : formCoordProj n k (s : ℝ) J ω = ω.ofLp J := rfl
              rw [hp]
              simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          exact he.trans ((hCij (I, J) h hh (ω.ofLp J)).trans
            (mul_le_mul_of_nonneg_left (sobolevForm_coord_norm_le ω J) (hCij_nn (I, J))))
    _ = C * ‖ω‖ := by
        simp only [C, Finset.sum_mul]

/-- Exact discrete Leibniz rule for smooth matrix multipliers on `H^s(𝕋ⁿ; Λ^k)`. -/
theorem diffQuotFormCLM_matMulSmooth {n k : ℕ}
    (A : FormIdx n k → FormIdx n k → SmoothPeriodic n) (s : ℕ) (j : Fin n) (h : ℝ)
    (ω : SobolevForm n k (s : ℝ)) :
    diffQuotFormCLM n k (s : ℝ) j h (matMulSmoothFormCLM A s ω) =
      matMulSmoothFormCLM A s (diffQuotFormCLM n k (s : ℝ) j h ω) +
      matMulSmoothFormCLM (fun I J => diffQuotSmooth (A I J) j h) s
        (shiftFormCLM n k (s : ℝ) j h ω) := by
  apply WithLp.ofLp_injective 2; funext I
  rw [WithLp.ofLp_add, Pi.add_apply, matMulSmoothFormCLM_coord, matMulSmoothFormCLM_coord]
  change diffQuotScalarCLM n (s : ℝ) j h ((matMulSmoothFormCLM A s ω).ofLp I) = _
  rw [matMulSmoothFormCLM_coord, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ => diffQuotScalarCLM_mulSmoothCLM (A I J) s j h (ω.ofLp J)

/-! ### Part 5: Discrete-to-Sobolev limit lemma -/

private theorem diffQuot_mult_tendsto (m_j : ℤ) :
    Tendsto (fun r : ℕ =>
      (((1 / (r + 1 : ℝ))⁻¹ : ℝ) : ℂ) *
        (Complex.exp (((2 * Real.pi * (m_j : ℝ) * (1 / (r + 1 : ℝ)) : ℝ) : ℂ) * Complex.I) - 1))
      atTop (𝓝 (((2 * Real.pi * (m_j : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  have hd : HasDerivAt
      (fun t : ℝ => Complex.exp (((2 * Real.pi * (m_j : ℝ) * t : ℝ) : ℂ) * Complex.I))
      (((2 * Real.pi * (m_j : ℝ) : ℝ) : ℂ) * Complex.I) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => ((2 * Real.pi * (m_j : ℝ) * t : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi * (m_j : ℝ) : ℝ) : ℂ) * Complex.I) 0 := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * (m_j : ℝ))).ofReal_comp.mul_const
          Complex.I)
    have h1 := (Complex.hasDerivAt_exp (((2 * Real.pi * (m_j : ℝ) * 0 : ℝ) : ℂ) * Complex.I)).comp
      0 hlin
    exact h1.congr_deriv (by simp)
  have hslope := hd.tendsto_slope_zero
  have hinv0 : Tendsto (fun r : ℕ => (1 / (r + 1 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    exact h.congr fun r => (one_div _).symm
  have hinv : Tendsto (fun r : ℕ => (1 / (r + 1 : ℝ))) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv0
      (Filter.Eventually.of_forall fun r => ne_of_gt (by positivity : (0 : ℝ) < 1 / (r + 1 : ℝ)))
  have hcomp := hslope.comp hinv
  refine hcomp.congr fun r => ?_
  simp only [Function.comp_def, Complex.real_smul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, zero_add, zero_mul]

/-- **Discrete-to-Sobolev limit lemma**: uniform-in-`h` `H^s` bounds on forward difference
quotients `D_j^{1/(r+1)} ω` promote `ω` to `H^{s+1}` with the exact quadratic norm estimate. -/
theorem sobolev_succ_of_diffQuot_bound {n k s : ℕ} (ω : SobolevForm n k (s : ℝ))
    (B : ℝ) (_hB : 0 ≤ B)
    (hbd : ∀ (r : ℕ) (j : Fin n),
      ‖diffQuotFormCLM n k (s : ℝ) j (1 / (r + 1 : ℝ)) ω‖ ≤ B) :
    ∃ ω' : SobolevForm n k ((s + 1 : ℕ) : ℝ),
      flatFormEmbed n k (by push_cast; linarith : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω' = ω ∧
      ‖ω'‖ ^ 2 ≤ ‖ω‖ ^ 2 + (n : ℝ) * B ^ 2 := by
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := Nat.cast_succ s
  have hfin_all : ∀ S : Finset (Freq n),
      ∑ I : FormIdx n k, ∑ ξ ∈ S,
        (sobolevWeight ((s + 1 : ℕ) : ℝ) ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2 ≤
      ‖ω‖ ^ 2 + (n : ℝ) * B ^ 2 := fun S => by
    have hsplit : ∀ I : FormIdx n k, ∀ ξ : Freq n,
        (sobolevWeight ((s + 1 : ℕ) : ℝ) ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2 =
        (sobolevWeight (s : ℝ) ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2 +
          ∑ j : Fin n, (sobolevWeight (s : ℝ) ξ) ^ 2 *
            ‖((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff ξ‖ ^ 2 :=
      fun I ξ => by
        rw [sobolevWeight_sq, hcast, Real.rpow_add (freqBracketSq_pos ξ), Real.rpow_one,
          ← sobolevWeight_sq, freqBracketSq, freqNormSq]
        have hj : ∑ j : Fin n, (sobolevWeight (s : ℝ) ξ) ^ 2 *
            ‖((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff ξ‖ ^ 2 =
          (sobolevWeight (s : ℝ) ξ) ^ 2 * ((2 * Real.pi) ^ 2 * ∑ j : Fin n, (ξ j : ℝ) ^ 2) *
            ‖(ω.ofLp I).coeff ξ‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs]; ring
        rw [hj]; ring
    have hgrad_le : ∑ I : FormIdx n k, ∑ ξ ∈ S, ∑ j : Fin n,
        (sobolevWeight (s : ℝ) ξ) ^ 2 *
          ‖((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff ξ‖ ^ 2 ≤
        (n : ℝ) * B ^ 2 := by
      have htend_ξ : ∀ (I : FormIdx n k) (j : Fin n) (ξ : Freq n),
          Tendsto (fun r : ℕ => (sobolevWeight (s : ℝ) ξ) ^ 2 *
            ‖((diffQuotFormCLM n k (s : ℝ) j (1 / (r + 1 : ℝ)) ω).ofLp I).coeff ξ‖ ^ 2)
          atTop (𝓝 ((sobolevWeight (s : ℝ) ξ) ^ 2 *
            ‖((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff ξ‖ ^ 2)) :=
        fun I j ξ => by
          have hc := (diffQuot_mult_tendsto (ξ j)).mul_const ((ω.ofLp I).coeff ξ)
          simpa only [diffQuotFormCLM_coeff] using
            ((hc.norm).pow 2).const_mul ((sobolevWeight (s : ℝ) ξ) ^ 2)
      have htend_sum : ∀ {ι : Type} (T : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ),
          (∀ i ∈ T, Tendsto (f i) atTop (𝓝 (L i))) →
          Tendsto (fun r => ∑ i ∈ T, f i r) atTop (𝓝 (∑ i ∈ T, L i)) := fun T f L hf => by
        classical
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a T)).add
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have htend_all : Tendsto (fun r : ℕ =>
          ∑ j : Fin n, ∑ I : FormIdx n k, ∑ ξ ∈ S, (sobolevWeight (s : ℝ) ξ) ^ 2 *
            ‖((diffQuotFormCLM n k (s : ℝ) j (1 / (r + 1 : ℝ)) ω).ofLp I).coeff ξ‖ ^ 2)
          atTop (𝓝 (∑ j : Fin n, ∑ I : FormIdx n k, ∑ ξ ∈ S, (sobolevWeight (s : ℝ) ξ) ^ 2 *
            ‖((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff ξ‖ ^ 2)) :=
        htend_sum Finset.univ _ _ fun j _ =>
          htend_sum Finset.univ _ _ fun I _ =>
            htend_sum S _ _ fun ξ _ => htend_ξ I j ξ
      have hle_j := le_of_tendsto htend_all (Filter.Eventually.of_forall fun r => by
        calc ∑ j : Fin n, ∑ I : FormIdx n k, ∑ ξ ∈ S, (sobolevWeight (s : ℝ) ξ) ^ 2 *
              ‖((diffQuotFormCLM n k (s : ℝ) j (1 / (r + 1 : ℝ)) ω).ofLp I).coeff ξ‖ ^ 2
            ≤ ∑ j : Fin n, ‖diffQuotFormCLM n k (s : ℝ) j (1 / (r + 1 : ℝ)) ω‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [sobolevForm_norm_sq_eq_sum]
              refine Finset.sum_le_sum fun I _ => ?_
              rw [SobolevScalar.norm_sq_eq_tsum]
              exact ((diffQuotFormCLM n k (s : ℝ) j (1 / (r + 1 : ℝ)) ω).ofLp I)
                |>.summable_weighted_norm_sq.sum_le_tsum S (fun _ _ => by positivity)
          _ ≤ ∑ _j : Fin n, B ^ 2 := Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hbd r j) 2
          _ = (n : ℝ) * B ^ 2 := by simp [Finset.sum_const])
      have hcomm : ∑ I : FormIdx n k, ∑ ξ ∈ S, ∑ j : Fin n,
          (sobolevWeight (s : ℝ) ξ) ^ 2 *
            ‖((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff ξ‖ ^ 2 =
        ∑ j : Fin n, ∑ I : FormIdx n k, ∑ ξ ∈ S, (sobolevWeight (s : ℝ) ξ) ^ 2 *
          ‖((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff ξ‖ ^ 2 := by
        simp_rw [Finset.sum_comm (s := S) (t := Finset.univ)]
        rw [Finset.sum_comm]
      rw [hcomm]; exact hle_j
    have h0_le : ∑ I : FormIdx n k, ∑ ξ ∈ S,
        (sobolevWeight (s : ℝ) ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2 ≤ ‖ω‖ ^ 2 := by
      rw [sobolevForm_norm_sq_eq_sum]
      refine Finset.sum_le_sum fun I _ => ?_
      rw [SobolevScalar.norm_sq_eq_tsum]
      exact (ω.ofLp I).summable_weighted_norm_sq.sum_le_tsum S (fun _ _ => by positivity)
    simp_rw [hsplit, Finset.sum_add_distrib]
    exact add_le_add h0_le hgrad_le
  have hmem_I : ∀ I : FormIdx n k,
      Memℓp (fun ξ => (sobolevWeight ((s + 1 : ℕ) : ℝ) ξ : ℂ) * (ω.ofLp I).coeff ξ) 2 :=
    fun I => by
      refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
      have hterm : ∀ ξ : Freq n,
          ‖(sobolevWeight ((s + 1 : ℕ) : ℝ) ξ : ℂ) * (ω.ofLp I).coeff ξ‖ ^ (2 : ℝ≥0∞).toReal =
          (sobolevWeight ((s + 1 : ℕ) : ℝ) ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2 := fun ξ => by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sobolevWeight_pos _ ξ).le, mul_pow]
      simp_rw [hterm]
      exact summable_of_sum_le (fun _ => by positivity) fun S =>
        (Finset.single_le_sum (f := fun I' => ∑ ξ ∈ S,
          (sobolevWeight ((s + 1 : ℕ) : ℝ) ξ) ^ 2 * ‖(ω.ofLp I').coeff ξ‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ I)).trans
          (hfin_all S)
  let ω' : SobolevForm n k ((s + 1 : ℕ) : ℝ) :=
    WithLp.toLp 2 fun I => ⟨(ω.ofLp I).coeff, (ω.ofLp I).herm, hmem_I I⟩
  refine ⟨ω', ?_, ?_⟩
  · apply WithLp.ofLp_injective 2; funext I; ext ξ
    rw [flatFormEmbed_apply, sobolevEmbed_coeff]
  · rw [sobolevForm_norm_sq_eq_sum]
    simp_rw [SobolevScalar.norm_sq_eq_tsum]
    have hs_I : ∀ I : FormIdx n k, Summable (fun ξ : Freq n =>
        (sobolevWeight ((s + 1 : ℕ) : ℝ) ξ) ^ 2 * ‖(ω'.ofLp I).coeff ξ‖ ^ 2) :=
      fun I => (ω'.ofLp I).summable_weighted_norm_sq
    rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun I _ => hs_I I)]
    refine (summable_sum fun I _ => hs_I I).tsum_le_of_sum_le fun S => ?_
    rw [Finset.sum_comm]
    exact hfin_all S


end BotgeAnalysis2Lean.Curved
