/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.CurvedKahlerZeroOrder

/-!
# Smooth Kähler metrics, matrix multipliers, and compound derivatives

Builds the smooth analytic operator layer for curved Kähler Hodge theory on `𝕋^{2m}`:

* `SmoothKahlerMetric`: smooth periodic Hermitian metric with closed Kähler 2-form `dω_g = 0`.
* `smoothMatOp`, `smoothPartialDerivForm`, and complexified wrappers `cSmoothMatOp`,
  `cSmoothPartialDeriv` on `AllSobolevForm` and `ComplexSmoothForm`, with exact algebra,
  adjointness, and Leibniz rules.
* `hasDerivAt_compoundMatrix_at_one`, `hasDerivAt_det_at_one` (Jacobi's formula), and
  `metricWeightSmooth_partialDeriv`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap MeasureTheory

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part 1: Smooth Kähler metrics -/

/-- A smooth `ℤ^{2m}`-periodic uniformly elliptic Hermitian metric with closed Kähler form. -/
structure SmoothKahlerMetric (m : ℕ) extends SmoothMetric (2 * m) where
  /-- Pointwise `J0`-compatibility `J0ᵀ g(x) J0 = g(x)`. -/
  hermitian : ∀ x : Fin (2 * m) → ℝ, IsHermitianMatrix (g x)
  /-- Closedness `dω_g = 0` in cyclic coordinate form. -/
  kahler_closed : ∀ (x : Fin (2 * m) → ℝ) (i j k : Fin (2 * m)),
    let dA : Fin (2 * m) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
      fun r a b => fderiv ℝ (fun y => g y a b) x (Pi.single r 1)
    ((J0 m)ᵀ * dA i) j k + ((J0 m)ᵀ * dA j) k i + ((J0 m)ᵀ * dA k) i j = 0

/-- Partial derivative matrix `∂_r g(x)`. -/
def SmoothKahlerMetric.dA {m : ℕ} (g : SmoothKahlerMetric m)
    (x : Fin (2 * m) → ℝ) (r : Fin (2 * m)) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun a b => fderiv ℝ (fun y => g.g y a b) x (Pi.single r 1)

theorem SmoothKahlerMetric.dA_isHermitian {m : ℕ} (g : SmoothKahlerMetric m)
    (x : Fin (2 * m) → ℝ) (r : Fin (2 * m)) :
    (g.dA x r).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext a b
  have hsym : (fun y => g.g y b a) = fun y => g.g y a b := funext fun y => by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] using
      congrFun (congrFun (g.symm y).eq a) b
  change fderiv ℝ (fun y => g.g y b a) x (Pi.single r 1) =
    fderiv ℝ (fun y => g.g y a b) x (Pi.single r 1)
  rw [hsym]

theorem SmoothKahlerMetric.dA_hermitian {m : ℕ} (g : SmoothKahlerMetric m)
    (x : Fin (2 * m) → ℝ) (r : Fin (2 * m)) :
    IsHermitianMatrix (g.dA x r) := by
  rw [IsHermitianMatrix]
  ext a b
  have hdiff : ∀ p q : Fin (2 * m),
      DifferentiableAt ℝ (fun y => g.g y p q) x := fun p q =>
    (g.smooth p q).differentiable (by simp) |>.differentiableAt
  have hlin : ∀ (i j : Fin (2 * m)),
      fderiv ℝ (fun y => ((J0 m)ᵀ * g.g y * J0 m) i j) x (Pi.single r 1) =
        ((J0 m)ᵀ * g.dA x r * J0 m) i j := fun i j => by
    have heq : (fun y => ((J0 m)ᵀ * g.g y * J0 m) i j) =
        fun y => ∑ p : Fin (2 * m), ∑ q : Fin (2 * m),
          ((J0 m)ᵀ i p * J0 m q j) * g.g y p q := funext fun y => by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
    rw [heq]
    have hfd : HasFDerivAt
        (fun y => ∑ p : Fin (2 * m), ∑ q : Fin (2 * m),
          ((J0 m)ᵀ i p * J0 m q j) * g.g y p q)
        (∑ p : Fin (2 * m), ∑ q : Fin (2 * m),
          ((J0 m)ᵀ i p * J0 m q j) • fderiv ℝ (fun y => g.g y p q) x) x :=
      HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun q _ =>
        (hdiff p q).hasFDerivAt.const_mul _
    rw [hfd.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
      dsimp only [SmoothKahlerMetric.dA]; ring
  have hconst : (fun y => ((J0 m)ᵀ * g.g y * J0 m) a b) = fun y => g.g y a b :=
    funext fun y => congrFun (congrFun (g.hermitian y) a) b
  rw [← hlin a b, hconst]; rfl

/-! ### Part 2: Smooth periodic matrix operators and partial derivatives -/

/-- Constant smooth periodic function. -/
def constSmoothPeriodic (n : ℕ) (c : ℝ) : SmoothPeriodic n :=
  c • (1 : SmoothPeriodic n)

@[simp] theorem constSmoothPeriodic_apply (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    constSmoothPeriodic n c x = c := by
  simp [constSmoothPeriodic]

/-- Rectangular smooth periodic matrix multiplier on `AllSobolevForm`. -/
def smoothMatOp {n k₁ k₂ : ℕ} (M : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n) :
    AllSobolevForm n k₁ →ₗ[ℝ] AllSobolevForm n k₂ where
  toFun ω I :=
    { atLevel := fun s =>
        let lvl : ℕ := Nat.ceil (max s 0)
        sobolevEmbed ((le_max_left s 0).trans (Nat.le_ceil _))
          (∑ J : FormIdx n k₁, mulSmoothCLM (M I J) lvl ((ω J).atLevel (lvl : ℝ)))
      compat := fun {s t} hst => by
        ext ξ
        let ls : ℕ := Nat.ceil (max s 0)
        let lt : ℕ := Nat.ceil (max t 0)
        have hle : ls ≤ lt := Nat.ceil_mono (max_le_max hst le_rfl)
        simp only [sobolevEmbed_coeff, scalarSumCoeff]
        refine Finset.sum_congr rfl fun J _ => ?_
        have h1 := congrArg (fun u => u.coeff ξ)
          (mulSmoothCLM_embedL2 (M I J) lt ((ω J).atLevel (lt : ℝ)))
        have h2 := congrArg (fun u => u.coeff ξ)
          (mulSmoothCLM_embedL2 (M I J) ls ((ω J).atLevel (ls : ℝ)))
        rw [sobolevEmbed_coeff] at h1 h2
        have harg : sobolevEmbed (Nat.cast_nonneg lt) ((ω J).atLevel (lt : ℝ)) =
            sobolevEmbed (Nat.cast_nonneg ls) ((ω J).atLevel (ls : ℝ)) := by
          ext ζ; simp only [sobolevEmbed_coeff]
          exact allSobolevForm_coeff_eq ω J _ _ ζ
        rw [h1, h2, harg] }
  map_add' ω η := by
    funext I; ext s ξ
    simp only [sobolevEmbed_coeff, scalarSumCoeff]
    change ∑ J, (mulSmoothCLM (M I J) (Nat.ceil (max s 0))
        ((ω J).atLevel (Nat.ceil (max s 0) : ℝ) +
          (η J).atLevel (Nat.ceil (max s 0) : ℝ))).coeff ξ =
      (sobolevEmbed ((le_max_left s 0).trans (Nat.le_ceil _))
        (∑ J, mulSmoothCLM (M I J) (Nat.ceil (max s 0))
          ((ω J).atLevel (Nat.ceil (max s 0) : ℝ)))).coeff ξ +
      (sobolevEmbed ((le_max_left s 0).trans (Nat.le_ceil _))
        (∑ J, mulSmoothCLM (M I J) (Nat.ceil (max s 0))
          ((η J).atLevel (Nat.ceil (max s 0) : ℝ)))).coeff ξ
    rw [sobolevEmbed_coeff, sobolevEmbed_coeff, scalarSumCoeff, scalarSumCoeff,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => by rw [map_add, SobolevScalar.add_coeff]
  map_smul' r ω := by
    funext I; ext s ξ
    simp only [sobolevEmbed_coeff, scalarSumCoeff, RingHom.id_apply]
    change ∑ J, (mulSmoothCLM (M I J) (Nat.ceil (max s 0))
        (r • (ω J).atLevel (Nat.ceil (max s 0) : ℝ))).coeff ξ =
      (r : ℂ) * (sobolevEmbed ((le_max_left s 0).trans (Nat.le_ceil _))
        (∑ J, mulSmoothCLM (M I J) (Nat.ceil (max s 0))
          ((ω J).atLevel (Nat.ceil (max s 0) : ℝ)))).coeff ξ
    rw [sobolevEmbed_coeff, scalarSumCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by
      rw [map_smul, SobolevScalar.smul_coeff]

theorem smoothMatOp_toL2 {n k₁ k₂ : ℕ} (M : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n)
    (ω : AllSobolevForm n k₁) (I : FormIdx n k₂) :
    (allSobolevFormToL2 (smoothMatOp M ω)).ofLp I =
      ∑ J : FormIdx n k₁, mulSmoothL2 (M I J) ((allSobolevFormToL2 ω).ofLp J) := by
  ext ξ
  rw [allSobolevFormToL2_coeff, scalarSumCoeff]
  change (sobolevEmbed _ (∑ J, mulSmoothCLM (M I J) (Nat.ceil (max (0 : ℝ) 0))
    ((ω J).atLevel ((Nat.ceil (max (0 : ℝ) 0) : ℕ) : ℝ)))).coeff ξ = _
  rw [sobolevEmbed_coeff, scalarSumCoeff]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 := congrArg (fun u => u.coeff ξ)
    (mulSmoothCLM_embedL2 (M I J) (Nat.ceil (max (0 : ℝ) 0)) ((ω J).atLevel _))
  rw [sobolevEmbed_coeff] at h1
  rw [h1]
  congr 2; ext ζ
  rw [sobolevEmbed_coeff, allSobolevFormToL2_coeff]
  exact allSobolevForm_coeff_eq ω J _ _ ζ

theorem mulSmoothL2_ae_eq {n : ℕ} (a : SmoothPeriodic n) (u : SobolevScalar n 0) :
    ((torusL2Equiv n).symm (mulSmoothL2 a u) : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
      fun t => periodicToTorusFun a.toFun t *
        ((torusL2Equiv n).symm u : UnitAddTorus (Fin n) → ℝ) t := by
  obtain ⟨M, hM, ha_bd⟩ := a.exists_bound
  rw [mulSmoothL2_eq a M hM ha_bd]
  let ha_tm : AEStronglyMeasurable (periodicToTorusFun a.toFun) (torusMeasure n) :=
    (measurable_periodicToTorusFun a.continuous.measurable).aestronglyMeasurable
  have heq : (torusL2Equiv n).symm
      (mulL2PeriodicCLM a.toFun a.continuous.measurable M hM ha_bd u) =
      mulLp2CLM (periodicToTorusFun a.toFun) ha_tm M hM
        (Filter.Eventually.of_forall fun _ => ha_bd _) ((torusL2Equiv n).symm u) := by
    change (torusL2Equiv n).symm (torusL2Equiv n
      (mulLp2CLM (periodicToTorusFun a.toFun) ha_tm M hM
        (Filter.Eventually.of_forall fun _ => ha_bd _) ((torusL2Equiv n).symm u))) = _
    exact (torusL2Equiv n).symm_apply_apply _
  rw [heq]
  exact coeFn_mulLp2CLM (periodicToTorusFun a.toFun) ha_tm M hM
    (Filter.Eventually.of_forall fun _ => ha_bd _) ((torusL2Equiv n).symm u)

theorem smoothMatOp_congr {n k₁ k₂ : ℕ}
    {M N : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n}
    (h : ∀ I J x, M I J x = N I J x) :
    smoothMatOp M = smoothMatOp N := by
  refine LinearMap.ext fun ω => allSobolevFormToL2_injective ?_
  apply WithLp.ofLp_injective 2; funext I
  rw [smoothMatOp_toL2, smoothMatOp_toL2]
  refine Finset.sum_congr rfl fun J _ => ?_
  have heq : M I J = N I J := by
    cases hM : M I J; cases hN : N I J
    congr; funext x; have := h I J x; rw [hM, hN] at this; exact this
  rw [heq]

theorem smoothMatOp_zero {n k₁ k₂ : ℕ} :
    smoothMatOp (fun (_ : FormIdx n k₂) (_ : FormIdx n k₁) => (0 : SmoothPeriodic n)) = 0 := by
  refine LinearMap.ext fun ω => allSobolevFormToL2_injective ?_
  apply WithLp.ofLp_injective 2; funext I
  rw [smoothMatOp_toL2, LinearMap.zero_apply, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun J _ => ?_
  apply (torusL2Equiv n).symm.injective; apply Lp.ext
  filter_upwards [mulSmoothL2_ae_eq (0 : SmoothPeriodic n) ((allSobolevFormToL2 ω).ofLp J),
    Lp.coeFn_zero ℝ 2 (torusMeasure n)] with t ht hz
  rw [ht, map_zero, hz, Pi.zero_apply]
  simp [periodicToTorusFun]

theorem smoothMatOp_add {n k₁ k₂ : ℕ}
    (M N : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n) :
    smoothMatOp (fun I J => M I J + N I J) = smoothMatOp M + smoothMatOp N := by
  refine LinearMap.ext fun ω => allSobolevFormToL2_injective ?_
  apply WithLp.ofLp_injective 2; funext I
  rw [smoothMatOp_toL2, LinearMap.add_apply, map_add, WithLp.ofLp_add, Pi.add_apply,
    smoothMatOp_toL2, smoothMatOp_toL2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  apply (torusL2Equiv n).symm.injective; apply Lp.ext
  let u := (allSobolevFormToL2 ω).ofLp J
  filter_upwards [mulSmoothL2_ae_eq (M I J + N I J) u,
    mulSmoothL2_ae_eq (M I J) u, mulSmoothL2_ae_eq (N I J) u,
    Lp.coeFn_add ((torusL2Equiv n).symm (mulSmoothL2 (M I J) u))
      ((torusL2Equiv n).symm (mulSmoothL2 (N I J) u))] with t hmn hm hn hadd
  rw [map_add, hadd, Pi.add_apply, hmn, hm, hn]
  have hp : periodicToTorusFun (M I J + N I J).toFun t =
      periodicToTorusFun (M I J).toFun t + periodicToTorusFun (N I J).toFun t := rfl
  rw [hp, add_mul]

theorem smoothMatOp_smul {n k₁ k₂ : ℕ} (r : ℝ)
    (M : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n) :
    smoothMatOp (fun I J => r • M I J) = r • smoothMatOp M := by
  refine LinearMap.ext fun ω => allSobolevFormToL2_injective ?_
  apply WithLp.ofLp_injective 2; funext I
  rw [smoothMatOp_toL2, LinearMap.smul_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smoothMatOp_toL2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  apply (torusL2Equiv n).symm.injective; apply Lp.ext
  let u := (allSobolevFormToL2 ω).ofLp J
  filter_upwards [mulSmoothL2_ae_eq (r • M I J) u, mulSmoothL2_ae_eq (M I J) u,
    Lp.coeFn_smul r ((torusL2Equiv n).symm (mulSmoothL2 (M I J) u))] with t hrm hm hsm
  rw [map_smul, hsm, Pi.smul_apply, smul_eq_mul, hrm, hm]
  have hp : periodicToTorusFun (r • M I J).toFun t = r * periodicToTorusFun (M I J).toFun t := rfl
  rw [hp, mul_assoc]

theorem smoothMatOp_comp {n k₁ k₂ k₃ : ℕ}
    (M : FormIdx n k₃ → FormIdx n k₂ → SmoothPeriodic n)
    (N : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n) :
    (smoothMatOp M).comp (smoothMatOp N) =
      smoothMatOp (fun I J => ∑ L : FormIdx n k₂, M I L * N L J) := by
  refine LinearMap.ext fun ω => allSobolevFormToL2_injective ?_
  apply WithLp.ofLp_injective 2; funext I
  rw [LinearMap.comp_apply, smoothMatOp_toL2, smoothMatOp_toL2]
  have hl : ∀ L : FormIdx n k₂,
      mulSmoothL2 (M I L) ((allSobolevFormToL2 (smoothMatOp N ω)).ofLp L) =
        ∑ J : FormIdx n k₁, mulSmoothL2 (M I L * N L J) ((allSobolevFormToL2 ω).ofLp J) := by
    intro L
    rw [smoothMatOp_toL2, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    apply (torusL2Equiv n).symm.injective; apply Lp.ext
    let u := (allSobolevFormToL2 ω).ofLp J
    filter_upwards [mulSmoothL2_ae_eq (M I L) (mulSmoothL2 (N L J) u),
      mulSmoothL2_ae_eq (N L J) u, mulSmoothL2_ae_eq (M I L * N L J) u] with t h1 h2 h3
    rw [h1, h2, h3]
    have hp : periodicToTorusFun (M I L * N L J).toFun t =
        periodicToTorusFun (M I L).toFun t * periodicToTorusFun (N L J).toFun t := rfl
    rw [hp, mul_assoc]
  simp_rw [hl]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  apply (torusL2Equiv n).symm.injective; apply Lp.ext
  let u := (allSobolevFormToL2 ω).ofLp J
  have hsum : ∀ (S : Finset (FormIdx n k₂)),
      ((torusL2Equiv n).symm (∑ L ∈ S, mulSmoothL2 (M I L * N L J) u) :
        UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
      ((torusL2Equiv n).symm (mulSmoothL2 (∑ L ∈ S, M I L * N L J) u) :
        UnitAddTorus (Fin n) → ℝ) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty =>
      filter_upwards [mulSmoothL2_ae_eq (0 : SmoothPeriodic n) u,
        Lp.coeFn_zero ℝ 2 (torusMeasure n)] with t ht hz
      rw [Finset.sum_empty, Finset.sum_empty, map_zero, hz, ht]; simp [periodicToTorusFun]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add]
      filter_upwards [Lp.coeFn_add ((torusL2Equiv n).symm (mulSmoothL2 (M I a * N a J) u))
          ((torusL2Equiv n).symm (∑ L ∈ S, mulSmoothL2 (M I L * N L J) u)),
        ih, mulSmoothL2_ae_eq (M I a * N a J) u,
        mulSmoothL2_ae_eq (∑ L ∈ S, M I L * N L J) u,
        mulSmoothL2_ae_eq (M I a * N a J + ∑ L ∈ S, M I L * N L J) u] with t hadd hih h1 h2 h3
      rw [hadd, Pi.add_apply, hih, h1, h2, h3]
      have hp : periodicToTorusFun (M I a * N a J + ∑ L ∈ S, M I L * N L J).toFun t =
          periodicToTorusFun (M I a * N a J).toFun t +
            periodicToTorusFun (∑ L ∈ S, M I L * N L J).toFun t := rfl
      rw [hp, add_mul]
  exact hsum Finset.univ

theorem smoothMatOp_one {n k : ℕ} :
    smoothMatOp (fun I J : FormIdx n k => constSmoothPeriodic n ((1 : Matrix _ _ ℝ) I J)) =
      LinearMap.id := by
  refine LinearMap.ext fun ω => allSobolevFormToL2_injective ?_
  apply WithLp.ofLp_injective 2; funext I
  rw [smoothMatOp_toL2, LinearMap.id_apply, Finset.sum_eq_single I]
  · apply (torusL2Equiv n).symm.injective; apply Lp.ext
    filter_upwards [mulSmoothL2_ae_eq (constSmoothPeriodic n ((1 : Matrix _ _ ℝ) I I))
      ((allSobolevFormToL2 ω).ofLp I)] with t ht
    rw [ht]
    have hp : periodicToTorusFun (constSmoothPeriodic n ((1 : Matrix _ _ ℝ) I I)).toFun t = 1 := by
      simp [periodicToTorusFun, constSmoothPeriodic_apply]
    rw [hp, one_mul]
  · intro J _ hJI
    apply (torusL2Equiv n).symm.injective; apply Lp.ext
    filter_upwards [mulSmoothL2_ae_eq (constSmoothPeriodic n ((1 : Matrix _ _ ℝ) I J))
      ((allSobolevFormToL2 ω).ofLp J), Lp.coeFn_zero ℝ 2 (torusMeasure n)] with t ht hz
    rw [ht, map_zero, hz, Pi.zero_apply]
    have hp : periodicToTorusFun (constSmoothPeriodic n ((1 : Matrix _ _ ℝ) I J)).toFun t = 0 := by
      simp [periodicToTorusFun, constSmoothPeriodic_apply, hJI.symm]
    rw [hp, zero_mul]
  · intro h; exact absurd (Finset.mem_univ I) h

theorem smoothMatOp_const_toL2 {n k₁ k₂ : ℕ} (C : Matrix (FormIdx n k₂) (FormIdx n k₁) ℝ)
    (ω : AllSobolevForm n k₁) (I : FormIdx n k₂) :
    (allSobolevFormToL2
        (smoothMatOp (fun I J => constSmoothPeriodic n (C I J)) ω)).ofLp I =
      ∑ J : FormIdx n k₁, C I J • (allSobolevFormToL2 ω).ofLp J := by
  rw [smoothMatOp_toL2]
  refine Finset.sum_congr rfl fun J _ => ?_
  apply (torusL2Equiv n).symm.injective; apply Lp.ext
  let u := (allSobolevFormToL2 ω).ofLp J
  filter_upwards [mulSmoothL2_ae_eq (constSmoothPeriodic n (C I J)) u,
    Lp.coeFn_smul (C I J) ((torusL2Equiv n).symm u)] with t ht hs
  rw [ht, map_smul, hs, Pi.smul_apply, smul_eq_mul]
  have hp : periodicToTorusFun (constSmoothPeriodic n (C I J)).toFun t = C I J := by
    simp [periodicToTorusFun, constSmoothPeriodic_apply]
  rw [hp]

theorem smoothMatOp_L2_inner {n k₁ k₂ : ℕ}
    (M : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n)
    (ω : AllSobolevForm n k₁) (η : AllSobolevForm n k₂) :
    ⟪allSobolevFormToL2 (smoothMatOp M ω), allSobolevFormToL2 η⟫_ℝ =
      ⟪allSobolevFormToL2 ω, allSobolevFormToL2 (smoothMatOp (fun J I => M I J) η)⟫_ℝ := by
  rw [sobolevForm_inner_eq_sum, sobolevForm_inner_eq_sum]
  simp_rw [smoothMatOp_toL2, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => ?_
  rw [← (torusL2Equiv n).symm.inner_map_map, ← (torusL2Equiv n).symm.inner_map_map,
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulSmoothL2_ae_eq (M I J) ((allSobolevFormToL2 ω).ofLp J),
    mulSmoothL2_ae_eq (M I J) ((allSobolevFormToL2 η).ofLp I)] with t h1 h2
  rw [h1, h2]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Smooth partial derivative `∂_j` on `AllSobolevForm n k`. -/
def smoothPartialDerivForm {n k : ℕ} (j : Fin n) :
    AllSobolevForm n k →ₗ[ℝ] AllSobolevForm n k where
  toFun ω I :=
    { atLevel := fun s => partialDeriv n j s (s + 1) (by linarith) ((ω I).atLevel (s + 1))
      compat := fun {s t} hst => by
        ext ξ
        rw [sobolevEmbed_coeff, partialDeriv_coeff, partialDeriv_coeff]
        congr 1; exact allSobolevForm_coeff_eq ω I (t + 1) (s + 1) ξ }
  map_add' ω η := by
    funext I; ext s ξ
    simp only [partialDeriv_coeff]
    change ((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I *
        (((ω I).atLevel (s + 1)).coeff ξ + ((η I).atLevel (s + 1)).coeff ξ) =
      (partialDeriv n j s (s + 1) (by linarith) ((ω I).atLevel (s + 1))).coeff ξ +
      (partialDeriv n j s (s + 1) (by linarith) ((η I).atLevel (s + 1))).coeff ξ
    rw [partialDeriv_coeff, partialDeriv_coeff]; ring
  map_smul' r ω := by
    funext I; ext s ξ
    simp only [partialDeriv_coeff, RingHom.id_apply]
    change ((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I *
        ((r : ℂ) * ((ω I).atLevel (s + 1)).coeff ξ) =
      (r : ℂ) * (partialDeriv n j s (s + 1) (by linarith) ((ω I).atLevel (s + 1))).coeff ξ
    rw [partialDeriv_coeff]; ring

theorem smoothPartialDerivForm_coeff {n k : ℕ} (j : Fin n) (ω : AllSobolevForm n k)
    (I : FormIdx n k) (s : ℝ) (ξ : Freq n) :
    ((smoothPartialDerivForm j ω I).atLevel s).coeff ξ =
      ((2 * Real.pi * (ξ j : ℝ) : ℝ) : ℂ) * Complex.I * ((ω I).atLevel s).coeff ξ := by
  change (partialDeriv n j s (s + 1) (by linarith) ((ω I).atLevel (s + 1))).coeff ξ = _
  rw [partialDeriv_coeff, allSobolevForm_coeff_eq ω I (s + 1) s ξ]

theorem smoothPartialDerivForm_comm {n k : ℕ} (i j : Fin n) (ω : AllSobolevForm n k) :
    smoothPartialDerivForm i (smoothPartialDerivForm j ω) =
      smoothPartialDerivForm j (smoothPartialDerivForm i ω) := by
  funext I; ext s ξ
  rw [smoothPartialDerivForm_coeff, smoothPartialDerivForm_coeff,
    smoothPartialDerivForm_coeff, smoothPartialDerivForm_coeff]; ring

theorem smoothPartialDerivForm_leibniz {n k₁ k₂ : ℕ}
    (M : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n) (j : Fin n)
    (ω : AllSobolevForm n k₁) :
    smoothPartialDerivForm j (smoothMatOp M ω) =
      smoothMatOp (fun I J => SmoothPeriodic.partialDeriv n j (M I J)) ω +
        smoothMatOp M (smoothPartialDerivForm j ω) := by
  apply allSobolevFormToL2_injective
  apply WithLp.ofLp_injective 2; funext I; ext ξ
  rw [allSobolevFormToL2_coeff, smoothPartialDerivForm_coeff,
    map_add, WithLp.ofLp_add, Pi.add_apply, SobolevScalar.add_coeff,
    smoothMatOp_toL2, smoothMatOp_toL2, ← allSobolevFormToL2_coeff, smoothMatOp_toL2,
    scalarSumCoeff, scalarSumCoeff, scalarSumCoeff, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  let u1 : SobolevScalar n 1 := (ω J).atLevel 1
  have hu0 : sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u1 = (allSobolevFormToL2 ω).ofLp J := by
    ext ζ; rw [sobolevEmbed_coeff, allSobolevFormToL2_coeff]
    exact allSobolevForm_coeff_eq ω J 1 0 ζ
  have hdu : partialDeriv n j 0 1 (by norm_num) u1 =
      (allSobolevFormToL2 (smoothPartialDerivForm j ω)).ofLp J := by
    ext ζ; rw [partialDeriv_coeff, allSobolevFormToL2_coeff, smoothPartialDerivForm_coeff]
    congr 1; exact allSobolevForm_coeff_eq ω J 1 0 ζ
  have hlb := mulSmoothL2_leibniz_coeff (M I J) j u1 ξ
  rw [hu0, hdu, SobolevScalar.add_coeff] at hlb
  exact hlb

theorem smoothPartialDerivForm_const {n k₁ k₂ : ℕ} (C : Matrix (FormIdx n k₂) (FormIdx n k₁) ℝ)
    (j : Fin n) (ω : AllSobolevForm n k₁) :
    smoothPartialDerivForm j (smoothMatOp (fun I J => constSmoothPeriodic n (C I J)) ω) =
      smoothMatOp (fun I J => constSmoothPeriodic n (C I J)) (smoothPartialDerivForm j ω) := by
  rw [smoothPartialDerivForm_leibniz]
  have hz : smoothMatOp (fun I J =>
      SmoothPeriodic.partialDeriv n j (constSmoothPeriodic n (C I J))) = 0 := by
    have : (fun I J => SmoothPeriodic.partialDeriv n j (constSmoothPeriodic n (C I J))) =
        fun _ _ => (0 : SmoothPeriodic n) := funext fun I => funext fun J => by
      apply SmoothPeriodic.ext; funext x
      rw [SmoothPeriodic.partialDeriv_apply]
      have hc : (constSmoothPeriodic n (C I J)).toFun = fun _ => C I J :=
        funext (constSmoothPeriodic_apply n (C I J))
      rw [hc]; simp
    rw [this]; exact smoothMatOp_zero
  rw [hz, LinearMap.zero_apply, zero_add]

theorem smoothD_eq_sum_wedge {n k : ℕ} :
    smoothD n k =
      ∑ r : Fin n, (smoothMatOp (fun I J => constSmoothPeriodic n (wedgeUnitMatrix n k r I J))).comp
        (smoothPartialDerivForm r) := by
  refine LinearMap.ext fun ω => allSobolevFormToL2_injective ?_
  apply WithLp.ofLp_injective 2; funext I; ext ξ
  rw [allSobolevFormToL2_coeff]
  change (∑ j : Fin n, if hj : j ∈ I.val then
      wedgeSign j (I.val.erase j) • partialDeriv n j 0 (0 + 1) (by linarith)
        ((ω (eraseIdx I j hj)).atLevel (0 + 1)) else 0 : SobolevScalar n 0).coeff ξ = _
  rw [LinearMap.sum_apply, map_sum, WithLp.ofLp_sum, Finset.sum_apply,
    scalarSumCoeff, scalarSumCoeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [LinearMap.comp_apply, smoothMatOp_const_toL2, scalarSumCoeff]
  by_cases hr : r ∈ I.val
  · rw [dite_eq_left hr, SobolevScalar.smul_coeff, partialDeriv_coeff,
      Finset.sum_eq_single (eraseIdx I r hr)]
    · rw [SobolevScalar.smul_coeff, allSobolevFormToL2_coeff, smoothPartialDerivForm_coeff]
      have hw : wedgeUnitMatrix n k r I (eraseIdx I r hr) = wedgeSign r (I.val.erase r) := by
        rw [wedgeUnitMatrix, wedgeUnit_repr, dite_eq_left hr]
        have h1 : (extBasis n k).repr (extBasis n k (eraseIdx I r hr)) (eraseIdx I r hr) = 1 := by
          rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (extBasis n k).orthonormal,
            ite_eq_left rfl]
        rw [h1, mul_one]
      rw [hw]; congr 2; exact allSobolevForm_coeff_eq ω _ _ _ _
    · intro J _ hJ
      have hw : wedgeUnitMatrix n k r I J = 0 := by
        rw [wedgeUnitMatrix, wedgeUnit_repr, dite_eq_left hr]
        have h1 : (extBasis n k).repr (extBasis n k J) (eraseIdx I r hr) = 0 := by
          rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (extBasis n k).orthonormal,
            ite_eq_right hJ.symm]
        rw [h1, mul_zero]
      rw [hw, zero_smul, SobolevScalar.zero_coeff]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hr, SobolevScalar.zero_coeff]
    refine (Finset.sum_eq_zero fun J _ => ?_).symm
    have hw : wedgeUnitMatrix n k r I J = 0 := by
      rw [wedgeUnitMatrix, wedgeUnit_repr, dite_eq_right hr]
    rw [hw, zero_smul, SobolevScalar.zero_coeff]

theorem curvedSmoothCodiffAll_eq_matrix {n k : ℕ} (g : SmoothMetric n) :
    curvedSmoothCodiffAll g k =
      (smoothMatOp (g.metricWeightInvSmooth k)).comp
        ((-(∑ r : Fin n,
          (smoothMatOp (fun I J => constSmoothPeriodic n (interiorUnitMatrix n k r I J))).comp
            (smoothPartialDerivForm r))).comp
          (smoothMatOp (g.metricWeightSmooth (k + 1)))) := by
  refine LinearMap.ext fun ω => allSobolevFormToL2_injective ?_
  have h1 : allSobolevFormToL2 (curvedSmoothCodiffAll g k ω) =
      allSobolevFormToL2 (smoothMatOp (g.metricWeightInvSmooth k)
        (-(∑ r : Fin n,
          smoothMatOp (fun I J => constSmoothPeriodic n (interiorUnitMatrix n k r I J))
            (smoothPartialDerivForm r (smoothMatOp (g.metricWeightSmooth (k + 1)) ω))))) := by
    apply WithLp.ofLp_injective 2; funext I; ext ξ
    rw [smoothMatOp_toL2, allSobolevFormToL2_coeff]
    change (sobolevEmbed _ ((curvedSmoothCodiff g k (Nat.ceil (max (0 : ℝ) 0)) _).ofLp I)).coeff ξ
      = _
    rw [sobolevEmbed_coeff]
    let m0 := Nat.ceil (max (0 : ℝ) 0)
    have hflat_codiff : ∀ η : AllSobolevForm n (k + 1),
        (allSobolevFormToL2 (-(∑ r : Fin n,
          smoothMatOp (fun I J => constSmoothPeriodic n (interiorUnitMatrix n k r I J))
            (smoothPartialDerivForm r η)))).ofLp =
        (flatCodiff n k 0 1 (by norm_num)
          (WithLp.toLp 2 fun J => (η J).atLevel 1)).ofLp := fun η => by
      funext J; ext ζ
      rw [map_neg, WithLp.ofLp_neg, Pi.neg_apply, SobolevScalar.neg_coeff,
        map_sum, WithLp.ofLp_sum, Finset.sum_apply, scalarSumCoeff, flatCodiff_apply,
        scalarSumCoeff, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smoothMatOp_const_toL2, scalarSumCoeff]
      by_cases hr : r ∉ J.val
      · rw [dite_eq_left hr, SobolevScalar.smul_coeff, partialDeriv_coeff,
          Finset.sum_eq_single (insertIdx J r hr)]
        · rw [SobolevScalar.smul_coeff, allSobolevFormToL2_coeff, smoothPartialDerivForm_coeff]
          have hi : interiorUnitMatrix n k r J (insertIdx J r hr) = wedgeSign r J.val := by
            rw [interiorUnitMatrix, Matrix.transpose_apply, wedgeUnitMatrix, wedgeUnit_repr,
              dite_eq_left (by simp [insertIdx_val])]
            have hws : wedgeSign r ((insertIdx J r hr).val.erase r) = wedgeSign r J.val := by
              rw [insertIdx_val, Finset.erase_insert hr]
            have he : eraseIdx (insertIdx J r hr) r (by simp [insertIdx_val]) = J :=
              Subtype.ext (Finset.erase_insert hr)
            rw [hws, he, OrthonormalBasis.repr_apply_apply,
              orthonormal_iff_ite.mp (extBasis n k).orthonormal, ite_eq_left rfl, mul_one]
          rw [hi]
          change -(↑(wedgeSign r J.val) *
              (↑(2 * Real.pi * ↑(ζ r)) * Complex.I * ((η (insertIdx J r hr)).atLevel 0).coeff ζ)) =
            ↑(-wedgeSign r J.val) *
              (↑(2 * Real.pi * ↑(ζ r)) * Complex.I * ((η (insertIdx J r hr)).atLevel 1).coeff ζ)
          rw [allSobolevForm_coeff_eq η (insertIdx J r hr) 1 0 ζ]
          push_cast; ring
        · intro L _ hL
          have hi : interiorUnitMatrix n k r J L = 0 := by
            rw [interiorUnitMatrix, Matrix.transpose_apply, wedgeUnitMatrix, wedgeUnit_repr]
            by_cases hLr : r ∈ L.val
            · rw [dite_eq_left hLr, OrthonormalBasis.repr_apply_apply,
                orthonormal_iff_ite.mp (extBasis n k).orthonormal]
              have hne' : eraseIdx L r hLr ≠ J := fun he => hL <| Subtype.ext <| by
                have := congrArg (insert r) (congrArg Subtype.val he)
                simpa [eraseIdx_val, insertIdx_val, Finset.insert_erase hLr] using this
              rw [ite_eq_right hne', mul_zero]
            · rw [dite_eq_right hLr]
          rw [hi, zero_smul, SobolevScalar.zero_coeff]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hr, SobolevScalar.zero_coeff, neg_eq_zero]
        refine Finset.sum_eq_zero fun L _ => ?_
        have hi : interiorUnitMatrix n k r J L = 0 := by
          rw [interiorUnitMatrix, Matrix.transpose_apply, wedgeUnitMatrix, wedgeUnit_repr]
          by_cases hLr : r ∈ L.val
          · rw [dite_eq_left hLr, OrthonormalBasis.repr_apply_apply,
              orthonormal_iff_ite.mp (extBasis n k).orthonormal]
            have hne' : eraseIdx L r hLr ≠ J := fun he => hr <| by
              rw [← congrArg Subtype.val he, eraseIdx_val]
              exact Finset.notMem_erase r L.val
            rw [ite_eq_right hne', mul_zero]
          · rw [dite_eq_right hLr]
        rw [hi, zero_smul, SobolevScalar.zero_coeff]
    have hce := curvedSmoothCodiff_embed g k 0 m0 (Nat.zero_le _)
      (WithLp.toLp 2 fun J => (ω J).atLevel ((m0 + 1 : ℕ) : ℝ))
    have hω : flatFormEmbed n (k + 1) (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.zero_le _) 1))
        (WithLp.toLp 2 fun J => (ω J).atLevel ((m0 + 1 : ℕ) : ℝ)) =
        WithLp.toLp 2 fun J => (ω J).atLevel ((0 + 1 : ℕ) : ℝ) := by
      apply WithLp.ofLp_injective 2; funext J; ext ζ
      rw [flatFormEmbed_apply, sobolevEmbed_coeff]
      exact allSobolevForm_coeff_eq ω J _ _ ζ
    rw [hω] at hce
    have h0 := congrArg (fun u => (u.ofLp I).coeff ξ) hce
    rw [flatFormEmbed_apply, sobolevEmbed_coeff] at h0
    rw [h0]; unfold curvedSmoothCodiff metricSmoothInvOp metricSmoothOp
    simp only [ContinuousLinearMap.comp_apply]
    rw [matMulSmoothFormCLM_coord, scalarSumCoeff, scalarSumCoeff]
    refine Finset.sum_congr rfl fun J _ => ?_
    have h1 := congrArg (fun u => u.coeff ξ)
      (mulSmoothCLM_embedL2 (g.metricWeightInvSmooth k I J) 0
        ((flatCodiff n k ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) (by norm_num)
          (matMulSmoothFormCLM (g.metricWeightSmooth (k + 1)) 1
            (WithLp.toLp 2 fun L => (ω L).atLevel ((1 : ℕ) : ℝ)))).ofLp J))
    rw [sobolevEmbed_coeff] at h1
    change (mulSmoothCLM (g.metricWeightInvSmooth k I J) 0
        ((flatCodiff n k ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ) (by norm_num)
          (matMulSmoothFormCLM (g.metricWeightSmooth (k + 1)) 1
            (WithLp.toLp 2 fun L => (ω L).atLevel ((1 : ℕ) : ℝ)))).ofLp J)).coeff ξ = _
    rw [h1]
    congr 2
    have hfc := congrFun (hflat_codiff (smoothMatOp (g.metricWeightSmooth (k + 1)) ω)) J
    rw [hfc]
    ext ζ
    rw [sobolevEmbed_coeff, flatCodiff_apply, flatCodiff_apply, scalarSumCoeff, scalarSumCoeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∉ J.val
    · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
        partialDeriv_coeff, partialDeriv_coeff]
      congr 1; congr 1
      let L := insertIdx J r hr
      change ((matMulSmoothFormCLM (g.metricWeightSmooth (k + 1)) 1
          (WithLp.toLp 2 fun M => (ω M).atLevel ((1 : ℕ) : ℝ))).ofLp L).coeff ζ =
        ((smoothMatOp (g.metricWeightSmooth (k + 1)) ω L).atLevel 1).coeff ζ
      rw [matMulSmoothFormCLM_coord, scalarSumCoeff]
      change _ = (sobolevEmbed _ (∑ M, mulSmoothCLM (g.metricWeightSmooth (k + 1) L M)
        (Nat.ceil (max (1 : ℝ) 0))
        ((ω M).atLevel (Nat.ceil (max (1 : ℝ) 0) : ℝ)))).coeff ζ
      rw [sobolevEmbed_coeff, scalarSumCoeff]
      refine Finset.sum_congr rfl fun M _ => ?_
      have ha := congrArg (fun u => u.coeff ζ)
        (mulSmoothCLM_embedL2 (g.metricWeightSmooth (k + 1) L M) 1
          ((ω M).atLevel ((1 : ℕ) : ℝ)))
      have hb := congrArg (fun u => u.coeff ζ)
        (mulSmoothCLM_embedL2 (g.metricWeightSmooth (k + 1) L M) (Nat.ceil (max (1 : ℝ) 0))
          ((ω M).atLevel (Nat.ceil (max (1 : ℝ) 0) : ℝ)))
      rw [sobolevEmbed_coeff] at ha hb
      rw [ha, hb]; congr 2; ext η
      simp only [sobolevEmbed_coeff]
      exact allSobolevForm_coeff_eq ω M _ _ η
    · rw [dite_eq_right hr, dite_eq_right hr]
      rfl
  simpa [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sum_apply] using h1

/-- Complexified rectangular smooth matrix multiplier on `ComplexSmoothForm`. -/
def cSmoothMatOp {m k₁ k₂ : ℕ}
    (M : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m)) :
    ComplexSmoothForm m k₁ →ₗ[ℂ] ComplexSmoothForm m k₂ :=
  Complexify.mapLM (smoothMatOp M)

/-- Complexified smooth partial derivative `∂_j` on `ComplexSmoothForm`. -/
def cSmoothPartialDeriv {m k : ℕ} (j : Fin (2 * m)) :
    ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k :=
  Complexify.mapLM (smoothPartialDerivForm j)

theorem cSmoothPartialDeriv_coeff {m k : ℕ} (j : Fin (2 * m)) (ω : ComplexSmoothForm m k)
    (ν : Freq (2 * m)) :
    complexSmoothCoeff (cSmoothPartialDeriv j ω) ν =
      (((2 * Real.pi * (ν j : ℝ) : ℝ) : ℂ) * Complex.I) • complexSmoothCoeff ω ν := by
  apply (cExtBasis m k).repr.injective; ext I
  rw [complexSmoothCoeff, complexSobolevCoeff_repr, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, complexSmoothCoeff, complexSobolevCoeff_repr]
  change ((smoothPartialDerivForm j ω.re I).atLevel 0).coeff ν +
      Complex.I * ((smoothPartialDerivForm j ω.im I).atLevel 0).coeff ν = _
  rw [smoothPartialDerivForm_coeff, smoothPartialDerivForm_coeff]
  change _ = _ * (((ω.re I).atLevel 0).coeff ν + Complex.I * ((ω.im I).atLevel 0).coeff ν)
  ring

theorem cSmoothMatOp_const_eq_liftCExtSmooth {m k₁ k₂ : ℕ}
    (C : Matrix (FormIdx (2 * m) k₂) (FormIdx (2 * m) k₁) ℝ) :
    cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (C I J)) =
      liftCExtSmooth (cMatrixOp C) := by
  refine LinearMap.ext fun ω => complexSmoothCoeff_ext fun ν => ?_
  apply (cExtBasis m k₂).repr.injective; ext I
  rw [liftCExtSmooth_coeff, cMatrixOp_repr, complexSmoothCoeff, complexSobolevCoeff_repr]
  have hr := congrArg (fun u => u.coeff ν) (smoothMatOp_const_toL2 C ω.re I)
  have hi := congrArg (fun u => u.coeff ν) (smoothMatOp_const_toL2 C ω.im I)
  rw [scalarSumCoeff] at hr hi
  change ((allSobolevFormToL2
      (smoothMatOp (fun I J => constSmoothPeriodic (2 * m) (C I J)) ω.re)).ofLp I).coeff ν +
    Complex.I * ((allSobolevFormToL2
      (smoothMatOp (fun I J => constSmoothPeriodic (2 * m) (C I J)) ω.im)).ofLp I).coeff ν = _
  rw [hr, hi, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [SobolevScalar.smul_coeff, SobolevScalar.smul_coeff, complexSmoothCoeff,
    complexSobolevCoeff_repr, allSobolevFormToL2_coeff, allSobolevFormToL2_coeff]
  change (C I J : ℂ) * ((ω.re J).atLevel 0).coeff ν +
      Complex.I * ((C I J : ℂ) * ((ω.im J).atLevel 0).coeff ν) =
    (C I J : ℂ) * (((ω.re J).atLevel 0).coeff ν + Complex.I * ((ω.im J).atLevel 0).coeff ν)
  ring

/-! ### Part 3: Compound-matrix derivative and Jacobi's formula -/

private theorem extDerivMatrix_mul_wedgeUnitMatrix {n : ℕ} (k : ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    extDerivMatrix (k + 1) X * wedgeUnitMatrix n k j =
      (∑ i : Fin n, X i j • wedgeUnitMatrix n k i) +
        wedgeUnitMatrix n k j * extDerivMatrix k X := by
  cases k with
  | zero =>
    simp only [extDerivMatrix, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc,
      interiorUnitMatrix_mul_wedgeUnitMatrix_zero, Matrix.mul_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ j) h
  | succ k =>
    simp only [extDerivMatrix, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    have hterm : ∀ p q : Fin n,
        wedgeUnitMatrix n (k + 1) p *
          (interiorUnitMatrix n (k + 1) q * wedgeUnitMatrix n (k + 1) j) =
        (if q = j then wedgeUnitMatrix n (k + 1) p else 0) +
          wedgeUnitMatrix n (k + 1) j * (wedgeUnitMatrix n k p * interiorUnitMatrix n k q) := by
      intro p q
      have hcl := eq_sub_of_add_eq (interiorUnitMatrix_mul_wedgeUnitMatrix_succ n k q j)
      have hanti := eq_neg_of_add_eq_zero_left (wedgeUnitMatrix_anticomm (n := n) (k := k) p j)
      calc wedgeUnitMatrix n (k + 1) p *
              (interiorUnitMatrix n (k + 1) q * wedgeUnitMatrix n (k + 1) j)
          = wedgeUnitMatrix n (k + 1) p *
              ((if q = j then (1 : Matrix (FormIdx n (k + 1)) (FormIdx n (k + 1)) ℝ) else 0) -
                wedgeUnitMatrix n k j * interiorUnitMatrix n k q) := by rw [hcl]
        _ = (if q = j then wedgeUnitMatrix n (k + 1) p else 0) -
              (wedgeUnitMatrix n (k + 1) p * wedgeUnitMatrix n k j) *
                interiorUnitMatrix n k q := by
            rw [Matrix.mul_sub, Matrix.mul_assoc]
            by_cases hqj : q = j <;> simp [hqj]
        _ = (if q = j then wedgeUnitMatrix n (k + 1) p else 0) +
              wedgeUnitMatrix n (k + 1) j *
                (wedgeUnitMatrix n k p * interiorUnitMatrix n k q) := by
            rw [hanti, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc]
    simp_rw [hterm, smul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ j) h

/-- Derivative of the `k`-th compound matrix at the identity:
`d/dt|_{t=0} Λ^k(γ(t)) = extDerivMatrix k (γ'(0))`. -/
theorem hasDerivAt_compoundMatrix_at_one {m : ℕ} :
    ∀ (k : ℕ) {γ : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
      {X : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ},
      γ 0 = 1 →
      (∀ i j, HasDerivAt (fun t => γ t i j) (X i j) 0) →
      ∀ I J : FormIdx (2 * m) k,
        HasDerivAt (fun t => compoundMatrix k (γ t) I J) (extDerivMatrix k X I J) 0
  | 0, γ, X, _, _, I, J => by
    have hconst : (fun t => compoundMatrix 0 (γ t) I J) = fun _ => 1 := funext fun t => by
      have hIJ : I = J := Subtype.ext
        ((Finset.card_eq_zero.mp I.prop).trans (Finset.card_eq_zero.mp J.prop).symm)
      subst hIJ; simp [compoundMatrix, Matrix.det_fin_zero]
    rw [hconst, extDerivMatrix]; exact hasDerivAt_const 0 1
  | k + 1, γ, X, hγ0, hγ', I, J => by
    have hne : J.val.Nonempty := Finset.card_pos.mp (by rw [J.prop]; omega)
    rcases hne with ⟨j, hj⟩
    let J' : FormIdx (2 * m) k := eraseIdx J j hj
    have hcol : ∀ (M : Matrix (FormIdx (2 * m) (k + 1)) (FormIdx (2 * m) (k + 1)) ℝ),
        M I J = wedgeSign j (J.val.erase j) * (M * wedgeUnitMatrix (2 * m) k j) I J' := fun M => by
      rw [Matrix.mul_apply, Finset.sum_eq_single J]
      · have hw : wedgeUnitMatrix (2 * m) k j J J' = wedgeSign j (J.val.erase j) := by
          rw [wedgeUnitMatrix, wedgeUnit_repr, dite_eq_left hj,
            OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (extBasis _ _).orthonormal,
            ite_eq_left rfl, mul_one]
        rw [hw, mul_comm, mul_assoc,
          show wedgeSign j (J.val.erase j) * wedgeSign j (J.val.erase j) = 1 by
            rw [wedgeSign, ← mul_pow]; norm_num, mul_one]
      · intro L _ hL
        have hw : wedgeUnitMatrix (2 * m) k j L J' = 0 := by
          rw [wedgeUnitMatrix, wedgeUnit_repr]
          by_cases hLj : j ∈ L.val
          · rw [dite_eq_left hLj, OrthonormalBasis.repr_apply_apply,
              orthonormal_iff_ite.mp (extBasis _ _).orthonormal]
            have hne' : eraseIdx L j hLj ≠ J' := fun he => hL <| Subtype.ext <| by
              have := congrArg (insert j) (congrArg Subtype.val he)
              simpa [J', eraseIdx_val, Finset.insert_erase hj, Finset.insert_erase hLj]
                using this
            rw [ite_eq_right hne', mul_zero]
          · rw [dite_eq_right hLj]
        rw [hw, mul_zero]
      · intro h; exact absurd (Finset.mem_univ J) h
    have hfun : (fun t => compoundMatrix (k + 1) (γ t) I J) =
        fun t => wedgeSign j (J.val.erase j) *
          ∑ i : Fin (2 * m), ∑ L : FormIdx (2 * m) k,
            γ t i j * (wedgeUnitMatrix (2 * m) k i I L * compoundMatrix k (γ t) L J') :=
      funext fun t => by
        rw [hcol (compoundMatrix (k + 1) (γ t)), compoundMatrix_mul_wedgeUnitMatrix]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Finset.mul_sum]
    have hderiv : HasDerivAt
        (fun t => wedgeSign j (J.val.erase j) *
          ∑ i : Fin (2 * m), ∑ L : FormIdx (2 * m) k,
            γ t i j * (wedgeUnitMatrix (2 * m) k i I L * compoundMatrix k (γ t) L J'))
        (wedgeSign j (J.val.erase j) *
          ∑ i : Fin (2 * m), ∑ L : FormIdx (2 * m) k,
            (X i j * (wedgeUnitMatrix (2 * m) k i I L * compoundMatrix k (γ 0) L J') +
              γ 0 i j * (wedgeUnitMatrix (2 * m) k i I L * extDerivMatrix k X L J'))) 0 := by
      have hterm : ∀ (i : Fin (2 * m)) (L : FormIdx (2 * m) k),
          HasDerivAt (fun t => γ t i j *
            (wedgeUnitMatrix (2 * m) k i I L * compoundMatrix k (γ t) L J'))
          (X i j * (wedgeUnitMatrix (2 * m) k i I L * compoundMatrix k (γ 0) L J') +
            γ 0 i j * (wedgeUnitMatrix (2 * m) k i I L * extDerivMatrix k X L J')) 0 :=
        fun i L => (hγ' i j).mul
          ((hasDerivAt_compoundMatrix_at_one k hγ0 hγ' L J').const_mul _)
      exact (HasDerivAt.fun_sum fun i _ =>
        HasDerivAt.fun_sum fun L _ => hterm i L).const_mul _
    rw [hfun]
    convert hderiv using 1
    rw [hcol (extDerivMatrix (k + 1) X), extDerivMatrix_mul_wedgeUnitMatrix, hγ0,
      compoundMatrix_one]
    congr 1
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, one_mul]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ j) h

private theorem extDerivMatrix_top_eq_trace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    extDerivMatrix n X ⟨Finset.univ, by simp⟩ ⟨Finset.univ, by simp⟩ = Matrix.trace X := by
  let U : FormIdx n n := ⟨Finset.univ, by simp⟩
  change extDerivMatrix n X U U = Matrix.trace X
  suffices h : ∀ d (hd : d = n),
      let Ud : FormIdx n d := ⟨Finset.univ, by simp [hd]⟩
      extDerivMatrix d X Ud Ud = Matrix.trace X from h n rfl
  intro d hd
  cases d with
  | zero =>
    simp only [extDerivMatrix, Matrix.trace, Matrix.diag]
    symm; exact Finset.sum_eq_zero fun i _ => by
      have h0 : 0 = n := hd
      have := i.isLt; omega
  | succ k =>
    let Ud : FormIdx n (k + 1) := ⟨Finset.univ, by simp [hd]⟩
    have hU_mem : ∀ p : Fin n, p ∈ Ud.val := fun p => Finset.mem_univ p
    have hentry : ∀ p q : Fin n,
        (wedgeUnitMatrix n k p * interiorUnitMatrix n k q) Ud Ud =
          if p = q then 1 else 0 := fun p q => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (eraseIdx Ud p (hU_mem p))]
      · have hw : wedgeUnitMatrix n k p Ud (eraseIdx Ud p (hU_mem p)) =
            wedgeSign p (Ud.val.erase p) := by
          rw [wedgeUnitMatrix, wedgeUnit_repr, dite_eq_left (hU_mem p),
            OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (extBasis _ _).orthonormal,
            ite_eq_left rfl, mul_one]
        have hi : interiorUnitMatrix n k q (eraseIdx Ud p (hU_mem p)) Ud =
            if p = q then wedgeSign p (Ud.val.erase p) else 0 := by
          rw [interiorUnitMatrix, Matrix.transpose_apply, wedgeUnitMatrix, wedgeUnit_repr,
            dite_eq_left (hU_mem q), OrthonormalBasis.repr_apply_apply,
            orthonormal_iff_ite.mp (extBasis _ _).orthonormal]
          by_cases hpq : p = q
          · subst hpq; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
          · have hne : eraseIdx Ud q (hU_mem q) ≠ eraseIdx Ud p (hU_mem p) := fun he =>
              absurd (hU_mem p) (by
                have := congrArg (p ∈ ·) (congrArg Subtype.val he)
                simpa [eraseIdx_val, hpq] using this)
            rw [ite_eq_right hne, ite_eq_right hpq, mul_zero]
        rw [hw, hi]
        by_cases hpq : p = q
        · rw [ite_eq_left hpq, ite_eq_left hpq, wedgeSign, ← mul_pow]; norm_num
        · rw [ite_eq_right hpq, ite_eq_right hpq, mul_zero]
      · intro L _ hL
        have hw : wedgeUnitMatrix n k p Ud L = 0 := by
          rw [wedgeUnitMatrix, wedgeUnit_repr, dite_eq_left (hU_mem p),
            OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (extBasis _ _).orthonormal,
            ite_eq_right hL.symm, mul_zero]
        rw [hw, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    change extDerivMatrix (k + 1) X Ud Ud = Matrix.trace X
    rw [extDerivMatrix]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hentry, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl

/-- Jacobi's formula at the identity: `d/dt|_{t=0} det(γ(t)) = trace(γ'(0))`. -/
theorem hasDerivAt_det_at_one {m : ℕ}
    {γ : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {X : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hγ0 : γ 0 = 1) (hγ' : ∀ i j, HasDerivAt (fun t => γ t i j) (X i j) 0) :
    HasDerivAt (fun t => (γ t).det) (Matrix.trace X) 0 := by
  let U : FormIdx (2 * m) (2 * m) := ⟨Finset.univ, by simp⟩
  have hdet : ∀ B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ, compoundMatrix (2 * m) B U U = B.det :=
    fun B => by
      change (B.submatrix (formEmb U) (formEmb U)).det = B.det
      have hbi : Function.Bijective (formEmb U) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨(formEmb U).injective, rfl⟩
      exact Matrix.det_reindex_self (Equiv.ofBijective (formEmb U) hbi).symm B
  have h := hasDerivAt_compoundMatrix_at_one (2 * m) hγ0 hγ' U U
  rw [extDerivMatrix_top_eq_trace X] at h
  simpa only [hdet] using h

theorem hasDerivAt_line {n : ℕ} (f : SmoothPeriodic n) (x : Fin n → ℝ) (r : Fin n) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single r 1))
      (SmoothPeriodic.partialDeriv n r f x) 0 := by
  have hf : HasFDerivAt f.toFun (fderiv ℝ f.toFun (x + (0 : ℝ) • Pi.single r 1))
      (x + (0 : ℝ) • Pi.single r 1) :=
    (f.smooth.differentiable (by simp) (x + (0 : ℝ) • Pi.single r 1)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single r (1 : ℝ)) (Pi.single r 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single r (1 : ℝ))).const_add x
  have hc := hf.comp_hasDerivAt 0 hline
  convert hc using 1
  · exact funext fun _ => rfl
  · rw [SmoothPeriodic.partialDeriv_apply, zero_smul, add_zero]

theorem hasDerivAt_inv_at_zero {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {dA : Matrix (Fin n) (Fin n) ℝ}
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun t => (A t)⁻¹ i j) 0)
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (dA i j) 0)
    (hu : ∀ t, A t * (A t)⁻¹ = 1) (i j : Fin n) :
    HasDerivAt (fun t => (A t)⁻¹ i j) ((-(A 0)⁻¹ * dA * (A 0)⁻¹) i j) 0 := by
  let D : Matrix (Fin n) (Fin n) ℝ := fun p q => deriv (fun t => (A t)⁻¹ p q) 0
  have hD : ∀ p q, HasDerivAt (fun t => (A t)⁻¹ p q) (D p q) 0 :=
    fun p q => (hdiff p q).hasDerivAt
  have hprod : dA * (A 0)⁻¹ + A 0 * D = 0 := by
    ext p q
    have h0 : HasDerivAt (fun t => ∑ l, A t p l * (A t)⁻¹ l q)
        (∑ l, (dA p l * (A 0)⁻¹ l q + A 0 p l * D l q)) 0 :=
      HasDerivAt.fun_sum fun l _ => (hA p l).mul (hD l q)
    have hconst : (fun t => ∑ l, A t p l * (A t)⁻¹ l q) = fun _ => (1 : Matrix _ _ ℝ) p q :=
      funext fun t => congrFun (congrFun (hu t) p) q
    rw [hconst] at h0
    have heq := h0.unique (hasDerivAt_const 0 ((1 : Matrix _ _ ℝ) p q))
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using heq
  have hD_eq : D = -(A 0)⁻¹ * dA * (A 0)⁻¹ := by
    have hA0u : IsUnit (A 0).det := by
      have : (A 0 * (A 0)⁻¹).det = 1 := by rw [hu 0, Matrix.det_one]
      rw [Matrix.det_mul] at this
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
    calc D = ((A 0)⁻¹ * A 0) * D := by rw [Matrix.nonsing_inv_mul _ hA0u, Matrix.one_mul]
      _ = (A 0)⁻¹ * (A 0 * D) := Matrix.mul_assoc _ _ _
      _ = (A 0)⁻¹ * (-(dA * (A 0)⁻¹)) := by rw [eq_neg_of_add_eq_zero_right hprod]
      _ = -(A 0)⁻¹ * dA * (A 0)⁻¹ := by simp [Matrix.mul_assoc]
  rw [← hD_eq]; exact hD i j

theorem metricWeightSmooth_partialDeriv {m k : ℕ} (g : SmoothKahlerMetric m)
    (x : Fin (2 * m) → ℝ) (r : Fin (2 * m)) :
    metricWeightInvMatrix k (g.g x) *
      Matrix.of (fun I J => SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth k I J) x) =
    ((1 / 2 : ℝ) * Matrix.trace ((g.g x)⁻¹ * g.dA x r)) • 1 -
      extDerivMatrix k (g.dA x r * (g.g x)⁻¹) := by
  let A : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun t => g.g (x + t • Pi.single r 1)
  have hA0 : A 0 = g.g x := by simp [A]
  have hA' : ∀ i j, HasDerivAt (fun t => A t i j) (g.dA x r i j) 0 := fun i j => by
    have hf : HasFDerivAt (fun y => g.g y i j) (fderiv ℝ (fun y => g.g y i j) x)
        (x + (0 : ℝ) • Pi.single r 1) := by
      simpa using (g.smooth i j).differentiable (by simp) |>.differentiableAt.hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => x + t • Pi.single r (1 : ℝ)) (Pi.single r 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single r (1 : ℝ))).const_add x
    exact hf.comp_hasDerivAt 0 hl
  have hAinv_diff : ∀ i j, DifferentiableAt ℝ (fun t => (A t)⁻¹ i j) 0 := fun i j => by
    have hsm := g.inv_entry_smooth i j
    have hl : DifferentiableAt ℝ (fun t : ℝ => x + t • Pi.single r (1 : ℝ)) 0 := by
      fun_prop
    exact (hsm.differentiable (by simp)).differentiableAt.comp 0 hl
  have hu : ∀ t, A t * (A t)⁻¹ = 1 := fun t =>
    Matrix.mul_nonsing_inv _ (isUnit_det_of_spectral (g.toRoughMetric.isSpectralBounded _))
  have hAinv' : ∀ i j, HasDerivAt (fun t => (A t)⁻¹ i j)
      ((-(g.g x)⁻¹ * g.dA x r * (g.g x)⁻¹) i j) 0 := fun i j => by
    simpa [hA0] using hasDerivAt_inv_at_zero hAinv_diff hA' hu i j
  let γ₁ : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun t => (g.g x)⁻¹ * A t
  have hγ₁0 : γ₁ 0 = 1 := by
    dsimp [γ₁]; rw [hA0, Matrix.nonsing_inv_mul _
      (isUnit_det_of_spectral (g.toRoughMetric.isSpectralBounded x))]
  have hγ₁' : ∀ i j, HasDerivAt (fun t => γ₁ t i j) (((g.g x)⁻¹ * g.dA x r) i j) 0 := fun i j =>
    by
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
        (hA' l j).const_mul ((g.g x)⁻¹ i l)
      simpa [γ₁, Matrix.mul_apply] using hd
  have hdet_pos : 0 < (g.g x).det := g.det_pos x
  have hdet_deriv : HasDerivAt (fun t => (A t).det)
      ((g.g x).det * Matrix.trace ((g.g x)⁻¹ * g.dA x r)) 0 := by
    have heq : (fun t => (A t).det) = fun t => (g.g x).det * (γ₁ t).det := funext fun t => by
      dsimp [γ₁]; rw [Matrix.det_mul, ← mul_assoc, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        mul_inv_cancel₀ hdet_pos.ne', one_mul]
    rw [heq]; exact (hasDerivAt_det_at_one hγ₁0 hγ₁').const_mul _
  have hsqrt_deriv : HasDerivAt (fun t => Real.sqrt (A t).det)
      ((1 / 2 : ℝ) * Real.sqrt (g.g x).det * Matrix.trace ((g.g x)⁻¹ * g.dA x r)) 0 := by
    have hs := hdet_deriv.sqrt (by rw [hA0]; exact hdet_pos.ne')
    convert hs using 1
    rw [hA0]
    have hne : Real.sqrt (g.g x).det ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
    have hsq : Real.sqrt (g.g x).det * Real.sqrt (g.g x).det = (g.g x).det :=
      Real.mul_self_sqrt hdet_pos.le
    field_simp [hne]
    rw [show Real.sqrt (g.g x).det ^ 2 = (g.g x).det by rw [sq, hsq]]; ring
  let γ₂ : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun t => g.g x * (A t)⁻¹
  have hγ₂0 : γ₂ 0 = 1 := by dsimp [γ₂]; rw [← hA0, hu 0]
  have hγ₂' : ∀ i j, HasDerivAt (fun t => γ₂ t i j) ((-(g.dA x r * (g.g x)⁻¹)) i j) 0 :=
    fun i j => by
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
        (hAinv' l j).const_mul (g.g x i l)
      have hmul : g.g x * (-(g.g x)⁻¹ * g.dA x r * (g.g x)⁻¹) = -(g.dA x r * (g.g x)⁻¹) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_det_of_spectral (g.toRoughMetric.isSpectralBounded x)),
          Matrix.one_mul]
      have heq_d : ∑ l, g.g x i l * (-(g.g x)⁻¹ * g.dA x r * (g.g x)⁻¹) l j =
          (-(g.dA x r * (g.g x)⁻¹)) i j := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hmul i) j
      rw [← heq_d]
      exact hd
  ext I J
  have hline_M : ∀ L, HasDerivAt (fun (t : ℝ) => g.metricWeightSmooth k L J (x + t • Pi.single r 1))
      (SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth k L J) x) 0 :=
    fun L => hasDerivAt_line (g.metricWeightSmooth k L J) x r
  have hlhs : HasDerivAt
      (fun (t : ℝ) => (metricWeightInvMatrix k (g.g x) * metricWeightMatrix k (A t)) I J)
      ((metricWeightInvMatrix k (g.g x) *
        Matrix.of (fun L M => SmoothPeriodic.partialDeriv (2 * m) r
          (g.metricWeightSmooth k L M) x)) I J) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun L _ =>
      (hline_M L).const_mul (metricWeightInvMatrix k (g.g x) I L)
  have hrhs_eq : (fun t => (metricWeightInvMatrix k (g.g x) * metricWeightMatrix k (A t)) I J) =
      fun t => ((Real.sqrt (g.g x).det)⁻¹ * Real.sqrt (A t).det) * compoundMatrix k (γ₂ t) I J :=
    funext fun t => by
      simp only [metricWeightInvMatrix, metricWeightMatrix, Matrix.smul_mul, Matrix.mul_smul,
        ← compoundMatrix_mul, Matrix.smul_apply, smul_eq_mul]
      dsimp only [γ₂]; ring
  rw [hrhs_eq] at hlhs
  have hprod := (hsqrt_deriv.const_mul (Real.sqrt (g.g x).det)⁻¹).mul
    (hasDerivAt_compoundMatrix_at_one k hγ₂0 hγ₂' I J)
  have heq := hlhs.unique hprod
  rw [heq, hA0, hγ₂0, compoundMatrix_one]
  have hne : Real.sqrt (g.g x).det ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
  have hneg_ext : extDerivMatrix k (-(g.dA x r * (g.g x)⁻¹)) =
      -extDerivMatrix k (g.dA x r * (g.g x)⁻¹) := by
    cases k <;> simp [extDerivMatrix, neg_smul, Finset.sum_neg_distrib]
  rw [hneg_ext]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.one_apply]
  field_simp [hne]; ring

end BotgeAnalysis2Lean.Kahler
