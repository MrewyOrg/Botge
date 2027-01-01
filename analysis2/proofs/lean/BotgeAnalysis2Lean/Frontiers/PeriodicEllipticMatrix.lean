/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.AKMBisectorial
public import BotgeAnalysis2Lean.Flat.SobolevMultipliers
public import BotgeAnalysis2Lean.Frontiers.PeriodicForms
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Periodic `W^{1,∞}` Elliptic Matrices, Drift Reduction, and `AKMData`

Foundational setup for the periodic Kato square-root framework on `𝕋ⁿ`:

1. `W1InfEllipticMatrix n`: `ℤⁿ`-periodic uniformly elliptic `W^{1,∞}` (Lipschitz) real matrix
   field (not assumed symmetric) with `κ ‖ξ‖² ≤ ξᵀ A(x) ξ`, `‖A(x)‖ ≤ M`, and entrywise
   Lipschitz constant `K`, plus coercion `ofSmoothPeriodic`.
2. Symmetric/antisymmetric split `A = A_s + A_a` and exact antisymmetric divergence reduction
   `-div(A_a ∇u) = V · ∇u` with `V_j = -∑_i ∂_i (A_a)_{ij} ∈ L^∞(𝕋ⁿ; ℝ)` from mixed-partial
   symmetry (`∑_{i,j} (A_a)_{ij} ∂_i ∂_j u = 0`).
3. `W1InfEllipticMatrix.toAKMData` on `KatoH0 n = Complexify (SobolevScalar n 0)` and
   `KatoH1 n = Complexify (WithLp 2 (Fin n → SobolevScalar n 0))`, matching `A.transpose`,
   and the complex periodic Poincaré inequality on `kerTᗮ`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace BigOperators ENNReal
open Filter Topology Submodule MeasureTheory
open BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Local helpers -/

private theorem int_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).congr
      (Eventually.of_forall fun x => (Finset.sum_insert (f := fun i => f i x) ha).symm)

private theorem integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (int_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem coeFn_mulL2Periodic {n : ℕ} (a : (Fin n → ℝ) → ℝ) (hm : Measurable a)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, |a x| ≤ M) (u : SobolevScalar n 0) :
    ((torusL2Equiv n).symm (mulL2PeriodicCLM a hm M hM hb u) : UnitAddTorus (Fin n) → ℝ)
      =ᵐ[torusMeasure n] fun t => periodicToTorusFun a t * ((torusL2Equiv n).symm u) t := by
  have heq : (torusL2Equiv n).symm (mulL2PeriodicCLM a hm M hM hb u) =
      mulLp2CLM (periodicToTorusFun a) (measurable_periodicToTorusFun hm).aestronglyMeasurable
        M hM (Eventually.of_forall fun _ => hb _) ((torusL2Equiv n).symm u) :=
    (torusL2Equiv n).symm_apply_apply _
  rw [heq]; exact coeFn_mulLp2CLM _ _ _ _ _ _

private theorem mulPeriodicSum_ae {n : ℕ} (a : Fin n → (Fin n → ℝ) → ℝ)
    (hm : ∀ j, Measurable (a j)) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ j x, |a j x| ≤ M)
    (v : Fin n → SobolevScalar n 0) (s : Finset (Fin n)) :
    ((torusL2Equiv n).symm (∑ j ∈ s, mulL2PeriodicCLM (a j) (hm j) M hM (hb j) (v j)) :
      UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n]
      fun t => ∑ j ∈ s, periodicToTorusFun (a j) t * ((torusL2Equiv n).symm (v j)) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (torusMeasure n)] with t ht; simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]; rw [map_add]
    filter_upwards [Lp.coeFn_add
        ((torusL2Equiv n).symm (mulL2PeriodicCLM (a k) (hm k) M hM (hb k) (v k)))
        ((torusL2Equiv n).symm (∑ j ∈ s, mulL2PeriodicCLM (a j) (hm j) M hM (hb j) (v j))),
      coeFn_mulL2Periodic (a k) (hm k) M hM (hb k) (v k), ih] with t hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]

/-! ### Part 1: `W^{1,∞}` uniformly elliptic periodic matrix fields and `A = A_s + A_a` -/

/-- A `ℤⁿ`-periodic uniformly elliptic `W^{1,∞}` (Lipschitz) real matrix field on `𝕋ⁿ`, not
assumed symmetric. Weak derivatives `∂_k A_{ij} := lipWeakDeriv (A · i j) k` lie in `L^∞`. -/
structure W1InfEllipticMatrix (n : ℕ) where
  /-- Pointwise real matrix field `A : ℝⁿ → Mat_n(ℝ)`. -/
  A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Uniform ellipticity constant `κ > 0`. -/
  κ : ℝ
  /-- Uniform Euclidean operator-norm bound `M ≥ κ`. -/
  M : ℝ
  /-- Entrywise Lipschitz constant `K` (bounding every `‖∂_k A_{ij}‖_∞`). -/
  K : NNReal
  /-- Strict positivity of `κ`. -/
  hκ : 0 < κ
  /-- Ordering `κ ≤ M`. -/
  hM : κ ≤ M
  /-- `ℤⁿ`-periodicity of every entry `A_{ij}`. -/
  periodic : ∀ i j : Fin n, IsPeriodicZ (fun x => A x i j)
  /-- Entrywise Lipschitz continuity (`A_{ij} ∈ W^{1,∞}(𝕋ⁿ; ℝ)`). -/
  lip : ∀ i j : Fin n, LipschitzWith K (fun x => A x i j)
  /-- Uniform ellipticity `κ ∑_i ξ_i² ≤ ∑_{i,j} ξ_i A_{ij}(x) ξ_j`. -/
  elliptic : ∀ (x ξ : Fin n → ℝ),
    κ * (∑ i : Fin n, ξ i ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, ξ i * A x i j * ξ j
  /-- Uniform operator-norm bound `∑_i (∑_j A_{ij}(x) ξ_j)² ≤ M² ∑_j ξ_j²`. -/
  opBound : ∀ (x ξ : Fin n → ℝ),
    ∑ i : Fin n, (∑ j : Fin n, A x i j * ξ j) ^ 2 ≤ M ^ 2 * (∑ j : Fin n, ξ j ^ 2)

/-- Every `SmoothPeriodic` function on `𝕋ⁿ` is globally Lipschitz. -/
theorem smoothPeriodic_lipschitz {n : ℕ} (f : SmoothPeriodic n) :
    ∃ K : NNReal, LipschitzWith K f.toFun := by
  choose Mj hMj_nn hMj using fun j : Fin n =>
    SmoothPeriodic.exists_bound (SmoothPeriodic.partialDeriv n j f)
  let K : NNReal := ⟨∑ j : Fin n, Mj j, Finset.sum_nonneg fun j _ => hMj_nn j⟩
  refine ⟨K, ?_⟩
  rw [← lipschitzOnWith_univ]
  refine convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ => f.smooth.differentiable (by simp) x) fun x _ =>
      ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v => ?_
  have hv : v = ∑ j : Fin n, (v j) • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    ext k; simp [Pi.single_apply]
  calc ‖fderiv ℝ f.toFun x v‖
      = ‖∑ j : Fin n, (v j) * fderiv ℝ f.toFun x (Pi.single j (1 : ℝ))‖ := by
          conv_lhs => rw [hv, map_sum]
          exact congrArg norm (Finset.sum_congr rfl fun _ _ => by simp [map_smul, smul_eq_mul])
    _ ≤ ∑ j : Fin n, |v j| * |SmoothPeriodic.partialDeriv n j f x| :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by
            rw [Real.norm_eq_abs, abs_mul, SmoothPeriodic.partialDeriv_apply])
    _ ≤ ∑ j : Fin n, ‖v‖ * Mj j := Finset.sum_le_sum fun j _ =>
          mul_le_mul (norm_le_pi_norm v j) (hMj j x) (abs_nonneg _) (norm_nonneg v)
    _ = (K : ℝ) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]; rfl

namespace W1InfEllipticMatrix

variable {n : ℕ} (A : W1InfEllipticMatrix n)

/-- Strict positivity of `M`. -/
theorem hM_pos : 0 < A.M := lt_of_lt_of_le A.hκ A.hM

/-- Measurability of every entry `A_{ij}`. -/
theorem measurable_entry (i j : Fin n) : Measurable (fun x => A.A x i j) :=
  (A.lip i j).continuous.measurable

/-- Weak partial derivative `∂_k A_{ij} ∈ L^∞(𝕋ⁿ; ℝ)` of the `(i, j)` entry. -/
def weakDeriv (k i j : Fin n) (x : Fin n → ℝ) : ℝ := lipWeakDeriv (fun y => A.A y i j) k x

theorem measurable_weakDeriv (k i j : Fin n) : Measurable (A.weakDeriv k i j) :=
  measurable_lipWeakDeriv (A.measurable_entry i j) k

theorem periodic_weakDeriv (k i j : Fin n) : IsPeriodicZ (A.weakDeriv k i j) :=
  isPeriodicZ_lipWeakDeriv (A.periodic i j) k

theorem abs_weakDeriv_le (k i j : Fin n) (x : Fin n → ℝ) : |A.weakDeriv k i j x| ≤ (A.K : ℝ) :=
  abs_lipWeakDeriv_le (A.lip i j) k x

/-- Every entry satisfies `|A_{ij}(x)| ≤ M`. -/
theorem entry_bound (x : Fin n → ℝ) (i j : Fin n) : |A.A x i j| ≤ A.M := by
  have h := A.opBound x (Pi.single j (1 : ℝ))
  have hs : ∑ b : Fin n, A.A x i b * (Pi.single j (1 : ℝ) : Fin n → ℝ) b = A.A x i j := by
    simp [Pi.single_apply]
  have hL : (A.A x i j) ^ 2 ≤ ∑ a : Fin n,
      (∑ b : Fin n, A.A x a b * (Pi.single j (1 : ℝ) : Fin n → ℝ) b) ^ 2 := by
    rw [← hs]; exact Finset.single_le_sum (f := fun a : Fin n =>
      (∑ b : Fin n, A.A x a b * (Pi.single j (1 : ℝ) : Fin n → ℝ) b) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hR : ∑ b : Fin n, ((Pi.single j (1 : ℝ) : Fin n → ℝ) b) ^ 2 = 1 := by
    simp [Pi.single_apply]
  rw [hR, mul_one] at h
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hL.trans h) A.hM_pos.le

/-- Bilinear Cauchy–Schwarz bound `|∑_{i,j} η_i A_{ij}(x) ξ_j| ≤ M ‖η‖ ‖ξ‖`. -/
theorem bilin_bound (x η ξ : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, η i * A.A x i j * ξ j| ≤
      A.M * Real.sqrt (∑ i : Fin n, η i ^ 2) * Real.sqrt (∑ j : Fin n, ξ j ^ 2) := by
  rw [show (∑ i : Fin n, ∑ j : Fin n, η i * A.A x i j * ξ j) =
      ∑ i : Fin n, η i * (∑ j : Fin n, A.A x i j * ξ j) from
    Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; simp [mul_assoc]]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i : Fin n => |η i|) (fun i : Fin n => |∑ j : Fin n, A.A x i j * ξ j|)
  simp_rw [sq_abs] at hcs
  have hR := Real.sqrt_le_sqrt (A.opBound x ξ)
  rw [Real.sqrt_mul (sq_nonneg A.M), Real.sqrt_sq A.hM_pos.le] at hR
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by rw [abs_mul])
    |>.trans hcs).trans ((mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- Pointwise transpose `Aᵀ` with the same ellipticity, norm, and Lipschitz constants. -/
def transpose : W1InfEllipticMatrix n where
  A x := (A.A x).transpose; κ := A.κ; M := A.M; K := A.K; hκ := A.hκ; hM := A.hM
  periodic i j := A.periodic j i; lip i j := A.lip j i
  elliptic x ξ := (A.elliptic x ξ).trans_eq (by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      by simp [Matrix.transpose_apply]; ring)
  opBound x ξ := by
    let η : Fin n → ℝ := fun i => ∑ j : Fin n, A.A x j i * ξ j
    have hnn : 0 ≤ ∑ i : Fin n, (η i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hself : ∑ i : Fin n, (η i) ^ 2 = ∑ j : Fin n, ∑ i : Fin n, ξ j * A.A x j i * η i := by
      calc ∑ i, (η i) ^ 2 = ∑ i, (∑ j, A.A x j i * ξ j) * η i :=
              Finset.sum_congr rfl fun _ _ => sq _
        _ = ∑ i, ∑ j, ξ j * A.A x j i * η i := Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := Finset.sum_comm
    have hle := (hself.trans_le (le_abs_self _)).trans (A.bilin_bound x ξ η)
    change ∑ i : Fin n, (η i) ^ 2 ≤ _
    by_cases h0 : Real.sqrt (∑ i : Fin n, (η i) ^ 2) = 0
    · rw [(Real.sqrt_eq_zero hnn).mp h0]; positivity
    · have hp : 0 < Real.sqrt (∑ i : Fin n, (η i) ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (show Real.sqrt (∑ i : Fin n, (η i) ^ 2) ≤ A.M * Real.sqrt (∑ j : Fin n, ξ j ^ 2) by
          nlinarith [Real.sq_sqrt hnn]) 2
      rwa [Real.sq_sqrt hnn, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hpow

private theorem lip_half_comb {f g : (Fin n → ℝ) → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hf : LipschitzWith A.K f) (hg : LipschitzWith A.K g) :
    LipschitzWith A.K (fun x => (1 / 2 : ℝ) * (f x + s * g x)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    have h1 := hf.dist_le_mul x y; have h2 := hg.dist_le_mul x y
    simp only [Real.dist_eq] at h1 h2 ⊢
    rw [show (1 / 2 : ℝ) * (f x + s * g x) - (1 / 2 : ℝ) * (f y + s * g y) =
      (1 / 2 : ℝ) * ((f x - f y) + s * (g x - g y)) by ring, abs_mul, abs_of_pos (by norm_num)]
    have hab : |s * (g x - g y)| = |g x - g y| := by
      rcases hs with rfl | rfl <;> simp [abs_sub_comm]
    linarith [abs_add_le (f x - f y) (s * (g x - g y))]

/-- Symmetric part `A_s = (A + Aᵀ) / 2`, preserving `κ`, `M`, and `K`. -/
def symmPart : W1InfEllipticMatrix n where
  A x := (1 / 2 : ℝ) • (A.A x + (A.A x).transpose)
  κ := A.κ; M := A.M; K := A.K; hκ := A.hκ; hM := A.hM
  periodic i j x m := by
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
      A.periodic i j x m, A.periodic j i x m]
  lip i j := by
    simpa [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply] using
      lip_half_comb A (Or.inl rfl) (A.lip i j) (A.lip j i)
  elliptic x ξ := by
    have h2 := A.transpose.elliptic x ξ; simp only [transpose] at h2
    rw [show ∑ i, ∑ j, ξ i * ((1 / 2 : ℝ) • (A.A x + (A.A x).transpose)) i j * ξ j =
        (1 / 2 : ℝ) * (∑ i, ∑ j, ξ i * A.A x i j * ξ j) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ξ i * (A.A x).transpose i j * ξ j) by
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
    linarith [A.elliptic x ξ]
  opBound x ξ := by
    have h2 := A.transpose.opBound x ξ; simp only [transpose] at h2
    have htri : ∑ i, (∑ j, ((1 / 2 : ℝ) • (A.A x + (A.A x).transpose)) i j * ξ j) ^ 2 ≤
        (1 / 2 : ℝ) * (∑ i, (∑ j, A.A x i j * ξ j) ^ 2) +
        (1 / 2 : ℝ) * (∑ i, (∑ j, (A.A x).transpose i j * ξ j) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
      set a := ∑ j, A.A x i j * ξ j; set b := ∑ j, (A.A x).transpose i j * ξ j
      rw [show (∑ j, ((1 / 2 : ℝ) • (A.A x + (A.A x).transpose)) i j * ξ j) = (a + b) / 2 by
        simp only [a, b, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.sum_div,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring]
      nlinarith [sq_nonneg (a - b)]
    linarith [A.opBound x ξ]

theorem symmPart_isSymm (x : Fin n → ℝ) : (A.symmPart.A x).IsSymm := by
  ext i j; simp only [symmPart, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]; ring

/-- Antisymmetric part `A_a = (A - Aᵀ) / 2`. -/
def antiPart (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A.A x - (A.A x).transpose)

theorem split_eq (x : Fin n → ℝ) : A.A x = A.symmPart.A x + A.antiPart x := by
  ext i j; simp only [symmPart, antiPart, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul]; ring

theorem antiPart_skew (x : Fin n → ℝ) (i j : Fin n) : A.antiPart x i j = -A.antiPart x j i := by
  simp only [antiPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

theorem antiPart_periodic (i j : Fin n) : IsPeriodicZ (fun x => A.antiPart x i j) := fun x m => by
  simp only [antiPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul,
    A.periodic i j x m, A.periodic j i x m]

theorem antiPart_lip (i j : Fin n) : LipschitzWith A.K (fun x => A.antiPart x i j) := by
  simpa [antiPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, sub_eq_add_neg]
    using lip_half_comb A (Or.inr rfl) (A.lip i j) (A.lip j i)

theorem antiPart_entry_bound (x : Fin n → ℝ) (i j : Fin n) : |A.antiPart x i j| ≤ A.M := by
  simp only [antiPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  rw [abs_mul, abs_of_pos (by norm_num)]
  linarith [abs_sub (A.A x i j) (A.A x j i), A.entry_bound x i j, A.entry_bound x j i]

theorem antiPart_measurable (i j : Fin n) : Measurable (fun x => A.antiPart x i j) :=
  (A.antiPart_lip i j).continuous.measurable

/-- Effective `L^∞` drift vector field `V_j(x) = -∑_i ∂_i (A_a)_{ij}(x)` with
`-div(A_a ∇u) = V · ∇u`. -/
def driftVec (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, lipWeakDeriv (fun y => A.antiPart y i j) i x

theorem driftVec_measurable (j : Fin n) : Measurable (A.driftVec j) :=
  (Finset.measurable_sum Finset.univ fun i _ =>
    measurable_lipWeakDeriv (A.antiPart_measurable i j) i).neg

theorem driftVec_periodic (j : Fin n) : IsPeriodicZ (A.driftVec j) := fun x m => by
  simp only [driftVec, neg_inj]
  exact Finset.sum_congr rfl fun i _ => isPeriodicZ_lipWeakDeriv (A.antiPart_periodic i j) i x m

theorem driftVec_abs_le (j : Fin n) (x : Fin n → ℝ) :
    |A.driftVec j x| ≤ (n : ℝ) * (A.K : ℝ) := by
  simp only [driftVec, abs_neg]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_lipWeakDeriv_le (A.antiPart_lip i j) i x)).trans_eq
    (by simp)

/-- Canonical coercion from a uniformly elliptic bounded `SmoothPeriodic` matrix field. -/
def ofSmoothPeriodic (A : Matrix (Fin n) (Fin n) (SmoothPeriodic n))
    (κ M : ℝ) (hκ : 0 < κ) (hM : κ ≤ M)
    (helliptic : ∀ (x ξ : Fin n → ℝ),
      κ * (∑ i : Fin n, ξ i ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, ξ i * A i j x * ξ j)
    (hopBound : ∀ (x ξ : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, A i j x * ξ j) ^ 2 ≤ M ^ 2 * (∑ j : Fin n, ξ j ^ 2)) :
    W1InfEllipticMatrix n :=
  let hlip : ∀ p : Fin n × Fin n, ∃ K : NNReal, LipschitzWith K (fun x => A p.1 p.2 x) :=
    fun p => smoothPeriodic_lipschitz (A p.1 p.2)
  { A := fun x => Matrix.of fun i j => A i j x, κ := κ, M := M, hκ := hκ, hM := hM
    K := Finset.univ.sup fun p : Fin n × Fin n => Classical.choose (hlip p)
    periodic := fun i j => (A i j).periodic
    lip := fun i j => (Classical.choose_spec (hlip (i, j))).weaken
      (Finset.le_sup (f := fun p : Fin n × Fin n => Classical.choose (hlip p))
        (Finset.mem_univ (i, j)))
    elliptic := helliptic, opBound := hopBound }

end W1InfEllipticMatrix

/-! ### Part 2: Real & complex spaces, `realGradOp`, drift reduction, and `AKMData` -/

/-- Canonical embedding `H¹(𝕋ⁿ) →L[ℝ] H⁰(𝕋ⁿ)`. -/
abbrev embedH1 (n : ℕ) : SobolevScalar n 1 →L[ℝ] SobolevScalar n 0 :=
  sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)

/-- Real `L²(𝕋ⁿ; ℝⁿ)` vector-field space. -/
abbrev RealVec (n : ℕ) : Type := WithLp 2 (Fin n → SobolevScalar n 0)

/-- Complex scalar `L²(𝕋ⁿ; ℂ)` Hilbert space `H₀`. -/
abbrev KatoH0 (n : ℕ) : Type := Complexify (SobolevScalar n 0)

/-- Complex vector-field `L²(𝕋ⁿ; ℂⁿ)` Hilbert space `H₁`. -/
abbrev KatoH1 (n : ℕ) : Type := Complexify (RealVec n)

private theorem akm_Q0_apply_csmul {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) {t : ℝ} (ht : t ≠ 0) (f : H₀) :
    D.Q0 t f = (t : ℂ) • (D.P0Dom t f).apply := by
  rw [D.Q0_apply ht]; exact (algebraMap_smul ℂ t _).symm

private theorem akm_TP0Div_apply_csmul {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    D.TP0Div t v = (t : ℂ) • (D.P0DivDom t v).apply := by
  have h1 : D.TP0Div t v = t • (D.P0DivDom t v).apply := by
    simp only [AKMData.TP0Div, AKMData.clmOfReal, dite_eq_left ht,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]
  rw [h1]; exact (algebraMap_smul ℂ t _).symm

private theorem akm_P0Div_apply_val {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    D.P0Div t v = (D.P0DivDom t v).val := by
  simp only [AKMData.P0Div, AKMData.clmOfReal, dite_eq_left ht,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]

private theorem embedH1_coeff {n : ℕ} (u : SobolevScalar n 1) (m : Freq n) :
    (embedH1 n u).coeff m = u.coeff m := sobolevEmbed_coeff _ u m

/-- Bounded gradient `∇ : H¹(𝕋ⁿ) →L[ℝ] L²(𝕋ⁿ; ℝⁿ)`. -/
def realGradCLM (n : ℕ) : SobolevScalar n 1 →L[ℝ] RealVec n :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 fun j => partialDeriv n j 0 1 (by norm_num) u
      map_add' := fun u v => WithLp.ofLp_injective 2 (funext fun j => map_add _ u v)
      map_smul' := fun r u => WithLp.ofLp_injective 2 (funext fun j => map_smul _ r u) }
    1 fun u => by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u)
      change ‖WithLp.toLp 2 (fun j => partialDeriv n j 0 1 (by norm_num) u)‖ ^ 2 ≤ ‖u‖ ^ 2
      rw [PiLp.norm_sq_eq_of_L2, norm_H1_sq_eq n u]; linarith [sq_nonneg ‖embedH1 n u‖]

@[simp] theorem realGradCLM_coord {n : ℕ} (u : SobolevScalar n 1) (j : Fin n) :
    (realGradCLM n u).ofLp j = partialDeriv n j 0 1 (by norm_num) u := rfl

theorem realGradCLM_norm_sq_eq {n : ℕ} (u : SobolevScalar n 1) :
    ‖realGradCLM n u‖ ^ 2 = ∑ j : Fin n, ‖partialDeriv n j 0 1 (by norm_num) u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [realGradCLM_coord]

theorem norm_H1_sq_eq_realGrad {n : ℕ} (u : SobolevScalar n 1) :
    ‖u‖ ^ 2 = ‖embedH1 n u‖ ^ 2 + ‖realGradCLM n u‖ ^ 2 := by
  rw [norm_H1_sq_eq n u, realGradCLM_norm_sq_eq]

/-- Closed densely defined real gradient `∇ : H⁰ →ₗ.[ℝ] L²(𝕋ⁿ; ℝⁿ)` with domain `H¹`. -/
def realGradOp (n : ℕ) : SobolevScalar n 0 →ₗ.[ℝ] RealVec n where
  domain := LinearMap.range (embedH1 n).toLinearMap
  toFun :=
    { toFun := fun x => realGradCLM n (Classical.choose x.2)
      map_add' := fun x y => by
        have heq := sobolevEmbed_injective (n := n) (by norm_num : (0 : ℝ) ≤ 1)
          ((Classical.choose_spec (x + y).2).trans (by
            rw [map_add]; exact congrArg₂ (· + ·) (Classical.choose_spec x.2).symm
              (Classical.choose_spec y.2).symm))
        change realGradCLM n (Classical.choose (x + y).2) = _; rw [heq, map_add]
      map_smul' := fun r x => by
        have heq := sobolevEmbed_injective (n := n) (by norm_num : (0 : ℝ) ≤ 1)
          ((Classical.choose_spec (r • x).2).trans (by
            rw [map_smul]; exact congrArg (r • ·) (Classical.choose_spec x.2).symm))
        change realGradCLM n (Classical.choose (r • x).2) =
          r • realGradCLM n (Classical.choose x.2)
        rw [heq, map_smul] }

theorem embed_mem_realGradOp {n : ℕ} (u : SobolevScalar n 1) :
    embedH1 n u ∈ (realGradOp n).domain := ⟨u, rfl⟩

theorem realGradOp_apply_embed {n : ℕ} (u : SobolevScalar n 1) :
    realGradOp n ⟨embedH1 n u, embed_mem_realGradOp u⟩ = realGradCLM n u := by
  have heq := sobolevEmbed_injective (by norm_num : (0 : ℝ) ≤ 1)
    (Classical.choose_spec (embed_mem_realGradOp u))
  change realGradCLM n (Classical.choose (embed_mem_realGradOp u)) = _; rw [heq]

private theorem realGradOp_apply_eq {n : ℕ} (a : (realGradOp n).domain) (b : SobolevScalar n 1)
    (h : embedH1 n b = a.1) : realGradOp n a = realGradCLM n b :=
  (congrArg (realGradOp n) (Subtype.ext h.symm)).trans (realGradOp_apply_embed b)

theorem realGradOp_dense (n : ℕ) : Dense ((realGradOp n).domain : Set (SobolevScalar n 0)) :=
  sobolevEmbed_denseRange (by norm_num : (0 : ℝ) ≤ 1)

theorem realGradOp_isClosed (n : ℕ) : (realGradOp n).IsClosed :=
  isSeqClosed_iff_isClosed.mp fun x p hx ht => by
    have hu_ex : ∀ k, ∃ u : SobolevScalar n 1, embedH1 n u = (x k).1 ∧ realGradCLM n u = (x k).2 :=
      fun k => by
        obtain ⟨hy, h2⟩ := mem_graph_iff_dom.mp (hx k); obtain ⟨u, hu⟩ := hy
        exact ⟨u, hu, (realGradOp_apply_eq ⟨(x k).1, ⟨u, hu⟩⟩ u hu).symm.trans h2⟩
    choose u hu1 hu2 using hu_ex
    have hc : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp
        (continuous_fst.tendsto p |>.comp ht).cauchySeq (ε / 2) (half_pos hε)
      obtain ⟨N2, hN2⟩ := Metric.cauchySeq_iff.mp
        (continuous_snd.tendsto p |>.comp ht).cauchySeq (ε / 2) (half_pos hε)
      refine ⟨max N1 N2, fun a ha b hb => ?_⟩
      have h1 : ‖(x a).1 - (x b).1‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN1 a (le_trans (le_max_left _ _) ha)
          b (le_trans (le_max_left _ _) hb)
      have h2 : ‖(x a).2 - (x b).2‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN2 a (le_trans (le_max_right _ _) ha)
          b (le_trans (le_max_right _ _) hb)
      rw [← hu1 a, ← hu1 b, ← map_sub] at h1; rw [← hu2 a, ← hu2 b, ← map_sub] at h2
      rw [dist_eq_norm]
      nlinarith [pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num : 2 ≠ 0),
        pow_lt_pow_left₀ h2 (norm_nonneg _) (by norm_num : 2 ≠ 0),
        norm_H1_sq_eq_realGrad (u a - u b), norm_nonneg (u a - u b)]
    obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hc
    have hp1 : embedH1 n u₀ = p.1 := tendsto_nhds_unique
      ((((embedH1 n).continuous.tendsto u₀).comp hu₀).congr hu1)
      (continuous_fst.tendsto p |>.comp ht)
    have hp2 : realGradCLM n u₀ = p.2 := tendsto_nhds_unique
      ((((realGradCLM n).continuous.tendsto u₀).comp hu₀).congr hu2)
      (continuous_snd.tendsto p |>.comp ht)
    exact mem_graph_iff_dom.mpr ⟨⟨u₀, hp1⟩,
      (realGradOp_apply_eq ⟨p.1, ⟨u₀, hp1⟩⟩ u₀ hp1).trans hp2⟩

/-- Characterization of `ker(∇)` as functions supported on the zero Fourier mode. -/
theorem mem_ker_realGradOp_iff {n : ℕ} (u : SobolevScalar n 0) :
    u ∈ kerSub (realGradOp n) ↔ ∀ m : Freq n, m ≠ 0 → u.coeff m = 0 := by
  rw [mem_kerSub_iff]; constructor
  · rintro ⟨hu, h0⟩ m hm; obtain ⟨v, hv⟩ := hu
    have hg0 : realGradCLM n v = 0 := (realGradOp_apply_eq ⟨u, ⟨v, hv⟩⟩ v hv).symm.trans h0
    have hsum := realGradCLM_norm_sq_eq v; rw [hg0, norm_zero, zero_pow (by norm_num)] at hsum
    obtain ⟨j, hj⟩ : ∃ j : Fin n, m j ≠ 0 := by
      by_contra h; push Not at h; exact hm (funext h)
    have hj0 : partialDeriv n j 0 1 (by norm_num) v = 0 := norm_eq_zero.mp (by
      have := Finset.single_le_sum (f := fun i : Fin n =>
        ‖partialDeriv n i 0 1 (by norm_num) v‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [norm_nonneg (partialDeriv n j 0 1 (by norm_num) v)])
    have hc := congrArg (fun w : SobolevScalar n 0 => w.coeff m) hj0; rw [partialDeriv_coeff] at hc
    rw [← hv]; change (embedH1 n v).coeff m = 0
    rw [embedH1_coeff, (mul_eq_zero.mp hc).resolve_left (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hj)))
      Complex.I_ne_zero)]
  · intro hz
    have hmem : Memℓp (fun m => (sobolevWeight 1 m : ℂ) * u.coeff m) 2 :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
        (summable_of_ne_finset_zero (s := {0}) fun m hm => by
          simp only [Finset.mem_singleton] at hm; simp [hz m hm])
    let v : SobolevScalar n 1 := ⟨u.coeff, u.herm, hmem⟩
    have hv : embedH1 n v = u := by ext m; exact embedH1_coeff v m
    refine ⟨⟨v, hv⟩, (realGradOp_apply_eq ⟨u, ⟨v, hv⟩⟩ v hv).trans ?_⟩
    apply WithLp.ofLp_injective 2; funext j; ext m; rw [realGradCLM_coord, partialDeriv_coeff]
    by_cases hm : m = 0
    · subst hm; simp
    · change _ * u.coeff m = 0; simp [hz m hm]

/-- Exact periodic Poincaré inequality on `𝕋ⁿ`: `2π ‖u‖_{L²} ≤ ‖∇ u‖_{L²}` on `(ker ∇)ᗮ`. -/
theorem realGradOp_poincare {n : ℕ} (u : SobolevScalar n 1)
    (hu : embedH1 n u ∈ (kerSub (realGradOp n))ᗮ) :
    2 * Real.pi * ‖embedH1 n u‖ ≤ ‖realGradCLM n u‖ := by
  have hc0 : u.coeff 0 = 0 := by
    let e0 : SobolevScalar n 0 := modeScalar n 0 0 1
    have h0 := hu e0 ((mem_ker_realGradOp_iff e0).mpr fun m hm => by simp [e0, modeScalar, hm])
    rw [real_inner_comm] at h0
    have hre := modeScalar_inner (embedH1 n u) 0 1
    rw [h0, map_one, mul_one, embedH1_coeff] at hre
    have him : (u.coeff 0).im = 0 := by
      have hh := congrArg Complex.im (u.herm 0); simp only [neg_zero, Complex.conj_im] at hh
      linarith
    exact Complex.ext (show (u.coeff 0).re = 0 by linarith) him
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, realGradCLM_norm_sq_eq, SobolevScalar.norm_sq_eq_tsum]
  simp_rw [SobolevScalar.norm_sq_eq_tsum]
  rw [← Summable.tsum_finsetSum fun _ _ => SobolevScalar.summable_weighted_norm_sq _,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun m => ?_)
    ((SobolevScalar.summable_weighted_norm_sq _).mul_left _)
    (summable_sum fun _ _ => SobolevScalar.summable_weighted_norm_sq _)
  by_cases hm : m = 0
  · subst hm; simp [hc0]
  · have hsum : ∑ j : Fin n, (sobolevWeight 0 m) ^ 2 *
        ‖(partialDeriv n j 0 1 (by norm_num) u).coeff m‖ ^ 2 =
        (2 * Real.pi) ^ 2 * freqNormSq m * ‖u.coeff m‖ ^ 2 := by
      rw [freqNormSq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [sobolevWeight_zero, one_pow, one_mul, partialDeriv_coeff, norm_mul, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hsum, sobolevWeight_zero, one_pow, one_mul, embedH1_coeff, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg _) (freqNormSq_ge_one_of_ne_zero hm)) (sq_nonneg _)

/-- Real matrix multiplication linear map `L²(𝕋ⁿ; ℝⁿ) →ₗ[ℝ] L²(𝕋ⁿ; ℝⁿ)`. -/
def mulMatrixLinear {n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hmeas : ∀ i j, Measurable (fun x => A x i j)) (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ x i j, |A x i j| ≤ M) : RealVec n →ₗ[ℝ] RealVec n where
  toFun v := WithLp.toLp 2 fun i => ∑ j : Fin n,
    mulL2PeriodicCLM (fun x => A x i j) (hmeas i j) M hM (fun x => hbd x i j) (v.ofLp j)
  map_add' _ _ := WithLp.ofLp_injective 2 (funext fun _ => by simp [Finset.sum_add_distrib])
  map_smul' _ _ := WithLp.ofLp_injective 2 (funext fun _ => by simp [Finset.smul_sum])

/-- Operator-norm bound for `mulMatrixLinear`. -/
theorem mulMatrixLinear_bound {n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hmeas : ∀ i j, Measurable (fun x => A x i j)) (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ x i j, |A x i j| ≤ M)
    (hop : ∀ (x ξ : Fin n → ℝ), ∑ i : Fin n, (∑ j : Fin n, A x i j * ξ j) ^ 2 ≤
      M ^ 2 * ∑ j : Fin n, ξ j ^ 2) (v : RealVec n) :
    ‖mulMatrixLinear A hmeas M hM hbd v‖ ≤ M * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hM (norm_nonneg v))
  let f : Fin n → Lp ℝ 2 (torusMeasure n) := fun j => (torusL2Equiv n).symm (v.ofLp j)
  have hsq : ∀ j, Integrable (fun t => (f j t) ^ 2) (torusMeasure n) :=
    fun j => (Lp.memLp (f j)).integrable_sq
  have hsi : Integrable (fun t => ∑ j : Fin n, (f j t) ^ 2) (torusMeasure n) :=
    int_finset_sum Finset.univ fun j _ => hsq j
  have hc : ∀ i : Fin n, ‖(mulMatrixLinear A hmeas M hM hbd v).ofLp i‖ ^ 2 =
      ∫ t, (∑ j : Fin n, periodicToTorusFun (fun x => A x i j) t *
        f j t) ^ 2 ∂(torusMeasure n) := fun i => by
    rw [← (torusL2Equiv n).symm.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulPeriodicSum_ae (fun j x => A x i j) (fun j => hmeas i j) M hM
      (fun j x => hbd x i j) v.ofLp Finset.univ] with t ht
    simp only [RCLike.inner_apply, conj_trivial]
    have ht' : ((torusL2Equiv n).symm ((mulMatrixLinear A hmeas M hM hbd v).ofLp i)) t =
        ∑ j : Fin n, periodicToTorusFun (fun x => A x i j) t * f j t := ht
    change ((torusL2Equiv n).symm ((mulMatrixLinear A hmeas M hM hbd v).ofLp i)) t *
      ((torusL2Equiv n).symm ((mulMatrixLinear A hmeas M hM hbd v).ofLp i)) t = _
    rw [ht', sq]
  have hii : ∀ i : Fin n, Integrable
      (fun t => (∑ j : Fin n, periodicToTorusFun (fun x => A x i j) t * f j t) ^ 2)
      (torusMeasure n) := fun i => by
    have ham : AEStronglyMeasurable
        (fun t => (∑ j : Fin n, periodicToTorusFun (fun x => A x i j) t * f j t) ^ 2)
        (torusMeasure n) :=
      ((Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
        (measurable_periodicToTorusFun (hmeas i j)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (f j))).congr (Eventually.of_forall fun _ => by simp)).pow 2
    refine (hsi.const_mul ((n : ℝ) * M ^ 2)).mono' ham (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun j : Fin n => |periodicToTorusFun (fun x => A x i j) t * f j t|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have h1 := pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans hcs) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    refine h1.trans ?_; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    rw [sq_abs, mul_pow]
    have hb2 := pow_le_pow_left₀ (abs_nonneg _)
      (hbd (fun k => (AddCircle.equivIoc (1 : ℝ) 0 (t k)).1) i j) 2
    rw [sq_abs] at hb2; exact mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
  have hvn : ‖v‖ ^ 2 = ∫ t, ∑ j : Fin n, (f j t) ^ 2 ∂(torusMeasure n) := by
    rw [PiLp.norm_sq_eq_of_L2, integral_finset_sum_eq Finset.univ fun j _ => hsq j]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← (torusL2Equiv n).symm.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ => by
        simp only [RCLike.inner_apply, conj_trivial]; exact (sq _).symm)
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [hc]
  rw [← integral_finset_sum_eq Finset.univ fun i _ => hii i, mul_pow, hvn, ← integral_const_mul]
  exact integral_mono (int_finset_sum Finset.univ fun i _ => hii i) (hsi.const_mul (M ^ 2))
    fun t => hop (fun k => (AddCircle.equivIoc (1 : ℝ) 0 (t k)).1) (fun j => f j t)

/-- Bounded matrix multiplication operator `M_A : L²(𝕋ⁿ; ℝⁿ) →L[ℝ] L²(𝕋ⁿ; ℝⁿ)`. -/
def mulMatrixRealCLM {n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hmeas : ∀ i j, Measurable (fun x => A x i j)) (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ x i j, |A x i j| ≤ M)
    (hop : ∀ (x ξ : Fin n → ℝ), ∑ i : Fin n, (∑ j : Fin n, A x i j * ξ j) ^ 2 ≤
      M ^ 2 * ∑ j : Fin n, ξ j ^ 2) : RealVec n →L[ℝ] RealVec n :=
  LinearMap.mkContinuous (mulMatrixLinear A hmeas M hM hbd) M
    (mulMatrixLinear_bound A hmeas M hM hbd hop)

theorem mulMatrixRealCLM_coord {n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hmeas : ∀ i j, Measurable (fun x => A x i j)) (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ x i j, |A x i j| ≤ M)
    (hop : ∀ (x ξ : Fin n → ℝ), ∑ i : Fin n, (∑ j : Fin n, A x i j * ξ j) ^ 2 ≤
      M ^ 2 * ∑ j : Fin n, ξ j ^ 2) (v : RealVec n) (i : Fin n) :
    (mulMatrixRealCLM A hmeas M hM hbd hop v).ofLp i =
      ∑ j : Fin n, mulL2PeriodicCLM (fun x => A x i j) (hmeas i j) M hM (fun x => hbd x i j)
        (v.ofLp j) := rfl

/-- Real matrix multiplication operator associated to `A : W1InfEllipticMatrix n`. -/
def W1InfEllipticMatrix.mulRealCLM {n : ℕ} (A : W1InfEllipticMatrix n) :
    RealVec n →L[ℝ] RealVec n :=
  mulMatrixRealCLM A.A A.measurable_entry A.M A.hM_pos.le A.entry_bound A.opBound

theorem W1InfEllipticMatrix.opNorm_mulRealCLM_le {n : ℕ} (A : W1InfEllipticMatrix n) :
    ‖A.mulRealCLM‖ ≤ A.M :=
  LinearMap.mkContinuous_norm_le _ A.hM_pos.le
    (mulMatrixLinear_bound A.A A.measurable_entry A.M A.hM_pos.le A.entry_bound A.opBound)

/-- Uniform ellipticity of `A.mulRealCLM` on `RealVec n`. -/
theorem W1InfEllipticMatrix.mulRealCLM_elliptic {n : ℕ} (A : W1InfEllipticMatrix n)
    (v : RealVec n) : A.κ * ‖v‖ ^ 2 ≤ ⟪v, A.mulRealCLM v⟫_ℝ := by
  let f : Fin n → Lp ℝ 2 (torusMeasure n) := fun j => (torusL2Equiv n).symm (v.ofLp j)
  have hsq : ∀ j, Integrable (fun t => (f j t) ^ 2) (torusMeasure n) :=
    fun j => (Lp.memLp (f j)).integrable_sq
  have hpr : ∀ i j, Integrable
      (fun t => f i t * periodicToTorusFun (fun x => A.A x i j) t * f j t) (torusMeasure n) :=
    fun i j => ((Lp.memLp (f i)).integrable_mul (Lp.memLp (f j))).norm.const_mul A.M |>.mono'
      (((Lp.aestronglyMeasurable (f i)).mul
        (measurable_periodicToTorusFun (A.measurable_entry i j)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (f j)))
      (Eventually.of_forall fun t => by
        change |f i t * periodicToTorusFun (fun x => A.A x i j) t * f j t| ≤ A.M * |f i t * f j t|
        rw [abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul_of_nonneg_left (A.entry_bound
          (fun k => (AddCircle.equivIoc (1 : ℝ) 0 (t k)).1) i j) (abs_nonneg (f i t))
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg (f j t))).trans_eq (by ring))
  have hL : ‖v‖ ^ 2 = ∫ t, ∑ i : Fin n, (f i t) ^ 2 ∂(torusMeasure n) := by
    rw [PiLp.norm_sq_eq_of_L2, integral_finset_sum_eq Finset.univ fun i _ => hsq i]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← (torusL2Equiv n).symm.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ => by
        simp only [RCLike.inner_apply, conj_trivial]; exact (sq _).symm)
  have hR : ⟪v, A.mulRealCLM v⟫_ℝ = ∫ t, ∑ i : Fin n, ∑ j : Fin n,
      f i t * periodicToTorusFun (fun x => A.A x i j) t * f j t ∂(torusMeasure n) := by
    rw [PiLp.inner_apply, integral_finset_sum_eq Finset.univ fun i _ =>
      int_finset_sum Finset.univ fun j _ => hpr i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (torusL2Equiv n).symm.inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulPeriodicSum_ae (fun j x => A.A x i j) (fun j => A.measurable_entry i j)
      A.M A.hM_pos.le (fun j x => A.entry_bound x i j) v.ofLp Finset.univ] with t ht
    simp only [RCLike.inner_apply, conj_trivial]
    change ((torusL2Equiv n).symm ((A.mulRealCLM v).ofLp i)) t * f i t = _
    rw [show ((torusL2Equiv n).symm ((A.mulRealCLM v).ofLp i)) t =
      ∑ j : Fin n, periodicToTorusFun (fun x => A.A x i j) t * f j t from ht, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR, ← integral_const_mul]
  exact integral_mono ((int_finset_sum Finset.univ fun i _ => hsq i).const_mul A.κ)
    (int_finset_sum Finset.univ fun i _ => int_finset_sum Finset.univ fun j _ => hpr i j)
    fun t => A.elliptic (fun k => (AddCircle.equivIoc (1 : ℝ) 0 (t k)).1) (fun i => f i t)

/-- Congruence lemma for `mulL2PeriodicCLM` under pointwise equal periodic symbols. -/
theorem mulL2Periodic_congr {n : ℕ} {a b : (Fin n → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (ba : ∀ x, |a x| ≤ M₁) (bb : ∀ x, |b x| ≤ M₂) (hab : ∀ x, a x = b x) :
    mulL2PeriodicCLM a ha M₁ hM₁ ba = mulL2PeriodicCLM b hb M₂ hM₂ bb := by
  ext u : 1; apply (torusL2Equiv n).symm.injective; apply Lp.ext
  filter_upwards [coeFn_mulL2Periodic a ha M₁ hM₁ ba u,
    coeFn_mulL2Periodic b hb M₂ hM₂ bb u] with t h1 h2
  rw [h1, h2]; exact congrArg (· * _) (hab _)

/-- Exact real adjoint identity `(A.mulRealCLM).adjoint = A.transpose.mulRealCLM`. -/
theorem W1InfEllipticMatrix.mulRealCLM_adjoint {n : ℕ} (A : W1InfEllipticMatrix n) :
    A.mulRealCLM.adjoint = A.transpose.mulRealCLM := by
  ext v : 1; apply ext_inner_right ℝ; intro w
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [W1InfEllipticMatrix.mulRealCLM, mulMatrixRealCLM_coord, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mulL2Periodic_congr (A.transpose.measurable_entry j i) (A.measurable_entry i j)
    A.transpose.M A.M A.transpose.hM_pos.le A.hM_pos.le
    (fun x => A.transpose.entry_bound x j i) (fun x => A.entry_bound x i j) (fun _ => rfl)]
  exact (mulL2FunCLM_isSymmetric
    (periodicToTorusFun (fun x => A.A x i j))
    (measurable_periodicToTorusFun (A.measurable_entry i j)).aestronglyMeasurable
    A.M A.hM_pos.le (Eventually.of_forall fun _ => A.entry_bound _ i j) (v.ofLp i) (w.ofLp j)).symm

/-- Real antisymmetric matrix multiplication operator `M_{A_a} : RealVec n →L[ℝ] RealVec n`. -/
def W1InfEllipticMatrix.antiMulRealCLM {n : ℕ} (A : W1InfEllipticMatrix n) :
    RealVec n →L[ℝ] RealVec n := A.mulRealCLM - A.symmPart.mulRealCLM

theorem W1InfEllipticMatrix.antiMulRealCLM_coord {n : ℕ} (A : W1InfEllipticMatrix n)
    (v : RealVec n) (i : Fin n) :
    (A.antiMulRealCLM v).ofLp i =
      ∑ j : Fin n, mulL2PeriodicCLM (fun x => A.antiPart x i j) (A.antiPart_measurable i j)
        A.M A.hM_pos.le (fun x => A.antiPart_entry_bound x i j) (v.ofLp j) := by
  change (A.mulRealCLM v).ofLp i - (A.symmPart.mulRealCLM v).ofLp i = _
  rw [W1InfEllipticMatrix.mulRealCLM, W1InfEllipticMatrix.mulRealCLM,
    mulMatrixRealCLM_coord, mulMatrixRealCLM_coord, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => (torusL2Equiv n).symm.injective (Lp.ext ?_)
  let u1 := mulL2PeriodicCLM (fun x => A.A x i j) (A.measurable_entry i j)
    A.M A.hM_pos.le (fun x => A.entry_bound x i j) (v.ofLp j)
  let u2 := mulL2PeriodicCLM (fun x => A.symmPart.A x i j) (A.symmPart.measurable_entry i j)
    A.M A.hM_pos.le (fun x => A.symmPart.entry_bound x i j) (v.ofLp j)
  let g1 : Lp ℝ 2 (torusMeasure n) := (torusL2Equiv n).symm u1
  let g2 : Lp ℝ 2 (torusMeasure n) := (torusL2Equiv n).symm u2
  have hsub_eq : ((torusL2Equiv n).symm (u1 - u2) : UnitAddTorus (Fin n) → ℝ) =
      ((g1 - g2 : Lp ℝ 2 (torusMeasure n)) : UnitAddTorus (Fin n) → ℝ) :=
    congrArg (fun z : Lp ℝ 2 (torusMeasure n) => (z : UnitAddTorus (Fin n) → ℝ)) (map_sub _ u1 u2)
  change ((torusL2Equiv n).symm (u1 - u2) : UnitAddTorus (Fin n) → ℝ) =ᵐ[torusMeasure n] _
  rw [hsub_eq]
  filter_upwards [Lp.coeFn_sub g1 g2,
    coeFn_mulL2Periodic (fun x => A.A x i j) (A.measurable_entry i j) A.M A.hM_pos.le
      (fun x => A.entry_bound x i j) (v.ofLp j),
    coeFn_mulL2Periodic (fun x => A.symmPart.A x i j) (A.symmPart.measurable_entry i j)
      A.M A.hM_pos.le (fun x => A.symmPart.entry_bound x i j) (v.ofLp j),
    coeFn_mulL2Periodic (fun x => A.antiPart x i j) (A.antiPart_measurable i j)
      A.M A.hM_pos.le (fun x => A.antiPart_entry_bound x i j) (v.ofLp j)] with t hsub h1 h2 h3
  rw [hsub, Pi.sub_apply, h1, h2, h3]
  have hsp := congrFun (congrFun (A.split_eq (fun k => (AddCircle.equivIoc (1 : ℝ) 0 (t k)).1))
    i) j
  simp only [Matrix.add_apply] at hsp
  change A.A _ i j * _ - A.symmPart.A _ i j * _ = A.antiPart _ i j * _; rw [hsp]; ring

/-- Real first-order drift operator `v ↦ V · v : RealVec n →L[ℝ] SobolevScalar n 0`. -/
def W1InfEllipticMatrix.driftOpReal {n : ℕ} (A : W1InfEllipticMatrix n) :
    RealVec n →L[ℝ] SobolevScalar n 0 :=
  LinearMap.mkContinuous
    { toFun := fun v => ∑ j : Fin n, mulL2PeriodicCLM (A.driftVec j) (A.driftVec_measurable j)
        ((n : ℝ) * (A.K : ℝ)) (by positivity) (A.driftVec_abs_le j) (v.ofLp j)
      map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum] }
    (Real.sqrt (n : ℝ) * ((n : ℝ) * (A.K : ℝ))) fun v => by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun j : Fin n => ‖v.ofLp j‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      exact (((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        ((mulL2PeriodicCLM _ _ _ _ _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (opNorm_mulL2PeriodicCLM_le _ _ _ _ _)
            (norm_nonneg _)))).trans_eq (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by
          rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg v)]; ring))

/-- Complexified first-order drift operator `v ↦ V · v : KatoH1 n →L[ℂ] KatoH0 n`. -/
def W1InfEllipticMatrix.driftOp {n : ℕ} (A : W1InfEllipticMatrix n) :
    KatoH1 n →L[ℂ] KatoH0 n := Complexify.mapCLM A.driftOpReal

/-- Exact antisymmetric divergence reduction (real): `⟪∇w, A_a ∇u⟫ = ⟪w, V · ∇u⟫`. -/
theorem W1InfEllipticMatrix.antisymm_div_eq_drift_real {n : ℕ} (A : W1InfEllipticMatrix n)
    (w u : SobolevScalar n 1) :
    ⟪realGradCLM n w, A.antiMulRealCLM (realGradCLM n u)⟫_ℝ =
      ⟪embedH1 n w, A.driftOpReal (realGradCLM n u)⟫_ℝ := by
  let lhs : SobolevScalar n 1 →L[ℝ] ℝ :=
    (innerSL ℝ (realGradCLM n w)).comp (A.antiMulRealCLM.comp (realGradCLM n))
  let rhs : SobolevScalar n 1 →L[ℝ] ℝ :=
    (innerSL ℝ (embedH1 n w)).comp (A.driftOpReal.comp (realGradCLM n))
  suffices hH2 : ∀ u2 : SobolevScalar n 2,
      lhs (sobolevEmbed (by norm_num : (1 : ℝ) ≤ 2) u2) =
      rhs (sobolevEmbed (by norm_num : (1 : ℝ) ≤ 2) u2) by
    have hd : DenseRange (sobolevEmbed (n := n) (by norm_num : (1 : ℝ) ≤ 2)) :=
      sobolevEmbed_denseRange (n := n) (by norm_num : (1 : ℝ) ≤ 2)
    exact closure_minimal (by rintro _ ⟨u2, rfl⟩; exact hH2 u2)
      (isClosed_eq lhs.continuous rhs.continuous) (hd u)
  intro u2
  let du : Fin n → SobolevScalar n 1 := fun j => partialDeriv n j 1 2 (by norm_num) u2
  have hdu_emb : ∀ j, embedH1 n (du j) =
      partialDeriv n j 0 1 (by norm_num) (sobolevEmbed (by norm_num : (1 : ℝ) ≤ 2) u2) :=
    fun j => by
      ext m; rw [embedH1_coeff, partialDeriv_coeff, partialDeriv_coeff, sobolevEmbed_coeff]
  let mulAaH1 : Fin n → Fin n → SobolevScalar n 1 →L[ℝ] SobolevScalar n 1 := fun i j =>
    mulLipH1CLM (fun x => A.antiPart x i j) (A.antiPart_lip i j)
      (A.antiPart_periodic i j) A.M A.hM_pos.le (fun x => A.antiPart_entry_bound x i j)
  let mulAaL2 : Fin n → Fin n → SobolevScalar n 0 →L[ℝ] SobolevScalar n 0 := fun i j =>
    mulL2PeriodicCLM (fun x => A.antiPart x i j)
      (A.antiPart_measurable i j) A.M A.hM_pos.le (fun x => A.antiPart_entry_bound x i j)
  let muldAa : Fin n → Fin n → SobolevScalar n 0 →L[ℝ] SobolevScalar n 0 := fun i j =>
    mulL2PeriodicCLM (lipWeakDeriv (fun x => A.antiPart x i j) i)
      (measurable_lipWeakDeriv (A.antiPart_measurable i j) i)
      (A.K : ℝ) A.K.coe_nonneg (abs_lipWeakDeriv_le (A.antiPart_lip i j) i)
  have hL : lhs (sobolevEmbed (by norm_num : (1 : ℝ) ≤ 2) u2) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪embedH1 n w,
        -(muldAa i j (embedH1 n (du j)) +
          mulAaL2 i j (partialDeriv n i 0 1 (by norm_num) (du j)))⟫_ℝ := by
    change ⟪realGradCLM n w, A.antiMulRealCLM _⟫_ℝ = _; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [A.antiMulRealCLM_coord, inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    change ⟪(realGradCLM n w).ofLp i, mulAaL2 i j ((realGradCLM n _).ofLp j)⟫_ℝ = _
    rw [realGradCLM_coord, realGradCLM_coord, ← hdu_emb j,
      ← mulLipH1CLM_embed _ (A.antiPart_lip i j) (A.antiPart_periodic i j) _ _ _ (du j),
      partialDeriv_skew n i w (mulAaH1 i j (du j)),
      mulLipH1CLM_leibniz _ (A.antiPart_lip i j) (A.antiPart_periodic i j) _ _ _ i (du j),
      ← inner_neg_right]
  have hcancel : ∑ i : Fin n, ∑ j : Fin n,
      mulAaL2 i j (partialDeriv n i 0 1 (by norm_num) (du j)) = 0 := by
    have hskew : ∀ i j, mulAaL2 i j (partialDeriv n i 0 1 (by norm_num) (du j)) =
        -mulAaL2 j i (partialDeriv n j 0 1 (by norm_num) (du i)) := fun i j => by
      have hcomm : partialDeriv n i 0 1 (by norm_num) (du j) =
          partialDeriv n j 0 1 (by norm_num) (du i) := by ext m; simp [du]; ring
      rw [hcomm]; apply (torusL2Equiv n).symm.injective; apply Lp.ext; rw [map_neg]
      let g := partialDeriv n j 0 1 (by norm_num) (du i)
      filter_upwards [Lp.coeFn_neg ((torusL2Equiv n).symm (mulAaL2 j i g)),
        coeFn_mulL2Periodic (fun x => A.antiPart x i j) (A.antiPart_measurable i j)
          A.M A.hM_pos.le (fun x => A.antiPart_entry_bound x i j) g,
        coeFn_mulL2Periodic (fun x => A.antiPart x j i) (A.antiPart_measurable j i)
          A.M A.hM_pos.le (fun x => A.antiPart_entry_bound x j i) g] with t hn h1 h2
      rw [hn, Pi.neg_apply, h1, h2]
      change A.antiPart _ i j * _ = -(A.antiPart _ j i * _); rw [A.antiPart_skew]; ring
    set S := ∑ i : Fin n, ∑ j : Fin n, mulAaL2 i j (partialDeriv n i 0 1 (by norm_num) (du j))
    have hself : S = -S := by
      dsimp only [S]; conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => hskew i j
    have h2 : (2 : ℝ) • S = 0 := by
      rw [two_smul]; conv_lhs => arg 1; rw [hself]
      exact neg_add_cancel S
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hdrift : ∀ j : Fin n, -(∑ i : Fin n, muldAa i j (embedH1 n (du j))) =
      mulL2PeriodicCLM (A.driftVec j) (A.driftVec_measurable j)
        ((n : ℝ) * (A.K : ℝ)) (by positivity) (A.driftVec_abs_le j) (embedH1 n (du j)) :=
    fun j => by
      apply (torusL2Equiv n).symm.injective; apply Lp.ext; rw [map_neg]
      let g := embedH1 n (du j)
      filter_upwards [Lp.coeFn_neg ((torusL2Equiv n).symm (∑ i : Fin n, muldAa i j g)),
        mulPeriodicSum_ae (fun i x => lipWeakDeriv (fun y => A.antiPart y i j) i x)
          (fun i => measurable_lipWeakDeriv (A.antiPart_measurable i j) i)
          (A.K : ℝ) A.K.coe_nonneg (fun i => abs_lipWeakDeriv_le (A.antiPart_lip i j) i)
          (fun _ => g) Finset.univ,
        coeFn_mulL2Periodic (A.driftVec j) (A.driftVec_measurable j)
          ((n : ℝ) * (A.K : ℝ)) (by positivity) (A.driftVec_abs_le j) g] with t hn h1 h2
      rw [hn, Pi.neg_apply, h1, h2]
      have hd : periodicToTorusFun (A.driftVec j) t =
          -∑ i : Fin n, periodicToTorusFun (fun y => lipWeakDeriv (fun z => A.antiPart z i j) i y)
            t := rfl
      rw [hd, neg_mul, Finset.sum_mul]
  rw [hL]
  calc _ = ⟪embedH1 n w, -(∑ i, ∑ j, muldAa i j (embedH1 n (du j))) -
          (∑ i, ∑ j, mulAaL2 i j (partialDeriv n i 0 1 (by norm_num) (du j)))⟫_ℝ := by
          simp_rw [neg_add, inner_add_right, Finset.sum_add_distrib, sub_eq_add_neg,
            inner_add_right, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
    _ = ⟪embedH1 n w, ∑ j, -(∑ i, muldAa i j (embedH1 n (du j)))⟫_ℝ := by
          rw [hcancel, sub_zero, Finset.sum_comm, ← Finset.sum_neg_distrib]
    _ = rhs (sobolevEmbed (by norm_num : (1 : ℝ) ≤ 2) u2) := by simp_rw [hdrift, hdu_emb]; rfl

/-- Complexified antisymmetric divergence reduction: `⟪∇w, A_a ∇u⟫ = ⟪w, V · ∇u⟫`. -/
theorem W1InfEllipticMatrix.antisymm_div_eq_drift {n : ℕ} (A : W1InfEllipticMatrix n)
    (w u : (Complexify.mapPMap (realGradOp n)).domain) :
    ⟪Complexify.mapPMap (realGradOp n) w,
        Complexify.mapCLM A.antiMulRealCLM (Complexify.mapPMap (realGradOp n) u)⟫_ℂ =
      ⟪w.1, A.driftOp (Complexify.mapPMap (realGradOp n) u)⟫_ℂ := by
  obtain ⟨wr, hwr⟩ := w.2.1; obtain ⟨wi, hwi⟩ := w.2.2
  obtain ⟨ur, hur⟩ := u.2.1; obtain ⟨ui, hui⟩ := u.2.2
  have h1 := realGradOp_apply_eq ⟨w.1.re, w.2.1⟩ wr hwr
  have h2 := realGradOp_apply_eq ⟨w.1.im, w.2.2⟩ wi hwi
  have h3 := realGradOp_apply_eq ⟨u.1.re, u.2.1⟩ ur hur
  have h4 := realGradOp_apply_eq ⟨u.1.im, u.2.2⟩ ui hui
  have hre : ⟪realGradCLM n wr, A.antiMulRealCLM (realGradCLM n ur)⟫_ℝ =
      ⟪w.1.re, A.driftOpReal (realGradCLM n ur)⟫_ℝ := by
    rw [← hwr]; exact A.antisymm_div_eq_drift_real wr ur
  have him : ⟪realGradCLM n wi, A.antiMulRealCLM (realGradCLM n ui)⟫_ℝ =
      ⟪w.1.im, A.driftOpReal (realGradCLM n ui)⟫_ℝ := by
    rw [← hwi]; exact A.antisymm_div_eq_drift_real wi ui
  have hri : ⟪realGradCLM n wr, A.antiMulRealCLM (realGradCLM n ui)⟫_ℝ =
      ⟪w.1.re, A.driftOpReal (realGradCLM n ui)⟫_ℝ := by
    rw [← hwr]; exact A.antisymm_div_eq_drift_real wr ui
  have hir : ⟪realGradCLM n wi, A.antiMulRealCLM (realGradCLM n ur)⟫_ℝ =
      ⟪w.1.im, A.driftOpReal (realGradCLM n ur)⟫_ℝ := by
    rw [← hwi]; exact A.antisymm_div_eq_drift_real wi ur
  apply Complex.ext
  · simp only [Complexify.inner_re, Complexify.mapCLM_re, Complexify.mapCLM_im,
      Complexify.mapPMap_re, Complexify.mapPMap_im, W1InfEllipticMatrix.driftOp,
      h1, h2, h3, h4, hre, him]
  · simp only [Complexify.inner_im, Complexify.mapCLM_re, Complexify.mapCLM_im,
      Complexify.mapPMap_re, Complexify.mapPMap_im, W1InfEllipticMatrix.driftOp,
      h1, h2, h3, h4, hri, hir]

/-- Instantiation of `AKMData` for `A : W1InfEllipticMatrix n`: `T = ∇`, `B = mul_A`. -/
def W1InfEllipticMatrix.toAKMData {n : ℕ} (A : W1InfEllipticMatrix n) :
    AKMData (KatoH0 n) (KatoH1 n) where
  T := Complexify.mapPMap (realGradOp n)
  hT_dense := Complexify.mapPMap_dense (realGradOp_dense n)
  hT_closed := Complexify.mapPMap_isClosed (realGradOp_isClosed n)
  B := Complexify.mapCLM A.mulRealCLM
  κ := A.κ; M := A.M; hκ := A.hκ; hM := A.hM
  hacc := fun v => by
    change A.κ * ‖v‖ ^ 2 ≤ ⟪v.re, A.mulRealCLM v.re⟫_ℝ + ⟪v.im, A.mulRealCLM v.im⟫_ℝ
    rw [Complexify.norm_sq_def]; linarith [A.mulRealCLM_elliptic v.re, A.mulRealCLM_elliptic v.im]
  hB_norm := (Complexify.opNorm_mapCLM_le A.mulRealCLM).trans A.opNorm_mulRealCLM_le

/-- The dual AKM data `A.toAKMData.adjoint` equals `A.transpose.toAKMData`. -/
theorem W1InfEllipticMatrix.toAKMData_adjoint_eq {n : ℕ} (A : W1InfEllipticMatrix n) :
    A.toAKMData.adjoint = A.transpose.toAKMData := by
  have hB : A.toAKMData.adjoint.B = A.transpose.toAKMData.B := by
    change (Complexify.mapCLM A.mulRealCLM).adjoint = Complexify.mapCLM A.transpose.mulRealCLM
    rw [Complexify.mapCLM_adjoint, A.mulRealCLM_adjoint]
  cases ha : A.toAKMData.adjoint; cases ht : A.transpose.toAKMData
  have hT : A.toAKMData.adjoint.T = A.transpose.toAKMData.T := rfl
  have hκ : A.toAKMData.adjoint.κ = A.transpose.toAKMData.κ := rfl
  have hM : A.toAKMData.adjoint.M = A.transpose.toAKMData.M := rfl
  rw [ha, ht] at hB hT hκ hM; dsimp only at hB hT hκ hM; subst hT hB hκ hM; rfl

/-- Complex Poincaré inequality on `A.toAKMData.GraphDom`: `2π ‖u.val‖ ≤ ‖u.apply‖` on `kerTᗮ`. -/
theorem W1InfEllipticMatrix.poincare_complex {n : ℕ} (A : W1InfEllipticMatrix n)
    (u : A.toAKMData.GraphDom) (hu : u.val ∈ A.toAKMData.kerTᗮ) :
    2 * Real.pi * ‖u.val‖ ≤ ‖u.apply‖ := by
  have horth : ∀ c ∈ kerSub (realGradOp n), ⟪c, u.val.re⟫_ℝ = 0 ∧ ⟪c, u.val.im⟫_ℝ = 0 :=
    fun c hc => by
      rcases mem_kerSub_iff.mp hc with ⟨hcm, hc0⟩
      have h0 := hu (Complexify.ofReal c)
        ⟨⟨Complexify.ofReal c, ⟨hcm, (realGradOp n).domain.zero_mem⟩⟩,
          Complexify.ext hc0 ((realGradOp n).toFun.map_zero), rfl⟩
      exact ⟨by simpa using congrArg Complex.re h0, by simpa using congrArg Complex.im h0⟩
  obtain ⟨ur, hur⟩ := u.mem.1; obtain ⟨ui, hui⟩ := u.mem.2
  have hur' : embedH1 n ur = u.val.re := hur
  have hui' : embedH1 n ui = u.val.im := hui
  have hr : 2 * Real.pi * ‖u.val.re‖ ≤ ‖u.apply.re‖ := by
    rw [← hur', show u.apply.re = realGradCLM n ur from
      realGradOp_apply_eq ⟨u.val.re, u.mem.1⟩ ur hur]
    exact realGradOp_poincare ur (fun c hc => by rw [hur']; exact (horth c hc).1)
  have hi : 2 * Real.pi * ‖u.val.im‖ ≤ ‖u.apply.im‖ := by
    rw [← hui', show u.apply.im = realGradCLM n ui from
      realGradOp_apply_eq ⟨u.val.im, u.mem.2⟩ ui hui]
    exact realGradOp_poincare ui (fun c hc => by rw [hui']; exact (horth c hc).2)
  refine le_of_sq_le_sq ?_ (norm_nonneg u.apply)
  rw [mul_pow, Complexify.norm_sq_def, Complexify.norm_sq_def]
  have h1 := pow_le_pow_left₀ (by positivity) hr 2; have h2 := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow] at h1 h2; linarith

end BotgeAnalysis2Lean.Frontiers
