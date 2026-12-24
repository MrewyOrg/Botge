/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Convolution

/-!
# Exact Weingarten Calculus and Baryonic Moments on `SU(3)`

Derives the exact low-degree Haar moments on `(SU(3), su3Haar)` from the explicit unitary irreps
`irrepSpace p q` (`SU3TensorIrrep`) and Schur matrix-entry orthogonality (`SU3Convolution`),
without introducing `Real.sqrt`:

1. Levi-Civita symbol `leviCivita3`, single/double contractions, and `SU(3)` cofactor identity.
2. Second-moment Weingarten formula `∫ U_{ij} star U_{kl} dU = (1/3) δ_{ik} δ_{jl}`, trace
   conjugation corollary, and vanishing first moment `∫ U_{ij} dU = 0`.
3. Orthogonal decomposition of `U_{i₁ j₁} U_{i₂ j₂}` into `irrepSpace 2 0 ⊕ irrepSpace 0 1`
   (`6 ⊕ 3̄`).
4. Exact fourth-moment Weingarten formula (`+1/8`, `-1/24`) and trace moments
   `∫ |Tr U|² dU = 1`, `∫ |Tr U|⁴ dU = 2`.
5. Exact cubic baryonic determinant moment `(1/6) ε_{i₁ i₂ i₃} ε_{j₁ j₂ j₃}`, gauge-invariant
   3-quark baryon observable `su3Baryon`, and `∫ (Tr U)³ dU = 1`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped InnerProductSpace

/-! ### Part 1: Levi-Civita Symbol and `SU(3)` Cofactor Identity -/

/-- Three-index Levi-Civita alternating symbol `ε_{ijk} ∈ {-1, 0, 1}` valued in `ℂ`. -/
def leviCivita3 (i j k : Fin 3) : ℂ :=
  if i = j ∨ j = k ∨ i = k then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
  else -1

theorem leviCivita3_star (i j k : Fin 3) : star (leviCivita3 i j k) = leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

theorem leviCivita3_swap₁₂ (i j k : Fin 3) : leviCivita3 j i k = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

theorem leviCivita3_contract_one (i₁ i₂ j₁ j₂ : Fin 3) :
    ∑ a : Fin 3, leviCivita3 i₁ i₂ a * leviCivita3 j₁ j₂ a =
      (if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0) - (if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0) := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Fin.sum_univ_three, leviCivita3]

theorem leviCivita3_contract_two (a b : Fin 3) :
    ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, leviCivita3 i₁ i₂ a * leviCivita3 i₁ i₂ b =
      if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, leviCivita3] <;> norm_num

theorem leviCivita3_sum_sq :
    ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
      leviCivita3 i₁ i₂ i₃ * leviCivita3 i₁ i₂ i₃ = 6 := by
  simp only [Fin.sum_univ_three, leviCivita3]
  norm_num

/-- Determinant invariance in Levi-Civita form on `SU(3)`. -/
theorem su3_det_leviCivita (U : SU3) (i₁ i₂ i₃ : Fin 3) :
    ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
      leviCivita3 j₁ j₂ j₃ * U.mat i₁ j₁ * U.mat i₂ j₂ * U.mat i₃ j₃ =
      leviCivita3 i₁ i₂ i₃ := by
  have hdet : U.mat 0 0 * U.mat 1 1 * U.mat 2 2 - U.mat 0 0 * U.mat 1 2 * U.mat 2 1 -
      U.mat 0 1 * U.mat 1 0 * U.mat 2 2 + U.mat 0 1 * U.mat 1 2 * U.mat 2 0 +
      U.mat 0 2 * U.mat 1 0 * U.mat 2 1 - U.mat 0 2 * U.mat 1 1 * U.mat 2 0 = 1 := by
    have h := U.det_eq_one
    rw [Matrix.det_fin_three] at h
    exact h
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃
  all_goals
    simp only [Fin.sum_univ_three, leviCivita3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    norm_num
    first
    | (ring; done)
    | (rw [← hdet]; ring)

/-- Unimodular `SU(3)` cofactor identity:
`∑_{k₁, k₂} U_{i₁ k₁} U_{i₂ k₂} ε_{k₁ k₂ b} = ∑_a ε_{i₁ i₂ a} conj(U_{ab})`. -/
theorem su3_cofactor_leviCivita (U : SU3) (i₁ i₂ b : Fin 3) :
    ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, U.mat i₁ k₁ * U.mat i₂ k₂ * leviCivita3 k₁ k₂ b =
      ∑ a : Fin 3, leviCivita3 i₁ i₂ a * star (U.mat a b) := by
  have hrhs : ∑ a : Fin 3, leviCivita3 i₁ i₂ a * star (U.mat a b) =
      ∑ a : Fin 3,
        (∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ k₃ : Fin 3,
          leviCivita3 k₁ k₂ k₃ * U.mat i₁ k₁ * U.mat i₂ k₂ * U.mat a k₃) * star (U.mat a b) := by
    refine Finset.sum_congr rfl fun a _ => by rw [su3_det_leviCivita U i₁ i₂ a]
  rw [hrhs]
  have hswap :
      ∑ a : Fin 3,
        (∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ k₃ : Fin 3,
          leviCivita3 k₁ k₂ k₃ * U.mat i₁ k₁ * U.mat i₂ k₂ * U.mat a k₃) * star (U.mat a b) =
      ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, ∑ k₃ : Fin 3,
        leviCivita3 k₁ k₂ k₃ * U.mat i₁ k₁ * U.mat i₂ k₂ *
          (∑ a : Fin 3, star (U.mat a b) * U.mat a k₃) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₃ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hswap]
  have hunit : ∀ k₃ : Fin 3,
      ∑ a : Fin 3, star (U.mat a b) * U.mat a k₃ = if b = k₃ then 1 else 0 := fun k₃ => by
    have h := congrFun (congrFun U.conjTranspose_mul_self b) k₃
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hunit]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, mul_one]; ring
  · intro k₃ _ hk; simp [hk.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-! ### Part 2: Haar Integral Helpers and Second-Moment Weingarten Formula -/

private theorem integrable_su3_cont {f : SU3 → ℂ} (hf : Continuous f) : Integrable f su3Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem continuous_mat_entry (i j : Fin 3) : Continuous fun U : SU3 => U.mat i j :=
  (continuous_apply j).comp ((continuous_apply i).comp SU3.continuous_mat)

private theorem esingle_ofLp {α : Type*} [DecidableEq α] (x y : α) :
    (EuclideanSpace.single x (1 : ℂ)).ofLp y = if y = x then 1 else 0 := by
  simp

private theorem norm_sq_ofReal_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Multi-index in `TensorIdx 1 0` for the fundamental basis vector `e_i`. -/
def fundIdx (i : Fin 3) : TensorIdx 1 0 := (fun _ => i, Fin.elim0)

/-- Fundamental basis vector `e_i ∈ irrepSpace 1 0`. -/
noncomputable def fundBasisVec (i : Fin 3) : irrepSpace 1 0 :=
  ⟨EuclideanSpace.single (fundIdx i) 1, by
    change EuclideanSpace.single (fundIdx i) 1 ∈ SymTensor 1 0
    intro π τ T
    have hπ : π = Equiv.refl (Fin 1) := Subsingleton.elim _ _
    have hτ : τ = Equiv.refl (Fin 0) := Subsingleton.elim _ _
    simp [hπ, hτ]⟩

private theorem fundBasisVec_inner (i k : Fin 3) :
    ⟪fundBasisVec i, fundBasisVec k⟫_ℂ = if i = k then 1 else 0 := by
  change ⟪EuclideanSpace.single (fundIdx i) (1 : ℂ),
    EuclideanSpace.single (fundIdx k) (1 : ℂ)⟫_ℂ = _
  rw [EuclideanSpace.inner_single_left, esingle_ofLp, map_one, one_mul]
  have heq : (fundIdx k = fundIdx i) ↔ i = k :=
    ⟨fun h => (congrFun (congrArg Prod.fst h) 0).symm, fun h => by subst h; rfl⟩
  have hsym : (fundIdx i = fundIdx k) ↔ i = k :=
    ⟨fun h => congrFun (congrArg Prod.fst h) 0, fun h => by subst h; rfl⟩
  simp [hsym]

private theorem fundBasisVec_matrix_entry (U : SU3) (i j : Fin 3) :
    ⟪fundBasisVec i, irrepAction 1 0 U (fundBasisVec j)⟫_ℂ = U.mat i j := by
  rw [Submodule.coe_inner, irrepAction_coe]
  change ⟪EuclideanSpace.single (fundIdx i) (1 : ℂ),
    tensorAction 1 0 U (EuclideanSpace.single (fundIdx j) (1 : ℂ))⟫_ℂ = U.mat i j
  rw [EuclideanSpace.inner_single_left, tensorAction_apply, map_one, one_mul]
  rw [Finset.sum_eq_single (fundIdx j)]
  · simp [tensorActionMat, fundIdx]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Change-of-basis matrix from `irrepONB 1 0` to `fundBasisVec`. -/
noncomputable def fundCob (i : Fin 3) (a : Fin (irrepDim 1 0)) : ℂ :=
  ⟪fundBasisVec i, irrepONB 1 0 a⟫_ℂ

theorem fundCob_mul_conjTranspose (i k : Fin 3) :
    ∑ a : Fin (irrepDim 1 0), fundCob i a * star (fundCob k a) = if i = k then 1 else 0 := by
  have h := (irrepONB 1 0).sum_inner_mul_inner (fundBasisVec i) (fundBasisVec k)
  rw [← fundBasisVec_inner i k, ← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold fundCob
  rw [← starRingEnd_apply, inner_conj_symm]

/-- Expansion of `U_{ij}` in terms of `su3IrrepMat 1 0 U`. -/
theorem su3_mat_eq_irrepMat_10 (U : SU3) (i j : Fin 3) :
    U.mat i j =
      ∑ a : Fin (irrepDim 1 0), ∑ b : Fin (irrepDim 1 0),
        fundCob i a * su3IrrepMat 1 0 U a b * star (fundCob j b) := by
  rw [← fundBasisVec_matrix_entry U i j]
  have h1 : irrepAction 1 0 U (fundBasisVec j) =
      ∑ b : Fin (irrepDim 1 0),
        star (fundCob j b) • irrepAction 1 0 U (irrepONB 1 0 b) := by
    conv_lhs => rw [← (irrepONB 1 0).sum_repr' (fundBasisVec j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul]
    congr 1
    unfold fundCob
    rw [← starRingEnd_apply, inner_conj_symm]
  have h2 : ∀ b : Fin (irrepDim 1 0),
      ⟪fundBasisVec i, irrepAction 1 0 U (irrepONB 1 0 b)⟫_ℂ =
        ∑ a : Fin (irrepDim 1 0), fundCob i a * su3IrrepMat 1 0 U a b := fun b => by
    have h := (irrepONB 1 0).sum_inner_mul_inner (fundBasisVec i)
      (irrepAction 1 0 U (irrepONB 1 0 b))
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => by rw [fundCob, su3IrrepMat_apply]
  rw [h1, inner_sum]
  simp_rw [inner_smul_right, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Multi-index in `TensorIdx 0 1` for the anti-fundamental basis vector `ē_i`. -/
def antiIdx (i : Fin 3) : TensorIdx 0 1 := (Fin.elim0, fun _ => i)

/-- Anti-fundamental basis vector `ē_i ∈ irrepSpace 0 1`. -/
noncomputable def antiBasisVec (i : Fin 3) : irrepSpace 0 1 :=
  ⟨EuclideanSpace.single (antiIdx i) 1, by
    change EuclideanSpace.single (antiIdx i) 1 ∈ SymTensor 0 1
    intro π τ T
    have hπ : π = Equiv.refl (Fin 0) := Subsingleton.elim _ _
    have hτ : τ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
    simp [hπ, hτ]⟩

private theorem antiBasisVec_inner (i k : Fin 3) :
    ⟪antiBasisVec i, antiBasisVec k⟫_ℂ = if i = k then 1 else 0 := by
  change ⟪EuclideanSpace.single (antiIdx i) (1 : ℂ),
    EuclideanSpace.single (antiIdx k) (1 : ℂ)⟫_ℂ = _
  rw [EuclideanSpace.inner_single_left, esingle_ofLp, map_one, one_mul]
  have hsym : (antiIdx i = antiIdx k) ↔ i = k :=
    ⟨fun h => congrFun (congrArg Prod.snd h) 0, fun h => by subst h; rfl⟩
  simp [hsym]

private theorem antiBasisVec_matrix_entry (U : SU3) (i j : Fin 3) :
    ⟪antiBasisVec i, irrepAction 0 1 U (antiBasisVec j)⟫_ℂ = star (U.mat i j) := by
  rw [Submodule.coe_inner, irrepAction_coe]
  change ⟪EuclideanSpace.single (antiIdx i) (1 : ℂ),
    tensorAction 0 1 U (EuclideanSpace.single (antiIdx j) (1 : ℂ))⟫_ℂ = star (U.mat i j)
  rw [EuclideanSpace.inner_single_left, tensorAction_apply, map_one, one_mul]
  rw [Finset.sum_eq_single (antiIdx j)]
  · simp [tensorActionMat, antiIdx]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Change-of-basis matrix from `irrepONB 0 1` to `antiBasisVec`. -/
noncomputable def antiCob (i : Fin 3) (a : Fin (irrepDim 0 1)) : ℂ :=
  ⟪antiBasisVec i, irrepONB 0 1 a⟫_ℂ

theorem antiCob_mul_conjTranspose (i k : Fin 3) :
    ∑ a : Fin (irrepDim 0 1), antiCob i a * star (antiCob k a) = if i = k then 1 else 0 := by
  have h := (irrepONB 0 1).sum_inner_mul_inner (antiBasisVec i) (antiBasisVec k)
  rw [← antiBasisVec_inner i k, ← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold antiCob
  rw [← starRingEnd_apply, inner_conj_symm]

/-- Expansion of `star (U_{ij})` in terms of `su3IrrepMat 0 1 U`. -/
theorem star_su3_mat_eq_irrepMat_01 (U : SU3) (i j : Fin 3) :
    star (U.mat i j) =
      ∑ a : Fin (irrepDim 0 1), ∑ b : Fin (irrepDim 0 1),
        antiCob i a * su3IrrepMat 0 1 U a b * star (antiCob j b) := by
  rw [← antiBasisVec_matrix_entry U i j]
  have h1 : irrepAction 0 1 U (antiBasisVec j) =
      ∑ b : Fin (irrepDim 0 1),
        star (antiCob j b) • irrepAction 0 1 U (irrepONB 0 1 b) := by
    conv_lhs => rw [← (irrepONB 0 1).sum_repr' (antiBasisVec j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul]
    congr 1
    unfold antiCob
    rw [← starRingEnd_apply, inner_conj_symm]
  have h2 : ∀ b : Fin (irrepDim 0 1),
      ⟪antiBasisVec i, irrepAction 0 1 U (irrepONB 0 1 b)⟫_ℂ =
        ∑ a : Fin (irrepDim 0 1), antiCob i a * su3IrrepMat 0 1 U a b := fun b => by
    have h := (irrepONB 0 1).sum_inner_mul_inner (antiBasisVec i)
      (irrepAction 0 1 U (irrepONB 0 1 b))
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => by rw [antiCob, su3IrrepMat_apply]
  rw [h1, inner_sum]
  simp_rw [inner_smul_right, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem integral_cob_orthogonality {ι : Type*} {p q : ℕ}
    (f : ι → Fin (irrepDim p q) → ℂ) (P : ι → ι → ℂ)
    (hf : ∀ x y, ∑ a : Fin (irrepDim p q), f x a * star (f y a) = P x y)
    (i j k l : ι) :
    ∫ U : SU3,
      (∑ a : Fin (irrepDim p q), ∑ b : Fin (irrepDim p q),
          f i a * su3IrrepMat p q U a b * star (f j b)) *
        star (∑ c : Fin (irrepDim p q), ∑ d : Fin (irrepDim p q),
          f k c * su3IrrepMat p q U c d * star (f l d)) ∂su3Haar =
      (1 : ℂ) / irrepDim p q * P i k * star (P j l) := by
  have hexp : ∀ U : SU3,
      (∑ a, ∑ b, f i a * su3IrrepMat p q U a b * star (f j b)) *
        star (∑ c, ∑ d, f k c * su3IrrepMat p q U c d * star (f l d)) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        (f i a * star (f k c) * (star (f j b) * f l d)) *
          (su3IrrepMat p q U a b * star (su3IrrepMat p q U c d)) := fun U => by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    simp only [star_mul, star_star]; ring
  simp_rw [hexp]
  have hint : ∀ a b c d : Fin (irrepDim p q),
      Continuous fun U : SU3 =>
        (f i a * star (f k c) * (star (f j b) * f l d)) *
          (su3IrrepMat p q U a b * star (su3IrrepMat p q U c d)) := fun a b c d =>
    continuous_const.mul ((continuous_su3IrrepMat_entry p q a b).mul
      (continuous_star.comp (continuous_su3IrrepMat_entry p q c d)))
  rw [integral_finsetSum _ fun a _ => integrable_su3_cont
    (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => hint a b c d)]
  have hstep : ∀ a : Fin (irrepDim p q),
      ∫ U : SU3, (∑ b, ∑ c, ∑ d,
        (f i a * star (f k c) * (star (f j b) * f l d)) *
          (su3IrrepMat p q U a b * star (su3IrrepMat p q U c d))) ∂su3Haar =
      ∑ b, ∑ c, ∑ d,
        (f i a * star (f k c) * (star (f j b) * f l d)) *
          (if a = c ∧ b = d then (1 : ℂ) / irrepDim p q else 0) := fun a => by
    rw [integral_finsetSum _ fun b _ => integrable_su3_cont
      (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => hint a b c d)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ => integrable_su3_cont
      (continuous_finsetSum _ fun d _ => hint a b c d)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun d _ => integrable_su3_cont (hint a b c d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, su3IrrepMat_orthogonality]
    simp only [and_self, ↓reduceDIte, Fin.cast_refl, id_eq]
  simp_rw [hstep]
  have hcollapse : ∀ a b : Fin (irrepDim p q),
      ∑ c, ∑ d,
        (f i a * star (f k c) * (star (f j b) * f l d)) *
          (if a = c ∧ b = d then (1 : ℂ) / irrepDim p q else 0) =
        (1 : ℂ) / irrepDim p q * (f i a * star (f k a)) * (star (f j b) * f l b) := fun a b => by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [and_self, ↓reduceIte]; ring
      · intro d _ hd; simp [hd.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [hc.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hcollapse, ← Finset.mul_sum]
  have hsum_b : ∑ b : Fin (irrepDim p q), star (f j b) * f l b = star (P j l) := by
    rw [← hf j l, star_sum]
    refine Finset.sum_congr rfl fun b _ => by simp [star_mul, mul_comm]
  simp_rw [hsum_b]
  calc ∑ a : Fin (irrepDim p q), (1 : ℂ) / irrepDim p q * (f i a * star (f k a)) * star (P j l)
      = (1 : ℂ) / irrepDim p q * (∑ a : Fin (irrepDim p q), f i a * star (f k a)) * star (P j l) :=
        by rw [Finset.mul_sum, Finset.sum_mul]
    _ = (1 : ℂ) / irrepDim p q * P i k * star (P j l) := by rw [hf i k]

private theorem integral_cob_cross_zero {ι₁ ι₂ : Type*}
    {p₁ q₁ p₂ q₂ : ℕ} (hne : p₁ ≠ p₂ ∨ q₁ ≠ q₂)
    (f₁ : ι₁ → Fin (irrepDim p₁ q₁) → ℂ) (f₂ : ι₂ → Fin (irrepDim p₂ q₂) → ℂ)
    (i j : ι₁) (k l : ι₂) :
    ∫ U : SU3,
      (∑ a, ∑ b, f₁ i a * su3IrrepMat p₁ q₁ U a b * star (f₁ j b)) *
        star (∑ c, ∑ d, f₂ k c * su3IrrepMat p₂ q₂ U c d * star (f₂ l d)) ∂su3Haar = 0 := by
  have hexp : ∀ U : SU3,
      (∑ a, ∑ b, f₁ i a * su3IrrepMat p₁ q₁ U a b * star (f₁ j b)) *
        star (∑ c, ∑ d, f₂ k c * su3IrrepMat p₂ q₂ U c d * star (f₂ l d)) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        (f₁ i a * star (f₂ k c) * (star (f₁ j b) * f₂ l d)) *
          (su3IrrepMat p₁ q₁ U a b * star (su3IrrepMat p₂ q₂ U c d)) := fun U => by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    simp only [star_mul, star_star]; ring
  simp_rw [hexp]
  have hint : ∀ a b c d, Continuous fun U : SU3 =>
      (f₁ i a * star (f₂ k c) * (star (f₁ j b) * f₂ l d)) *
        (su3IrrepMat p₁ q₁ U a b * star (su3IrrepMat p₂ q₂ U c d)) := fun a b c d =>
    continuous_const.mul ((continuous_su3IrrepMat_entry p₁ q₁ a b).mul
      (continuous_star.comp (continuous_su3IrrepMat_entry p₂ q₂ c d)))
  rw [integral_finsetSum _ fun a _ => integrable_su3_cont
    (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => hint a b c d)]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_su3_cont
    (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => hint a b c d)]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => integrable_su3_cont
    (continuous_finsetSum _ fun d _ => hint a b c d)]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [integral_finsetSum _ fun d _ => integrable_su3_cont (hint a b c d)]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [integral_const_mul, su3IrrepMat_orthogonality]
  have hnot : ¬ (p₁ = p₂ ∧ q₁ = q₂) := not_and_or.mpr hne
  simp [hnot]

/-- Exact vanishing first moment of `SU(3)` matrix entries. -/
theorem integral_su3_mat_entry (i j : Fin 3) :
    ∫ U : SU3, U.mat i j ∂su3Haar = 0 := by
  have h00 : ∀ U : SU3, su3IrrepMat 0 0 U ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := fun U => by
    have htr := su3IrrepMat_trace 0 0 U
    rw [su3MatChar_zero_zero] at htr
    simp only [Matrix.trace, Matrix.diag] at htr
    have hsum : ∑ a : Fin (irrepDim 0 0), su3IrrepMat 0 0 U a a =
        su3IrrepMat 0 0 U ⟨0, by decide⟩ ⟨0, by decide⟩ := by
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · intro a _ ha; exfalso; apply ha; ext
        have hlt : a.val < 1 := by simpa [irrepDim_zero_zero] using a.isLt
        exact Nat.lt_one_iff.mp hlt
      · intro habs; exact absurd (Finset.mem_univ _) habs
    exact hsum.symm.trans htr
  have heq : (fun U : SU3 => U.mat i j) = fun U =>
      (∑ a, ∑ b, fundCob i a * su3IrrepMat 1 0 U a b * star (fundCob j b)) *
        star (∑ c : Fin (irrepDim 0 0), ∑ d : Fin (irrepDim 0 0),
          (1 : ℂ) * su3IrrepMat 0 0 U c d * star (1 : ℂ)) := by
    ext U
    have h1 : (∑ c : Fin (irrepDim 0 0), ∑ d : Fin (irrepDim 0 0),
        (1 : ℂ) * su3IrrepMat 0 0 U c d * star (1 : ℂ)) = 1 := by
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · rw [one_mul, star_one, mul_one]; exact h00 U
        · intro d _ hd; exfalso; apply hd; ext
          have hlt : d.val < 1 := by simpa [irrepDim_zero_zero] using d.isLt
          exact Nat.lt_one_iff.mp hlt
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc; exfalso; apply hc; ext
        have hlt : c.val < 1 := by simpa [irrepDim_zero_zero] using c.isLt
        exact Nat.lt_one_iff.mp hlt
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, star_one, mul_one, ← su3_mat_eq_irrepMat_10 U i j]
  rw [heq]
  exact integral_cob_cross_zero (Or.inl (by decide)) fundCob (fun (_ : Fin 1) _ => 1) i j 0 0

/-- Exact `SU(3)` second-moment Weingarten formula:
`∫ U_{ij} conj(U_{kl}) dU = (1/3) δ_{ik} δ_{jl}`. -/
theorem su3_weingarten_2 (i j k l : Fin 3) :
    ∫ U : SU3, U.mat i j * star (U.mat k l) ∂su3Haar =
      if i = k ∧ j = l then (1 : ℂ) / 3 else 0 := by
  simp_rw [su3_mat_eq_irrepMat_10]
  rw [integral_cob_orthogonality fundCob (fun a b => if a = b then 1 else 0)
    fundCob_mul_conjTranspose i j k l]
  rw [irrepDim_one_zero]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- Trace-conjugation corollary of `su3_weingarten_2`:
`∫ Tr(U A U⁻¹ B) dU = (1/3) Tr(A) Tr(B)`. -/
theorem su3_weingarten_2_trace (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ U : SU3, (U.mat * A * U⁻¹.mat * B).trace ∂su3Haar =
      (1 / 3 : ℂ) * A.trace * B.trace := by
  let g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → SU3 → ℂ := fun i j k l U =>
    (A j k * B l i) * (U.mat i j * star (U.mat l k))
  have hg_cont : ∀ i j k l, Continuous (g i j k l) := fun i j k l =>
    continuous_const.mul ((continuous_mat_entry i j).mul
      (continuous_star.comp (continuous_mat_entry l k)))
  have hexp : ∀ U : SU3, (U.mat * A * U⁻¹.mat * B).trace =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g i j k l U := fun U => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, SU3.mat_inv,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, g]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_su3_cont
    (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun l _ => hg_cont i j k l)]
  have hstep : ∀ i : Fin 3,
      ∫ U : SU3, (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, g i j k l U) ∂su3Haar =
      (1 / 3 : ℂ) * A.trace * B i i := fun i => by
    rw [integral_finsetSum Finset.univ fun j _ => integrable_su3_cont
      (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => hg_cont i j k l)]
    have hj : ∀ j : Fin 3,
        ∫ U : SU3, (∑ k : Fin 3, ∑ l : Fin 3, g i j k l U) ∂su3Haar =
        (1 / 3 : ℂ) * A j j * B i i := fun j => by
      rw [integral_finsetSum Finset.univ fun k _ => integrable_su3_cont
        (continuous_finsetSum _ fun l _ => hg_cont i j k l)]
      have hk : ∀ k : Fin 3,
          ∫ U : SU3, (∑ l : Fin 3, g i j k l U) ∂su3Haar =
          if j = k then (1 / 3 : ℂ) * A j k * B i i else 0 := fun k => by
        rw [integral_finsetSum Finset.univ fun l _ => integrable_su3_cont (hg_cont i j k l)]
        have hl_eq : ∀ l : Fin 3, ∫ U : SU3, g i j k l U ∂su3Haar =
            (A j k * B l i) * (if i = l ∧ j = k then (1 : ℂ) / 3 else 0) := fun l => by
          dsimp only [g]; rw [integral_const_mul, su3_weingarten_2]
        simp_rw [hl_eq]
        rw [Finset.sum_eq_single i]
        · by_cases hjk : j = k <;> simp [hjk]; ring
        · intro l _ hl; simp [hl.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hk]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk'; simp [hk'.symm]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    simp_rw [hj]
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hstep, Matrix.trace, Matrix.diag, Finset.mul_sum]

/-! ### Part 3: Quadratic Decomposition `ℂ³ ⊗ ℂ³ = Sym²(ℂ³) ⊕ Λ²(ℂ³)` -/

/-- Multi-index in `TensorIdx 2 0` for the pair `(i₁, i₂)`. -/
def pairIdx (i₁ i₂ : Fin 3) : TensorIdx 2 0 := (![i₁, i₂], Fin.elim0)

/-- Standard basis vector `e_{i₁} ⊗ e_{i₂} ∈ TensorSpace 2 0`. -/
noncomputable def pairBasisVec (i₁ i₂ : Fin 3) : TensorSpace 2 0 :=
  EuclideanSpace.single (pairIdx i₁ i₂) 1

private theorem pairIdx_eq_iff (x : TensorIdx 2 0) (a b : Fin 3) :
    (x = pairIdx a b) ↔ x.1 0 = a ∧ x.1 1 = b := by
  constructor
  · intro h; subst h; simp [pairIdx]
  · rintro ⟨h0, h1⟩
    exact Prod.ext (by funext k; fin_cases k <;> simp [pairIdx, h0, h1])
      (funext fun k => Fin.elim0 k)

/-- Symmetrized vector `(1/2)(e_{i₁} ⊗ e_{i₂} + e_{i₂} ⊗ e_{i₁}) ∈ irrepSpace 2 0`. -/
noncomputable def sym2Vec (i₁ i₂ : Fin 3) : irrepSpace 2 0 :=
  ⟨(1 / 2 : ℂ) • (pairBasisVec i₁ i₂ + pairBasisVec i₂ i₁), by
    change _ ∈ SymTensor 2 0
    intro π ρ σ τ
    have hτ : τ ∘ ρ = τ := funext fun k => Fin.elim0 k
    have hperm : π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0 := by
      have h0 : π 0 = 0 ∨ π 0 = 1 := by omega
      have h1 : π 1 = 0 ∨ π 1 = 1 := by omega
      have hne : π 0 ≠ π 1 := fun h => absurd (π.injective h) (by decide)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
    change (1 / 2 : ℂ) * ((pairBasisVec i₁ i₂).ofLp (σ ∘ π, τ ∘ ρ) +
        (pairBasisVec i₂ i₁).ofLp (σ ∘ π, τ ∘ ρ)) =
      (1 / 2 : ℂ) * ((pairBasisVec i₁ i₂).ofLp (σ, τ) + (pairBasisVec i₂ i₁).ofLp (σ, τ))
    rw [hτ]
    simp only [pairBasisVec, esingle_ofLp, pairIdx_eq_iff, Function.comp_apply]
    rcases hperm with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
    · simp only [hp0, hp1]
    · simp only [hp0, hp1, and_comm]; ring⟩

/-- Antisymmetrized vector `(1/2)(e_{i₁} ⊗ e_{i₂} - e_{i₂} ⊗ e_{i₁}) ∈ TensorSpace 2 0`. -/
noncomputable def anti2Vec (i₁ i₂ : Fin 3) : TensorSpace 2 0 :=
  (1 / 2 : ℂ) • (pairBasisVec i₁ i₂ - pairBasisVec i₂ i₁)

/-- Levi-Civita antisymmetric tensor `ε_{••c} ∈ TensorSpace 2 0`. -/
noncomputable def leviVec (c : Fin 3) : TensorSpace 2 0 :=
  WithLp.toLp 2 fun x => leviCivita3 (x.1 0) (x.1 1) c

private theorem pairBasisVec_eq_sym_add_anti (i₁ i₂ : Fin 3) :
    pairBasisVec i₁ i₂ = (sym2Vec i₁ i₂).1 + anti2Vec i₁ i₂ := by
  ext x
  change (pairBasisVec i₁ i₂).ofLp x =
    (1 / 2 : ℂ) * ((pairBasisVec i₁ i₂).ofLp x + (pairBasisVec i₂ i₁).ofLp x) +
      (1 / 2 : ℂ) * ((pairBasisVec i₁ i₂).ofLp x - (pairBasisVec i₂ i₁).ofLp x)
  ring

private theorem inner_pairBasisVec (i₁ i₂ k₁ k₂ : Fin 3) :
    ⟪pairBasisVec i₁ i₂, pairBasisVec k₁ k₂⟫_ℂ = if i₁ = k₁ ∧ i₂ = k₂ then 1 else 0 := by
  simp only [pairBasisVec, EuclideanSpace.inner_single_left, esingle_ofLp, map_one, one_mul,
    pairIdx_eq_iff]
  by_cases h1 : i₁ = k₁ <;> by_cases h2 : i₂ = k₂ <;>
    simp [h1, h2, pairIdx, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem inner_sym2Vec (i₁ i₂ k₁ k₂ : Fin 3) :
    ⟪sym2Vec i₁ i₂, sym2Vec k₁ k₂⟫_ℂ =
      (1 / 2 : ℂ) * ((if i₁ = k₁ ∧ i₂ = k₂ then 1 else 0) +
        (if i₁ = k₂ ∧ i₂ = k₁ then 1 else 0)) := by
  rw [Submodule.coe_inner]
  dsimp only [sym2Vec]
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right]
  simp_rw [inner_pairBasisVec]
  have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [h12]
  by_cases h1 : i₁ = k₁ <;> by_cases h2 : i₂ = k₂ <;>
    by_cases h3 : i₁ = k₂ <;> by_cases h4 : i₂ = k₁ <;>
    simp_all <;> norm_num

private theorem inner_leviVec_symTensor (c : Fin 3) (T : irrepSpace 2 0) :
    ⟪leviVec c, T.1⟫_ℂ = 0 := by
  have hsym : ∀ x : TensorIdx 2 0,
      T.1.ofLp (x.1 ∘ Equiv.swap 0 1, x.2) = T.1.ofLp x := fun x => by
    have h := T.2 (Equiv.swap 0 1) (Equiv.refl (Fin 0)) x.1 x.2
    have ht : x.2 ∘ Equiv.refl (Fin 0) = x.2 := funext fun k => Fin.elim0 k
    rwa [ht] at h
  have hneg : ⟪leviVec c, T.1⟫_ℂ = -⟪leviVec c, T.1⟫_ℂ := by
    let e : TensorIdx 2 0 ≃ TensorIdx 2 0 :=
      { toFun := fun x => (x.1 ∘ Equiv.swap 0 1, x.2)
        invFun := fun x => (x.1 ∘ Equiv.swap 0 1, x.2)
        left_inv := fun x => Prod.ext (by funext k; simp) rfl
        right_inv := fun x => Prod.ext (by funext k; simp) rfl }
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change T.1.ofLp (x.1 ∘ Equiv.swap 0 1, x.2) *
        star (leviCivita3 (x.1 (Equiv.swap 0 1 0)) (x.1 (Equiv.swap 0 1 1)) c) =
      -(T.1.ofLp x * star (leviCivita3 (x.1 0) (x.1 1) c))
    rw [hsym x, Equiv.swap_apply_left, Equiv.swap_apply_right, leviCivita3_swap₁₂, star_neg]
    ring
  linear_combination hneg / 2

private theorem anti2Vec_eq_sum_leviVec (i₁ i₂ : Fin 3) :
    anti2Vec i₁ i₂ = (1 / 2 : ℂ) • ∑ c : Fin 3, leviCivita3 i₁ i₂ c • leviVec c := by
  ext x
  simp only [anti2Vec, pairBasisVec, PiLp.smul_apply, PiLp.sub_apply, esingle_ofLp,
    pairIdx_eq_iff, WithLp.ofLp_sum, Finset.sum_apply, leviVec, smul_eq_mul]
  congr 1
  have hc := leviCivita3_contract_one i₁ i₂ (x.1 0) (x.1 1)
  have hrhs : ∑ c : Fin 3, leviCivita3 i₁ i₂ c * leviCivita3 (x.1 0) (x.1 1) c =
      (if i₁ = x.1 0 ∧ i₂ = x.1 1 then 1 else 0) -
        (if i₁ = x.1 1 ∧ i₂ = x.1 0 then 1 else 0) := hc
  rw [hrhs]
  by_cases h1 : i₁ = x.1 0 <;> by_cases h2 : i₂ = x.1 1 <;>
    by_cases h3 : i₁ = x.1 1 <;> by_cases h4 : i₂ = x.1 0 <;>
    simp_all [eq_comm]

private theorem inner_anti2Vec_symTensor (i₁ i₂ : Fin 3) (T : irrepSpace 2 0) :
    ⟪anti2Vec i₁ i₂, T.1⟫_ℂ = 0 := by
  rw [anti2Vec_eq_sum_leviVec, inner_smul_left, sum_inner]
  simp_rw [inner_smul_left, inner_leviVec_symTensor, mul_zero, Finset.sum_const_zero, mul_zero]

private theorem inner_leviVec (a b : Fin 3) :
    ⟪leviVec a, leviVec b⟫_ℂ = if a = b then 2 else 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, leviVec, leviCivita3_star]
  have hsum : ∑ x : TensorIdx 2 0, leviCivita3 (x.1 0) (x.1 1) b * leviCivita3 (x.1 0) (x.1 1) a =
      ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, leviCivita3 i₁ i₂ a * leviCivita3 i₁ i₂ b := by
    let e : Fin 3 × Fin 3 ≃ TensorIdx 2 0 :=
      { toFun := fun p => pairIdx p.1 p.2
        invFun := fun x => (x.1 0, x.1 1)
        left_inv := fun ⟨p₁, p₂⟩ => by simp [pairIdx]
        right_inv := fun x => Prod.ext (by funext k; fin_cases k <;> simp [pairIdx])
          (funext fun k => Fin.elim0 k) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
    simp [e, pairIdx, mul_comm]
  rw [hsum, leviCivita3_contract_two]

private theorem tensorAction_leviVec (U : SU3) (c : Fin 3) :
    tensorAction 2 0 U (leviVec c) = ∑ a : Fin 3, star (U.mat a c) • leviVec a := by
  ext x
  simp only [tensorAction_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    leviVec, smul_eq_mul]
  let e : Fin 3 × Fin 3 ≃ TensorIdx 2 0 :=
    { toFun := fun p => pairIdx p.1 p.2
      invFun := fun y => (y.1 0, y.1 1)
      left_inv := fun ⟨p₁, p₂⟩ => by simp [pairIdx]
      right_inv := fun y => Prod.ext (by funext k; fin_cases k <;> simp [pairIdx])
        (funext fun k => Fin.elim0 k) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ k₁ k₂ : Fin 3,
      tensorActionMat 2 0 U x (e (k₁, k₂)) * leviCivita3 ((e (k₁, k₂)).1 0) ((e (k₁, k₂)).1 1) c =
        U.mat (x.1 0) k₁ * U.mat (x.1 1) k₂ * leviCivita3 k₁ k₂ c := fun k₁ k₂ => by
    simp [tensorActionMat, e, pairIdx, Fin.prod_univ_two]
  simp_rw [hterm, su3_cofactor_leviCivita U (x.1 0) (x.1 1) c]
  refine Finset.sum_congr rfl fun a _ => by ring

private theorem pairBasisVec_matrix_entry (U : SU3) (i₁ j₁ i₂ j₂ : Fin 3) :
    ⟪pairBasisVec i₁ i₂, tensorAction 2 0 U (pairBasisVec j₁ j₂)⟫_ℂ =
      U.mat i₁ j₁ * U.mat i₂ j₂ := by
  simp only [pairBasisVec, EuclideanSpace.inner_single_left, tensorAction_apply, map_one, one_mul]
  rw [Finset.sum_eq_single (pairIdx j₁ j₂)]
  · simp [tensorActionMat, pairIdx, Fin.prod_univ_two]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Change-of-basis matrix from `irrepONB 2 0` to `sym2Vec`. -/
noncomputable def sym2Cob (ij : Fin 3 × Fin 3) (a : Fin (irrepDim 2 0)) : ℂ :=
  ⟪sym2Vec ij.1 ij.2, irrepONB 2 0 a⟫_ℂ

theorem sym2Cob_mul_conjTranspose (p q : Fin 3 × Fin 3) :
    ∑ a : Fin (irrepDim 2 0), sym2Cob p a * star (sym2Cob q a) =
      (1 / 2 : ℂ) * ((if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
        (if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0)) := by
  have h := (irrepONB 2 0).sum_inner_mul_inner (sym2Vec p.1 p.2) (sym2Vec q.1 q.2)
  rw [← inner_sym2Vec p.1 p.2 q.1 q.2, ← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold sym2Cob
  rw [← starRingEnd_apply, inner_conj_symm]

/-- Master quadratic decomposition of `U_{i₁ j₁} U_{i₂ j₂}` into `Sym²(ℂ³) ⊕ Λ²(ℂ³) ≅ 6 ⊕ 3̄`. -/
theorem su3_mat_mul_eq_sym_add_anti (U : SU3) (i₁ j₁ i₂ j₂ : Fin 3) :
    U.mat i₁ j₁ * U.mat i₂ j₂ =
      (∑ a : Fin (irrepDim 2 0), ∑ b : Fin (irrepDim 2 0),
          sym2Cob (i₁, i₂) a * su3IrrepMat 2 0 U a b * star (sym2Cob (j₁, j₂) b)) +
        (1 / 2 : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3,
          leviCivita3 i₁ i₂ c * leviCivita3 j₁ j₂ d * star (U.mat c d) := by
  rw [← pairBasisVec_matrix_entry U i₁ j₁ i₂ j₂,
    pairBasisVec_eq_sym_add_anti i₁ i₂, pairBasisVec_eq_sym_add_anti j₁ j₂,
    map_add, inner_add_left, inner_add_right, inner_add_right]
  have hcross1 : ⟪anti2Vec i₁ i₂, tensorAction 2 0 U (sym2Vec j₁ j₂).1⟫_ℂ = 0 :=
    inner_anti2Vec_symTensor i₁ i₂ (irrepAction 2 0 U (sym2Vec j₁ j₂))
  have hcross2 : ⟪(sym2Vec i₁ i₂).1, tensorAction 2 0 U (anti2Vec j₁ j₂)⟫_ℂ = 0 := by
    rw [anti2Vec_eq_sum_leviVec, map_smul, map_sum, inner_smul_right, inner_sum]
    have h0 : ∀ d : Fin 3,
        ⟪(sym2Vec i₁ i₂).1, tensorAction 2 0 U (leviCivita3 j₁ j₂ d • leviVec d)⟫_ℂ = 0 :=
      fun d => by
        rw [map_smul, tensorAction_leviVec, inner_smul_right, inner_sum]
        have ha : ∀ a : Fin 3, ⟪(sym2Vec i₁ i₂).1, star (U.mat a d) • leviVec a⟫_ℂ = 0 :=
          fun a => by
            rw [inner_smul_right]
            have h := inner_leviVec_symTensor a (sym2Vec i₁ i₂)
            have hsym : ⟪(sym2Vec i₁ i₂).1, leviVec a⟫_ℂ = 0 := by
              rw [← inner_conj_symm, h, map_zero]
            rw [hsym, mul_zero]
        simp_rw [ha, Finset.sum_const_zero, mul_zero]
    simp_rw [h0, Finset.sum_const_zero, mul_zero]
  rw [hcross1, hcross2, add_zero, zero_add]
  have hsym_eq : ⟪(sym2Vec i₁ i₂).1, tensorAction 2 0 U (sym2Vec j₁ j₂).1⟫_ℂ =
      ∑ a : Fin (irrepDim 2 0), ∑ b : Fin (irrepDim 2 0),
        sym2Cob (i₁, i₂) a * su3IrrepMat 2 0 U a b * star (sym2Cob (j₁, j₂) b) := by
    change ⟪sym2Vec i₁ i₂, irrepAction 2 0 U (sym2Vec j₁ j₂)⟫_ℂ = _
    have h1 : irrepAction 2 0 U (sym2Vec j₁ j₂) =
        ∑ b : Fin (irrepDim 2 0),
          star (sym2Cob (j₁, j₂) b) • irrepAction 2 0 U (irrepONB 2 0 b) := by
      conv_lhs => rw [← (irrepONB 2 0).sum_repr' (sym2Vec j₁ j₂)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul]; congr 1
      unfold sym2Cob; rw [← starRingEnd_apply, inner_conj_symm]
    have h2 : ∀ b : Fin (irrepDim 2 0),
        ⟪sym2Vec i₁ i₂, irrepAction 2 0 U (irrepONB 2 0 b)⟫_ℂ =
          ∑ a : Fin (irrepDim 2 0), sym2Cob (i₁, i₂) a * su3IrrepMat 2 0 U a b := fun b => by
      have h := (irrepONB 2 0).sum_inner_mul_inner (sym2Vec i₁ i₂)
        (irrepAction 2 0 U (irrepONB 2 0 b))
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => by rw [sym2Cob, su3IrrepMat_apply]
    rw [h1, inner_sum]
    simp_rw [inner_smul_right, h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hanti_eq : ⟪anti2Vec i₁ i₂, tensorAction 2 0 U (anti2Vec j₁ j₂)⟫_ℂ =
      (1 / 2 : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3,
        leviCivita3 i₁ i₂ c * leviCivita3 j₁ j₂ d * star (U.mat c d) := by
    rw [anti2Vec_eq_sum_leviVec i₁ i₂, anti2Vec_eq_sum_leviVec j₁ j₂,
      map_smul, map_sum, inner_smul_left, inner_smul_right, sum_inner]
    have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
      simp [starRingEnd_apply]
    rw [h12]
    have hinner : ∑ c : Fin 3,
        ⟪leviCivita3 i₁ i₂ c • leviVec c,
          ∑ d : Fin 3, tensorAction 2 0 U (leviCivita3 j₁ j₂ d • leviVec d)⟫_ℂ =
        2 * ∑ c : Fin 3, ∑ d : Fin 3,
          leviCivita3 i₁ i₂ c * leviCivita3 j₁ j₂ d * star (U.mat c d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hlc : (starRingEnd ℂ) (leviCivita3 i₁ i₂ c) = leviCivita3 i₁ i₂ c :=
        leviCivita3_star i₁ i₂ c
      rw [inner_smul_left, hlc, inner_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_smul, tensorAction_leviVec, inner_smul_right, inner_sum]
      have ha : ∑ a : Fin 3, ⟪leviVec c, star (U.mat a d) • leviVec a⟫_ℂ =
          2 * star (U.mat c d) := by
        simp_rw [inner_smul_right, inner_leviVec]
        rw [Finset.sum_eq_single c]
        · simp [mul_comm]
        · intro a _ ha; simp [ha.symm]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      rw [ha]; ring
    rw [hinner]; ring
  rw [hsym_eq, hanti_eq]

/-! ### Part 4: Exact Fourth-Moment Weingarten Formula and Trace Moments -/

private theorem integral_sym2_anti_zero (p q : Fin 3 × Fin 3) (k₁ k₂ l₁ l₂ : Fin 3) :
    ∫ U : SU3,
      (∑ a : Fin (irrepDim 2 0), ∑ b : Fin (irrepDim 2 0),
          sym2Cob p a * su3IrrepMat 2 0 U a b * star (sym2Cob q b)) *
        star ((1 / 2 : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3,
          leviCivita3 k₁ k₂ c * leviCivita3 l₁ l₂ d * star (U.mat c d)) ∂su3Haar = 0 := by
  let S : SU3 → ℂ := fun U =>
    ∑ a : Fin (irrepDim 2 0), ∑ b : Fin (irrepDim 2 0),
      sym2Cob p a * su3IrrepMat 2 0 U a b * star (sym2Cob q b)
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_const.mul (continuous_su3IrrepMat_entry 2 0 a b)).mul continuous_const
  let g : Fin 3 → Fin 3 → SU3 → ℂ := fun c d U =>
    (leviCivita3 k₁ k₂ c * leviCivita3 l₁ l₂ d) * (S U * star (star (U.mat c d)))
  have hg_cont : ∀ c d, Continuous (g c d) := fun c d =>
    continuous_const.mul (hS_cont.mul (continuous_star.comp (continuous_star.comp
      (continuous_mat_entry c d))))
  have hexp : ∀ U : SU3,
      S U * star ((1 / 2 : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3,
          leviCivita3 k₁ k₂ c * leviCivita3 l₁ l₂ d * star (U.mat c d)) =
      (1 / 2 : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3, g c d U := fun U => by
    have h12 : star (1 / 2 : ℂ) = 1 / 2 := by rw [Complex.star_def, map_div₀, map_one, map_ofNat]
    simp only [star_mul, Fin.sum_univ_three, star_add, h12, leviCivita3_star, g]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_const_mul]
  rw [integral_finsetSum Finset.univ fun c _ => integrable_su3_cont
    (continuous_finsetSum _ fun d _ => hg_cont c d)]
  have hc : ∀ c : Fin 3,
      ∫ U : SU3, ∑ d : Fin 3, g c d U ∂su3Haar = 0 := fun c => by
    rw [integral_finsetSum Finset.univ fun d _ => integrable_su3_cont (hg_cont c d)]
    refine Finset.sum_eq_zero fun d _ => ?_
    dsimp only [g]; rw [integral_const_mul]
    have hz : ∫ U : SU3, S U * star (star (U.mat c d)) ∂su3Haar = 0 := by
      simp_rw [star_su3_mat_eq_irrepMat_01]
      exact integral_cob_cross_zero (Or.inl (by decide)) sym2Cob antiCob p q c d
    rw [hz, mul_zero]
  simp_rw [hc, Finset.sum_const_zero, mul_zero]

/-- Exact `SU(3)` fourth-moment Weingarten formula with coefficients `+1/8` and `-1/24`. -/
theorem su3_weingarten_4 (i₁ j₁ i₂ j₂ k₁ l₁ k₂ l₂ : Fin 3) :
    ∫ U : SU3,
      U.mat i₁ j₁ * U.mat i₂ j₂ * star (U.mat k₁ l₁) * star (U.mat k₂ l₂) ∂su3Haar =
      (1 / 8 : ℂ) *
          ((if i₁ = k₁ ∧ i₂ = k₂ then 1 else 0) * (if j₁ = l₁ ∧ j₂ = l₂ then 1 else 0) +
            (if i₁ = k₂ ∧ i₂ = k₁ then 1 else 0) * (if j₁ = l₂ ∧ j₂ = l₁ then 1 else 0)) -
        (1 / 24 : ℂ) *
          ((if i₁ = k₁ ∧ i₂ = k₂ then 1 else 0) * (if j₁ = l₂ ∧ j₂ = l₁ then 1 else 0) +
            (if i₁ = k₂ ∧ i₂ = k₁ then 1 else 0) * (if j₁ = l₁ ∧ j₂ = l₂ then 1 else 0)) := by
  let S : Fin 3 × Fin 3 → Fin 3 × Fin 3 → SU3 → ℂ := fun p q U =>
    ∑ a : Fin (irrepDim 2 0), ∑ b : Fin (irrepDim 2 0),
      sym2Cob p a * su3IrrepMat 2 0 U a b * star (sym2Cob q b)
  let A : Fin 3 × Fin 3 → Fin 3 × Fin 3 → SU3 → ℂ := fun p q U =>
    (1 / 2 : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3,
      leviCivita3 p.1 p.2 c * leviCivita3 q.1 q.2 d * star (U.mat c d)
  have hS_cont : ∀ p q, Continuous (S p q) := fun p q =>
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_const.mul (continuous_su3IrrepMat_entry 2 0 a b)).mul continuous_const
  have hA_cont : ∀ p q, Continuous (A p q) := fun p q =>
    continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
      continuous_const.mul (continuous_star.comp (continuous_mat_entry c d)))
  have hSS_int : Integrable (fun U => S (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U))
      su3Haar := integrable_su3_cont ((hS_cont _ _).mul (continuous_star.comp (hS_cont _ _)))
  have hSA_int : Integrable (fun U => S (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U))
      su3Haar := integrable_su3_cont ((hS_cont _ _).mul (continuous_star.comp (hA_cont _ _)))
  have hAS_int : Integrable (fun U => A (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U))
      su3Haar := integrable_su3_cont ((hA_cont _ _).mul (continuous_star.comp (hS_cont _ _)))
  have hAA_int : Integrable (fun U => A (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U))
      su3Haar := integrable_su3_cont ((hA_cont _ _).mul (continuous_star.comp (hA_cont _ _)))
  have hdecomp : ∀ U : SU3,
      U.mat i₁ j₁ * U.mat i₂ j₂ * star (U.mat k₁ l₁) * star (U.mat k₂ l₂) =
        (S (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U) +
          S (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U)) +
        (A (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U) +
          A (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U)) := fun U => by
    have h1 := su3_mat_mul_eq_sym_add_anti U i₁ j₁ i₂ j₂
    have h2 := congrArg star (su3_mat_mul_eq_sym_add_anti U k₁ l₁ k₂ l₂)
    simp only [star_mul, star_add] at h2
    calc U.mat i₁ j₁ * U.mat i₂ j₂ * star (U.mat k₁ l₁) * star (U.mat k₂ l₂)
        = (U.mat i₁ j₁ * U.mat i₂ j₂) * (star (U.mat k₂ l₂) * star (U.mat k₁ l₁)) := by ring
      _ = (S (i₁, i₂) (j₁, j₂) U + A (i₁, i₂) (j₁, j₂) U) *
            (star (S (k₁, k₂) (l₁, l₂) U) + star (A (k₁, k₂) (l₁, l₂) U)) := by
          dsimp only [S, A]; rw [h1, h2, star_mul (1 / 2 : ℂ)]
      _ = (S (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U) +
            S (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U)) +
          (A (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U) +
            A (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U)) := by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hdecomp),
    integral_add (f := fun U => S (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U) +
        S (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U))
      (g := fun U => A (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U) +
        A (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U))
      (hSS_int.add hSA_int) (hAS_int.add hAA_int),
    integral_add (f := fun U => S (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U))
      (g := fun U => S (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U)) hSS_int hSA_int,
    integral_add (f := fun U => A (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U))
      (g := fun U => A (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U)) hAS_int hAA_int]
  have hSA : ∫ U : SU3, S (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U) ∂su3Haar = 0 :=
    integral_sym2_anti_zero (i₁, i₂) (j₁, j₂) k₁ k₂ l₁ l₂
  have hAS : ∫ U : SU3, A (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U) ∂su3Haar = 0 := by
    have hconj : ∫ U : SU3, A (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U) ∂su3Haar =
        star (∫ U : SU3, S (k₁, k₂) (l₁, l₂) U * star (A (i₁, i₂) (j₁, j₂) U) ∂su3Haar) := by
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => by simp [mul_comm])
    rw [hconj, integral_sym2_anti_zero (k₁, k₂) (l₁, l₂) i₁ i₂ j₁ j₂, star_zero]
  have hSS : ∫ U : SU3, S (i₁, i₂) (j₁, j₂) U * star (S (k₁, k₂) (l₁, l₂) U) ∂su3Haar =
      (1 / 6 : ℂ) *
        ((1 / 2 : ℂ) * ((if i₁ = k₁ ∧ i₂ = k₂ then 1 else 0) +
          (if i₁ = k₂ ∧ i₂ = k₁ then 1 else 0))) *
        ((1 / 2 : ℂ) * ((if j₁ = l₁ ∧ j₂ = l₂ then 1 else 0) +
          (if j₁ = l₂ ∧ j₂ = l₁ then 1 else 0))) := by
    have h := integral_cob_orthogonality sym2Cob
      (fun p q => (1 / 2 : ℂ) * ((if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
        (if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0)))
      sym2Cob_mul_conjTranspose (i₁, i₂) (j₁, j₂) (k₁, k₂) (l₁, l₂)
    have hdim : (irrepDim 2 0 : ℂ) = 6 := by rw [irrepDim_two_zero]; norm_num
    rw [hdim] at h
    have hst : star ((1 / 2 : ℂ) * ((if j₁ = l₁ ∧ j₂ = l₂ then (1 : ℂ) else 0) +
        (if j₁ = l₂ ∧ j₂ = l₁ then (1 : ℂ) else 0))) =
      (1 / 2 : ℂ) * ((if j₁ = l₁ ∧ j₂ = l₂ then 1 else 0) +
        (if j₁ = l₂ ∧ j₂ = l₁ then 1 else 0)) := by split_ifs <;> norm_num
    dsimp only at h
    rw [hst] at h
    exact h
  have hAA : ∫ U : SU3, A (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U) ∂su3Haar =
      (1 / 12 : ℂ) *
        ((if i₁ = k₁ ∧ i₂ = k₂ then 1 else 0) - (if i₁ = k₂ ∧ i₂ = k₁ then 1 else 0)) *
        ((if j₁ = l₁ ∧ j₂ = l₂ then 1 else 0) - (if j₁ = l₂ ∧ j₂ = l₁ then 1 else 0)) := by
    let g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → SU3 → ℂ := fun c d c' d' U =>
      (leviCivita3 i₁ i₂ c * leviCivita3 j₁ j₂ d *
        leviCivita3 k₁ k₂ c' * leviCivita3 l₁ l₂ d') *
        (U.mat c' d' * star (U.mat c d))
    have hg_cont : ∀ c d c' d', Continuous (g c d c' d') := fun c d c' d' =>
      continuous_const.mul ((continuous_mat_entry c' d').mul
        (continuous_star.comp (continuous_mat_entry c d)))
    have hexp : ∀ U : SU3, A (i₁, i₂) (j₁, j₂) U * star (A (k₁, k₂) (l₁, l₂) U) =
        (1 / 4 : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3, ∑ c' : Fin 3, ∑ d' : Fin 3, g c d c' d' U :=
      fun U => by
        dsimp only [A, g]
        rw [star_mul, star_sum]
        have h12 : star (1 / 2 : ℂ) = 1 / 2 := by
          rw [Complex.star_def, map_div₀, map_one, map_ofNat]
        have hst : ∀ c' : Fin 3, star (∑ d' : Fin 3,
            leviCivita3 k₁ k₂ c' * leviCivita3 l₁ l₂ d' * star (U.mat c' d')) =
            ∑ d' : Fin 3, leviCivita3 k₁ k₂ c' * leviCivita3 l₁ l₂ d' * U.mat c' d' :=
          fun c' => by
            simp only [Fin.sum_univ_three, star_add, star_mul, star_star, leviCivita3_star]
            ring
        simp_rw [h12, hst]
        simp only [Fin.sum_univ_three]
        ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_const_mul]
    rw [integral_finsetSum Finset.univ fun c _ => integrable_su3_cont
      (continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun c' _ =>
        continuous_finsetSum _ fun d' _ => hg_cont c d c' d')]
    have hstep : ∀ c : Fin 3,
        ∫ U : SU3, (∑ d : Fin 3, ∑ c' : Fin 3, ∑ d' : Fin 3, g c d c' d' U) ∂su3Haar =
        (1 / 3 : ℂ) * (leviCivita3 i₁ i₂ c * leviCivita3 k₁ k₂ c) *
          ∑ d : Fin 3, leviCivita3 j₁ j₂ d * leviCivita3 l₁ l₂ d := fun c => by
      rw [integral_finsetSum Finset.univ fun d _ => integrable_su3_cont
        (continuous_finsetSum _ fun c' _ => continuous_finsetSum _ fun d' _ => hg_cont c d c' d')]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_finsetSum Finset.univ fun c' _ => integrable_su3_cont
        (continuous_finsetSum _ fun d' _ => hg_cont c d c' d')]
      rw [Finset.sum_eq_single c]
      · rw [integral_finsetSum Finset.univ fun d' _ => integrable_su3_cont (hg_cont c d c d')]
        rw [Finset.sum_eq_single d]
        · dsimp only [g]; rw [integral_const_mul, su3_weingarten_2]; simp; ring
        · intro d' _ hd'
          dsimp only [g]; rw [integral_const_mul, su3_weingarten_2]
          rw [ite_eq_right (fun h => absurd h.2 hd')]; simp
        · intro hd; exact absurd (Finset.mem_univ d) hd
      · intro c' _ hc'
        rw [integral_finsetSum Finset.univ fun d' _ => integrable_su3_cont (hg_cont c d c' d')]
        refine Finset.sum_eq_zero fun d' _ => ?_
        dsimp only [g]; rw [integral_const_mul, su3_weingarten_2]
        rw [ite_eq_right (fun h => absurd h.1 hc')]; simp
      · intro hc; exact absurd (Finset.mem_univ c) hc
    simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum,
      leviCivita3_contract_one i₁ i₂ k₁ k₂, leviCivita3_contract_one j₁ j₂ l₁ l₂]
    ring
  rw [hSS, hSA, hAS, hAA]
  ring

/-- Second trace moment: `∫ ‖Tr U‖² dU = 1` (complex-valued form). -/
theorem integral_normSq_trace_sq :
    ∫ U : SU3, ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) ∂su3Haar = 1 := by
  let g : Fin 3 → Fin 3 → SU3 → ℂ := fun i k U => U.mat i i * star (U.mat k k)
  have hg_cont : ∀ i k, Continuous (g i k) := fun i k =>
    (continuous_mat_entry i i).mul (continuous_star.comp (continuous_mat_entry k k))
  have hexp : ∀ U : SU3, ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin 3, ∑ k : Fin 3, g i k U := fun U => by
    rw [norm_sq_ofReal_eq_mul_star]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, star_add, g]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_su3_cont
    (continuous_finsetSum _ fun k _ => hg_cont i k)]
  have hi : ∀ i : Fin 3, ∫ U : SU3, (∑ k : Fin 3, g i k U) ∂su3Haar = (1 : ℂ) / 3 := fun i => by
    rw [integral_finsetSum Finset.univ fun k _ => integrable_su3_cont (hg_cont i k)]
    have hk : ∀ k : Fin 3, ∫ U : SU3, g i k U ∂su3Haar = if i = k then (1 : ℂ) / 3 else 0 :=
      fun k => by simpa [g] using su3_weingarten_2 i i k k
    simp_rw [hk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk'; simp [hk'.symm]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Fourth trace moment: `∫ ‖Tr U‖⁴ dU = 2` (complex-valued form). -/
theorem integral_normSq_trace_pow_four :
    ∫ U : SU3, ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar = 2 := by
  let g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → SU3 → ℂ := fun i₁ i₂ k₁ k₂ U =>
    U.mat i₁ i₁ * U.mat i₂ i₂ * star (U.mat k₁ k₁) * star (U.mat k₂ k₂)
  have hg_cont : ∀ i₁ i₂ k₁ k₂, Continuous (g i₁ i₂ k₁ k₂) := fun i₁ i₂ k₁ k₂ =>
    (((continuous_mat_entry i₁ i₁).mul (continuous_mat_entry i₂ i₂)).mul
      (continuous_star.comp (continuous_mat_entry k₁ k₁))).mul
      (continuous_star.comp (continuous_mat_entry k₂ k₂))
  have hexp : ∀ U : SU3, ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) =
      ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, g i₁ i₂ k₁ k₂ U := fun U => by
    have h4 : ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) =
        ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) * ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h4, norm_sq_ofReal_eq_mul_star]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, star_add, g]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [integral_finsetSum Finset.univ fun i₁ _ => integrable_su3_cont
    (continuous_finsetSum _ fun i₂ _ => continuous_finsetSum _ fun k₁ _ =>
      continuous_finsetSum _ fun k₂ _ => hg_cont i₁ i₂ k₁ k₂)]
  have h1 : ∀ i₁ : Fin 3,
      ∫ U : SU3, (∑ i₂ : Fin 3, ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, g i₁ i₂ k₁ k₂ U) ∂su3Haar =
      ∑ i₂ : Fin 3, ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
        ((1 / 8 : ℂ) *
            ((if i₁ = k₁ ∧ i₂ = k₂ then 1 else 0) + (if i₁ = k₂ ∧ i₂ = k₁ then 1 else 0)) -
          (1 / 24 : ℂ) *
            ((if i₁ = k₁ ∧ i₂ = k₂ ∧ i₁ = k₂ then 1 else 0) +
              (if i₁ = k₂ ∧ i₂ = k₁ ∧ i₁ = k₁ then 1 else 0))) := fun i₁ => by
    rw [integral_finsetSum Finset.univ fun i₂ _ => integrable_su3_cont
      (continuous_finsetSum _ fun k₁ _ => continuous_finsetSum _ fun k₂ _ => hg_cont i₁ i₂ k₁ k₂)]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [integral_finsetSum Finset.univ fun k₁ _ => integrable_su3_cont
      (continuous_finsetSum _ fun k₂ _ => hg_cont i₁ i₂ k₁ k₂)]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun k₂ _ => integrable_su3_cont (hg_cont i₁ i₂ k₁ k₂)]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp only [g]
    rw [su3_weingarten_4]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> norm_num
  simp_rw [h1]
  simp only [Fin.sum_univ_three]
  norm_num

/-! ### Part 5: Exact Cubic Baryonic Determinant Moment and 3-Quark Observable -/

/-- Exact `SU(3)` cubic determinant moment:
`∫ U_{i₁ j₁} U_{i₂ j₂} U_{i₃ j₃} dU = (1/6) ε_{i₁ i₂ i₃} ε_{j₁ j₂ j₃}`. -/
theorem su3_weingarten_cubic (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3) :
    ∫ U : SU3, U.mat i₁ j₁ * U.mat i₂ j₂ * U.mat i₃ j₃ ∂su3Haar =
      (1 / 6 : ℂ) * leviCivita3 i₁ i₂ i₃ * leviCivita3 j₁ j₂ j₃ := by
  let S : SU3 → ℂ := fun U =>
    ∑ a : Fin (irrepDim 2 0), ∑ b : Fin (irrepDim 2 0),
      sym2Cob (i₁, i₂) a * su3IrrepMat 2 0 U a b * star (sym2Cob (j₁, j₂) b)
  let A : SU3 → ℂ := fun U =>
    (1 / 2 : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3,
      leviCivita3 i₁ i₂ c * leviCivita3 j₁ j₂ d * star (U.mat c d)
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_const.mul (continuous_su3IrrepMat_entry 2 0 a b)).mul continuous_const
  have hA_cont : Continuous A :=
    continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
      continuous_const.mul (continuous_star.comp (continuous_mat_entry c d)))
  have hsplit : ∀ U : SU3,
      U.mat i₁ j₁ * U.mat i₂ j₂ * U.mat i₃ j₃ = S U * U.mat i₃ j₃ + A U * U.mat i₃ j₃ :=
    fun U => by rw [su3_mat_mul_eq_sym_add_anti U i₁ j₁ i₂ j₂]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_add (f := fun U => S U * U.mat i₃ j₃) (g := fun U => A U * U.mat i₃ j₃)
      (integrable_su3_cont (hS_cont.mul (continuous_mat_entry i₃ j₃)))
      (integrable_su3_cont (hA_cont.mul (continuous_mat_entry i₃ j₃)))]
  have h0 : ∫ U : SU3, S U * U.mat i₃ j₃ ∂su3Haar = 0 := by
    have heq : ∀ U : SU3, S U * U.mat i₃ j₃ =
        (∑ a, ∑ b, sym2Cob (i₁, i₂) a * su3IrrepMat 2 0 U a b * star (sym2Cob (j₁, j₂) b)) *
          star (∑ c, ∑ d, antiCob i₃ c * su3IrrepMat 0 1 U c d * star (antiCob j₃ d)) := fun U => by
      rw [← star_su3_mat_eq_irrepMat_01 U i₃ j₃, star_star]
    rw [integral_congr_ae (Filter.Eventually.of_forall heq)]
    exact integral_cob_cross_zero (Or.inl (by decide)) sym2Cob antiCob (i₁, i₂) (j₁, j₂) i₃ j₃
  have h1 : ∫ U : SU3, A U * U.mat i₃ j₃ ∂su3Haar =
      (1 / 6 : ℂ) * leviCivita3 i₁ i₂ i₃ * leviCivita3 j₁ j₂ j₃ := by
    let g : Fin 3 → Fin 3 → SU3 → ℂ := fun c d U =>
      (leviCivita3 i₁ i₂ c * leviCivita3 j₁ j₂ d) * (U.mat i₃ j₃ * star (U.mat c d))
    have hg_cont : ∀ c d, Continuous (g c d) := fun c d =>
      continuous_const.mul ((continuous_mat_entry i₃ j₃).mul
        (continuous_star.comp (continuous_mat_entry c d)))
    have heq : ∀ U : SU3, A U * U.mat i₃ j₃ =
        (1 / 2 : ℂ) * ∑ c : Fin 3, ∑ d : Fin 3, g c d U := fun U => by
      dsimp only [A, g]; simp only [Fin.sum_univ_three]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_const_mul]
    rw [integral_finsetSum Finset.univ fun c _ => integrable_su3_cont
      (continuous_finsetSum _ fun d _ => hg_cont c d)]
    rw [Finset.sum_eq_single i₃]
    · rw [integral_finsetSum Finset.univ fun d _ => integrable_su3_cont (hg_cont i₃ d)]
      rw [Finset.sum_eq_single j₃]
      · dsimp only [g]; rw [integral_const_mul, su3_weingarten_2]; simp; ring
      · intro d _ hd; dsimp only [g]; rw [integral_const_mul, su3_weingarten_2]; simp [hd.symm]
      · intro hj; exact absurd (Finset.mem_univ j₃) hj
    · intro c _ hc
      rw [integral_finsetSum Finset.univ fun d _ => integrable_su3_cont (hg_cont c d)]
      refine Finset.sum_eq_zero fun d _ => ?_
      dsimp only [g]; rw [integral_const_mul, su3_weingarten_2]; simp [hc.symm]
    · intro hi; exact absurd (Finset.mem_univ i₃) hi
  rw [h0, h1, zero_add]

/-- Gauge-invariant 3-quark baryon contraction
`(1/6) ∑ ε_{i₁ i₂ i₃} ε_{j₁ j₂ j₃} (U₁)_{i₁ j₁} (U₂)_{i₂ j₂} (U₃)_{i₃ j₃}`. -/
noncomputable def su3Baryon (U₁ U₂ U₃ : SU3) : ℂ :=
  (1 / 6 : ℂ) * ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
    ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
      leviCivita3 i₁ i₂ i₃ * leviCivita3 j₁ j₂ j₃ *
        U₁.mat i₁ j₁ * U₂.mat i₂ j₂ * U₃.mat i₃ j₃

/-- Integral representation of `su3Baryon` via the cubic Weingarten moment. -/
theorem su3Baryon_eq_integral (U₁ U₂ U₃ : SU3) :
    su3Baryon U₁ U₂ U₃ =
      ∫ W : SU3, (U₁.mat * W.mat).trace * (U₂.mat * W.mat).trace *
        (U₃.mat * W.mat).trace ∂su3Haar := by
  let g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → SU3 → ℂ :=
    fun i₁ j₁ i₂ j₂ i₃ j₃ W =>
      (U₁.mat i₁ j₁ * U₂.mat i₂ j₂ * U₃.mat i₃ j₃) *
        (W.mat j₁ i₁ * W.mat j₂ i₂ * W.mat j₃ i₃)
  have hg_cont : ∀ i₁ j₁ i₂ j₂ i₃ j₃, Continuous (g i₁ j₁ i₂ j₂ i₃ j₃) :=
    fun i₁ j₁ i₂ j₂ i₃ j₃ =>
      continuous_const.mul (((continuous_mat_entry j₁ i₁).mul (continuous_mat_entry j₂ i₂)).mul
        (continuous_mat_entry j₃ i₃))
  have hexp : ∀ W : SU3,
      (U₁.mat * W.mat).trace * (U₂.mat * W.mat).trace * (U₃.mat * W.mat).trace =
      ∑ i₁ : Fin 3, ∑ j₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₂ : Fin 3, ∑ i₃ : Fin 3, ∑ j₃ : Fin 3,
        g i₁ j₁ i₂ j₂ i₃ j₃ W := fun W => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, g]
    ring
  symm
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  have hrhs :
      ∫ W : SU3, (∑ i₁ : Fin 3, ∑ j₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₂ : Fin 3,
        ∑ i₃ : Fin 3, ∑ j₃ : Fin 3, g i₁ j₁ i₂ j₂ i₃ j₃ W) ∂su3Haar =
      ∑ i₁ : Fin 3, ∑ j₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₂ : Fin 3, ∑ i₃ : Fin 3, ∑ j₃ : Fin 3,
        (U₁.mat i₁ j₁ * U₂.mat i₂ j₂ * U₃.mat i₃ j₃) *
          ((1 / 6 : ℂ) * leviCivita3 j₁ j₂ j₃ * leviCivita3 i₁ i₂ i₃) := by
    rw [integral_finsetSum Finset.univ fun i₁ _ => integrable_su3_cont
      (continuous_finsetSum _ fun j₁ _ => continuous_finsetSum _ fun i₂ _ =>
        continuous_finsetSum _ fun j₂ _ => continuous_finsetSum _ fun i₃ _ =>
          continuous_finsetSum _ fun j₃ _ => hg_cont i₁ j₁ i₂ j₂ i₃ j₃)]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun j₁ _ => integrable_su3_cont
      (continuous_finsetSum _ fun i₂ _ => continuous_finsetSum _ fun j₂ _ =>
        continuous_finsetSum _ fun i₃ _ => continuous_finsetSum _ fun j₃ _ =>
          hg_cont i₁ j₁ i₂ j₂ i₃ j₃)]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun i₂ _ => integrable_su3_cont
      (continuous_finsetSum _ fun j₂ _ => continuous_finsetSum _ fun i₃ _ =>
        continuous_finsetSum _ fun j₃ _ => hg_cont i₁ j₁ i₂ j₂ i₃ j₃)]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [integral_finsetSum Finset.univ fun j₂ _ => integrable_su3_cont
      (continuous_finsetSum _ fun i₃ _ => continuous_finsetSum _ fun j₃ _ =>
        hg_cont i₁ j₁ i₂ j₂ i₃ j₃)]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [integral_finsetSum Finset.univ fun i₃ _ => integrable_su3_cont
      (continuous_finsetSum _ fun j₃ _ => hg_cont i₁ j₁ i₂ j₂ i₃ j₃)]
    refine Finset.sum_congr rfl fun i₃ _ => ?_
    rw [integral_finsetSum Finset.univ fun j₃ _ => integrable_su3_cont
      (hg_cont i₁ j₁ i₂ j₂ i₃ j₃)]
    refine Finset.sum_congr rfl fun j₃ _ => ?_
    dsimp only [g]; rw [integral_const_mul, su3_weingarten_cubic]
  rw [hrhs, su3Baryon, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.mul_sum]
  have hs1 : ∑ j₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₂ : Fin 3, ∑ i₃ : Fin 3, ∑ j₃ : Fin 3,
      (U₁.mat i₁ j₁ * U₂.mat i₂ j₂ * U₃.mat i₃ j₃) *
        ((1 / 6 : ℂ) * leviCivita3 j₁ j₂ j₃ * leviCivita3 i₁ i₂ i₃) =
      ∑ i₂ : Fin 3, ∑ i₃ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
        (1 / 6 : ℂ) * (leviCivita3 i₁ i₂ i₃ * leviCivita3 j₁ j₂ j₃ *
          U₁.mat i₁ j₁ * U₂.mat i₂ j₂ * U₃.mat i₃ j₃) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    have h2 : ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ i₃ : Fin 3, ∑ j₃ : Fin 3,
        (U₁.mat i₁ j₁ * U₂.mat i₂ j₂ * U₃.mat i₃ j₃) *
          ((1 / 6 : ℂ) * leviCivita3 j₁ j₂ j₃ * leviCivita3 i₁ i₂ i₃) =
        ∑ j₁ : Fin 3, ∑ i₃ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
          (U₁.mat i₁ j₁ * U₂.mat i₂ j₂ * U₃.mat i₃ j₃) *
            ((1 / 6 : ℂ) * leviCivita3 j₁ j₂ j₃ * leviCivita3 i₁ i₂ i₃) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun j₁ _ =>
      Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => by ring
  rw [hs1]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  simp_rw [Finset.mul_sum]

/-- Left/right `SU(3) × SU(3)` gauge invariance of `su3Baryon`. -/
theorem su3Baryon_gauge_inv (g₁ g₂ U₁ U₂ U₃ : SU3) :
    su3Baryon (g₁ * U₁ * g₂⁻¹) (g₁ * U₂ * g₂⁻¹) (g₁ * U₃ * g₂⁻¹) = su3Baryon U₁ U₂ U₃ := by
  rw [su3Baryon_eq_integral, su3Baryon_eq_integral]
  have htr : ∀ U W : SU3,
      ((g₁ * U * g₂⁻¹).mat * W.mat).trace = (U.mat * (g₂⁻¹ * W * g₁).mat).trace := fun U W => by
    calc ((g₁ * U * g₂⁻¹).mat * W.mat).trace
        = (g₁.mat * (U.mat * g₂⁻¹.mat * W.mat)).trace := by
          simp only [SU3.mat_mul, Matrix.mul_assoc]
      _ = (U.mat * g₂⁻¹.mat * W.mat * g₁.mat).trace := Matrix.trace_mul_comm _ _
      _ = (U.mat * (g₂⁻¹ * W * g₁).mat).trace := by
          simp only [SU3.mat_mul, Matrix.mul_assoc]
  simp_rw [htr]
  let f : SU3 → ℂ := fun W =>
    (U₁.mat * W.mat).trace * (U₂.mat * W.mat).trace * (U₃.mat * W.mat).trace
  have hL := (measurePreserving_su3Haar_mul_left g₂⁻¹).integral_comp
    (Homeomorph.mulLeft g₂⁻¹).measurableEmbedding (fun W => f (W * g₁))
  have hR := (measurePreserving_su3Haar_mul_right g₁).integral_comp
    (Homeomorph.mulRight g₁).measurableEmbedding f
  exact hL.trans hR

/-- Normalization `su3Baryon 1 1 1 = 1`. -/
theorem su3Baryon_one : su3Baryon 1 1 1 = 1 := by
  rw [su3Baryon]
  have hsum : ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
      ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
        leviCivita3 i₁ i₂ i₃ * leviCivita3 j₁ j₂ j₃ *
          (1 : SU3).mat i₁ j₁ * (1 : SU3).mat i₂ j₂ * (1 : SU3).mat i₃ j₃ =
      ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
        leviCivita3 i₁ i₂ i₃ * leviCivita3 i₁ i₂ i₃ := by
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun i₃ _ => ?_
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single i₃]
        · simp [SU3.mat_one]
        · intro j₃ _ h; simp [SU3.mat_one, h.symm]
        · intro h; exact absurd (Finset.mem_univ i₃) h
      · intro j₂ _ h; exact Finset.sum_eq_zero fun j₃ _ => by simp [SU3.mat_one, h.symm]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · intro j₁ _ h
      exact Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun j₃ _ => by
        simp [SU3.mat_one, h.symm]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  rw [hsum, leviCivita3_sum_sq]; norm_num

/-- Exact cubic trace moment `∫ (Tr U)³ dU = 1`. -/
theorem integral_trace_cube : ∫ U : SU3, U.mat.trace ^ 3 ∂su3Haar = 1 := by
  have h := su3Baryon_eq_integral 1 1 1
  rw [su3Baryon_one] at h
  have heq : ∀ W : SU3,
      ((1 : SU3).mat * W.mat).trace * ((1 : SU3).mat * W.mat).trace *
        ((1 : SU3).mat * W.mat).trace = W.mat.trace ^ 3 := fun W => by
    simp [SU3.mat_one, pow_three, mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall heq)] at h
  exact h.symm

end

end BotgeAnalysisLean
