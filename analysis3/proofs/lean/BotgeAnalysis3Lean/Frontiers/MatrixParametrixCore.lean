/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.MatrixSymbols
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Matrix Elliptic Parametrix and A Priori Estimates

Part of **Theorem 5.1** (`thm:book-matrix-systems`) of Analysis Book Three:

* `metivierCommRing`: local `CommRing` structure on `MetivierSpace n r` (`r > 0`).
* Cramer/adjugate matrix inversion (`matMetivierInv`) in
  `Matrix (Fin N) (Fin N) (MetivierSpace n r)` using `Matrix.det`, `Matrix.adjugate`, and
  `metivierInv`, plus uniform norm bound `exists_matMetivierInv_bound`.
* `IsEllipticMatrixSymbol` (uniform determinant lower bound `c ‖ξ‖^{N m} ≤ ‖det A(x, ξ)‖`), plus
  `isEllipticMatrixSymbol_of_coercive` showing coercive operator lower bounds
  `c₀ ‖ξ‖^m ‖v‖ ≤ ‖A(x, ξ) v‖` imply determinant ellipticity with constant `c₀ ^ N`.
* `principalMatParametrix`, `matEllipticParametrix` (finite Neumann-series bucket recursion of
  `⌈r⌉` stages), two-sided Besov remainder bounds of order `-r`, and elliptic a priori estimates
  on `(B^s_{p,q})^N` and `(F^s_{p,q})^N`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin
open BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Local `CommRing` structure on `MetivierSpace n r` and Cramer matrix inversion -/

/-- `CommRing` structure on `MetivierSpace n r` induced by `metivierOne` and `metivierMul`. -/
@[instance_reducible]
def metivierCommRing (n : ℕ) {r : ℝ} (hr : 0 < r) : CommRing (MetivierSpace n r) where
  toAddCommGroup := inferInstance
  mul := fun a b => metivierMul n hr a b
  one := metivierOne n r
  left_distrib a b c := map_add (metivierMul n hr a) b c
  right_distrib a b c := by
    change metivierMul n hr (a + b) c = metivierMul n hr a c + metivierMul n hr b c
    rw [metivierMul_comm hr (a + b) c, map_add, metivierMul_comm hr c a, metivierMul_comm hr c b]
  zero_mul a := by
    change metivierMul n hr 0 a = 0
    rw [metivierMul_comm hr 0 a]; exact map_zero (metivierMul n hr a)
  mul_zero a := map_zero (metivierMul n hr a)
  mul_assoc := metivierMul_assoc hr
  one_mul := metivierMul_one_left hr
  mul_one := metivierMul_one_right hr
  mul_comm := metivierMul_comm hr
  natCast k := (k : ℂ) • metivierOne n r
  natCast_zero := by simp
  natCast_succ k := by
    change ((k + 1 : ℕ) : ℂ) • metivierOne n r = (k : ℂ) • metivierOne n r + metivierOne n r
    push_cast; rw [add_smul, one_smul]
  intCast k := (k : ℂ) • metivierOne n r
  intCast_ofNat k := by
    change (((k : ℕ) : ℤ) : ℂ) • metivierOne n r = (k : ℂ) • metivierOne n r
    simp
  intCast_negSucc k := by
    change ((Int.negSucc k : ℤ) : ℂ) • metivierOne n r =
      -(((k + 1 : ℕ) : ℂ) • metivierOne n r)
    rw [Int.cast_negSucc, neg_smul]

/-- `N × N` matrix over `MetivierSpace n r` with the product (max-entry) Banach norm. -/
abbrev MatMetivier (n N : ℕ) (r : ℝ) := Fin N → Fin N → MetivierSpace n r

/-- Pointwise matrix evaluation `x ↦ (M i j)(x) ∈ Matrix (Fin N) (Fin N) ℂ`. -/
def matEvalAt {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (M : MatMetivier n N r) (x : Torus n) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j => metivierToContinuous n hr (M i j) x

/-- Determinant of `M ∈ M_N(MetivierSpace n r)` evaluated at `x` equals
`det (matEvalAt hr M x)`. -/
theorem metivierToContinuous_det {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (M : MatMetivier n N r) (x : Torus n) :
    letI : CommRing (MetivierSpace n r) := metivierCommRing n hr
    metivierToContinuous n hr (Matrix.of M).det x = (matEvalAt hr M x).det := by
  let : CommRing (MetivierSpace n r) := metivierCommRing n hr
  let ev : MetivierSpace n r →+* ℂ :=
    { toFun := fun f => metivierToContinuous n hr f x
      map_one' := by
        exact congrArg (fun f : C(Torus n, ℂ) => f x) (metivierToContinuous_metivierOne hr)
      map_mul' := fun a b => by
        change metivierToContinuous n hr (metivierMul n hr a b) x = _
        rw [metivierToContinuous_metivierMul hr]; rfl
      map_zero' := by simp
      map_add' := fun a b => by simp }
  exact ev.map_det (Matrix.of M)

/-- Matrix product in `M_N(MetivierSpace n r)`. -/
def matMetivierMul {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (A B : MatMetivier n N r) :
    MatMetivier n N r :=
  fun i j => ∑ k : Fin N, metivierMul n hr (A i k) (B k j)

/-- Identity matrix in `M_N(MetivierSpace n r)`. -/
def matMetivierOne (n N : ℕ) (r : ℝ) : MatMetivier n N r :=
  fun i j => if i = j then metivierOne n r else 0

theorem norm_matMetivierMul_le {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (A B : MatMetivier n N r) :
    ‖matMetivierMul hr A B‖ ≤ (N : ℝ) * metivierMulConst n hr * ‖A‖ * ‖B‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity [metivierMulConst_pos n hr])]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity [metivierMulConst_pos n hr])]
  intro j
  calc ‖∑ k : Fin N, metivierMul n hr (A i k) (B k j)‖
      ≤ ∑ k : Fin N, ‖metivierMul n hr (A i k) (B k j)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin N, metivierMulConst n hr * ‖A‖ * ‖B‖ :=
        Finset.sum_le_sum fun k _ =>
          (norm_metivierMul_le hr (A i k) (B k j)).trans (by
            have hA : ‖A i k‖ ≤ ‖A‖ := (norm_le_pi_norm (A i) k).trans (norm_le_pi_norm A i)
            have hB : ‖B k j‖ ≤ ‖B‖ := (norm_le_pi_norm (B k) j).trans (norm_le_pi_norm B k)
            gcongr
            · exact mul_nonneg (metivierMulConst_pos n hr).le (norm_nonneg A)
            · exact (metivierMulConst_pos n hr).le)
    _ = (N : ℝ) * metivierMulConst n hr * ‖A‖ * ‖B‖ := by simp; ring

/-- Real-bilinear continuous multiplication on `MatMetivier n N r`. -/
def matMetivierMulRealCLM (n N : ℕ) {r : ℝ} (hr : 0 < r) :
    MatMetivier n N r →L[ℝ] MatMetivier n N r →L[ℝ] MatMetivier n N r :=
  LinearMap.mkContinuous₂
    { toFun := fun A =>
        { toFun := fun B => matMetivierMul hr A B
          map_add' := fun B₁ B₂ => by
            funext i j; simp only [matMetivierMul, Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun c B => by
            funext i j
            change ∑ k : Fin N, metivierMul n hr (A i k) ((c : ℂ) • B k j) =
              (c : ℂ) • ∑ k : Fin N, metivierMul n hr (A i k) (B k j)
            simp_rw [map_smul, Finset.smul_sum] }
      map_add' := fun A₁ A₂ => LinearMap.ext fun B => by
        funext i j; dsimp [matMetivierMul]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          change metivierMul n hr (A₁ i k + A₂ i k) (B k j) = _
          rw [map_add]; rfl
      map_smul' := fun c A => LinearMap.ext fun B => by
        funext i j; dsimp [matMetivierMul]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          change metivierMul n hr ((c : ℂ) • A i k) (B k j) = _
          rw [map_smul]; rfl }
    ((N : ℝ) * metivierMulConst n hr) (norm_matMetivierMul_le hr)

theorem matMetivierMul_assoc {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (A B C : MatMetivier n N r) :
    matMetivierMul hr (matMetivierMul hr A B) C = matMetivierMul hr A (matMetivierMul hr B C) := by
  let : CommRing (MetivierSpace n r) := metivierCommRing n hr
  exact congrArg Matrix.of.symm (Matrix.mul_assoc (Matrix.of A) (Matrix.of B) (Matrix.of C))

theorem matMetivierMul_one_left {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (A : MatMetivier n N r) :
    matMetivierMul hr (matMetivierOne n N r) A = A := by
  let : CommRing (MetivierSpace n r) := metivierCommRing n hr
  exact congrArg Matrix.of.symm (Matrix.one_mul (Matrix.of A))

theorem matMetivierMul_one_right {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (A : MatMetivier n N r) :
    matMetivierMul hr A (matMetivierOne n N r) = A := by
  let : CommRing (MetivierSpace n r) := metivierCommRing n hr
  exact congrArg Matrix.of.symm (Matrix.mul_one (Matrix.of A))

theorem matMetivierInv_unique {n N : ℕ} {r : ℝ} (hr : 0 < r)
    {M B₁ B₂ : MatMetivier n N r}
    (h₁ : matMetivierMul hr B₁ M = matMetivierOne n N r)
    (h₂ : matMetivierMul hr M B₂ = matMetivierOne n N r) : B₁ = B₂ := by
  calc B₁ = matMetivierMul hr B₁ (matMetivierOne n N r) := (matMetivierMul_one_right hr B₁).symm
    _ = matMetivierMul hr B₁ (matMetivierMul hr M B₂) := by rw [h₂]
    _ = matMetivierMul hr (matMetivierMul hr B₁ M) B₂ := (matMetivierMul_assoc hr B₁ M B₂).symm
    _ = matMetivierMul hr (matMetivierOne n N r) B₂ := by rw [h₁]
    _ = B₂ := matMetivierMul_one_left hr B₂

/-- Cramer/adjugate inverse `M⁻¹ = (det M)⁻¹ • adj(M)` in `M_N(MetivierSpace n r)`. -/
def matMetivierInv {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (M : MatMetivier n N r)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : Torus n, c ≤ ‖(matEvalAt hr M x).det‖) :
    MatMetivier n N r :=
  letI : CommRing (MetivierSpace n r) := metivierCommRing n hr
  have hc' : ∃ c : ℝ, 0 < c ∧ ∀ x : Torus n, c ≤ ‖metivierToContinuous n hr (Matrix.of M).det x‖ :=
    by
      obtain ⟨c, hc0, h⟩ := hc
      exact ⟨c, hc0, fun x => by rw [metivierToContinuous_det hr M x]; exact h x⟩
  let dInv := metivierInv hr (Matrix.of M).det hc'
  fun i j => metivierMul n hr dInv ((Matrix.of M).adjugate i j)

theorem matMetivierMul_inv_left {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (M : MatMetivier n N r)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : Torus n, c ≤ ‖(matEvalAt hr M x).det‖) :
    matMetivierMul hr (matMetivierInv hr M hc) M = matMetivierOne n N r := by
  let : CommRing (MetivierSpace n r) := metivierCommRing n hr
  have hc' : ∃ c : ℝ, 0 < c ∧ ∀ x : Torus n, c ≤ ‖metivierToContinuous n hr (Matrix.of M).det x‖ :=
    by
      obtain ⟨c, hc0, h⟩ := hc
      exact ⟨c, hc0, fun x => by rw [metivierToContinuous_det hr M x]; exact h x⟩
  have hmul : (metivierInv hr (Matrix.of M).det hc' • (Matrix.of M).adjugate) * Matrix.of M = 1 :=
    by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
        show metivierInv hr (Matrix.of M).det hc' * (Matrix.of M).det = 1 from
          metivierMul_metivierInv_left hr _ _, one_smul]
  exact congrArg Matrix.of.symm hmul

theorem matMetivierMul_inv_right {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (M : MatMetivier n N r)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ x : Torus n, c ≤ ‖(matEvalAt hr M x).det‖) :
    matMetivierMul hr M (matMetivierInv hr M hc) = matMetivierOne n N r := by
  let : CommRing (MetivierSpace n r) := metivierCommRing n hr
  have hc' : ∃ c : ℝ, 0 < c ∧ ∀ x : Torus n, c ≤ ‖metivierToContinuous n hr (Matrix.of M).det x‖ :=
    by
      obtain ⟨c, hc0, h⟩ := hc
      exact ⟨c, hc0, fun x => by rw [metivierToContinuous_det hr M x]; exact h x⟩
  have hmul : Matrix.of M * (metivierInv hr (Matrix.of M).det hc' • (Matrix.of M).adjugate) = 1 :=
    by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
        show metivierInv hr (Matrix.of M).det hc' * (Matrix.of M).det = 1 from
          metivierMul_metivierInv_left hr _ _, one_smul]
  exact congrArg Matrix.of.symm hmul

/-- Uniform norm bound on `det` in `M_N(MetivierSpace n r)`. -/
theorem norm_matMetivierDet_le {n N : ℕ} {r : ℝ} (hr : 0 < r)
    (M : MatMetivier n N r) :
    letI : CommRing (MetivierSpace n r) := metivierCommRing n hr
    ‖(Matrix.of M).det‖ ≤ (Nat.factorial N : ℝ) * max 1 ‖metivierOne n r‖ *
      (max 1 (metivierMulConst n hr)) ^ N * (max 1 ‖M‖) ^ N := by
  let : CommRing (MetivierSpace n r) := metivierCommRing n hr
  rw [Matrix.det_apply]
  have hprod : ∀ (S : Finset (Fin N)) (f : Fin N → MetivierSpace n r),
      ‖∏ i ∈ S, f i‖ ≤ max 1 ‖metivierOne n r‖ *
        (max 1 (metivierMulConst n hr)) ^ S.card * ∏ i ∈ S, ‖f i‖ := fun S f => by
    classical
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero, mul_one]
      exact le_max_right 1 ‖metivierOne n r‖
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
      calc ‖metivierMul n hr (f a) (∏ i ∈ s, f i)‖
          ≤ metivierMulConst n hr * ‖f a‖ * ‖∏ i ∈ s, f i‖ := norm_metivierMul_le hr _ _
        _ ≤ max 1 (metivierMulConst n hr) * ‖f a‖ *
              (max 1 ‖metivierOne n r‖ * (max 1 (metivierMulConst n hr)) ^ s.card *
                ∏ i ∈ s, ‖f i‖) := by
            gcongr; exact le_max_right 1 _
        _ = max 1 ‖metivierOne n r‖ *
              ((max 1 (metivierMulConst n hr)) ^ s.card * max 1 (metivierMulConst n hr)) *
              (‖f a‖ * ∏ i ∈ s, ‖f i‖) := by ring
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • ∏ i : Fin N, Matrix.of M (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin N), ‖∏ i : Fin N, Matrix.of M (σ i) i‖ :=
        Finset.sum_le_sum fun σ _ => by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ ∑ _σ : Equiv.Perm (Fin N),
          max 1 ‖metivierOne n r‖ * (max 1 (metivierMulConst n hr)) ^ N * (max 1 ‖M‖) ^ N :=
        Finset.sum_le_sum fun σ _ => (hprod Finset.univ _).trans (by
          rw [Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hprod_le : ∀ S : Finset (Fin N),
              ∏ i ∈ S, ‖M (σ i) i‖ ≤ (max 1 ‖M‖) ^ S.card := fun S => by
            classical
            induction S using Finset.induction with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
              exact mul_le_mul
                (((norm_le_pi_norm (M (σ a)) a).trans (norm_le_pi_norm M (σ a))).trans
                  (le_max_right 1 _))
                ih (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                (le_trans zero_le_one (le_max_left 1 _))
          simpa [Finset.card_univ, Fintype.card_fin] using hprod_le Finset.univ)
    _ = (Nat.factorial N : ℝ) * max 1 ‖metivierOne n r‖ *
          (max 1 (metivierMulConst n hr)) ^ N * (max 1 ‖M‖) ^ N := by
        simp [Fintype.card_perm, Fintype.card_fin]; ring

/-- Uniform norm bound on `matMetivierInv` given `‖M‖ ≤ B` and `‖det M(x)‖ ≥ c > 0`. -/
theorem exists_matMetivierInv_bound (n N : ℕ) {r : ℝ} (hr : 0 < r) {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : MatMetivier n N r)
      (hdet : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr M x).det‖),
      ‖M‖ ≤ B → (∀ x : Torus n, c ≤ ‖(matEvalAt hr M x).det‖) →
      ‖matMetivierInv hr M hdet‖ ≤ K := by
  let : CommRing (MetivierSpace n r) := metivierCommRing n hr
  set B₁ : ℝ := max B ‖metivierOne n r‖
  have hB₁ : 0 ≤ B₁ := le_trans hB (le_max_left _ _)
  set M_det : ℝ := (Nat.factorial N : ℝ) * max 1 ‖metivierOne n r‖ *
    (max 1 (metivierMulConst n hr)) ^ N * (max 1 B₁) ^ N
  have hMdet_nn : 0 ≤ M_det := by positivity
  obtain ⟨K_det, hKdet_nn, hKdet⟩ := exists_metivier_inv_bound n hr hc hMdet_nn
  refine ⟨metivierMulConst n hr * K_det * M_det, by positivity [metivierMulConst_pos n hr],
    fun M hdet hM hlow => ?_⟩
  have hdet_bd : ‖(Matrix.of M).det‖ ≤ M_det := (norm_matMetivierDet_le hr M).trans (by
    have hle : max 1 ‖M‖ ≤ max 1 B₁ := max_le_max_left 1 (hM.trans (le_max_left _ _))
    dsimp only [M_det]; gcongr)
  obtain ⟨g, hg_mul, hg_bd⟩ := hKdet (Matrix.of M).det hdet_bd fun x => by
    rw [metivierToContinuous_det hr M x]; exact hlow x
  have hdInv_eq : metivierInv hr (Matrix.of M).det (by
      obtain ⟨c', hc'0, h'⟩ := hdet
      exact ⟨c', hc'0, fun x => by rw [metivierToContinuous_det hr M x]; exact h' x⟩) = g :=
    metivierMul_inv_unique hr (metivierMul_metivierInv_left hr (Matrix.of M).det _) hg_mul
  rw [pi_norm_le_iff_of_nonneg (by positivity [metivierMulConst_pos n hr])]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity [metivierMulConst_pos n hr])]
  intro j
  change ‖metivierMul n hr _ ((Matrix.of M).adjugate i j)‖ ≤ _
  rw [hdInv_eq]
  have hadj_bd : ‖(Matrix.of M).adjugate i j‖ ≤ M_det := by
    rw [Matrix.adjugate_apply]
    let U : MatMetivier n N r :=
      Matrix.of.symm ((Matrix.of M).updateRow j (Pi.single i (1 : MetivierSpace n r)))
    refine (norm_matMetivierDet_le hr U).trans ?_
    have hupd_le : ‖U‖ ≤ B₁ := by
      rw [pi_norm_le_iff_of_nonneg hB₁]; intro a
      rw [pi_norm_le_iff_of_nonneg hB₁]; intro b
      dsimp only [U]
      by_cases ha : a = j
      · subst ha; simp only [Matrix.of_symm_apply, Matrix.updateRow_self]
        by_cases hb : b = i
        · subst hb; simp only [Pi.single_eq_same]; exact le_max_right B _
        · rw [Pi.single_eq_of_ne hb, norm_zero]; exact hB₁
      · simp only [Matrix.of_symm_apply, Matrix.updateRow_ne ha]
        exact ((norm_le_pi_norm (M a) b).trans (norm_le_pi_norm M a)).trans
          (hM.trans (le_max_left _ _))
    have hle : max 1 ‖U‖ ≤ max 1 B₁ := max_le_max_left 1 hupd_le
    dsimp only [M_det]; gcongr
  calc ‖metivierMul n hr g ((Matrix.of M).adjugate i j)‖
      ≤ metivierMulConst n hr * ‖g‖ * ‖(Matrix.of M).adjugate i j‖ := norm_metivierMul_le hr _ _
    _ ≤ metivierMulConst n hr * K_det * M_det := by
        gcongr
        · exact mul_nonneg (metivierMulConst_pos n hr).le hKdet_nn
        · exact (metivierMulConst_pos n hr).le

/-! ### 2. Ellipticity, Fréchet derivative, and principal matrix parametrix -/

/-- Uniform ellipticity of a matrix symbol `A ∈ Γ^m_r(𝕋ⁿ; ℂ^{N × N})` (`r > 0`):
there exist `c > 0` and `R₀ ≥ 1` such that `c ‖ξ‖^{N m} ≤ ‖det A(x, ξ)‖` for all `‖ξ‖ ≥ R₀`. -/
def IsEllipticMatrixSymbol {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m r) (c R₀ : ℝ) : Prop :=
  0 < c ∧ 1 ≤ R₀ ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ →
    ∀ x : Torus n, c * ‖ξ‖ ^ ((N : ℝ) * m) ≤ ‖(matEvalAt hr (fun i j => (A i j).val ξ) x).det‖

/-- Coercive lower bound `c₀ ‖ξ‖^m ‖v‖ ≤ ‖A(x, ξ) v‖` implies determinant ellipticity with
constant `c₀ ^ N` (via eigenvalues over `ℂ`). -/
theorem isEllipticMatrixSymbol_of_coercive {n N : ℕ} {m r c₀ R₀ : ℝ} (hr : 0 < r)
    (hc₀ : 0 < c₀) (hR₀ : 1 ≤ R₀) (A : MatrixSymbol n N m r)
    (hcoerc : ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ → ∀ x : Torus n,
      ∀ v : EuclideanSpace ℂ (Fin N),
        c₀ * ‖ξ‖ ^ m * ‖v‖ ≤ ‖WithLp.toLp 2 (Matrix.mulVec (matEvalAt hr
          (fun i j => (A i j).val ξ) x) (WithLp.ofLp v))‖) :
    IsEllipticMatrixSymbol hr A (c₀ ^ N) R₀ := by
  refine ⟨pow_pos hc₀ N, hR₀, fun ξ hξ x => ?_⟩
  let M : Matrix (Fin N) (Fin N) ℂ := matEvalAt hr (fun i j => (A i j).val ξ) x
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one (hR₀.trans hξ)
  set α : ℝ := c₀ * ‖ξ‖ ^ m
  have hα_pos : 0 < α := mul_pos hc₀ (Real.rpow_pos_of_pos hξ_pos m)
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hdet : M.det = (M.charpoly.roots.map id).prod := by
    simpa using Matrix.det_eq_prod_roots_charpoly M
  have hroot_bd : ∀ μ ∈ M.charpoly.roots, α ≤ ‖μ‖ := fun μ hμ => by
    have h0 : M.charpoly.eval μ = 0 := (Polynomial.mem_roots (M.charpoly_monic.ne_zero)).mp hμ
    have hsc : Matrix.scalar (Fin N) μ = μ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
    have hdet0 : (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det = 0 := by
      rwa [← hsc, ← Matrix.eval_charpoly]
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hMw : M.mulVec w = μ • w := by
      have hsub : μ • w - M.mulVec w = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hw_ker
      exact (sub_eq_zero.mp hsub).symm
    let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 w
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h =>
      hw_ne (by simpa [v] using congrArg WithLp.ofLp h)
    have hc_v := hcoerc ξ hξ x v
    change α * ‖v‖ ≤ ‖WithLp.toLp 2 (M.mulVec w)‖ at hc_v
    rw [hMw, show WithLp.toLp 2 (μ • w) = μ • v from rfl, norm_smul] at hc_v
    exact le_of_mul_le_mul_right hc_v hv_pos
  have hcard : M.charpoly.roots.card = N := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, M.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hnorm_prod : ∀ (s : Multiset ℂ), (s.map fun μ => ‖μ‖).prod = ‖s.prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons μ s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, ih]
  have hprod_le : ∀ (s : Multiset ℂ), (∀ μ ∈ s, α ≤ ‖μ‖) →
      α ^ s.card ≤ (s.map fun μ => ‖μ‖).prod :=
    fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons μ s ih =>
        intro hs
        rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        exact mul_le_mul (hs μ (Multiset.mem_cons_self _ _))
          (ih fun ν hν => hs ν (Multiset.mem_cons_of_mem hν))
          (pow_nonneg hα_pos.le _) (norm_nonneg _)
  calc c₀ ^ N * ‖ξ‖ ^ ((N : ℝ) * m)
      = α ^ N := by
        dsimp [α]; rw [mul_pow, ← Real.rpow_natCast (‖ξ‖ ^ m) N, ← Real.rpow_mul hξ_pos.le]
        congr 2; ring
    _ = α ^ M.charpoly.roots.card := by rw [hcard]
    _ ≤ (M.charpoly.roots.map fun μ => ‖μ‖).prod := hprod_le _ hroot_bd
    _ = ‖M.det‖ := by rw [hdet, Multiset.map_id, hnorm_prod]

/-- Matrix value map `ξ ↦ (A i j).val ξ ∈ M_N(MetivierSpace n r)`. -/
def matSymVal {n N : ℕ} {m r : ℝ} (A : MatrixSymbol n N m r)
    (ξ : EuclideanSpace ℝ (Fin n)) : MatMetivier n N r :=
  fun i j => (A i j).val ξ

/-- Pointwise matrix inverse `ξ ↦ (A(ξ))⁻¹` on `{‖ξ‖ ≥ R₀}` (extended by `0` inside). -/
def matEllipticInvVal {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r} {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) (ξ : EuclideanSpace ℝ (Fin n)) :
    MatMetivier n N r :=
  if hξ : R₀ ≤ ‖ξ‖ then
    matMetivierInv hr (matSymVal A ξ) ⟨c * ‖ξ‖ ^ ((N : ℝ) * m),
      mul_pos hA.1 (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hA.2.1.trans hξ)) _),
      hA.2.2 ξ hξ⟩
  else 0

theorem matEllipticInvVal_mul_left {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : R₀ ≤ ‖ξ‖) :
    matMetivierMul hr (matEllipticInvVal hA ξ) (matSymVal A ξ) = matMetivierOne n N r := by
  unfold matEllipticInvVal; simp only [hξ, ↓reduceDIte]
  exact matMetivierMul_inv_left hr _ _

theorem matEllipticInvVal_mul_right {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : R₀ ≤ ‖ξ‖) :
    matMetivierMul hr (matSymVal A ξ) (matEllipticInvVal hA ξ) = matMetivierOne n N r := by
  unfold matEllipticInvVal; simp only [hξ, ↓reduceDIte]
  exact matMetivierMul_inv_right hr _ _

/-- Order-`0` uniform bound `‖(A(ξ))⁻¹‖ ≤ K₀ ⟨ξ⟩^{-m}` on `{‖ξ‖ ≥ R₀}`. -/
theorem exists_norm_matEllipticInvVal_le {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ →
      ‖matEllipticInvVal hA ξ‖ ≤ K₀ * (eucBracket ξ) ^ (-m) := by
  set c₁ : ℝ := c * (min 1 ((2 : ℝ) ^ (-m / 2))) ^ N
  have hc₁ : 0 < c₁ :=
    mul_pos hA.1 (pow_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)) N)
  obtain ⟨K₀, hK₀, hinv⟩ := exists_matMetivierInv_bound n N hr hc₁ (matSymSeminorm_nonneg 0 A)
  refine ⟨K₀, hK₀, fun ξ hξ => ?_⟩
  have hξ_ge1 : (1 : ℝ) ≤ ‖ξ‖ := hA.2.1.trans hξ
  have hξ_half : (1 / 2 : ℝ) ≤ ‖ξ‖ := by linarith
  have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
  set lam : ℝ := (eucBracket ξ) ^ (-m)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hbr_pos (-m)
  let M_sc : MatMetivier n N r := (lam : ℂ) • matSymVal A ξ
  have hM_norm : ‖M_sc‖ ≤ matSymSeminorm 0 A := by
    unfold matSymSeminorm
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => symbolSeminorm_nonneg 0 _)]; intro i
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => symbolSeminorm_nonneg 0 _)]; intro j
    change ‖(((eucBracket ξ) ^ (-m) : ℝ) : ℂ) • (A i j).val ξ‖ ≤ _
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hbr_pos (-m)).le]
    have h0 := le_symbolSeminorm (N := 0) (k := 0) le_rfl (A i j) hξ_half
    rw [Nat.cast_zero, zero_sub, norm_iteratedFDeriv_zero] at h0
    have hle_sum : symbolSeminorm 0 (A i j) ≤
        ∑ i' : Fin N, ∑ j' : Fin N, symbolSeminorm 0 (A i' j') :=
      (Finset.single_le_sum (f := fun j' : Fin N => symbolSeminorm 0 (A i j'))
        (fun _ _ => symbolSeminorm_nonneg 0 _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun i' : Fin N => ∑ j' : Fin N, symbolSeminorm 0 (A i' j'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => symbolSeminorm_nonneg 0 _)
        (Finset.mem_univ i))
    exact h0.trans hle_sum
  have hM_low : ∀ x : Torus n, c₁ ≤ ‖(matEvalAt hr M_sc x).det‖ := fun x => by
    have hev : matEvalAt hr M_sc x = (lam : ℂ) • matEvalAt hr (matSymVal A ξ) x := by
      ext i j; dsimp [matEvalAt, M_sc]
      have hsm := map_smul (metivierToContinuous n hr) (lam : ℂ) ((A i j).val ξ)
      exact congrArg (fun f : C(Torus n, ℂ) => f x) hsm
    rw [hev, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hlam_pos.le]
    have hbr_le : eucBracket ξ ≤ Real.sqrt 2 * ‖ξ‖ := by
      calc eucBracket ξ = Real.sqrt (1 + ‖ξ‖ ^ 2) := rfl
        _ ≤ Real.sqrt (2 * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hξ_ge1])
        _ = Real.sqrt 2 * Real.sqrt (‖ξ‖ ^ 2) := Real.sqrt_mul zero_le_two _
        _ = Real.sqrt 2 * ‖ξ‖ := by rw [Real.sqrt_sq (norm_nonneg ξ)]
    have hbr_ge : ‖ξ‖ ≤ eucBracket ξ := by
      calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
        _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hratio : min 1 ((2 : ℝ) ^ (-m / 2)) ≤ lam * ‖ξ‖ ^ m := by
      have hdiv : lam * ‖ξ‖ ^ m = (‖ξ‖ / eucBracket ξ) ^ m := by
        dsimp only [lam]
        rw [Real.div_rpow (norm_nonneg ξ) hbr_pos.le, Real.rpow_neg hbr_pos.le, inv_mul_eq_div]
      rw [hdiv]
      rcases le_or_gt 0 m with hm | hm
      · refine (min_le_right 1 _).trans ?_
        have hlo : (Real.sqrt 2)⁻¹ ≤ ‖ξ‖ / eucBracket ξ :=
          (le_div_iff₀ hbr_pos).mpr
            ((inv_mul_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr hbr_le)
        have hpow_eq : (2 : ℝ) ^ (-m / 2) = ((Real.sqrt 2)⁻¹) ^ m := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        rw [hpow_eq]; exact Real.rpow_le_rpow (by positivity) hlo hm
      · refine (min_le_left 1 _).trans ?_
        simpa using Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) hbr_pos)
          ((div_le_one hbr_pos).mpr hbr_ge) hm.le
    have hpow_ratio : (min 1 ((2 : ℝ) ^ (-m / 2))) ^ N ≤ lam ^ N * ‖ξ‖ ^ ((N : ℝ) * m) := by
      have h1 := pow_le_pow_left₀ (le_min zero_le_one (Real.rpow_nonneg zero_le_two _)) hratio N
      rwa [mul_pow, ← Real.rpow_natCast (‖ξ‖ ^ m) N, ← Real.rpow_mul (norm_nonneg ξ),
        show m * (N : ℝ) = (N : ℝ) * m by ring] at h1
    calc c₁ = c * (min 1 ((2 : ℝ) ^ (-m / 2))) ^ N := rfl
      _ ≤ c * (lam ^ N * ‖ξ‖ ^ ((N : ℝ) * m)) := mul_le_mul_of_nonneg_left hpow_ratio hA.1.le
      _ = lam ^ N * (c * ‖ξ‖ ^ ((N : ℝ) * m)) := by ring
      _ ≤ lam ^ N * ‖(matEvalAt hr (matSymVal A ξ) x).det‖ :=
          mul_le_mul_of_nonneg_left (hA.2.2 ξ hξ x) (pow_nonneg hlam_pos.le N)
  have hdet_ex : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr M_sc x).det‖ :=
    ⟨c₁, hc₁, hM_low⟩
  have hG_bd := hinv M_sc hdet_ex hM_norm hM_low
  let G := matMetivierInv hr M_sc hdet_ex
  have heq : matEllipticInvVal hA ξ = (lam : ℂ) • G := by
    refine matMetivierInv_unique hr (matEllipticInvVal_mul_left hA hξ) ?_
    have hsm : matMetivierMul hr (matSymVal A ξ) ((lam : ℂ) • G) = matMetivierMul hr M_sc G := by
      funext i j; simp only [matMetivierMul, M_sc, Pi.smul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change metivierMul n hr ((A i k).val ξ) ((lam : ℂ) • G k j) =
        metivierMul n hr ((lam : ℂ) • (A i k).val ξ) (G k j)
      rw [map_smul, metivierMul_comm hr ((lam : ℂ) • (A i k).val ξ), map_smul,
        metivierMul_comm hr (G k j)]
    rw [hsm]; exact matMetivierMul_inv_right hr M_sc hdet_ex
  rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, mul_comm]
  exact mul_le_mul_of_nonneg_right hG_bd hlam_pos.le

/-- Left-multiplication bilinear operator `W ↦ (L ↦ W · L)` on matrix-valued derivatives. -/
def matLeftMulCompCLM (n N : ℕ) {r : ℝ} (hr : 0 < r) :
    MatMetivier n N r →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] MatMetivier n N r) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] MatMetivier n N r) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (MatMetivier n N r)
    (MatMetivier n N r)).comp (matMetivierMulRealCLM n N hr)

/-- Right-multiplication bilinear operator `W ↦ (L ↦ L · W)` on matrix-valued derivatives. -/
def matRightMulCompCLM (n N : ℕ) {r : ℝ} (hr : 0 < r) :
    MatMetivier n N r →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] MatMetivier n N r) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] MatMetivier n N r) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (MatMetivier n N r)
    (MatMetivier n N r)).comp (matMetivierMulRealCLM n N hr).flip

/-- Smoothness of `matSymVal A` on `{‖ξ‖ > 1/4}`. -/
theorem contDiffOn_matSymVal {n N : ℕ} {m r : ℝ} (A : MatrixSymbol n N m r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (matSymVal A) {ξ | (1 / 4 : ℝ) < ‖ξ‖} := by
  rw [contDiffOn_pi]; intro i
  rw [contDiffOn_pi]; intro j
  exact (A i j).smooth

/-- Exact Fréchet derivative `D(A⁻¹) = - A⁻¹ · (DA) · A⁻¹` on `{‖ξ‖ > R₀}`. -/
theorem hasFDerivAt_matEllipticInvVal {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : R₀ < ‖ξ‖) :
    HasFDerivAt (matEllipticInvVal hA)
      (- matLeftMulCompCLM n N hr (matEllipticInvVal hA ξ)
        (matRightMulCompCLM n N hr (matEllipticInvVal hA ξ) (fderiv ℝ (matSymVal A) ξ))) ξ := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ζ | R₀ < ‖ζ‖}
  have hU_sub : U ⊆ {ζ | (1 / 4 : ℝ) < ‖ζ‖} := fun ζ (hζ : R₀ < ‖ζ‖) =>
    show (1 / 4 : ℝ) < ‖ζ‖ by linarith [hA.2.1]
  have hA_diff : HasFDerivAt (matSymVal A) (fderiv ℝ (matSymVal A) ξ) ξ :=
    (((contDiffOn_matSymVal A).contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (hU_sub hξ))).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨K₀, hK₀, hinv_bd⟩ := exists_norm_matEllipticInvVal_le hA
  set δ : ℝ := min 1 ((‖ξ‖ - R₀) / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hball_sub : Metric.ball ξ δ ⊆ U := fun ζ hζ => by
    have hdist : ‖ζ - ξ‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have htri : ‖ξ‖ - ‖ζ‖ ≤ ‖ζ - ξ‖ := by
      have := norm_sub_norm_le ξ ζ; rwa [norm_sub_rev] at this
    change R₀ < ‖ζ‖; linarith [min_le_right 1 ((‖ξ‖ - R₀) / 2)]
  set My : ℝ := K₀ * max 1 ((1 + (‖ξ‖ + 1) ^ 2) ^ (-m / 2))
  have hMy : ∀ ζ ∈ Metric.ball ξ δ, ‖matEllipticInvVal hA ζ‖ ≤ My := fun ζ hζ => by
    refine (hinv_bd ζ (hball_sub hζ).le).trans (mul_le_mul_of_nonneg_left ?_ hK₀)
    have hge1 : 1 ≤ eucBracket ζ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖ζ‖])
    rcases le_or_gt 0 m with hm | hm
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hge1 (neg_nonpos.mpr hm)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right 1 _)
      have hdist : ‖ζ - ξ‖ < 1 := lt_of_lt_of_le
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hζ) (min_le_left _ _)
      have hζ_le : ‖ζ‖ ≤ ‖ξ‖ + 1 := by linarith [norm_sub_norm_le ζ ξ]
      have hbr : eucBracket ζ = (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
        unfold eucBracket; rw [Real.sqrt_eq_rpow]
      rw [hbr, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (-m) = -m / 2 by ring]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ζ, norm_nonneg ξ])
        (by linarith)
  set Cmul : ℝ := (N : ℝ) * metivierMulConst n hr
  have hCmul_nn : 0 ≤ Cmul := by positivity [metivierMulConst_pos n hr]
  have hmul_sub : ∀ X Y Z : MatMetivier n N r,
      matMetivierMul hr X (matMetivierMul hr (Y - Z) X) =
        matMetivierMul hr X (matMetivierMul hr Y X) -
          matMetivierMul hr X (matMetivierMul hr Z X) := fun X Y Z => by
    have h1 := map_sub (matMetivierMulRealCLM n N hr) Y Z
    have h2 : matMetivierMul hr (Y - Z) X = matMetivierMul hr Y X - matMetivierMul hr Z X :=
      congrArg (fun L => L X) h1
    rw [h2]; exact map_sub (matMetivierMulRealCLM n N hr X) _ _
  have hsub_l : ∀ X Y Z : MatMetivier n N r,
      matMetivierMul hr (X - Y) Z = matMetivierMul hr X Z - matMetivierMul hr Y Z := fun X Y Z =>
    congrArg (fun L : MatMetivier n N r →L[ℝ] MatMetivier n N r => L Z)
      (map_sub (matMetivierMulRealCLM n N hr) X Y)
  have hsub_r : ∀ X Y Z : MatMetivier n N r,
      matMetivierMul hr X (Y - Z) = matMetivierMul hr X Y - matMetivierMul hr X Z := fun X Y Z =>
    map_sub (matMetivierMulRealCLM n N hr X) Y Z
  have hsub_id : ∀ ζ ∈ U, matEllipticInvVal hA ζ - matEllipticInvVal hA ξ =
      -matMetivierMul hr (matEllipticInvVal hA ζ)
          (matMetivierMul hr (matSymVal A ζ - matSymVal A ξ) (matEllipticInvVal hA ξ)) :=
    fun ζ hζ => by
      have h1 := matEllipticInvVal_mul_left hA hξ.le
      have h2 := matEllipticInvVal_mul_left hA hζ.le
      have hcalc : matMetivierMul hr (matEllipticInvVal hA ζ)
          (matMetivierMul hr (matSymVal A ζ - matSymVal A ξ) (matEllipticInvVal hA ξ)) =
          matEllipticInvVal hA ξ - matEllipticInvVal hA ζ := by
        rw [hsub_l, hsub_r, ← matMetivierMul_assoc hr, h2, matMetivierMul_one_left hr,
          matEllipticInvVal_mul_right hA hξ.le, matMetivierMul_one_right hr]
      rw [hcalc, neg_sub]
  have hy_cont : ContinuousAt (matEllipticInvVal hA) ξ := by
    rw [Metric.continuousAt_iff]; intro ε hε
    set K := Cmul ^ 2 * My * ‖matEllipticInvVal hA ξ‖ + 1
    have hK_pos : 0 < K := by positivity
    obtain ⟨δ₁, hδ₁, hda⟩ := (Metric.continuousAt_iff.mp hA_diff.continuousAt) (ε / K)
      (div_pos hε hK_pos)
    refine ⟨min δ δ₁, lt_min hδ hδ₁, fun ζ hζ => ?_⟩
    have hζ_b : ζ ∈ Metric.ball ξ δ := lt_of_lt_of_le hζ (min_le_left _ _)
    have hζ_a : ‖matSymVal A ζ - matSymVal A ξ‖ < ε / K := by
      simpa [dist_eq_norm] using hda (lt_of_lt_of_le hζ (min_le_right _ _))
    rw [dist_eq_norm, hsub_id ζ (hball_sub hζ_b), norm_neg]
    calc ‖matMetivierMul hr (matEllipticInvVal hA ζ)
            (matMetivierMul hr (matSymVal A ζ - matSymVal A ξ) (matEllipticInvVal hA ξ))‖
        ≤ Cmul * ‖matEllipticInvVal hA ζ‖ *
            (Cmul * ‖matSymVal A ζ - matSymVal A ξ‖ * ‖matEllipticInvVal hA ξ‖) :=
          (norm_matMetivierMul_le hr _ _).trans (mul_le_mul_of_nonneg_left
            (norm_matMetivierMul_le hr _ _) (mul_nonneg hCmul_nn (norm_nonneg _)))
      _ ≤ Cmul * My * (Cmul * ‖matSymVal A ζ - matSymVal A ξ‖ * ‖matEllipticInvVal hA ξ‖) := by
          gcongr; exact hMy ζ hζ_b
      _ = (Cmul ^ 2 * My * ‖matEllipticInvVal hA ξ‖) * ‖matSymVal A ζ - matSymVal A ξ‖ := by ring
      _ ≤ K * ‖matSymVal A ζ - matSymVal A ξ‖ := by
          gcongr; dsimp only [K]; linarith
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hζ_a hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set C1 : ℝ := Cmul ^ 2 * My * ‖matEllipticInvVal hA ξ‖ + 1
  set C2 : ℝ := Cmul ^ 2 * ‖fderiv ℝ (matSymVal A) ξ‖ * ‖matEllipticInvVal hA ξ‖ + 1
  have hC1 : 0 < C1 := by positivity
  have hC2 : 0 < C2 := by positivity
  have hev1 : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ξ + h ∈ Metric.ball ξ δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with h hh
    simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hev2 := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hA_diff))
    (div_pos (half_pos hε) hC1)
  have hev3 : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ‖matEllipticInvVal hA (ξ + h) - matEllipticInvVal hA ξ‖ ≤ (ε / 2) / C2 := by
    have ht := hy_cont.tendsto.comp (by simpa using (continuous_const_add ξ).tendsto 0)
    exact ((Metric.tendsto_nhds.mp ht) ((ε / 2) / C2) (div_pos (half_pos hε) hC2)).mono
      fun h hh => by rw [dist_eq_norm] at hh; exact hh.le
  filter_upwards [hev1, hev2, hev3] with h hh_b hh_a hh_y
  set yξ := matEllipticInvVal hA ξ
  set yζ := matEllipticInvVal hA (ξ + h)
  set T₁ := matMetivierMul hr yζ (matMetivierMul hr
    (matSymVal A (ξ + h) - matSymVal A ξ - fderiv ℝ (matSymVal A) ξ h) yξ)
  set T₂ := matMetivierMul hr (yζ - yξ) (matMetivierMul hr (fderiv ℝ (matSymVal A) ξ h) yξ)
  have hrem : yζ - yξ - (- matLeftMulCompCLM n N hr yξ
      (matRightMulCompCLM n N hr yξ (fderiv ℝ (matSymVal A) ξ))) h = -T₁ - T₂ := by
    have hL1 : T₁ = matMetivierMul hr yζ (matMetivierMul hr
        (matSymVal A (ξ + h) - matSymVal A ξ) yξ) -
      matMetivierMul hr yζ (matMetivierMul hr (fderiv ℝ (matSymVal A) ξ h) yξ) := by
      dsimp only [T₁]; rw [hsub_l, hsub_r]
    have hL2 : T₂ = matMetivierMul hr yζ (matMetivierMul hr (fderiv ℝ (matSymVal A) ξ h) yξ) -
      matMetivierMul hr yξ (matMetivierMul hr (fderiv ℝ (matSymVal A) ξ h) yξ) :=
      hsub_l yζ yξ _
    have hneg_app : (- matLeftMulCompCLM n N hr yξ
        (matRightMulCompCLM n N hr yξ (fderiv ℝ (matSymVal A) ξ))) h =
      - matMetivierMul hr yξ (matMetivierMul hr (fderiv ℝ (matSymVal A) ξ h) yξ) := rfl
    rw [hsub_id (ξ + h) (hball_sub hh_b), hneg_app, sub_neg_eq_add, hL1, hL2]; abel
  rw [hrem]
  have ht1 : ‖T₁‖ ≤ (ε / 2) * ‖h‖ := by
    calc ‖T₁‖ ≤ Cmul * ‖yζ‖ * (Cmul * ‖matSymVal A (ξ + h) - matSymVal A ξ -
            fderiv ℝ (matSymVal A) ξ h‖ * ‖yξ‖) :=
          (norm_matMetivierMul_le hr _ _).trans (mul_le_mul_of_nonneg_left
            (norm_matMetivierMul_le hr _ _) (mul_nonneg hCmul_nn (norm_nonneg _)))
      _ ≤ Cmul * My * (Cmul * ‖matSymVal A (ξ + h) - matSymVal A ξ -
            fderiv ℝ (matSymVal A) ξ h‖ * ‖yξ‖) := by gcongr; exact hMy (ξ + h) hh_b
      _ = (Cmul ^ 2 * My * ‖yξ‖) * ‖matSymVal A (ξ + h) - matSymVal A ξ -
            fderiv ℝ (matSymVal A) ξ h‖ := by ring
      _ ≤ C1 * ‖matSymVal A (ξ + h) - matSymVal A ξ - fderiv ℝ (matSymVal A) ξ h‖ := by
          gcongr; dsimp only [C1]; linarith
      _ ≤ C1 * (((ε / 2) / C1) * ‖h‖) := mul_le_mul_of_nonneg_left hh_a hC1.le
      _ = (ε / 2) * ‖h‖ := by field_simp [hC1.ne']
  have ht2 : ‖T₂‖ ≤ (ε / 2) * ‖h‖ := by
    have hfh := (fderiv ℝ (matSymVal A) ξ).le_opNorm h
    calc ‖T₂‖ ≤ Cmul * ‖yζ - yξ‖ * (Cmul * ‖fderiv ℝ (matSymVal A) ξ h‖ * ‖yξ‖) :=
          (norm_matMetivierMul_le hr _ _).trans (mul_le_mul_of_nonneg_left
            (norm_matMetivierMul_le hr _ _) (mul_nonneg hCmul_nn (norm_nonneg _)))
      _ ≤ Cmul * ‖yζ - yξ‖ * (Cmul * (‖fderiv ℝ (matSymVal A) ξ‖ * ‖h‖) * ‖yξ‖) := by gcongr
      _ ≤ (C2 * ‖yζ - yξ‖) * ‖h‖ := by
          have : 0 ≤ ‖yζ - yξ‖ * ‖h‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have : Cmul ^ 2 * ‖fderiv ℝ (matSymVal A) ξ‖ * ‖yξ‖ ≤ C2 := by
            dsimp only [C2]; linarith
          nlinarith
      _ ≤ (C2 * ((ε / 2) / C2)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_y hC2.le) (norm_nonneg _)
      _ = (ε / 2) * ‖h‖ := by field_simp [hC2.ne']
  exact ((norm_sub_le (-T₁) T₂).trans_eq (by rw [norm_neg])).trans (by linarith)

/-- `C^∞` smoothness of `matEllipticInvVal hA` on `{‖ξ‖ > R₀}`. -/
theorem contDiffOn_matEllipticInvVal {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (matEllipticInvVal hA) {ξ | R₀ < ‖ξ‖} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_sub : U ⊆ {ξ | (1 / 4 : ℝ) < ‖ξ‖} := fun ξ (hξ : R₀ < ‖ξ‖) =>
    show (1 / 4 : ℝ) < ‖ξ‖ by linarith [hA.2.1]
  rw [contDiffOn_infty]; intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun ξ hξ => (hasFDerivAt_matEllipticInvVal hA hξ).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
    refine ⟨fun ξ hξ =>
      (hasFDerivAt_matEllipticInvVal hA hξ).differentiableAt.differentiableWithinAt,
      fun htop => by simp at htop, ?_⟩
    refine ContDiffOn.congr ?_ fun ξ hξ => (hasFDerivAt_matEllipticInvVal hA hξ).fderiv
    have hA_fd : ContDiffOn ℝ (k : ℕ∞) (fderiv ℝ (matSymVal A)) U := by
      have hs : ContDiffOn ℝ (k + 1 : ℕ) (matSymVal A) U :=
        ((contDiffOn_matSymVal A).mono hU_sub).of_le (by simp)
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU_open] at hs; exact hs.2.2
    have hinner := ((matRightMulCompCLM n N hr).contDiff.contDiffOn.comp ih
      (mapsTo_univ _ _)).clm_apply hA_fd
    exact (((matLeftMulCompCLM n N hr).contDiff.contDiffOn.comp ih
      (mapsTo_univ _ _)).clm_apply hinner).neg

/-- Bilinear Leibniz bracket bound for non-commutative matrix ODE recursion. -/
private theorem norm_iteratedFDeriv_bilinear_bracket_le {n : ℕ} {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (B : M →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] M) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] M))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {y : EuclideanSpace ℝ (Fin n) → M} {g : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] M)}
    (hy : ContDiffOn ℝ (⊤ : ℕ∞) y U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ U) {N j : ℕ} (hjN : j ≤ N)
    {α β C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hy_bd : ∀ q ≤ j, ‖iteratedFDeriv ℝ q y ξ‖ ≤ C₁ * (eucBracket ξ) ^ (-((q : ℝ) + α)))
    (hg_bd : ∀ q ≤ j, ‖iteratedFDeriv ℝ q g ξ‖ ≤ C₂ * (eucBracket ξ) ^ (-((q : ℝ) + β))) :
    ‖iteratedFDeriv ℝ j (fun ζ => B (y ζ) (g ζ)) ξ‖ ≤
      (‖B‖ * (2 : ℝ) ^ N * C₁ * C₂) * (eucBracket ξ) ^ (-((j : ℝ) + (α + β))) := by
  have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
  have hleib := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hy.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
    (hg.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
    hU.uniqueDiffOn hξ (N := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hU hξ] at hleib
  refine hleib.trans ?_
  have hterm : ∀ q ∈ Finset.range (j + 1),
      (j.choose q : ℝ) * ‖iteratedFDerivWithin ℝ q y U ξ‖ *
          ‖iteratedFDerivWithin ℝ (j - q) g U ξ‖ ≤
        (j.choose q : ℝ) * (C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + (α + β)))) := fun q hq => by
    rw [iteratedFDerivWithin_of_isOpen q hU hξ, iteratedFDerivWithin_of_isOpen (j - q) hU hξ]
    have hqj : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hpow : (eucBracket ξ) ^ (-((q : ℝ) + α)) *
        (eucBracket ξ) ^ (-(((j - q : ℕ) : ℝ) + β)) =
        (eucBracket ξ) ^ (-((j : ℝ) + (α + β))) := by
      rw [← Real.rpow_add hbr_pos]; congr 1; rw [Nat.cast_sub hqj]; ring
    calc (j.choose q : ℝ) * ‖iteratedFDeriv ℝ q y ξ‖ * ‖iteratedFDeriv ℝ (j - q) g ξ‖
        ≤ (j.choose q : ℝ) * (C₁ * (eucBracket ξ) ^ (-((q : ℝ) + α))) *
            (C₂ * (eucBracket ξ) ^ (-(((j - q : ℕ) : ℝ) + β))) := by
          gcongr
          · exact hy_bd q hqj
          · exact hg_bd (j - q) (Nat.sub_le j q)
      _ = (j.choose q : ℝ) * (C₁ * C₂ * ((eucBracket ξ) ^ (-((q : ℝ) + α)) *
            (eucBracket ξ) ^ (-(((j - q : ℕ) : ℝ) + β)))) := by ring
      _ = _ := by rw [hpow]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg _)).trans ?_
  rw [← Finset.sum_mul, show (∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ)) = (2 : ℝ) ^ j by
    exact_mod_cast Nat.sum_range_choose j]
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hjN
  calc ‖B‖ * ((2 : ℝ) ^ j * (C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + (α + β)))))
      ≤ ‖B‖ * ((2 : ℝ) ^ N * (C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + (α + β))))) := by gcongr
    _ = (‖B‖ * (2 : ℝ) ^ N * C₁ * C₂) * (eucBracket ξ) ^ (-((j : ℝ) + (α + β))) := by ring

/-- Non-commutative ODE seminorm bound for `Dy = - B₁(y, B₂(y, Dg))`. -/
theorem exists_norm_iteratedFDeriv_matInv_ode {n : ℕ} {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (B₁ B₂ : M →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] M) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] M))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {y g : EuclideanSpace ℝ (Fin n) → M}
    (hy : ContDiffOn ℝ (⊤ : ℕ∞) y U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hode : ∀ ξ ∈ U, fderiv ℝ y ξ = -B₁ (y ξ) (B₂ (y ξ) (fderiv ℝ g ξ)))
    {m K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hy0 : ∀ ξ ∈ U, ‖y ξ‖ ≤ K₀ * (eucBracket ξ) ^ (-m))
    (hg_bd : ∀ k : ℕ, ∃ S : ℝ, 0 ≤ S ∧ ∀ ξ ∈ U,
      (eucBracket ξ) ^ ((k : ℝ) - m) * ‖iteratedFDeriv ℝ k g ξ‖ ≤ S) (k : ℕ) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ ξ ∈ U,
      (eucBracket ξ) ^ ((k : ℝ) + m) * ‖iteratedFDeriv ℝ k y ξ‖ ≤ M_k := by
  have hg_fd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ g) U := by
    rw [contDiffOn_infty]; intro j
    have hs : ContDiffOn ℝ (j + 1 : ℕ) g U := hg.of_le (by simp)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU] at hs; exact hs.2.2
  have hin_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun ζ => B₂ (y ζ) (fderiv ℝ g ζ)) U :=
    ((B₂.contDiff.contDiffOn.comp hy (mapsTo_univ _ _)).clm_apply hg_fd).of_le (by simp)
  choose S_g hSg0 hSg using hg_bd
  suffices hstrong : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ N, ∀ ξ ∈ U,
      (eucBracket ξ) ^ ((j : ℝ) + m) * ‖iteratedFDeriv ℝ j y ξ‖ ≤ C by
    obtain ⟨C, hC0, hC⟩ := hstrong k; exact ⟨C, hC0, fun ξ hξ => hC k le_rfl ξ hξ⟩
  intro N; induction N with
  | zero =>
    refine ⟨K₀, hK₀, fun j hj ξ hξ => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [Nat.cast_zero, zero_add, norm_iteratedFDeriv_zero]
    have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
    calc (eucBracket ξ) ^ m * ‖y ξ‖
        ≤ (eucBracket ξ) ^ m * (K₀ * (eucBracket ξ) ^ (-m)) :=
          mul_le_mul_of_nonneg_left (hy0 ξ hξ) (by positivity)
      _ = K₀ * ((eucBracket ξ) ^ m * (eucBracket ξ) ^ (-m)) := by ring
      _ = K₀ := by rw [← Real.rpow_add hbr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  | succ N ih =>
    obtain ⟨M_N, hMN0, hMN⟩ := ih
    set Sa : ℝ := ∑ q ∈ Finset.range (N + 2), S_g q
    have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun q _ => hSg0 q
    set M_in : ℝ := ‖B₂‖ * (2 : ℝ) ^ N * M_N * Sa
    have hMin0 : 0 ≤ M_in := by positivity
    set M_succ : ℝ := ‖B₁‖ * (2 : ℝ) ^ N * M_N * M_in
    refine ⟨max M_N M_succ, le_trans hMN0 (le_max_left _ _), fun j hj ξ hξ => ?_⟩
    by_cases hjN : j ≤ N
    · exact (hMN j hjN ξ hξ).trans (le_max_left _ _)
    · obtain rfl : j = N + 1 := by omega
      refine le_trans ?_ (le_max_right M_N M_succ)
      have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
      have hfderiv_eq : fderiv ℝ y =ᶠ[𝓝 ξ] - (fun ζ => B₁ (y ζ) (B₂ (y ζ) (fderiv ℝ g ζ))) := by
        filter_upwards [hU.mem_nhds hξ] with ζ hζ; exact hode ζ hζ
      rw [← norm_iteratedFDeriv_fderiv,
        (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hfderiv_eq N).eq_of_nhds,
        iteratedFDeriv_neg_apply, norm_neg]
      have hy_bd : ∀ q ≤ N, ‖iteratedFDeriv ℝ q y ξ‖ ≤
          M_N * (eucBracket ξ) ^ (-((q : ℝ) + m)) := fun q hqN => by
        rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact hMN q hqN ξ hξ
      have hg_qbd : ∀ q ≤ N, ‖iteratedFDeriv ℝ q (fderiv ℝ g) ξ‖ ≤
          Sa * (eucBracket ξ) ^ (-((q : ℝ) + (1 - m))) := fun q hqN => by
        rw [norm_iteratedFDeriv_fderiv]
        have h1 := (hSg (q + 1) ξ hξ).trans (Finset.single_le_sum (f := S_g) (fun i _ => hSg0 i)
          (show q + 1 ∈ Finset.range (N + 2) from Finset.mem_range.mpr (by omega)))
        rw [show ((q + 1 : ℕ) : ℝ) - m = (q : ℝ) + (1 - m) by push_cast; ring] at h1
        rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact h1
      have hin_bd : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun ζ => B₂ (y ζ) (fderiv ℝ g ζ)) ξ‖ ≤
          M_in * (eucBracket ξ) ^ (-((i : ℝ) + 1)) := fun i hiN => by
        have h := norm_iteratedFDeriv_bilinear_bracket_le B₂ hU hy hg_fd hξ hiN hMN0 hSa0
          (fun q hq => hy_bd q (hq.trans hiN)) (fun q hq => hg_qbd q (hq.trans hiN))
        rwa [show m + (1 - m) = (1 : ℝ) by ring] at h
      have hout_bd := norm_iteratedFDeriv_bilinear_bracket_le B₁ hU hy hin_cd hξ le_rfl hMN0 hMin0
        hy_bd hin_bd
      rw [show (N : ℝ) + (m + 1) = ((N + 1 : ℕ) : ℝ) + m by push_cast; ring] at hout_bd
      calc (eucBracket ξ) ^ (((N + 1 : ℕ) : ℝ) + m) * _
          ≤ (eucBracket ξ) ^ (((N + 1 : ℕ) : ℝ) + m) *
              (M_succ * (eucBracket ξ) ^ (-(((N + 1 : ℕ) : ℝ) + m))) :=
            mul_le_mul_of_nonneg_left hout_bd (by positivity)
        _ = M_succ * ((eucBracket ξ) ^ (((N + 1 : ℕ) : ℝ) + m) *
              (eucBracket ξ) ^ (-(((N + 1 : ℕ) : ℝ) + m))) := by ring
        _ = M_succ := by rw [← Real.rpow_add hbr_pos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Entrywise derivative norm bound for `matSymVal A`: `‖D^j (matSymVal A)(ξ)‖ ≤
∑_{i,l} ‖D^j (A i l)(ξ)‖` (avoiding `N = 0` issues). -/
theorem norm_iteratedFDeriv_matSymVal_le {n N : ℕ} {m r : ℝ} (A : MatrixSymbol n N m r)
    (j : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : (1 / 4 : ℝ) < ‖ξ‖) :
    ‖iteratedFDeriv ℝ j (matSymVal A) ξ‖ ≤
      ∑ i : Fin N, ∑ l : Fin N, ‖iteratedFDeriv ℝ j (A i l).val ξ‖ := by
  have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | (1 / 4 : ℝ) < ‖ζ‖} :=
    isOpen_lt continuous_const continuous_norm
  set S : ℝ := ∑ i : Fin N, ∑ l : Fin N, ‖iteratedFDeriv ℝ j (A i l).val ξ‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ContinuousMultilinearMap.opNorm_le_bound hS fun v => ?_
  have hprod_nn : 0 ≤ ∏ k : Fin j, ‖v k‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hS hprod_nn)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hS hprod_nn)]
  intro l
  let ev_il : MatMetivier n N r →L[ℝ] MetivierSpace n r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => MetivierSpace n r) l).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N =>
        Fin N → MetivierSpace n r) i)
  have hev_eq : (iteratedFDeriv ℝ j (matSymVal A) ξ v) i l =
      iteratedFDeriv ℝ j (A i l).val ξ v := by
    have hcomp := ev_il.iteratedFDeriv_comp_left (x := ξ) (f := matSymVal A) (i := j)
      ((contDiffOn_matSymVal A).contDiffAt (hopen.mem_nhds hξ))
      (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))
    exact (congrArg (fun L => L v) hcomp).symm
  rw [hev_eq]
  have hle_S : ‖iteratedFDeriv ℝ j (A i l).val ξ‖ ≤ S :=
    (Finset.single_le_sum (f := fun l' : Fin N => ‖iteratedFDeriv ℝ j (A i l').val ξ‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum
      (f := fun i' : Fin N => ∑ l' : Fin N, ‖iteratedFDeriv ℝ j (A i' l').val ξ‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hle_S hprod_nn)

/-- Symbol seminorm bounds on `matEllipticInvVal hA` of order `-m` on `{‖ξ‖ > R₀}`. -/
theorem exists_norm_iteratedFDeriv_matEllipticInvVal_le {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀) (k : ℕ) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ < ‖ξ‖ →
      (eucBracket ξ) ^ ((k : ℝ) + m) * ‖iteratedFDeriv ℝ k (matEllipticInvVal hA) ξ‖ ≤ M_k := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_sub : U ⊆ {ξ | (1 / 4 : ℝ) < ‖ξ‖} := fun ξ (hξ : R₀ < ‖ξ‖) =>
    show (1 / 4 : ℝ) < ‖ξ‖ by linarith [hA.2.1]
  obtain ⟨K₀, hK₀, hinv⟩ := exists_norm_matEllipticInvVal_le hA
  refine exists_norm_iteratedFDeriv_matInv_ode
    (matLeftMulCompCLM n N hr) (matRightMulCompCLM n N hr) hU_open
    (contDiffOn_matEllipticInvVal hA) ((contDiffOn_matSymVal A).mono hU_sub)
    (fun ξ hξ => (hasFDerivAt_matEllipticInvVal hA hξ).fderiv) hK₀
    (fun ξ hξ => hinv ξ hξ.le) (fun j => ?_) k
  refine ⟨matSymSeminorm j A, matSymSeminorm_nonneg j A, fun ξ hξ => ?_⟩
  have hbr_nn : 0 ≤ (eucBracket ξ) ^ ((j : ℝ) - m) := by positivity [eucBracket_pos ξ]
  have h1 := norm_iteratedFDeriv_matSymVal_le A j (hU_sub hξ)
  refine (mul_le_mul_of_nonneg_left h1 hbr_nn).trans ?_
  rw [Finset.mul_sum]; unfold matSymSeminorm
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ =>
    le_symbolSeminorm le_rfl (A i l) (by change R₀ < ‖ξ‖ at hξ; linarith [hA.2.1])

/-- **Principal matrix elliptic parametrix**
`B^{(0)}(·, ξ) := (1 - radialCutoff ((5/4) R₀) (2 R₀) ξ) • (A(ξ))⁻¹ ∈ Γ^{-m}_r(𝕋ⁿ; ℂ^{N × N})`. -/
def principalMatParametrix {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r) {A : MatrixSymbol n N m r}
    (hA : IsEllipticMatrixSymbol hr A c R₀) : MatrixSymbol n N (-m) r :=
  fun i j =>
    { val := fun ξ =>
        (1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ : ℝ) • matEllipticInvVal hA ξ i j
      smooth := by
        let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun ξ => 1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ
        have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const.sub (contDiff_radialCutoff n _ _)
        have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hA.2.1
        intro ξ _
        by_cases hξ : ‖ξ‖ < (5 / 4 : ℝ) * R₀
        · have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | ‖ζ‖ < (5 / 4 : ℝ) * R₀} :=
            isOpen_lt continuous_norm continuous_const
          refine ((contDiffAt_const (c := (0 : MetivierSpace n r))).congr_of_eventuallyEq
            ?_).contDiffWithinAt
          have hR₀_le : (0 : ℝ) ≤ (5 / 4 : ℝ) * R₀ := by linarith
          have hR₀_lt : (5 / 4 : ℝ) * R₀ < 2 * R₀ := by linarith
          filter_upwards [hopen.mem_nhds hξ] with ζ hζ
          simp only [radialCutoff_eq_one_of_norm_le hR₀_le hR₀_lt hζ.le, sub_self, zero_smul]
        · push Not at hξ
          have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | R₀ < ‖ζ‖} :=
            isOpen_lt continuous_const continuous_norm
          have hξ_gt : R₀ < ‖ξ‖ := by linarith
          have hcomp := (contDiffOn_pi.mp (contDiffOn_pi.mp
            (contDiffOn_matEllipticInvVal hA) i) j).contDiffAt (hopen.mem_nhds hξ_gt)
          exact (hψ_cd.contDiffAt.smul hcomp).contDiffWithinAt
      deriv_bound := fun k => by
        let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun ξ => 1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ
        have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const.sub (contDiff_radialCutoff n _ _)
        have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hA.2.1
        have hR₀_le : (0 : ℝ) ≤ (5 / 4 : ℝ) * R₀ := by linarith
        have hR₀_lt : (5 / 4 : ℝ) * R₀ < 2 * R₀ := by linarith
        have hψ_bd : ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ q ≤ k, ∀ ξ : EuclideanSpace ℝ (Fin n),
            ‖iteratedFDeriv ℝ q ψ ξ‖ ≤ Cψ := by
          have hq_bd : ∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
              ‖iteratedFDeriv ℝ q ψ ξ‖ ≤ Cq := fun q => by
            obtain ⟨Cq, hCq⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
              (2 * R₀ + 1)).image ((hψ_cd.continuous_iteratedFDeriv (by simp)).norm)).bddAbove
            refine ⟨max 1 Cq, le_trans zero_le_one (le_max_left _ _), fun ξ => ?_⟩
            by_cases hξ : ‖ξ‖ ≤ 2 * R₀ + 1
            · exact (hCq ⟨ξ, by simpa [Metric.mem_closedBall, dist_zero_right] using hξ, rfl⟩).trans
                (le_max_right 1 Cq)
            · push Not at hξ
              have heq1 : ψ =ᶠ[𝓝 ξ] fun _ => (1 : ℝ) := by
                filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
                  (show 2 * R₀ < ‖ξ‖ by linarith)] with ζ hζ
                simp only [ψ, radialCutoff_eq_zero_of_norm_ge hR₀_le hR₀_lt hζ.le, sub_zero]
              rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq1 q).eq_of_nhds]
              cases q with
              | zero => rw [norm_iteratedFDeriv_zero, norm_one]; exact le_max_left 1 Cq
              | succ q' =>
                rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q'), Pi.zero_apply, norm_zero]
                exact le_trans zero_le_one (le_max_left _ _)
          choose Cq hCq0 hCq using hq_bd
          refine ⟨∑ q ∈ Finset.range (k + 1), Cq q, Finset.sum_nonneg fun q _ => hCq0 q,
            fun q hqk ξ => (hCq q ξ).trans (Finset.single_le_sum (fun j _ => hCq0 j)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hqk)))⟩
        obtain ⟨Cψ, hCψ0, hCψ⟩ := hψ_bd
        have hy_all : ∀ q : ℕ, ∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ < ‖ξ‖ →
            (eucBracket ξ) ^ ((q : ℝ) + m) *
              ‖iteratedFDeriv ℝ q (fun ζ => matEllipticInvVal hA ζ i j) ξ‖ ≤ Mq := fun q => by
          obtain ⟨Mq, hMq0, hMq⟩ := exists_norm_iteratedFDeriv_matEllipticInvVal_le hA q
          refine ⟨Mq, hMq0, fun ξ hξ => ?_⟩
          let ev_ij : MatMetivier n N r →L[ℝ] MetivierSpace n r :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => MetivierSpace n r) j).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N =>
                Fin N → MetivierSpace n r) i)
          have hnorm_le : ‖iteratedFDeriv ℝ q (fun ζ => matEllipticInvVal hA ζ i j) ξ‖ ≤
              ‖iteratedFDeriv ℝ q (matEllipticInvVal hA) ξ‖ := by
            have hcomp := ev_ij.iteratedFDeriv_comp_left (x := ξ) (f := matEllipticInvVal hA)
              (i := q) ((contDiffOn_matEllipticInvVal hA).contDiffAt
                ((isOpen_lt continuous_const continuous_norm).mem_nhds hξ))
              (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤))
            refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
            have hv : (iteratedFDeriv ℝ q (fun ζ => matEllipticInvVal hA ζ i j) ξ) v =
                (iteratedFDeriv ℝ q (matEllipticInvVal hA) ξ v) i j :=
              congrArg (fun L => L v) hcomp
            rw [hv]
            exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans
              (ContinuousMultilinearMap.le_opNorm _ v)
          exact (mul_le_mul_of_nonneg_left hnorm_le (by positivity [eucBracket_pos ξ])).trans
            (hMq ξ hξ)
        choose Mq hMq0 hMq using hy_all
        set M_y : ℝ := ∑ q ∈ Finset.range (k + 1), Mq q
        have hMy0 : 0 ≤ M_y := Finset.sum_nonneg fun q _ => hMq0 q
        set Cbr : ℝ := (1 + (2 * R₀ + 1) ^ 2) ^ ((k : ℝ) / 2)
        refine ⟨max (Mq k) ((2 : ℝ) ^ k * Cψ * M_y * Cbr),
          le_trans (hMq0 k) (le_max_left _ _), fun ξ hξ => ?_⟩
        rw [sub_neg_eq_add]
        by_cases hlow : ‖ξ‖ < (5 / 4 : ℝ) * R₀
        · have heq0 : (fun ζ => ψ ζ • matEllipticInvVal hA ζ i j) =ᶠ[𝓝 ξ] 0 := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlow] with ζ hζ
            simp [ψ, radialCutoff_eq_one_of_norm_le hR₀_le hR₀_lt hζ.le]
          rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq0 k).eq_of_nhds]
          have hzero_d :
              iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → MetivierSpace n r) ξ = 0 := by
            cases k with
            | zero => ext; simp
            | succ k' =>
              change iteratedFDeriv ℝ (k' + 1)
                (fun _ : EuclideanSpace ℝ (Fin n) => (0 : MetivierSpace n r)) ξ = 0
              rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
          rw [hzero_d, norm_zero, mul_zero]; exact le_trans (hMq0 k) (le_max_left _ _)
        · push Not at hlow
          by_cases hhi : 2 * R₀ < ‖ξ‖
          · have heqy : (fun ζ => ψ ζ • matEllipticInvVal hA ζ i j) =ᶠ[𝓝 ξ]
                (fun ζ => matEllipticInvVal hA ζ i j) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hhi] with ζ hζ
              simp [ψ, radialCutoff_eq_zero_of_norm_ge hR₀_le hR₀_lt hζ.le]
            rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heqy k).eq_of_nhds]
            exact (hMq k ξ (by linarith)).trans (le_max_left _ _)
          · push Not at hhi
            have hopen : IsOpen {ζ : EuclideanSpace ℝ (Fin n) | R₀ < ‖ζ‖} :=
              isOpen_lt continuous_const continuous_norm
            have hξ_gt : R₀ < ‖ξ‖ := by linarith
            have hy_cd := contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_matEllipticInvVal hA) i) j
            have hleib := norm_iteratedFDerivWithin_smul_le_leibniz hopen hψ_cd.contDiffOn hy_cd
              hξ_gt (k := k) (by simp)
            refine le_trans (mul_le_mul_of_nonneg_left hleib
              (by positivity [eucBracket_pos ξ])) (le_trans ?_ (le_max_right (Mq k) _))
            rw [Finset.mul_sum]
            have hterm : ∀ q ∈ Finset.range (k + 1),
                (eucBracket ξ) ^ ((k : ℝ) + m) *
                  ((k.choose q : ℝ) * ‖iteratedFDeriv ℝ q ψ ξ‖ *
                    ‖iteratedFDeriv ℝ (k - q) (fun ζ => matEllipticInvVal hA ζ i j) ξ‖) ≤
                  (k.choose q : ℝ) * (Cψ * M_y * Cbr) := fun q hq => by
              have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
              have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
              have hy_kq : ‖iteratedFDeriv ℝ (k - q) (fun ζ => matEllipticInvVal hA ζ i j) ξ‖ ≤
                  M_y * (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) + m)) := by
                have h1 := (hMq (k - q) ξ hξ_gt).trans (Finset.single_le_sum (fun l _ => hMq0 l)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k q))))
                rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
                  le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact h1
              have hpow : (eucBracket ξ) ^ ((k : ℝ) + m) *
                  (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) + m)) = (eucBracket ξ) ^ (q : ℝ) := by
                rw [← Real.rpow_add hbr_pos]; congr 1; rw [Nat.cast_sub hqk]; ring
              have hbr_q : (eucBracket ξ) ^ (q : ℝ) ≤ Cbr := by
                have hge1 : 1 ≤ eucBracket ξ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖ξ‖])
                have hbr_le : eucBracket ξ ≤ (1 + (2 * R₀ + 1) ^ 2) ^ (1 / 2 : ℝ) := by
                  unfold eucBracket; rw [Real.sqrt_eq_rpow]
                  exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ])
                    (by norm_num)
                calc (eucBracket ξ) ^ (q : ℝ) ≤ (eucBracket ξ) ^ (k : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hge1 (Nat.cast_le.mpr hqk)
                  _ ≤ ((1 + (2 * R₀ + 1) ^ 2) ^ (1 / 2 : ℝ)) ^ (k : ℝ) :=
                      Real.rpow_le_rpow hbr_pos.le hbr_le (Nat.cast_nonneg k)
                  _ = Cbr := by
                      rw [← Real.rpow_mul (by positivity)]; dsimp only [Cbr]; congr 1; ring
              calc _ ≤ (eucBracket ξ) ^ ((k : ℝ) + m) *
                      ((k.choose q : ℝ) * Cψ *
                        (M_y * (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) + m)))) := by
                    gcongr; exact hCψ q hqk ξ
                _ = (k.choose q : ℝ) * (Cψ * M_y * ((eucBracket ξ) ^ ((k : ℝ) + m) *
                      (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) + m)))) := by ring
                _ ≤ (k.choose q : ℝ) * (Cψ * M_y * Cbr) := by rw [hpow]; gcongr
            refine (Finset.sum_le_sum hterm).trans_eq ?_
            rw [← Finset.sum_mul, show (∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ)) =
              (2 : ℝ) ^ k by exact_mod_cast Nat.sum_range_choose k]; ring }

theorem principalMatParametrix_mul_left {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 2 * R₀ ≤ ‖ξ‖) :
    matMetivierMul hr (matSymVal (principalMatParametrix hr hA) ξ) (matSymVal A ξ) =
      matMetivierOne n N r := by
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hA.2.1
  have hval : matSymVal (principalMatParametrix hr hA) ξ = matEllipticInvVal hA ξ := by
    funext i j
    change (1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ : ℝ) • matEllipticInvVal hA ξ i j =
      matEllipticInvVal hA ξ i j
    rw [radialCutoff_eq_zero_of_norm_ge (by linarith) (by linarith) hξ, sub_zero, one_smul]
  rw [hval]; exact matEllipticInvVal_mul_left hA (by linarith)

theorem principalMatParametrix_mul_right {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsEllipticMatrixSymbol hr A c R₀)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 2 * R₀ ≤ ‖ξ‖) :
    matMetivierMul hr (matSymVal A ξ) (matSymVal (principalMatParametrix hr hA) ξ) =
      matMetivierOne n N r := by
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hA.2.1
  have hval : matSymVal (principalMatParametrix hr hA) ξ = matEllipticInvVal hA ξ := by
    funext i j
    change (1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ : ℝ) • matEllipticInvVal hA ξ i j =
      matEllipticInvVal hA ξ i j
    rw [radialCutoff_eq_zero_of_norm_ge (by linarith) (by linarith) hξ, sub_zero, one_smul]
  rw [hval]; exact matEllipticInvVal_mul_right hA (by linarith)

end BotgeAnalysis3Lean.Frontiers
