/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Finite-mode fermionic Fock space, CAR algebra, and Slater determinants

Constructs the concrete `m`-mode fermionic Fock space `FermionFock m = ℓ²({0,1}^m, ℂ)` with
Jordan–Wigner creation and annihilation operators, proves the exact canonical anticommutation
relations (CAR), derives the Pauli exclusion one-body density-matrix bound `0 ≤ γ ≤ I`, and
defines `N`-particle antisymmetric Slater determinants with Pauli vanishing:

* `FermionFock m`: finite-mode fermionic Fock space `EuclideanSpace ℂ (Fin m → Bool)`.
* `vacuum m`, `numberOp m`, `annihilate m j`, `create m j`: Fock vacuum, particle-number operator,
  and Jordan–Wigner ladder operators.
* `create_eq_adjoint_annihilate`, `car_annihilate_annihilate`, `car_create_create`, `car_anticomm`:
  exact CAR algebra.
* `pauli_oneBody_density_bound`: `‖a(v) Ψ‖² + ‖a*(v) Ψ‖² = ‖v‖² ‖Ψ‖²`,
  `0 ≤ Re ⟪v, γ v⟫ ≤ ‖v‖² ‖Ψ‖²`, and `∑ j, Re γ_{jj} ≤ m ‖Ψ‖²`.
* `slaterDet`, `slaterDet_eq_zero_of_eq`, `slaterDet_swap`: antisymmetric `N`-particle wavefunctions
  and Pauli exclusion vanishing.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace BotgeQuantum3Lean.ManyBody

/-- Concrete `m`-mode fermionic Fock space spanned by occupation-number configurations
`Fin m → Bool`. -/
abbrev FermionFock (m : ℕ) := EuclideanSpace ℂ (Fin m → Bool)

/-- Standard orthonormal occupation-number basis vector `|n⟩ ∈ FermionFock m`. -/
def fockBasis (m : ℕ) (n : Fin m → Bool) : FermionFock m :=
  EuclideanSpace.single n 1

/-- The fermionic vacuum state `|0, …, 0⟩`. -/
def vacuum (m : ℕ) : FermionFock m :=
  fockBasis m (fun _ => false)

/-- Occupation count strictly below mode `j`. -/
def countBelow {m : ℕ} (j : Fin m) (n : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin m => k < j ∧ n k = true).card

/-- Jordan–Wigner sign `(-1)^{#{k < j | n_k = true}} ∈ {±1} ⊂ ℂ`. -/
def jwSign {m : ℕ} (j : Fin m) (n : Fin m → Bool) : ℂ :=
  (-1 : ℂ) ^ countBelow j n

lemma jwSign_sq {m : ℕ} (j : Fin m) (n : Fin m → Bool) : jwSign j n * jwSign j n = 1 := by
  unfold jwSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma star_jwSign {m : ℕ} (j : Fin m) (n : Fin m → Bool) : star (jwSign j n) = jwSign j n := by
  unfold jwSign
  simp

lemma countBelow_update_self {m : ℕ} (j : Fin m) (n : Fin m → Bool) (b : Bool) :
    countBelow j (Function.update n j b) = countBelow j n := by
  unfold countBelow
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hkj, hb⟩; exact ⟨hkj, by rwa [Function.update_of_ne hkj.ne] at hb⟩
  · rintro ⟨hkj, hb⟩; exact ⟨hkj, by rwa [Function.update_of_ne hkj.ne]⟩

lemma jwSign_update_self {m : ℕ} (j : Fin m) (n : Fin m → Bool) (b : Bool) :
    jwSign j (Function.update n j b) = jwSign j n := by
  unfold jwSign; rw [countBelow_update_self]

lemma countBelow_update_of_gt {m : ℕ} {j k : Fin m} (hjk : j < k) (n : Fin m → Bool) (b : Bool) :
    countBelow j (Function.update n k b) = countBelow j n := by
  unfold countBelow
  congr 1; ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : ∀ h : l < j, l ≠ k := fun h => (h.trans hjk).ne
  constructor
  · rintro ⟨hlj, hb⟩; exact ⟨hlj, by rwa [Function.update_of_ne (hne hlj)] at hb⟩
  · rintro ⟨hlj, hb⟩; exact ⟨hlj, by rwa [Function.update_of_ne (hne hlj)]⟩

lemma jwSign_update_of_gt {m : ℕ} {j k : Fin m} (hjk : j < k) (n : Fin m → Bool) (b : Bool) :
    jwSign j (Function.update n k b) = jwSign j n := by
  unfold jwSign; rw [countBelow_update_of_gt hjk]

lemma jwSign_update_true_of_lt {m : ℕ} {j k : Fin m} (hkj : k < j) {n : Fin m → Bool}
    (hk : n k = false) :
    jwSign j (Function.update n k true) = -jwSign j n := by
  unfold jwSign countBelow
  have hset : (Finset.univ.filter fun l : Fin m => l < j ∧ Function.update n k true l = true) =
      insert k (Finset.univ.filter fun l : Fin m => l < j ∧ n l = true) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hlk : l = k
    · subst hlk; simp [hkj]
    · simp [hlk]
  have hnot : k ∉ Finset.univ.filter fun l : Fin m => l < j ∧ n l = true := by
    simp [hk]
  rw [hset, Finset.card_insert_of_notMem hnot, pow_succ]
  ring

lemma jwSign_update_false_of_lt {m : ℕ} {j k : Fin m} (hkj : k < j) {n : Fin m → Bool}
    (hk : n k = true) :
    jwSign j (Function.update n k false) = -jwSign j n := by
  have h := jwSign_update_true_of_lt hkj (n := Function.update n k false) (by simp)
  rw [Function.update_idem, Function.update_eq_self_iff.mpr hk.symm] at h
  rw [h]; ring

/-- Pointwise action of the Jordan–Wigner annihilation operator `a_j`. -/
def annihilateFun (m : ℕ) (j : Fin m) (Ψ : FermionFock m) : FermionFock m :=
  WithLp.toLp 2 fun n =>
    if n j = false then jwSign j n * Ψ (Function.update n j true) else 0

/-- Pointwise action of the Jordan–Wigner creation operator `a_j*`. -/
def createFun (m : ℕ) (j : Fin m) (Ψ : FermionFock m) : FermionFock m :=
  WithLp.toLp 2 fun n =>
    if n j = true then jwSign j n * Ψ (Function.update n j false) else 0

/-- Jordan–Wigner fermionic annihilation operator `a_j : FermionFock m →L[ℂ] FermionFock m`. -/
def annihilate (m : ℕ) (j : Fin m) : FermionFock m →L[ℂ] FermionFock m :=
  ({ toFun := annihilateFun m j
     map_add' := fun x y => by
       ext n; unfold annihilateFun
       by_cases h : n j = false <;> simp [h, mul_add]
     map_smul' := fun c x => by
       ext n; unfold annihilateFun
       by_cases h : n j = false <;> simp [h]; ring } :
    FermionFock m →ₗ[ℂ] FermionFock m).toContinuousLinearMap

/-- Jordan–Wigner fermionic creation operator `a_j* : FermionFock m →L[ℂ] FermionFock m`. -/
def create (m : ℕ) (j : Fin m) : FermionFock m →L[ℂ] FermionFock m :=
  ({ toFun := createFun m j
     map_add' := fun x y => by
       ext n; unfold createFun
       by_cases h : n j = true <;> simp [h, mul_add]
     map_smul' := fun c x => by
       ext n; unfold createFun
       by_cases h : n j = true <;> simp [h]; ring } :
    FermionFock m →ₗ[ℂ] FermionFock m).toContinuousLinearMap

@[simp]
theorem annihilate_apply (m : ℕ) (j : Fin m) (Ψ : FermionFock m) (n : Fin m → Bool) :
    annihilate m j Ψ n =
      if n j = false then jwSign j n * Ψ (Function.update n j true) else 0 := rfl

@[simp]
theorem create_apply (m : ℕ) (j : Fin m) (Ψ : FermionFock m) (n : Fin m → Bool) :
    create m j Ψ n =
      if n j = true then jwSign j n * Ψ (Function.update n j false) else 0 := rfl

/-- The creation operator `a_j*` is the exact Hilbert-space adjoint of `a_j`. -/
theorem create_eq_adjoint_annihilate (m : ℕ) (j : Fin m) :
    create m j = (annihilate m j).adjoint := by
  ext Φ : 1
  refine ext_inner_right ℂ fun Ψ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  dsimp only [dotProduct]
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun n => Function.update n j (!n j)
      invFun := fun n => Function.update n j (!n j)
      left_inv := fun n => by
        ext k; by_cases h : k = j
        · subst h; simp
        · simp [Function.update_of_ne h]
      right_inv := fun n => by
        ext k; by_cases h : k = j
        · subst h; simp
        · simp [Function.update_of_ne h] }
  rw [← Equiv.sum_comp flip]
  refine Finset.sum_congr rfl fun n _ => ?_
  change Ψ (flip n) * star (create m j Φ (flip n)) =
    annihilate m j Ψ n * star (Φ n)
  rw [create_apply, annihilate_apply]
  by_cases hn : n j = false
  · have hfn_j : flip n j = true := by simp [flip, hn]
    have hupd : Function.update (flip n) j false = n := by
      ext k; by_cases h : k = j
      · subst h; simp [hn]
      · simp [flip, Function.update_of_ne h]
    have hfn_eq : flip n = Function.update n j true := by
      simp [flip, hn]
    rw [ite_eq_left hfn_j, ite_eq_left hn, hupd, hfn_eq, jwSign_update_self, star_mul, star_jwSign]
    ring
  · have hnt : n j = true := by cases h : n j <;> simp_all
    have hfn_j : flip n j = false := by simp [flip, hnt]
    simp [hfn_j, hnt]

/-- **CAR I**: `a_j a_k + a_k a_j = 0` for all modes `j, k`. -/
theorem car_annihilate_annihilate (m : ℕ) (j k : Fin m) :
    annihilate m j ∘L annihilate m k + annihilate m k ∘L annihilate m j = 0 := by
  ext Ψ n
  change annihilate m j (annihilate m k Ψ) n + annihilate m k (annihilate m j Ψ) n = 0
  simp only [annihilate_apply]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · by_cases hnj : n j = false <;> by_cases hnk : n k = false
    · have hu1 : Function.update n j true k = false := by rwa [Function.update_of_ne hjk.ne.symm]
      have hu2 : Function.update n k true j = false := by rwa [Function.update_of_ne hjk.ne]
      rw [ite_eq_left hnj, ite_eq_left hu1, ite_eq_left hnk, ite_eq_left hu2,
        jwSign_update_of_gt hjk, jwSign_update_true_of_lt hjk hnj,
        Function.update_comm hjk.ne]
      ring
    · simp [hnj, hnk, Function.update_of_ne hjk.ne.symm]
    · simp [hnj, hnk, Function.update_of_ne hjk.ne]
    · simp [hnj, hnk]
  · by_cases hnj : n j = false <;> simp [hnj]
  · by_cases hnj : n j = false <;> by_cases hnk : n k = false
    · have hu1 : Function.update n j true k = false := by rwa [Function.update_of_ne hkj.ne]
      have hu2 : Function.update n k true j = false := by rwa [Function.update_of_ne hkj.ne.symm]
      rw [ite_eq_left hnj, ite_eq_left hu1, ite_eq_left hnk, ite_eq_left hu2,
        jwSign_update_true_of_lt hkj hnk, jwSign_update_of_gt hkj,
        Function.update_comm hkj.ne.symm]
      ring
    · simp [hnj, hnk, Function.update_of_ne hkj.ne]
    · simp [hnj, hnk, Function.update_of_ne hkj.ne.symm]
    · simp [hnj, hnk]

/-- Nilpotency `a_j² = 0`. -/
theorem annihilate_sq (m : ℕ) (j : Fin m) :
    annihilate m j ∘L annihilate m j = 0 := by
  ext Ψ n
  change annihilate m j (annihilate m j Ψ) n = 0
  simp only [annihilate_apply]
  by_cases h : n j = false <;> simp [h]

/-- **CAR II**: `a_j* a_k* + a_k* a_j* = 0` for all modes `j, k`. -/
theorem car_create_create (m : ℕ) (j k : Fin m) :
    create m j ∘L create m k + create m k ∘L create m j = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (car_annihilate_annihilate m k j)
  simpa only [map_add, map_zero, ContinuousLinearMap.adjoint_comp,
    ← create_eq_adjoint_annihilate] using h

/-- Nilpotency `(a_j*)² = 0`. -/
theorem create_sq (m : ℕ) (j : Fin m) :
    create m j ∘L create m j = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (annihilate_sq m j)
  simpa only [map_zero, ContinuousLinearMap.adjoint_comp,
    ← create_eq_adjoint_annihilate] using h

/-- **CAR III**: `a_j a_k* + a_k* a_j = δ_{jk} I` for all modes `j, k`. -/
theorem car_anticomm (m : ℕ) (j k : Fin m) :
    annihilate m j ∘L create m k + create m k ∘L annihilate m j =
      if j = k then (1 : FermionFock m →L[ℂ] FermionFock m) else 0 := by
  ext Ψ n
  change annihilate m j (create m k Ψ) n + create m k (annihilate m j Ψ) n = _
  simp only [annihilate_apply, create_apply]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [ite_eq_right hjk.ne]
    by_cases hnj : n j = false <;> by_cases hnk : n k = true
    · have hu1 : Function.update n j true k = true := by rwa [Function.update_of_ne hjk.ne.symm]
      have hu2 : Function.update n k false j = false := by rwa [Function.update_of_ne hjk.ne]
      rw [ite_eq_left hnj, ite_eq_left hu1, ite_eq_left hnk, ite_eq_left hu2,
        jwSign_update_true_of_lt hjk hnj, jwSign_update_of_gt hjk,
        Function.update_comm hjk.ne]
      change _ = (0 : ℂ)
      ring
    · simp [hnj, hnk, Function.update_of_ne hjk.ne.symm]
    · simp [hnj, hnk, Function.update_of_ne hjk.ne]
    · simp [hnj, hnk]
  · rw [ite_eq_left rfl]
    by_cases hnj : n j = false
    · have hnt : ¬ n j = true := by simp [hnj]
      rw [ite_eq_left hnj, ite_eq_left (by simp), ite_eq_right hnt, add_zero,
        jwSign_update_self, ← mul_assoc, jwSign_sq, one_mul,
        Function.update_idem, Function.update_eq_self_iff.mpr hnj.symm]
      rfl
    · have hnt : n j = true := by cases h : n j <;> simp_all
      rw [ite_eq_right hnj, ite_eq_left hnt, ite_eq_left (by simp), zero_add,
        jwSign_update_self, ← mul_assoc, jwSign_sq, one_mul,
        Function.update_idem, Function.update_eq_self_iff.mpr hnt.symm]
      rfl
  · rw [ite_eq_right hkj.ne.symm]
    by_cases hnj : n j = false <;> by_cases hnk : n k = true
    · have hu1 : Function.update n j true k = true := by rwa [Function.update_of_ne hkj.ne]
      have hu2 : Function.update n k false j = false := by rwa [Function.update_of_ne hkj.ne.symm]
      rw [ite_eq_left hnj, ite_eq_left hu1, ite_eq_left hnk, ite_eq_left hu2,
        jwSign_update_of_gt hkj, jwSign_update_false_of_lt hkj hnk,
        Function.update_comm hkj.ne.symm]
      change _ = (0 : ℂ)
      ring
    · simp [hnj, hnk, Function.update_of_ne hkj.ne]
    · simp [hnj, hnk, Function.update_of_ne hkj.ne.symm]
    · simp [hnj, hnk]

/-- Contraction bound `‖a_j‖ ≤ 1` (and hence `‖a_j*‖ ≤ 1`). -/
theorem opNorm_annihilate_le_one (m : ℕ) (j : Fin m) : ‖annihilate m j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ => ?_
  rw [one_mul]
  have hsq : ‖annihilate m j Ψ‖ ^ 2 + ‖create m j Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    have hcar := congrArg (fun T : FermionFock m →L[ℂ] FermionFock m => (⟪Ψ, T Ψ⟫_ℂ).re)
      (car_anticomm m j j)
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right, Complex.add_re] at hcar
    rw [create_eq_adjoint_annihilate, ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_left] at hcar
    have h1 : (⟪create m j Ψ, create m j Ψ⟫_ℂ).re = ‖create m j Ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : (⟪annihilate m j Ψ, annihilate m j Ψ⟫_ℂ).re = ‖annihilate m j Ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h3 : (⟪Ψ, Ψ⟫_ℂ).re = ‖Ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← create_eq_adjoint_annihilate, h1, h2] at hcar
    change _ = (⟪Ψ, Ψ⟫_ℂ).re at hcar
    rw [h3] at hcar
    linarith
  nlinarith [norm_nonneg (annihilate m j Ψ), norm_nonneg Ψ, sq_nonneg ‖create m j Ψ‖]

/-- Contraction bound `‖a_j*‖ ≤ 1`. -/
theorem opNorm_create_le_one (m : ℕ) (j : Fin m) : ‖create m j‖ ≤ 1 := by
  rw [create_eq_adjoint_annihilate, ContinuousLinearMap.adjoint.norm_map]
  exact opNorm_annihilate_le_one m j

/-- Particle-number operator `N = ∑_j a_j* a_j`. -/
def numberOp (m : ℕ) : FermionFock m →L[ℂ] FermionFock m :=
  ∑ j : Fin m, create m j ∘L annihilate m j

/-- Explicit diagonal action of `numberOp m` in the occupation-number basis. -/
theorem numberOp_apply (m : ℕ) (Ψ : FermionFock m) (n : Fin m → Bool) :
    numberOp m Ψ n = (((Finset.univ.filter fun j : Fin m => n j = true).card : ℝ) : ℂ) * Ψ n := by
  unfold numberOp
  rw [sum_apply]
  change (∑ j : Fin m, create m j (annihilate m j Ψ)) n = _
  rw [show (∑ j : Fin m, create m j (annihilate m j Ψ)) n =
      ∑ j : Fin m, create m j (annihilate m j Ψ) n from by
    induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp]
  have hterm : ∀ j : Fin m,
      create m j (annihilate m j Ψ) n = if n j = true then Ψ n else 0 := fun j => by
    simp only [create_apply, annihilate_apply]
    by_cases h : n j = true
    · rw [ite_eq_left h, ite_eq_left (by simp), ite_eq_left h, jwSign_update_self,
        ← mul_assoc, jwSign_sq, one_mul, Function.update_idem,
        Function.update_eq_self_iff.mpr h.symm]
    · simp [h]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  norm_cast

/-- Smeared fermionic annihilation operator `a(v) = ∑_j conj(v_j) a_j`. -/
def smearedAnnihilate {m : ℕ} (v : EuclideanSpace ℂ (Fin m)) :
    FermionFock m →L[ℂ] FermionFock m :=
  ∑ j : Fin m, star (v j) • annihilate m j

/-- Smeared fermionic creation operator `a*(v) = ∑_j v_j a_j*`. -/
def smearedCreate {m : ℕ} (v : EuclideanSpace ℂ (Fin m)) :
    FermionFock m →L[ℂ] FermionFock m :=
  ∑ j : Fin m, v j • create m j

theorem smearedCreate_eq_adjoint {m : ℕ} (v : EuclideanSpace ℂ (Fin m)) :
    smearedCreate v = (smearedAnnihilate v).adjoint := by
  unfold smearedCreate smearedAnnihilate
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ, ← create_eq_adjoint_annihilate]
  simp

/-- One-body reduced density matrix `γ_{jk}(Ψ) = ⟪Ψ, a_k* a_j Ψ⟫`. -/
def oneBodyDM {m : ℕ} (Ψ : FermionFock m) : Matrix (Fin m) (Fin m) ℂ :=
  fun j k => ⟪Ψ, (create m k ∘L annihilate m j) Ψ⟫_ℂ

/-- **Pauli exclusion one-body density-matrix bound**: for every `Ψ ∈ FermionFock m` and every
single-particle vector `v ∈ ℂ^m`, `‖a(v) Ψ‖² + ‖a*(v) Ψ‖² = ‖v‖² ‖Ψ‖²`, so
`0 ≤ Re ⟪v, γ(Ψ) v⟫ ≤ ‖v‖² ‖Ψ‖²` and `∑_j Re γ_{jj}(Ψ) ≤ m ‖Ψ‖²`. -/
theorem pauli_oneBody_density_bound {m : ℕ} (Ψ : FermionFock m) :
    (∀ v : EuclideanSpace ℂ (Fin m),
      ‖smearedAnnihilate v Ψ‖ ^ 2 + ‖smearedCreate v Ψ‖ ^ 2 = ‖v‖ ^ 2 * ‖Ψ‖ ^ 2) ∧
    (∀ v : EuclideanSpace ℂ (Fin m),
      0 ≤ (⟪v, WithLp.toLp 2 (oneBodyDM Ψ |>.mulVec v.ofLp)⟫_ℂ).re ∧
      (⟪v, WithLp.toLp 2 (oneBodyDM Ψ |>.mulVec v.ofLp)⟫_ℂ).re ≤ ‖v‖ ^ 2 * ‖Ψ‖ ^ 2) ∧
    ∑ j : Fin m, (oneBodyDM Ψ j j).re ≤ (m : ℝ) * ‖Ψ‖ ^ 2 := by
  have hcar_v : ∀ v : EuclideanSpace ℂ (Fin m),
      smearedAnnihilate v ∘L smearedCreate v + smearedCreate v ∘L smearedAnnihilate v =
        ((‖v‖ ^ 2 : ℝ) : ℂ) • (1 : FermionFock m →L[ℂ] FermionFock m) := by
    intro v
    unfold smearedAnnihilate smearedCreate
    have hexp :
        (∑ j : Fin m, star (v j) • annihilate m j) ∘L (∑ k : Fin m, v k • create m k) +
          (∑ k : Fin m, v k • create m k) ∘L (∑ j : Fin m, star (v j) • annihilate m j) =
        ∑ j : Fin m, ∑ k : Fin m, (star (v j) * v k) •
          (annihilate m j ∘L create m k + create m k ∘L annihilate m j) := by
      ext Φ : 1
      simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
        map_sum, map_smul]
      have hterm : ∀ (j k : Fin m),
          (star (v j) * v k) • (annihilate m j (create m k Φ) + create m k (annihilate m j Φ)) =
          star (v j) • v k • annihilate m j (create m k Φ) +
            v k • star (v j) • create m k (annihilate m j Φ) := fun j k => by
        rw [smul_add, mul_smul, mul_comm (star (v j)) (v k), mul_smul]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [smul_comm]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_comm]
    rw [hexp]
    simp_rw [car_anticomm, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_smul]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj']
  have hnorm_sum : ∀ v : EuclideanSpace ℂ (Fin m),
      ‖smearedAnnihilate v Ψ‖ ^ 2 + ‖smearedCreate v Ψ‖ ^ 2 = ‖v‖ ^ 2 * ‖Ψ‖ ^ 2 := by
    intro v
    have h := congrArg (fun T : FermionFock m →L[ℂ] FermionFock m => (⟪Ψ, T Ψ⟫_ℂ).re)
      (hcar_v v)
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      inner_add_right, Complex.add_re, inner_smul_right] at h
    rw [smearedCreate_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_left, ← smearedCreate_eq_adjoint] at h
    have h1 : (⟪smearedCreate v Ψ, smearedCreate v Ψ⟫_ℂ).re = ‖smearedCreate v Ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : (⟪smearedAnnihilate v Ψ, smearedAnnihilate v Ψ⟫_ℂ).re =
        ‖smearedAnnihilate v Ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h3 : (((‖v‖ ^ 2 : ℝ) : ℂ) * ⟪Ψ, Ψ⟫_ℂ).re = ‖v‖ ^ 2 * ‖Ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
      change ‖v‖ ^ 2 * ((‖Ψ‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 * ‖Ψ‖ ^ 2
      simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1, h2] at h
    change _ = (((‖v‖ ^ 2 : ℝ) : ℂ) * ⟪Ψ, Ψ⟫_ℂ).re at h
    rw [h3] at h
    linarith
  have hquad : ∀ v : EuclideanSpace ℂ (Fin m),
      ⟪v, WithLp.toLp 2 (oneBodyDM Ψ |>.mulVec v.ofLp)⟫_ℂ =
        ((‖smearedAnnihilate v Ψ‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    have hlhs : ⟪v, WithLp.toLp 2 (oneBodyDM Ψ |>.mulVec v.ofLp)⟫_ℂ =
        ∑ j : Fin m, ∑ k : Fin m, star (v j) * v k * oneBodyDM Ψ j k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      dsimp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      change oneBodyDM Ψ j k * v k * star (v j) = star (v j) * v k * oneBodyDM Ψ j k
      ring
    have hrhs : ⟪Ψ, (smearedCreate v ∘L smearedAnnihilate v) Ψ⟫_ℂ =
        ∑ j : Fin m, ∑ k : Fin m, star (v j) * v k * oneBodyDM Ψ j k := by
      unfold smearedCreate smearedAnnihilate oneBodyDM
      simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
        map_sum, map_smul, inner_sum, inner_smul_right]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hlhs, ← hrhs, ContinuousLinearMap.comp_apply, smearedCreate_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hbound : ∀ v : EuclideanSpace ℂ (Fin m),
      0 ≤ (⟪v, WithLp.toLp 2 (oneBodyDM Ψ |>.mulVec v.ofLp)⟫_ℂ).re ∧
      (⟪v, WithLp.toLp 2 (oneBodyDM Ψ |>.mulVec v.ofLp)⟫_ℂ).re ≤ ‖v‖ ^ 2 * ‖Ψ‖ ^ 2 := by
    intro v
    rw [hquad v, Complex.ofReal_re]
    exact ⟨sq_nonneg _, by nlinarith [hnorm_sum v, sq_nonneg ‖smearedCreate v Ψ‖]⟩
  refine ⟨hnorm_sum, hbound, ?_⟩
  have hdiag : ∀ j : Fin m, (oneBodyDM Ψ j j).re ≤ ‖Ψ‖ ^ 2 := fun j => by
    have hb := (hbound (EuclideanSpace.single j 1)).2
    have hnorm1 : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
    rw [hnorm1, one_pow, one_mul] at hb
    have heq : ⟪EuclideanSpace.single j (1 : ℂ),
        WithLp.toLp 2 (oneBodyDM Ψ |>.mulVec (EuclideanSpace.single j (1 : ℂ)).ofLp)⟫_ℂ =
        oneBodyDM Ψ j j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [heq] at hb
  calc ∑ j : Fin m, (oneBodyDM Ψ j j).re
      ≤ ∑ _ : Fin m, ‖Ψ‖ ^ 2 := Finset.sum_le_sum fun j _ => hdiag j
    _ = (m : ℝ) * ‖Ψ‖ ^ 2 := by simp

/-- Normalized `N`-particle Slater determinant built from orbitals `u : Fin N → X → ℂ`. -/
def slaterDet {N : ℕ} {X : Type*} (u : Fin N → X → ℂ) (x : Fin N → X) : ℂ :=
  ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) * Matrix.det (fun i j : Fin N => u j (x i))

/-- **Pauli exclusion vanishing**: a Slater determinant vanishes identically whenever two
distinct orbitals coincide. -/
theorem slaterDet_eq_zero_of_eq {N : ℕ} {X : Type*} (u : Fin N → X → ℂ)
    {j k : Fin N} (hjk : j ≠ k) (heq : u j = u k) (x : Fin N → X) :
    slaterDet u x = 0 := by
  unfold slaterDet
  have hdet : Matrix.det (fun i l : Fin N => u l (x i)) = 0 :=
    Matrix.det_zero_of_column_eq hjk fun i => congrFun heq (x i)
  rw [hdet, mul_zero]

/-- **Antisymmetry of Slater determinants** under particle permutations `σ ∈ S_N`. -/
theorem slaterDet_permute {N : ℕ} {X : Type*} (u : Fin N → X → ℂ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → X) :
    slaterDet u (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * slaterDet u x := by
  unfold slaterDet
  have hdet := Matrix.det_permute σ (fun i j : Fin N => u j (x i))
  change _ * Matrix.det (Matrix.submatrix (fun i j : Fin N => u j (x i)) σ id) = _
  rw [hdet]; ring

end BotgeQuantum3Lean.ManyBody
