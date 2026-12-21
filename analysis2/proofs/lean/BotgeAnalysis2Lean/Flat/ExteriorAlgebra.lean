/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Real exterior algebra, Hodge star, and Clifford identity on `ℝⁿ`

Constructs the pointwise algebraic backbone for Part II (flat `𝕋ⁿ`) and Part III (curved
`(𝕋ⁿ, g)`), keeping everything strictly over `ℝ`:

* `ExtForm n k`: `⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))` with canonical orthonormal basis
  `extBasis n k` indexed by `FormIdx n k := Set.powersetCard (Fin n) k` (cardinality
  `n.choose k`).
* `wedgeSign`, `shuffleInv`, `hodgeSign`: sign combinatorics with exact Grassmann, Bochner,
  involution, and codifferential sign identities.
* `hodgeStarPair`, `hodgeStar`: isometric Hodge star `⋆ : Λ^k →ₗᵢ[ℝ] Λ^{n-k}` with
  `⋆² = (-1)^{k(n-k)} id`.
* `wedgeUnit`, `interiorUnit`: exterior and interior multiplication by unit covectors `e_j`,
  satisfying `(wedgeUnit n k j).adjoint = interiorUnit n k j`, `wedgeUnit_anticomm`,
  `clifford_anticomm`, and `codiff_star_alg`.
* `clifford_freq_norm_sq`: complexified frequency Clifford norm identity
  `‖ξ ∧ c‖² + ‖ι_ξ c‖² = |ξ|² ‖c‖²`, used to prove `DomBoth = H¹` on `𝕋ⁿ`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Finset

namespace BotgeAnalysis2Lean.Flat

/-! ### Exterior powers and orthonormal basis -/

/-- The `k`-th real exterior power `Λ^k(ℝⁿ)` with its canonical Gram inner product. -/
abbrev ExtForm (n k : ℕ) : Type :=
  ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))

/-- Index set of `k`-element subsets of `Fin n`. -/
abbrev FormIdx (n k : ℕ) : Type :=
  Set.powersetCard (Fin n) k

/-- Canonical orthonormal basis of `ExtForm n k` indexed by `FormIdx n k`. -/
def extBasis (n k : ℕ) : OrthonormalBasis (FormIdx n k) ℝ (ExtForm n k) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k

theorem card_formIdx (n k : ℕ) : Fintype.card (FormIdx n k) = n.choose k := by
  rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem finrank_extForm (n k : ℕ) : Module.finrank ℝ (ExtForm n k) = n.choose k := by
  rw [Module.finrank_eq_card_basis (extBasis n k).toBasis, card_formIdx]

/-! ### Index combinatorics on `FormIdx n k` -/

/-- Erase `j ∈ J` from a `(k + 1)`-index to get a `k`-index. -/
def eraseIdx {n k : ℕ} (J : FormIdx n (k + 1)) (j : Fin n) (hj : j ∈ J.val) : FormIdx n k :=
  ⟨J.val.erase j, by
    change (J.val.erase j).card = k
    rw [Finset.card_erase_of_mem hj, J.prop]
    omega⟩

/-- Insert `j ∉ I` into a `k`-index to get a `(k + 1)`-index. -/
def insertIdx {n k : ℕ} (I : FormIdx n k) (j : Fin n) (hj : j ∉ I.val) : FormIdx n (k + 1) :=
  ⟨insert j I.val, by
    change (insert j I.val).card = k + 1
    rw [Finset.card_insert_of_notMem hj, I.prop]⟩

@[simp]
theorem eraseIdx_val {n k : ℕ} (J : FormIdx n (k + 1)) (j : Fin n) (hj : j ∈ J.val) :
    (eraseIdx J j hj).val = J.val.erase j := rfl

@[simp]
theorem insertIdx_val {n k : ℕ} (I : FormIdx n k) (j : Fin n) (hj : j ∉ I.val) :
    (insertIdx I j hj).val = insert j I.val := rfl

@[simp]
theorem eraseIdx_insertIdx {n k : ℕ} (I : FormIdx n k) (j : Fin n) (hj : j ∉ I.val) :
    eraseIdx (insertIdx I j hj) j (Finset.mem_insert_self j I.val) = I := by
  apply Subtype.ext; exact Finset.erase_insert hj

@[simp]
theorem insertIdx_eraseIdx {n k : ℕ} (J : FormIdx n (k + 1)) (j : Fin n) (hj : j ∈ J.val) :
    insertIdx (eraseIdx J j hj) j (Finset.notMem_erase j J.val) = J := by
  apply Subtype.ext; exact Finset.insert_erase hj

/-- Complement equivalence `FormIdx n k ≃ FormIdx n m` whenever `k + m = n`. -/
def complIdx {n k m : ℕ} (h : k + m = n) : FormIdx n k ≃ FormIdx n m where
  toFun I :=
    ⟨I.valᶜ, by
      change I.valᶜ.card = m
      have hc : I.val.card = k := I.prop
      have htot := Finset.card_compl I.val
      simp only [Fintype.card_fin] at htot
      omega⟩
  invFun J :=
    ⟨J.valᶜ, by
      change J.valᶜ.card = k
      have hc : J.val.card = m := J.prop
      have htot := Finset.card_compl J.val
      simp only [Fintype.card_fin] at htot
      omega⟩
  left_inv I := Subtype.ext (compl_compl I.val)
  right_inv J := Subtype.ext (compl_compl J.val)

@[simp]
theorem complIdx_val {n k m : ℕ} (h : k + m = n) (I : FormIdx n k) :
    (complIdx h I).val = I.valᶜ := rfl

/-! ### Orientation and Hodge-star shuffle signs -/

/-- Sign `(-1)^{|{r ∈ I | r < j}|}` for wedging or contracting along `e_j`. -/
def wedgeSign {n : ℕ} (j : Fin n) (I : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ (I.filter (· < j)).card

theorem wedgeSign_sq {n : ℕ} (j : Fin n) (I : Finset (Fin n)) :
    wedgeSign j I * wedgeSign j I = 1 := by
  rw [wedgeSign, ← mul_pow]; norm_num

theorem wedgeSign_insert_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) {S : Finset (Fin n)}
    (hi : i ∉ S) :
    wedgeSign j (insert i S) = -wedgeSign j S := by
  rw [wedgeSign, wedgeSign, Finset.filter_insert, ite_eq_left hij,
    Finset.card_insert_of_notMem (by simp [hi]), pow_succ]
  ring

theorem wedgeSign_insert_of_not_lt {n : ℕ} {i j : Fin n} (hij : ¬ i < j) {S : Finset (Fin n)} :
    wedgeSign j (insert i S) = wedgeSign j S := by
  rw [wedgeSign, wedgeSign, Finset.filter_insert, ite_eq_right hij]

theorem wedgeSign_erase_self {n : ℕ} (j : Fin n) (S : Finset (Fin n)) :
    wedgeSign j (S.erase j) = wedgeSign j S := by
  rw [wedgeSign, wedgeSign]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩

theorem wedgeSign_anticomm {n : ℕ} {i j : Fin n} (hne : i ≠ j) {S : Finset (Fin n)}
    (hi : i ∉ S) (hj : j ∉ S) :
    wedgeSign i S * wedgeSign j (insert i S) +
    wedgeSign j S * wedgeSign i (insert j S) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [wedgeSign_insert_of_lt hlt hi, wedgeSign_insert_of_not_lt (not_lt.mpr hlt.le)]; ring
  · rw [wedgeSign_insert_of_lt hgt hj, wedgeSign_insert_of_not_lt (not_lt.mpr hgt.le)]; ring

theorem wedgeSign_bochner_cancel {n : ℕ} {i j : Fin n} (hne : i ≠ j) {S : Finset (Fin n)}
    (hi : i ∉ S) (hj : j ∉ S) :
    wedgeSign j (insert i S) * wedgeSign i (insert j S) +
    wedgeSign i S * wedgeSign j S = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [wedgeSign_insert_of_lt hlt hi, wedgeSign_insert_of_not_lt (not_lt.mpr hlt.le)]; ring
  · rw [wedgeSign_insert_of_lt hgt hj, wedgeSign_insert_of_not_lt (not_lt.mpr hgt.le)]; ring

/-- Number of inversions `|{(a, b) ∈ A × B | b < a}|` between two index sets. -/
def shuffleInv {n : ℕ} (A B : Finset (Fin n)) : ℕ :=
  ∑ a ∈ A, (B.filter (· < a)).card

theorem shuffleInv_insert_left {n : ℕ} {j : Fin n} {A B : Finset (Fin n)} (hj : j ∉ A) :
    shuffleInv (insert j A) B = shuffleInv A B + (B.filter (· < j)).card := by
  rw [shuffleInv, shuffleInv, Finset.sum_insert hj, add_comm]

theorem shuffleInv_insert_right {n : ℕ} {j : Fin n} {A B : Finset (Fin n)} (hj : j ∉ B) :
    shuffleInv A (insert j B) = shuffleInv A B + (A.filter (j < ·)).card := by
  rw [shuffleInv, shuffleInv]
  have hterm : ∀ a ∈ A,
      ((insert j B).filter (· < a)).card =
        (B.filter (· < a)).card + if j < a then 1 else 0 := fun a _ => by
    rw [Finset.filter_insert]
    by_cases hja : j < a
    · rw [ite_eq_left hja, ite_eq_left hja, Finset.card_insert_of_notMem (by simp [hj])]
    · rw [ite_eq_right hja, ite_eq_right hja, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

theorem shuffleInv_add_symm {n : ℕ} {A B : Finset (Fin n)} (hd : Disjoint A B) :
    shuffleInv A B + shuffleInv B A = A.card * B.card := by
  rw [shuffleInv, shuffleInv]
  have hswap : ∑ b ∈ B, (A.filter (· < b)).card = ∑ a ∈ A, (B.filter (a < ·)).card := by
    calc ∑ b ∈ B, (A.filter (· < b)).card
        = ∑ b ∈ B, ∑ a ∈ A, (if a < b then 1 else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ a ∈ A, ∑ b ∈ B, (if a < b then 1 else 0) := Finset.sum_comm
      _ = ∑ a ∈ A, (B.filter (a < ·)).card := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
  rw [hswap, ← Finset.sum_add_distrib]
  have hpart : ∀ a ∈ A, (B.filter (· < a)).card + (B.filter (a < ·)).card = B.card := fun a ha => by
    have hnot : a ∉ B := Finset.disjoint_left.mp hd ha
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext b
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · intro hb
        have hne : b ≠ a := fun heq => hnot (heq ▸ hb)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hb, hlt⟩
        · exact Or.inr ⟨hb, hgt⟩
    · rw [Finset.disjoint_left]
      intro b hb1 hb2
      have h1 : b < a := (Finset.mem_filter.mp hb1).2
      have h2 : a < b := (Finset.mem_filter.mp hb2).2
      exact lt_asymm h1 h2
  rw [Finset.sum_congr rfl hpart, Finset.sum_const, smul_eq_mul]

/-- Hodge star sign `ε(I) = (-1)^{shuffleInv I Iᶜ}` satisfying `e_I ∧ ⋆e_I = e_{0,...,n-1}`. -/
def hodgeSign {n : ℕ} (I : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ shuffleInv I Iᶜ

theorem hodgeSign_sq {n : ℕ} (I : Finset (Fin n)) : hodgeSign I * hodgeSign I = 1 := by
  rw [hodgeSign, ← mul_pow]; norm_num

theorem hodgeSign_compl {n : ℕ} (I : Finset (Fin n)) :
    hodgeSign I * hodgeSign Iᶜ = (-1 : ℝ) ^ (I.card * (n - I.card)) := by
  rw [hodgeSign, hodgeSign, compl_compl, ← pow_add,
    shuffleInv_add_symm disjoint_compl_right]
  have hcard : Iᶜ.card = n - I.card := by
    have := Finset.card_compl I; simp only [Fintype.card_fin] at this; exact this
  rw [hcard]

/-- Exact codifferential sign identity: on a `(k + 1)`-form (`p = k + 1`),
`(-1)^{n(p+1)+1} ⋆ d ⋆ = -ι_j ∂_j`. -/
theorem hodgeSign_codiff {n k : ℕ} {J : Finset (Fin n)} {j : Fin n}
    (hJ : J.card = k + 1) (hj : j ∈ J) :
    (-1 : ℝ) ^ (n * (k + 2) + 1) *
      (hodgeSign J * wedgeSign j Jᶜ * hodgeSign (insert j Jᶜ)) =
    -wedgeSign j (J.erase j) := by
  let I := J.erase j
  let A := Jᶜ
  have hjI : j ∉ I := Finset.notMem_erase j J
  have hjA : j ∉ A := by simp [A, hj]
  have hJ_eq : J = insert j I := (Finset.insert_erase hj).symm
  have hcompl : (insert j A)ᶜ = I := by
    ext r; simp only [Finset.mem_compl, Finset.mem_insert, A, I, Finset.mem_erase]
    constructor
    · intro hr; push Not at hr; exact hr
    · rintro ⟨hrj, hrJ⟩; push Not; exact ⟨hrj, hrJ⟩
  have hI_card : I.card = k := by
    rw [show I = J.erase j from rfl, Finset.card_erase_of_mem hj, hJ]; omega
  have hA_card : A.card = n - (k + 1) := by
    have := Finset.card_compl J; simp only [Fintype.card_fin, hJ] at this; exact this
  have hdisj : Disjoint I A := by
    rw [Finset.disjoint_left]
    intro r hrI hrA
    exact (Finset.mem_compl.mp hrA) (Finset.mem_of_mem_erase hrI)
  have hinv_add : shuffleInv I A + shuffleInv A I = k * (n - (k + 1)) := by
    rw [shuffleInv_add_symm hdisj, hI_card, hA_card]
  have h1 : shuffleInv J A = shuffleInv I A + (A.filter (· < j)).card := by
    rw [hJ_eq]; exact shuffleInv_insert_left hjI
  have h2 : shuffleInv (insert j A) (insert j A)ᶜ =
      shuffleInv A I + (I.filter (· < j)).card := by
    rw [hcompl]; exact shuffleInv_insert_left hjA
  have hmul :
      (-1 : ℝ) ^ (n * (k + 2) + 1) *
        (hodgeSign J * wedgeSign j A * hodgeSign (insert j A)) * wedgeSign j I = -1 := by
    rw [hodgeSign, hodgeSign, wedgeSign, wedgeSign, h1, h2]
    have hpow :
        (-1 : ℝ) ^ (n * (k + 2) + 1) *
          ((-1 : ℝ) ^ (shuffleInv I A + (A.filter (· < j)).card) *
           (-1 : ℝ) ^ (A.filter (· < j)).card *
           (-1 : ℝ) ^ (shuffleInv A I + (I.filter (· < j)).card)) *
          (-1 : ℝ) ^ (I.filter (· < j)).card =
        (-1 : ℝ) ^ (n * (k + 2) + 1 + (shuffleInv I A + shuffleInv A I) +
          2 * (A.filter (· < j)).card + 2 * (I.filter (· < j)).card) := by
      simp only [← pow_add]; congr 1; ring
    rw [hpow, hinv_add]
    have hle : k + 1 ≤ n := by
      have := Finset.card_le_univ J; simp only [Fintype.card_fin, hJ] at this; exact this
    have hodd : Odd (n * (k + 2) + 1 + k * (n - (k + 1)) +
        2 * (A.filter (· < j)).card + 2 * (I.filter (· < j)).card) := by
      have hkn : k * (n - (k + 1)) + k * (k + 1) = k * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      rcases heven with ⟨q, hq⟩
      have hq_le : q ≤ k * n + n := by
        have h1 : k * (k + 1) ≤ k * n := Nat.mul_le_mul_left k hle
        omega
      refine ⟨k * n + n - q + (A.filter (· < j)).card + (I.filter (· < j)).card, ?_⟩
      have h2q : k * (k + 1) = 2 * q := by omega
      have hsub : k * (n - (k + 1)) = k * n - k * (k + 1) := by omega
      have hnk : n * (k + 2) = k * n + 2 * n := by ring
      omega
    exact hodd.neg_one_pow
  have hsq : wedgeSign j I * wedgeSign j I = 1 := wedgeSign_sq j I
  linear_combination hmul * wedgeSign j I -
    ((-1 : ℝ) ^ (n * (k + 2) + 1) *
      (hodgeSign J * wedgeSign j A * hodgeSign (insert j A))) * hsq

/-! ### Hodge star `⋆`, exterior multiplication `e_j ∧`, and interior multiplication `ι_j` -/

/-- Auxiliary linear map of the Hodge star for `k + m = n`. -/
def hodgeStarLM {n k m : ℕ} (h : k + m = n) : ExtForm n k →ₗ[ℝ] ExtForm n m :=
  (extBasis n k).toBasis.constr ℝ fun I =>
    hodgeSign I.val • extBasis n m (complIdx h I)

theorem hodgeStarLM_basis {n k m : ℕ} (h : k + m = n) (I : FormIdx n k) :
    hodgeStarLM h (extBasis n k I) = hodgeSign I.val • extBasis n m (complIdx h I) := by
  simp [hodgeStarLM]

theorem hodgeStarLM_comp {n k m : ℕ} (h : k + m = n) (α : ExtForm n k) :
    hodgeStarLM (add_comm k m ▸ h) (hodgeStarLM h α) = (-1 : ℝ) ^ (k * m) • α := by
  have heq : (hodgeStarLM (add_comm k m ▸ h)).comp (hodgeStarLM h) =
      (-1 : ℝ) ^ (k * m) • LinearMap.id := by
    apply (extBasis n k).toBasis.ext
    intro I
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      OrthonormalBasis.coe_toBasis, hodgeStarLM_basis, map_smul, smul_smul]
    have hc : complIdx (add_comm k m ▸ h) (complIdx h I) = I := Subtype.ext (compl_compl I.val)
    rw [hc, complIdx_val, hodgeSign_compl]
    have hcard : I.val.card = k := I.prop
    have hsub : n - k = m := by omega
    rw [hcard, hsub]
  exact LinearMap.congr_fun heq α

/-- Isometric Hodge star `⋆ : ExtForm n k ≃ₗᵢ[ℝ] ExtForm n m` whenever `k + m = n`. -/
def hodgeStarPair {n k m : ℕ} (h : k + m = n) : ExtForm n k ≃ₗᵢ[ℝ] ExtForm n m :=
  let leq : ExtForm n k ≃ₗ[ℝ] ExtForm n m :=
    LinearEquiv.ofLinearMap
      (hodgeStarLM h)
      ((-1 : ℝ) ^ (k * m) • hodgeStarLM (add_comm k m ▸ h))
      (LinearMap.ext fun α => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.id_apply]
        have h' : m + k = n := add_comm k m ▸ h
        have := hodgeStarLM_comp h' α
        rw [show hodgeStarLM (add_comm m k ▸ h') = hodgeStarLM h from rfl] at this
        rw [this, smul_smul, mul_comm k m, ← mul_pow]
        norm_num)
      (LinearMap.ext fun α => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
        rw [hodgeStarLM_comp h α, smul_smul, ← mul_pow]
        norm_num)
  { toLinearEquiv := leq
    norm_map' := fun α => by
      have hinner : ∀ β : ExtForm n k,
          ⟪hodgeStarLM h β, hodgeStarLM h β⟫ = ⟪β, β⟫ := fun β => by
        rw [← (extBasis n m).repr.inner_map_map, ← (extBasis n k).repr.inner_map_map]
        have hrepr : ∀ J : FormIdx n m,
            (extBasis n m).repr (hodgeStarLM h β) J =
              hodgeSign J.valᶜ * (extBasis n k).repr β ((complIdx h).symm J) := fun J => by
          conv_lhs => rw [← (extBasis n k).sum_repr β]
          simp only [map_sum, map_smul, hodgeStarLM_basis, WithLp.ofLp_sum, Finset.sum_apply,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          have hterm : ∀ I : FormIdx n k,
              (extBasis n k).repr β I *
                (hodgeSign I.val * (extBasis n m).repr (extBasis n m (complIdx h I)) J) =
              if I = (complIdx h).symm J then
                hodgeSign J.valᶜ * (extBasis n k).repr β ((complIdx h).symm J)
              else 0 := fun I => by
            rw [OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply]
            by_cases heq : J = complIdx h I
            · have hI : I = (complIdx h).symm J := by rw [heq, Equiv.symm_apply_apply]
              rw [ite_eq_left heq, ite_eq_left hI, mul_one, hI]
              have hv : ((complIdx h).symm J).val = J.valᶜ := rfl
              rw [hv, mul_comm]
            · have hI : I ≠ (complIdx h).symm J := fun hc =>
                heq (by rw [hc, Equiv.apply_symm_apply])
              rw [ite_eq_right heq, ite_eq_right hI, mul_zero, mul_zero]
          rw [Finset.sum_congr rfl fun I _ => hterm I, Finset.sum_ite_eq']
          simp
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, hrepr]
        refine Fintype.sum_equiv (complIdx h).symm _ _ fun J => ?_
        have hs : hodgeSign J.valᶜ * hodgeSign J.valᶜ = 1 := hodgeSign_sq J.valᶜ
        linear_combination ((extBasis n k).repr β ((complIdx h).symm J)) ^ 2 * hs
      have hsq : ⟪hodgeStarLM h α, hodgeStarLM h α⟫ = ⟪α, α⟫ := hinner α
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
      change ‖hodgeStarLM h α‖ = ‖α‖
      nlinarith [norm_nonneg (hodgeStarLM h α), norm_nonneg α] }

theorem hodgeStarPair_basis {n k m : ℕ} (h : k + m = n) (I : FormIdx n k) :
    hodgeStarPair h (extBasis n k I) = hodgeSign I.val • extBasis n m (complIdx h I) :=
  hodgeStarLM_basis h I

theorem hodgeStarPair_comp_self {n k m : ℕ} (h : k + m = n) (α : ExtForm n k) :
    hodgeStarPair (add_comm k m ▸ h) (hodgeStarPair h α) = (-1 : ℝ) ^ (k * m) • α :=
  hodgeStarLM_comp h α

theorem hodgeStarPair_repr {n k m : ℕ} (h : k + m = n) (α : ExtForm n k) (J : FormIdx n m) :
    (extBasis n m).repr (hodgeStarPair h α) J =
      hodgeSign J.valᶜ * (extBasis n k).repr α ((complIdx h).symm J) := by
  conv_lhs => rw [← (extBasis n k).sum_repr α]
  simp only [map_sum, map_smul, hodgeStarPair_basis, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ I : FormIdx n k,
      (extBasis n k).repr α I *
        (hodgeSign I.val * (extBasis n m).repr (extBasis n m (complIdx h I)) J) =
      if I = (complIdx h).symm J then
        hodgeSign J.valᶜ * (extBasis n k).repr α ((complIdx h).symm J)
      else 0 := fun I => by
    rw [OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply]
    by_cases heq : J = complIdx h I
    · have hI : I = (complIdx h).symm J := by rw [heq, Equiv.symm_apply_apply]
      rw [ite_eq_left heq, ite_eq_left hI, mul_one, hI]
      have hv : ((complIdx h).symm J).val = J.valᶜ := rfl
      rw [hv, mul_comm]
    · have hI : I ≠ (complIdx h).symm J := fun hc => heq (by rw [hc, Equiv.apply_symm_apply])
      rw [ite_eq_right heq, ite_eq_right hI, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun I _ => hterm I, Finset.sum_ite_eq']
  simp

/-- Hodge star `⋆ : ExtForm n k ≃ₗᵢ[ℝ] ExtForm n (n - k)` for `k ≤ n`. -/
def hodgeStar {n k : ℕ} (hk : k ≤ n) : ExtForm n k ≃ₗᵢ[ℝ] ExtForm n (n - k) :=
  hodgeStarPair (Nat.add_sub_of_le hk)

theorem hodgeStar_hodgeStar {n k : ℕ} (hk : k ≤ n) (α : ExtForm n k) :
    hodgeStarPair (Nat.sub_add_cancel hk) (hodgeStar hk α) = (-1 : ℝ) ^ (k * (n - k)) • α :=
  hodgeStarPair_comp_self (Nat.add_sub_of_le hk) α

/-- Exterior multiplication `α ↦ e_j ∧ α` on `ExtForm n k`. -/
def wedgeUnit (n k : ℕ) (j : Fin n) : ExtForm n k →L[ℝ] ExtForm n (k + 1) :=
  LinearMap.toContinuousLinearMap <| (extBasis n k).toBasis.constr ℝ fun I =>
    if hj : j ∉ I.val then
      wedgeSign j I.val • extBasis n (k + 1) (insertIdx I j hj)
    else 0

/-- Interior multiplication `ι_{e_j}` on `ExtForm n (k + 1)`. -/
def interiorUnit (n k : ℕ) (j : Fin n) : ExtForm n (k + 1) →L[ℝ] ExtForm n k :=
  LinearMap.toContinuousLinearMap <| (extBasis n (k + 1)).toBasis.constr ℝ fun J =>
    if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) • extBasis n k (eraseIdx J j hj)
    else 0

theorem wedgeUnit_basis (n k : ℕ) (j : Fin n) (I : FormIdx n k) :
    wedgeUnit n k j (extBasis n k I) =
      if hj : j ∉ I.val then
        wedgeSign j I.val • extBasis n (k + 1) (insertIdx I j hj)
      else 0 := by
  change (extBasis n k).toBasis.constr ℝ _ ((extBasis n k).toBasis I) = _
  exact Module.Basis.constr_basis _ _ _ _

theorem interiorUnit_basis (n k : ℕ) (j : Fin n) (J : FormIdx n (k + 1)) :
    interiorUnit n k j (extBasis n (k + 1) J) =
      if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) • extBasis n k (eraseIdx J j hj)
      else 0 := by
  change (extBasis n (k + 1)).toBasis.constr ℝ _ ((extBasis n (k + 1)).toBasis J) = _
  exact Module.Basis.constr_basis _ _ _ _

theorem wedgeUnit_repr (n k : ℕ) (j : Fin n) (α : ExtForm n k) (J : FormIdx n (k + 1)) :
    (extBasis n (k + 1)).repr (wedgeUnit n k j α) J =
      if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) * (extBasis n k).repr α (eraseIdx J j hj)
      else 0 := by
  conv_lhs => rw [← (extBasis n k).sum_repr α]
  simp only [map_sum, map_smul, wedgeUnit_basis, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj]
    have hterm : ∀ I : FormIdx n k,
        (extBasis n k).repr α I *
          (extBasis n (k + 1)).repr
            (if hi : j ∉ I.val then
              wedgeSign j I.val • extBasis n (k + 1) (insertIdx I j hi)
            else 0) J =
        if I = eraseIdx J j hj then
          wedgeSign j (J.val.erase j) * (extBasis n k).repr α (eraseIdx J j hj)
        else 0 := fun I => by
      by_cases hi : j ∉ I.val
      · rw [dite_eq_left hi, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply]
        by_cases heq : J = insertIdx I j hi
        · have hI : I = eraseIdx J j hj := by
            apply Subtype.ext
            have hv := congrArg Subtype.val heq
            change J.val = insert j I.val at hv
            change I.val = J.val.erase j
            rw [hv, Finset.erase_insert hi]
          rw [ite_eq_left heq, ite_eq_left hI, mul_one, hI, eraseIdx_val, mul_comm]
        · have hI : I ≠ eraseIdx J j hj := fun hc => heq (by
            apply Subtype.ext
            have hv := congrArg Subtype.val hc
            change I.val = J.val.erase j at hv
            change J.val = insert j I.val
            rw [hv, Finset.insert_erase hj])
          rw [ite_eq_right heq, ite_eq_right hI, mul_zero, mul_zero]
      · have hI : I ≠ eraseIdx J j hj := fun hc =>
          hi (by rw [hc, eraseIdx_val]; exact Finset.notMem_erase _ _)
        rw [dite_eq_right hi, map_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, ite_eq_right hI]
    rw [Finset.sum_congr rfl fun I _ => hterm I, Finset.sum_ite_eq']
    simp
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun I _ => ?_
    by_cases hi : j ∉ I.val
    · rw [dite_eq_left hi, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply]
      have hne : J ≠ insertIdx I j hi := fun heq =>
        hj (by rw [heq, insertIdx_val]; exact Finset.mem_insert_self _ _)
      rw [ite_eq_right hne, mul_zero, mul_zero]
    · rw [dite_eq_right hi, map_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_zero]

theorem interiorUnit_repr (n k : ℕ) (j : Fin n) (β : ExtForm n (k + 1)) (I : FormIdx n k) :
    (extBasis n k).repr (interiorUnit n k j β) I =
      if hj : j ∉ I.val then
        wedgeSign j I.val * (extBasis n (k + 1)).repr β (insertIdx I j hj)
      else 0 := by
  conv_lhs => rw [← (extBasis n (k + 1)).sum_repr β]
  simp only [map_sum, map_smul, interiorUnit_basis, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j ∉ I.val
  · rw [dite_eq_left hj]
    have hterm : ∀ J : FormIdx n (k + 1),
        (extBasis n (k + 1)).repr β J *
          (extBasis n k).repr
            (if hJ : j ∈ J.val then
              wedgeSign j (J.val.erase j) • extBasis n k (eraseIdx J j hJ)
            else 0) I =
        if J = insertIdx I j hj then
          wedgeSign j I.val * (extBasis n (k + 1)).repr β (insertIdx I j hj)
        else 0 := fun J => by
      by_cases hJ : j ∈ J.val
      · rw [dite_eq_left hJ, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply]
        by_cases heq : I = eraseIdx J j hJ
        · have hJ' : J = insertIdx I j hj := by
            apply Subtype.ext
            have hv := congrArg Subtype.val heq
            change I.val = J.val.erase j at hv
            change J.val = insert j I.val
            rw [hv, Finset.insert_erase hJ]
          rw [ite_eq_left heq, ite_eq_left hJ', mul_one, hJ', insertIdx_val, Finset.erase_insert hj,
            mul_comm]
        · have hJ' : J ≠ insertIdx I j hj := fun hc => heq (by
            apply Subtype.ext
            have hv := congrArg Subtype.val hc
            change J.val = insert j I.val at hv
            change I.val = J.val.erase j
            rw [hv, Finset.erase_insert hj])
          rw [ite_eq_right heq, ite_eq_right hJ', mul_zero, mul_zero]
      · have hJ' : J ≠ insertIdx I j hj := fun hc =>
          hJ (by rw [hc, insertIdx_val]; exact Finset.mem_insert_self _ _)
        rw [dite_eq_right hJ, map_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, ite_eq_right hJ']
    rw [Finset.sum_congr rfl fun J _ => hterm J, Finset.sum_ite_eq']
    simp
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hJ : j ∈ J.val
    · rw [dite_eq_left hJ, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply]
      have hne : I ≠ eraseIdx J j hJ := fun heq =>
        hj (by rw [heq, eraseIdx_val]; exact Finset.notMem_erase _ _)
      rw [ite_eq_right hne, mul_zero, mul_zero]
    · rw [dite_eq_right hJ, map_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_zero]

/-- `interiorUnit n k j` is the exact Hilbert-space adjoint of `wedgeUnit n k j`. -/
theorem wedgeUnit_adjoint_eq_interiorUnit (n k : ℕ) (j : Fin n) :
    (wedgeUnit n k j).adjoint = interiorUnit n k j := by
  refine ContinuousLinearMap.ext fun β => ext_inner_left ℝ fun α => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [← (extBasis n (k + 1)).repr.inner_map_map, ← (extBasis n k).repr.inner_map_map]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, wedgeUnit_repr, interiorUnit_repr]
  let sJ : Finset (FormIdx n (k + 1)) := Finset.univ.filter fun J => j ∈ J.val
  let sI : Finset (FormIdx n k) := Finset.univ.filter fun I => j ∉ I.val
  have hL : ∑ J : FormIdx n (k + 1),
      (extBasis n (k + 1)).repr β J *
        (if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) * (extBasis n k).repr α (eraseIdx J j hj)
        else 0) =
      ∑ J ∈ sJ.attach,
        (extBasis n (k + 1)).repr β J.1 *
          (wedgeSign j (J.1.val.erase j) *
            (extBasis n k).repr α (eraseIdx J.1 j (Finset.mem_filter.mp J.2).2)) := by
    rw [← Finset.sum_subset (Finset.subset_univ sJ) (fun J _ hJ => by
      have hn : j ∉ J.val := by simpa [sJ] using hJ
      rw [dite_eq_right hn, mul_zero]), ← Finset.sum_attach sJ]
    exact Finset.sum_congr rfl fun J _ => by rw [dite_eq_left (Finset.mem_filter.mp J.2).2]
  have hR : ∑ I : FormIdx n k,
      (if hj : j ∉ I.val then
        wedgeSign j I.val * (extBasis n (k + 1)).repr β (insertIdx I j hj) else 0) *
        (extBasis n k).repr α I =
      ∑ I ∈ sI.attach,
        (wedgeSign j I.1.val *
          (extBasis n (k + 1)).repr β (insertIdx I.1 j (Finset.mem_filter.mp I.2).2)) *
          (extBasis n k).repr α I.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ sI) (fun I _ hI => by
      have hm : j ∈ I.val := by
        by_contra hn; exact hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      rw [dite_eq_right (not_not.mpr hm), zero_mul]), ← Finset.sum_attach sI]
    exact Finset.sum_congr rfl fun I _ => by rw [dite_eq_left (Finset.mem_filter.mp I.2).2]
  rw [hL, hR]
  refine Finset.sum_bij
    (fun J _ => ⟨eraseIdx J.1 j (Finset.mem_filter.mp J.2).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change j ∉ J.1.val.erase j; exact Finset.notMem_erase j J.1.val⟩⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun J₁ _ J₂ _ heq => by
      apply Subtype.ext
      have h := congrArg (fun I : {I // I ∈ sI} =>
        insertIdx I.1 j (Finset.mem_filter.mp I.2).2) heq
      simpa only [insertIdx_eraseIdx] using h)
    (fun I _ =>
      ⟨⟨insertIdx I.1 j (Finset.mem_filter.mp I.2).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change j ∈ insert j I.1.val; exact Finset.mem_insert_self j I.1.val⟩⟩,
        Finset.mem_attach _ _,
        Subtype.ext (eraseIdx_insertIdx I.1 j (Finset.mem_filter.mp I.2).2)⟩)
    (fun J _ => by
      have hj := (Finset.mem_filter.mp J.2).2
      have h1 : (eraseIdx J.1 j hj).val = J.1.val.erase j := rfl
      have h2 : insertIdx (eraseIdx J.1 j hj) j (Finset.notMem_erase j J.1.val) = J.1 :=
        insertIdx_eraseIdx J.1 j hj
      change (extBasis n (k + 1)).repr β J.1 *
          (wedgeSign j (J.1.val.erase j) * (extBasis n k).repr α (eraseIdx J.1 j hj)) =
        (wedgeSign j (eraseIdx J.1 j hj).val *
          (extBasis n (k + 1)).repr β
            (insertIdx (eraseIdx J.1 j hj) j (Finset.notMem_erase j J.1.val))) *
          (extBasis n k).repr α (eraseIdx J.1 j hj)
      rw [h1, h2]
      ring)

/-- Grassmann anticommutation `e_i ∧ e_j ∧ α + e_j ∧ e_i ∧ α = 0`. -/
theorem wedgeUnit_anticomm (n k : ℕ) (i j : Fin n) (α : ExtForm n k) :
    wedgeUnit n (k + 1) i (wedgeUnit n k j α) +
    wedgeUnit n (k + 1) j (wedgeUnit n k i α) = 0 := by
  apply (extBasis n (k + 2)).repr.injective
  ext K
  simp only [map_add, map_zero, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply,
    wedgeUnit_repr]
  by_cases hi : i ∈ K.val
  · by_cases hj : j ∈ K.val
    · by_cases hij : i = j
      · subst hij
        have hnot : i ∉ (eraseIdx K i hi).val := Finset.notMem_erase i K.val
        rw [dite_eq_left hi, dite_eq_right hnot, mul_zero, add_zero]
      · have hj' : j ∈ (eraseIdx K i hi).val := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
        have hi' : i ∈ (eraseIdx K j hj).val := Finset.mem_erase.mpr ⟨hij, hi⟩
        rw [dite_eq_left hi, dite_eq_left hj', dite_eq_left hj, dite_eq_left hi']
        let S := (K.val.erase i).erase j
        have hS_eq : (K.val.erase j).erase i = S := by ext r; simp [S, and_left_comm]
        have hmask : eraseIdx (eraseIdx K j hj) i hi' = eraseIdx (eraseIdx K i hi) j hj' :=
          Subtype.ext hS_eq
        have hKi : K.val.erase i = insert j S := by
          ext r; simp only [S, Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hri, hrK⟩ => if hrj : r = j then Or.inl hrj else Or.inr ⟨hrj, hri, hrK⟩,
            fun h => h.elim (fun hrj => hrj ▸ ⟨Ne.symm hij, hj⟩)
              (fun ⟨_, hri, hrK⟩ => ⟨hri, hrK⟩)⟩
        have hKj : K.val.erase j = insert i S := by
          ext r; simp only [S, Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hrj, hrK⟩ => if hri : r = i then Or.inl hri else Or.inr ⟨hrj, hri, hrK⟩,
            fun h => h.elim (fun hri => hri ▸ ⟨hij, hi⟩) (fun ⟨hrj, _, hrK⟩ => ⟨hrj, hrK⟩)⟩
        have hsgn := wedgeSign_anticomm hij (by simp [S] : i ∉ S) (by simp [S] : j ∉ S)
        have h1 : wedgeSign i (K.val.erase i) = wedgeSign i (insert j S) :=
          congrArg (wedgeSign i) hKi
        have h2 : wedgeSign j (K.val.erase j) = wedgeSign j (insert i S) :=
          congrArg (wedgeSign j) hKj
        have h3 : (eraseIdx K i hi).val.erase j = S := rfl
        have h4 : (eraseIdx K j hj).val.erase i = S := hS_eq
        rw [h1, h2, h3, h4, hmask]
        linear_combination (extBasis n k).repr α (eraseIdx (eraseIdx K i hi) j hj') * hsgn
    · have hj' : j ∉ (eraseIdx K i hi).val := fun hc => hj (Finset.mem_of_mem_erase hc)
      rw [dite_eq_left hi, dite_eq_right hj', dite_eq_right hj, mul_zero, add_zero]
  · by_cases hj : j ∈ K.val
    · have hi' : i ∉ (eraseIdx K j hj).val := fun hc => hi (Finset.mem_of_mem_erase hc)
      rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi', mul_zero, zero_add]
    · rw [dite_eq_right hi, dite_eq_right hj, add_zero]

/-- Degree-0 Clifford relation `ι_j (e_i ∧ α) = δ_{ij} α`. -/
theorem clifford_anticomm_zero (n : ℕ) (i j : Fin n) (α : ExtForm n 0) :
    interiorUnit n 0 j (wedgeUnit n 0 i α) = if i = j then α else 0 := by
  apply (extBasis n 0).repr.injective
  ext I
  have hI_empty : I.val = ∅ := Finset.card_eq_zero.mp I.prop
  have hjI : j ∉ I.val := by rw [hI_empty]; exact Finset.notMem_empty j
  have hiI : i ∉ I.val := by rw [hI_empty]; exact Finset.notMem_empty i
  rw [interiorUnit_repr, dite_eq_left hjI, wedgeUnit_repr]
  by_cases hij : i = j
  · subst hij
    have hm : i ∈ (insertIdx I i hiI).val := Finset.mem_insert_self i I.val
    rw [ite_eq_left rfl, dite_eq_left hm, eraseIdx_insertIdx]
    have h1 : (insertIdx I i hiI).val.erase i = I.val := Finset.erase_insert hiI
    rw [h1]
    linear_combination (extBasis n 0).repr α I * wedgeSign_sq i I.val
  · have hnm : i ∉ (insertIdx I j hjI).val := by
      change i ∉ insert j I.val; simp [hij, hiI]
    rw [ite_eq_right hij, dite_eq_right hnm, mul_zero, map_zero, WithLp.ofLp_zero, Pi.zero_apply]

/-- Exact Clifford anticommutation at degree `k + 1`:
`e_i ∧ ι_j α + ι_j (e_i ∧ α) = δ_{ij} α`. -/
theorem clifford_anticomm_succ (n k : ℕ) (i j : Fin n) (α : ExtForm n (k + 1)) :
    wedgeUnit n k i (interiorUnit n k j α) +
    interiorUnit n (k + 1) j (wedgeUnit n (k + 1) i α) =
      if i = j then α else 0 := by
  apply (extBasis n (k + 1)).repr.injective
  ext I
  simp only [map_add, WithLp.ofLp_add, Pi.add_apply, wedgeUnit_repr, interiorUnit_repr]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases hi : i ∈ I.val
    · rw [dite_eq_left hi, dite_eq_right (not_not.mpr hi), add_zero]
      have hni : i ∉ (eraseIdx I i hi).val := Finset.notMem_erase i I.val
      rw [dite_eq_left hni, insertIdx_eraseIdx]
      have h1 : (eraseIdx I i hi).val = I.val.erase i := rfl
      rw [h1]
      linear_combination (extBasis n (k + 1)).repr α I * wedgeSign_sq i (I.val.erase i)
    · rw [dite_eq_right hi, dite_eq_left hi, zero_add]
      have hmi : i ∈ (insertIdx I i hi).val := Finset.mem_insert_self i I.val
      rw [dite_eq_left hmi, eraseIdx_insertIdx]
      have h1 : (insertIdx I i hi).val.erase i = I.val := Finset.erase_insert hi
      rw [h1]
      linear_combination (extBasis n (k + 1)).repr α I * wedgeSign_sq i I.val
  · rw [ite_eq_right hij]
    by_cases hi : i ∈ I.val
    · by_cases hj : j ∈ I.val
      · rw [dite_eq_left hi, dite_eq_right (not_not.mpr hj), add_zero]
        have hj' : j ∈ (eraseIdx I i hi).val := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
        rw [dite_eq_right (not_not.mpr hj'), mul_zero]
        simp
      · rw [dite_eq_left hi, dite_eq_left hj]
        have hj' : j ∉ (eraseIdx I i hi).val := fun hc => hj (Finset.mem_of_mem_erase hc)
        have hi' : i ∈ (insertIdx I j hj).val := Finset.mem_insert_of_mem hi
        rw [dite_eq_left hj', dite_eq_left hi']
        let S := I.val.erase i
        have hI_eq : I.val = insert i S := (Finset.insert_erase hi).symm
        have hiS : i ∉ S := Finset.notMem_erase i I.val
        have hjS : j ∉ S := fun hc => hj (Finset.mem_of_mem_erase hc)
        have hmask : eraseIdx (insertIdx I j hj) i hi' = insertIdx (eraseIdx I i hi) j hj' := by
          apply Subtype.ext
          change (insert j I.val).erase i = insert j (I.val.erase i)
          exact Finset.erase_insert_of_ne (Ne.symm hij)
        have h3 : wedgeSign j I.val = wedgeSign j (insert i S) := congrArg (wedgeSign j) hI_eq
        have h4 : wedgeSign j (eraseIdx I i hi).val = wedgeSign j S := rfl
        have hsgn := wedgeSign_bochner_cancel hij hiS hjS
        rw [h3, h4, hmask]
        change wedgeSign i (I.val.erase i) * (wedgeSign j S *
            (extBasis n (k + 1)).repr α (insertIdx (eraseIdx I i hi) j hj')) +
          wedgeSign j (insert i S) * (wedgeSign i ((insert j I.val).erase i) *
            (extBasis n (k + 1)).repr α (insertIdx (eraseIdx I i hi) j hj')) = _
        have h2 : (insert j I.val).erase i = insert j S := Finset.erase_insert_of_ne (Ne.symm hij)
        rw [h2, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
        linear_combination
          (extBasis n (k + 1)).repr α (insertIdx (eraseIdx I i hi) j hj') * hsgn
    · rw [dite_eq_right hi, zero_add]
      by_cases hj : j ∈ I.val
      · rw [dite_eq_right (not_not.mpr hj)]
        simp
      · rw [dite_eq_left hj]
        have hi' : i ∉ (insertIdx I j hj).val := by
          change i ∉ insert j I.val; simp [hij, hi]
        rw [dite_eq_right hi', mul_zero]
        simp

/-- Algebraic Hodge-star codifferential identity: for `p = k + 1`,
`(-1)^{n(p+1)+1} ⋆ (e_j ∧ ⋆ α) = -ι_j α`. -/
theorem codiff_star_alg {n k m : ℕ} (h₁ : (k + 1) + m = n) (j : Fin n)
    (α : ExtForm n (k + 1)) :
    (-1 : ℝ) ^ (n * (k + 2) + 1) •
      hodgeStarPair (show (m + 1) + k = n by omega)
        (wedgeUnit n m j (hodgeStarPair h₁ α)) =
      -interiorUnit n k j α := by
  apply (extBasis n k).repr.injective
  ext I
  simp only [map_smul, map_neg, Pi.smul_apply, Pi.neg_apply, WithLp.ofLp_smul, WithLp.ofLp_neg,
    smul_eq_mul, hodgeStarPair_repr, wedgeUnit_repr, interiorUnit_repr]
  by_cases hj : j ∉ I.val
  · rw [dite_eq_left hj]
    let J : FormIdx n (k + 1) := insertIdx I j hj
    have hjJ : j ∈ J.val := Finset.mem_insert_self j I.val
    have hj_compl : j ∈ ((complIdx (show (m + 1) + k = n by omega)).symm I).val :=
      Finset.mem_compl.mpr hj
    rw [dite_eq_left hj_compl]
    have hidx : (complIdx h₁).symm (eraseIdx ((complIdx (show (m + 1) + k = n by omega)).symm I)
        j hj_compl) = J := by
      apply Subtype.ext
      change (I.valᶜ.erase j)ᶜ = insert j I.val
      ext r; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      by_cases h : r = j <;> simp [h]
    rw [hidx]
    have hsign := hodgeSign_codiff (n := n) (k := k) J.prop hjJ
    have hJc : J.valᶜ = I.valᶜ.erase j := by
      ext r; simp only [J, insertIdx_val, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
      push Not; rfl
    have hJer : J.val.erase j = I.val := Finset.erase_insert hj
    have hJIc : insert j (I.valᶜ.erase j) = I.valᶜ :=
      Finset.insert_erase (Finset.mem_compl.mpr hj)
    rw [hJc, hJIc, hJer] at hsign
    have he1 : ((complIdx (show (m + 1) + k = n by omega)).symm I).val.erase j = I.valᶜ.erase j :=
      rfl
    have he2 : (eraseIdx ((complIdx (show (m + 1) + k = n by omega)).symm I) j hj_compl).valᶜ =
        J.val := by
      change (I.valᶜ.erase j)ᶜ = insert j I.val
      ext r; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      by_cases h : r = j <;> simp [h]
    rw [he1, he2]
    linear_combination (extBasis n (k + 1)).repr α J * hsign
  · have hj_in : j ∈ I.val := not_not.mp hj
    have hj_nc : j ∉ ((complIdx (show (m + 1) + k = n by omega)).symm I).val := by
      change j ∉ I.valᶜ; simp [hj_in]
    rw [dite_eq_right hj, dite_eq_right hj_nc, mul_zero, mul_zero, neg_zero]

/-! ### Frequency-wise Clifford norm identity for `DomBoth = H¹` -/

/-- Exact real Clifford norm identity: for any vector `ξ : Fin n → ℝ` and `α : ExtForm n k`,
`‖∑ j, ξ j • (e_j ∧ α)‖² + ‖∑ j, ξ j • (ι_j α)‖² = (∑ j, ξ j ^ 2) * ‖α‖²`. -/
theorem clifford_norm_sq (n k : ℕ) (ξ : Fin n → ℝ) (α : ExtForm n k) :
    ‖∑ j : Fin n, ξ j • wedgeUnit n k j α‖ ^ 2 +
    (match k with
      | 0 => (0 : ℝ)
      | k' + 1 => ‖∑ j : Fin n, ξ j • interiorUnit n k' j α‖ ^ 2) =
    (∑ j : Fin n, ξ j ^ 2) * ‖α‖ ^ 2 := by
  have hw : ‖∑ j : Fin n, ξ j • wedgeUnit n k j α‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        ξ i * ξ j * ⟪α, interiorUnit n k j (wedgeUnit n k i α)⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_comm ((wedgeUnit n k j) α) _,
      ← wedgeUnit_adjoint_eq_interiorUnit, ContinuousLinearMap.adjoint_inner_right]
    ring
  cases k with
  | zero =>
    rw [hw, add_zero]
    have hterm : ∀ i j : Fin n,
        ξ i * ξ j * ⟪α, interiorUnit n 0 j (wedgeUnit n 0 i α)⟫ =
        if i = j then ξ i ^ 2 * ‖α‖ ^ 2 else 0 := fun i j => by
      rw [clifford_anticomm_zero]
      by_cases hij : i = j
      · subst hij; simp [pow_two]
      · simp [hij]
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul]
  | succ k' =>
    have hi : ‖∑ j : Fin n, ξ j • interiorUnit n k' j α‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ξ i * ξ j * ⟪α, wedgeUnit n k' i (interiorUnit n k' j α)⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right,
        ← wedgeUnit_adjoint_eq_interiorUnit, ContinuousLinearMap.adjoint_inner_left]
      ring
    have hstep : ‖∑ j : Fin n, ξ j • wedgeUnit n (k' + 1) j α‖ ^ 2 +
        ‖∑ j : Fin n, ξ j • interiorUnit n k' j α‖ ^ 2 =
        (∑ j : Fin n, ξ j ^ 2) * ‖α‖ ^ 2 := by
      rw [hw, hi, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin n,
          ξ i * ξ j * ⟪α, interiorUnit n (k' + 1) j (wedgeUnit n (k' + 1) i α)⟫ +
          ξ i * ξ j * ⟪α, wedgeUnit n k' i (interiorUnit n k' j α)⟫ =
          if i = j then ξ i ^ 2 * ‖α‖ ^ 2 else 0 := fun j => by
        rw [← mul_add, ← inner_add_right,
          add_comm (interiorUnit n (k' + 1) j (wedgeUnit n (k' + 1) i α)) _,
          clifford_anticomm_succ]
        by_cases hij : i = j
        · subst hij; simp [pow_two]
        · simp [hij]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp
    exact hstep

/-- Complexified coordinate-form Clifford norm identity (used for `DomBoth = H¹` on `𝕋ⁿ`):
for any real frequency `ξ : Fin n → ℝ` and complex coefficients `c : FormIdx n k → ℂ`,
`‖∑ j, ξ_j (e_j ∧ c)‖² + ‖∑ j, ξ_j (ι_j c)‖² = (∑ j, ξ_j²) * ‖c‖²`. -/
theorem clifford_freq_norm_sq (n k : ℕ) (ξ : Fin n → ℝ) (c : FormIdx n k → ℂ) :
    (∑ J : FormIdx n (k + 1),
      ‖∑ j : Fin n,
        if hj : j ∈ J.val then
          ((wedgeSign j (J.val.erase j) * ξ j : ℝ) : ℂ) * c (eraseIdx J j hj)
        else 0‖ ^ 2) +
    (match k with
      | 0 => (0 : ℝ)
      | k' + 1 =>
        ∑ I : FormIdx n k',
          ‖∑ j : Fin n,
            if hj : j ∉ I.val then
              ((wedgeSign j I.val * ξ j : ℝ) : ℂ) * c (insertIdx I j hj)
            else 0‖ ^ 2) =
    (∑ j : Fin n, ξ j ^ 2) * (∑ I : FormIdx n k, ‖c I‖ ^ 2) := by
  let αRe : ExtForm n k := (extBasis n k).repr.symm (WithLp.toLp 2 fun I => (c I).re)
  let αIm : ExtForm n k := (extBasis n k).repr.symm (WithLp.toLp 2 fun I => (c I).im)
  have hRe := clifford_norm_sq n k ξ αRe
  have hIm := clifford_norm_sq n k ξ αIm
  have hnorm_split : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hw_coord : ∀ (α : ExtForm n k) (J : FormIdx n (k + 1)),
      (extBasis n (k + 1)).repr (∑ j : Fin n, ξ j • wedgeUnit n k j α) J =
        ∑ j : Fin n,
          if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) * ξ j * (extBasis n k).repr α (eraseIdx J j hj)
          else 0 := fun α J => by
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, wedgeUnit_repr]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj]; ring
    · rw [dite_eq_right hj, dite_eq_right hj, mul_zero]
  have hw_sq : ∀ α : ExtForm n k,
      ‖∑ j : Fin n, ξ j • wedgeUnit n k j α‖ ^ 2 =
        ∑ J : FormIdx n (k + 1),
          (∑ j : Fin n,
            if hj : j ∈ J.val then
              wedgeSign j (J.val.erase j) * ξ j * (extBasis n k).repr α (eraseIdx J j hj)
            else 0) ^ 2 := fun α => by
    rw [← (extBasis n (k + 1)).repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hw_coord, Real.norm_eq_abs, sq_abs]
  have hα_sq : ∀ α : ExtForm n k,
      ‖α‖ ^ 2 = ∑ I : FormIdx n k, ((extBasis n k).repr α I) ^ 2 := fun α => by
    rw [← (extBasis n k).repr.norm_map, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun I _ => by rw [Real.norm_eq_abs, sq_abs]
  have hRe_r : ∀ I : FormIdx n k, (extBasis n k).repr αRe I = (c I).re := fun I => by
    simp [αRe]
  have hIm_r : ∀ I : FormIdx n k, (extBasis n k).repr αIm I = (c I).im := fun I => by
    simp [αIm]
  have hW_eq : ∑ J : FormIdx n (k + 1),
      ‖∑ j : Fin n,
        if hj : j ∈ J.val then
          ((wedgeSign j (J.val.erase j) * ξ j : ℝ) : ℂ) * c (eraseIdx J j hj)
        else 0‖ ^ 2 =
      ‖∑ j : Fin n, ξ j • wedgeUnit n k j αRe‖ ^ 2 +
      ‖∑ j : Fin n, ξ j • wedgeUnit n k j αIm‖ ^ 2 := by
    rw [hw_sq αRe, hw_sq αIm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hnorm_split]
    congr 1
    · congr 1
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ J.val
      · simp [hj, hRe_r]
      · simp [hj]
    · congr 1
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ J.val
      · simp [hj, hIm_r]
      · simp [hj]
  have hR_eq : (∑ j : Fin n, ξ j ^ 2) * (∑ I : FormIdx n k, ‖c I‖ ^ 2) =
      (∑ j : Fin n, ξ j ^ 2) * ‖αRe‖ ^ 2 + (∑ j : Fin n, ξ j ^ 2) * ‖αIm‖ ^ 2 := by
    rw [← mul_add, hα_sq αRe, hα_sq αIm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hRe_r, hIm_r, hnorm_split]
  cases k with
  | zero =>
    rw [hW_eq, add_zero, hR_eq]
    rw [add_zero] at hRe hIm
    linarith
  | succ k' =>
    have hi_coord : ∀ (α : ExtForm n (k' + 1)) (I : FormIdx n k'),
        (extBasis n k').repr (∑ j : Fin n, ξ j • interiorUnit n k' j α) I =
          ∑ j : Fin n,
            if hj : j ∉ I.val then
              wedgeSign j I.val * ξ j * (extBasis n (k' + 1)).repr α (insertIdx I j hj)
            else 0 := fun α I => by
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, interiorUnit_repr]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ I.val
      · rw [dite_eq_left hj, dite_eq_left hj]; ring
      · rw [dite_eq_right hj, dite_eq_right hj, mul_zero]
    have hi_sq : ∀ α : ExtForm n (k' + 1),
        ‖∑ j : Fin n, ξ j • interiorUnit n k' j α‖ ^ 2 =
          ∑ I : FormIdx n k',
            (∑ j : Fin n,
              if hj : j ∉ I.val then
                wedgeSign j I.val * ξ j * (extBasis n (k' + 1)).repr α (insertIdx I j hj)
              else 0) ^ 2 := fun α => by
      rw [← (extBasis n k').repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hi_coord, Real.norm_eq_abs, sq_abs]
    have hI_eq : ∑ I : FormIdx n k',
        ‖∑ j : Fin n,
          if hj : j ∉ I.val then
            ((wedgeSign j I.val * ξ j : ℝ) : ℂ) * c (insertIdx I j hj)
          else 0‖ ^ 2 =
        ‖∑ j : Fin n, ξ j • interiorUnit n k' j αRe‖ ^ 2 +
        ‖∑ j : Fin n, ξ j • interiorUnit n k' j αIm‖ ^ 2 := by
      rw [hi_sq αRe, hi_sq αIm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hnorm_split]
      congr 1
      · congr 1
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ I.val
        · simp [hj, hRe_r]
        · simp [hj]
      · congr 1
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ I.val
        · simp [hj, hIm_r]
        · simp [hj]
    change (∑ J, ‖∑ j, if hj : j ∈ J.val then
        ((wedgeSign j (J.val.erase j) * ξ j : ℝ) : ℂ) * c (eraseIdx J j hj) else 0‖ ^ 2) +
      (∑ I, ‖∑ j, if hj : j ∉ I.val then
        ((wedgeSign j I.val * ξ j : ℝ) : ℂ) * c (insertIdx I j hj) else 0‖ ^ 2) =
      (∑ j, ξ j ^ 2) * ∑ I, ‖c I‖ ^ 2
    rw [hW_eq, hI_eq, hR_eq]
    change (‖∑ j, ξ j • wedgeUnit n (k' + 1) j αRe‖ ^ 2 +
        ‖∑ j, ξ j • interiorUnit n k' j αRe‖ ^ 2) = _ at hRe
    change (‖∑ j, ξ j • wedgeUnit n (k' + 1) j αIm‖ ^ 2 +
        ‖∑ j, ξ j • interiorUnit n k' j αIm‖ ^ 2) = _ at hIm
    linarith

end BotgeAnalysis2Lean.Flat
