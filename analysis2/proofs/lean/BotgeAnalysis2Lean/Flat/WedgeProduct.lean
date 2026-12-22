/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Flat.FlatHodge

/-!
# General exterior product and graded Leibniz rule on `𝕋ⁿ`

Extends `Flat.ExteriorAlgebra` and `Flat.FlatHodge` with the general bilinear wedge product on
pointwise exterior forms `ExtForm n p` and smooth periodic forms `AllSobolevForm n p`:

* `unionIdx`, `wedgePairSign`, and associativity/commutativity/Leibniz sign identities built on
  `shuffleInv` and `wedgeSign`.
* `extFormCast`, `wedgeForm`, `wedgeForm_graded_comm`, `wedgeForm_assoc`, `wedgeForm_one_left`,
  and `wedgeForm_hodgeStar_inner` (`α ∧ ⋆β = ⟪α, β⟫ vol`).
* `allSobolevMul`, `allSobolevPartialDeriv`, and `allSobolevPartialDeriv_mul` (scalar Leibniz
  rule transported across `smoothPeriodicEquivAllSobolev`).
* `smoothFormCast`, `smoothWedge`, `smoothWedge_graded_comm`, `smoothWedge_assoc`,
  `smoothD_smoothWedge` (graded Leibniz rule), and `smoothD_smoothWedge_closed_left`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Finset

namespace BotgeAnalysis2Lean.Flat

/-! ### Part A: Combinatorics and pointwise exterior product -/

/-- Disjoint union of a `p`-index and a `q`-index as a `(p + q)`-index. -/
def unionIdx {n p q : ℕ} (I : FormIdx n p) (J : FormIdx n q) (hd : Disjoint I.val J.val) :
    FormIdx n (p + q) :=
  ⟨I.val ∪ J.val, by
    change (I.val ∪ J.val).card = p + q
    rw [Finset.card_union_of_disjoint hd, I.prop, J.prop]⟩

@[simp] theorem unionIdx_val {n p q : ℕ} (I : FormIdx n p) (J : FormIdx n q)
    (hd : Disjoint I.val J.val) : (unionIdx I J hd).val = I.val ∪ J.val := rfl

/-- Shuffle sign `(-1)^{shuffleInv A B}` for wedging basis forms `e_A ∧ e_B`. -/
def wedgePairSign {n : ℕ} (A B : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ shuffleInv A B

theorem wedgePairSign_sq {n : ℕ} (A B : Finset (Fin n)) :
    wedgePairSign A B * wedgePairSign A B = 1 := by
  rw [wedgePairSign, ← mul_pow]; norm_num

@[simp] theorem wedgePairSign_empty_left {n : ℕ} (B : Finset (Fin n)) :
    wedgePairSign ∅ B = 1 := by
  simp [wedgePairSign, shuffleInv]

@[simp] theorem wedgePairSign_empty_right {n : ℕ} (A : Finset (Fin n)) :
    wedgePairSign A ∅ = 1 := by
  simp [wedgePairSign, shuffleInv]

theorem shuffleInv_union_left {n : ℕ} {A B C : Finset (Fin n)} (hAB : Disjoint A B) :
    shuffleInv (A ∪ B) C = shuffleInv A C + shuffleInv B C := by
  simp only [shuffleInv, Finset.sum_union hAB]

theorem shuffleInv_union_right {n : ℕ} {A B C : Finset (Fin n)} (hBC : Disjoint B C) :
    shuffleInv A (B ∪ C) = shuffleInv A B + shuffleInv A C := by
  simp only [shuffleInv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact hBC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem wedgePairSign_comm {n : ℕ} {A B : Finset (Fin n)} (hd : Disjoint A B) :
    wedgePairSign B A = (-1 : ℝ) ^ (A.card * B.card) * wedgePairSign A B := by
  have hsum : shuffleInv A B + shuffleInv B A = A.card * B.card := shuffleInv_add_symm hd
  rw [wedgePairSign, wedgePairSign]
  calc (-1 : ℝ) ^ shuffleInv B A
      = (-1 : ℝ) ^ (shuffleInv B A + 2 * shuffleInv A B) := by
          rw [pow_add, pow_mul]; norm_num
    _ = (-1 : ℝ) ^ (A.card * B.card + shuffleInv A B) := by
          congr 1; omega
    _ = (-1 : ℝ) ^ (A.card * B.card) * (-1 : ℝ) ^ shuffleInv A B := pow_add _ _ _

theorem wedgePairSign_assoc {n : ℕ} {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) :
    wedgePairSign A B * wedgePairSign (A ∪ B) C =
      wedgePairSign B C * wedgePairSign A (B ∪ C) := by
  simp only [wedgePairSign, ← pow_add, shuffleInv_union_left hAB, shuffleInv_union_right hBC]
  congr 1; ring

theorem wedgePairSign_insert_left_leibniz {n : ℕ} {j : Fin n} {I J : Finset (Fin n)}
    (hjI : j ∉ I) (hIJ : Disjoint I J) :
    wedgeSign j I * wedgePairSign (insert j I) J =
      wedgeSign j (I ∪ J) * wedgePairSign I J := by
  rw [wedgeSign, wedgeSign, wedgePairSign, wedgePairSign, shuffleInv_insert_left hjI,
    Finset.filter_union,
    Finset.card_union_of_disjoint (hIJ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    ← pow_add, ← pow_add]
  congr 1; ring

theorem wedgePairSign_insert_right_leibniz {n : ℕ} {j : Fin n} {I J : Finset (Fin n)}
    (hjI : j ∉ I) (hjJ : j ∉ J) (hIJ : Disjoint I J) :
    (-1 : ℝ) ^ I.card * (wedgeSign j J * wedgePairSign I (insert j J)) =
      wedgeSign j (I ∪ J) * wedgePairSign I J := by
  have hpart : I.card = (I.filter (· < j)).card + (I.filter (j < ·)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ha
        have hne : a ≠ j := fun h => hjI (h ▸ ha)
        exact (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨ha, h⟩) (fun h => Or.inr ⟨ha, h⟩)
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact lt_asymm (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp ha2).2
  rw [wedgeSign, wedgeSign, wedgePairSign, wedgePairSign, shuffleInv_insert_right hjJ,
    Finset.filter_union,
    Finset.card_union_of_disjoint (hIJ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp only [← pow_add]
  calc (-1 : ℝ) ^ (I.card + ((J.filter (· < j)).card +
        (shuffleInv I J + (I.filter (j < ·)).card)))
      = (-1 : ℝ) ^ (((I.filter (· < j)).card + (J.filter (· < j)).card + shuffleInv I J) +
          2 * (I.filter (j < ·)).card) := by
          congr 1; omega
    _ = (-1 : ℝ) ^ ((I.filter (· < j)).card + (J.filter (· < j)).card + shuffleInv I J) := by
          rw [pow_add, pow_mul]; norm_num

/-- Isometric degree cast `ExtForm n k₁ ≃ₗᵢ[ℝ] ExtForm n k₂` along `k₁ = k₂`. -/
def extFormCast {n k₁ k₂ : ℕ} (h : k₁ = k₂) : ExtForm n k₁ ≃ₗᵢ[ℝ] ExtForm n k₂ :=
  h ▸ LinearIsometryEquiv.refl ℝ (ExtForm n k₁)

theorem extFormCast_basis {n k₁ k₂ : ℕ} (h : k₁ = k₂) (I : FormIdx n k₁) :
    extFormCast h (extBasis n k₁ I) = extBasis n k₂ ⟨I.val, h ▸ I.prop⟩ := by
  subst h; rfl

theorem extFormCast_repr {n k₁ k₂ : ℕ} (h : k₁ = k₂) (α : ExtForm n k₁) (K : FormIdx n k₂) :
    (extBasis n k₂).repr (extFormCast h α) K =
      (extBasis n k₁).repr α ⟨K.val, h.symm ▸ K.prop⟩ := by
  subst h; rfl

/-- Pointwise exterior product `∧ : ExtForm n p →ₗ[ℝ] ExtForm n q →ₗ[ℝ] ExtForm n (p + q)`. -/
def wedgeForm (n p q : ℕ) : ExtForm n p →ₗ[ℝ] ExtForm n q →ₗ[ℝ] ExtForm n (p + q) :=
  (extBasis n p).toBasis.constr ℝ fun I =>
    ((extBasis n q).toBasis.constr ℝ fun J =>
      if hd : Disjoint I.val J.val then
        wedgePairSign I.val J.val • extBasis n (p + q) (unionIdx I J hd)
      else 0 : ExtForm n q →ₗ[ℝ] ExtForm n (p + q))

theorem wedgeForm_basis {n p q : ℕ} (I : FormIdx n p) (J : FormIdx n q) :
    wedgeForm n p q (extBasis n p I) (extBasis n q J) =
      if hd : Disjoint I.val J.val then
        wedgePairSign I.val J.val • extBasis n (p + q) (unionIdx I J hd)
      else 0 := by
  have h1 : wedgeForm n p q (extBasis n p I) =
      (extBasis n q).toBasis.constr ℝ (fun J =>
        if hd : Disjoint I.val J.val then
          wedgePairSign I.val J.val • extBasis n (p + q) (unionIdx I J hd)
        else 0) :=
    Module.Basis.constr_basis (extBasis n p).toBasis ℝ _ I
  rw [h1]
  exact Module.Basis.constr_basis (extBasis n q).toBasis ℝ _ J

theorem wedgeForm_repr {n p q : ℕ} (α : ExtForm n p) (β : ExtForm n q) (K : FormIdx n (p + q)) :
    (extBasis n (p + q)).repr (wedgeForm n p q α β) K =
      ∑ I : FormIdx n p, ∑ J : FormIdx n q,
        if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
          wedgePairSign I.val J.val * (extBasis n p).repr α I * (extBasis n q).repr β J
        else 0 := by
  conv_lhs => rw [← (extBasis n p).sum_repr α, ← (extBasis n q).sum_repr β]
  rw [map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, map_sum, LinearMap.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, wedgeForm_basis]
  by_cases hd : Disjoint I.val J.val
  · rw [dite_eq_left hd, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply]
    by_cases hU : I.val ∪ J.val = K.val
    · have hK : K = unionIdx I J hd := Subtype.ext hU.symm
      rw [ite_eq_left hK, ite_eq_left ⟨hd, hU⟩, mul_one]; ring
    · have hK : K ≠ unionIdx I J hd := fun hc => hU (congrArg Subtype.val hc).symm
      rw [ite_eq_right hK, ite_eq_right (fun hc => hU hc.2)]; ring
  · rw [dite_eq_right hd, map_zero, WithLp.ofLp_zero, Pi.zero_apply,
      ite_eq_right (fun hc => hd hc.1)]; ring

theorem wedgeForm_graded_comm {n p q : ℕ} (α : ExtForm n p) (β : ExtForm n q) :
    wedgeForm n q p β α =
      (-1 : ℝ) ^ (p * q) • extFormCast (add_comm p q) (wedgeForm n p q α β) := by
  apply (extBasis n (q + p)).repr.injective; ext K
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, extFormCast_repr,
    wedgeForm_repr, wedgeForm_repr, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases h : Disjoint I.val J.val ∧ I.val ∪ J.val = K.val
  · have h' : Disjoint J.val I.val ∧ J.val ∪ I.val = K.val :=
      ⟨h.1.symm, Finset.union_comm J.val I.val ▸ h.2⟩
    rw [ite_eq_left h', ite_eq_left h, wedgePairSign_comm h.1, I.prop, J.prop]; ring
  · have h' : ¬(Disjoint J.val I.val ∧ J.val ∪ I.val = K.val) := fun hc =>
      h ⟨hc.1.symm, Finset.union_comm I.val J.val ▸ hc.2⟩
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

theorem wedgeForm_assoc {n p q r : ℕ} (α : ExtForm n p) (β : ExtForm n q) (γ : ExtForm n r) :
    wedgeForm n (p + q) r (wedgeForm n p q α β) γ =
      extFormCast (Nat.add_assoc p q r).symm
        (wedgeForm n p (q + r) α (wedgeForm n q r β γ)) := by
  have heq : ∀ (I : FormIdx n p) (J : FormIdx n q) (L : FormIdx n r),
      wedgeForm n (p + q) r (wedgeForm n p q (extBasis n p I) (extBasis n q J))
        (extBasis n r L) =
      extFormCast (Nat.add_assoc p q r).symm
        (wedgeForm n p (q + r) (extBasis n p I)
          (wedgeForm n q r (extBasis n q J) (extBasis n r L))) := fun I J L => by
    rw [wedgeForm_basis, wedgeForm_basis]
    by_cases hIJ : Disjoint I.val J.val
    · rw [dite_eq_left hIJ, map_smul, LinearMap.smul_apply, wedgeForm_basis]
      by_cases hJL : Disjoint J.val L.val
      · rw [dite_eq_left hJL, map_smul, wedgeForm_basis]
        by_cases hIL : Disjoint I.val L.val
        · have h1 : Disjoint (unionIdx I J hIJ).val L.val :=
            Finset.disjoint_union_left.mpr ⟨hIL, hJL⟩
          have h2 : Disjoint I.val (unionIdx J L hJL).val :=
            Finset.disjoint_union_right.mpr ⟨hIJ, hIL⟩
          rw [dite_eq_left h1, dite_eq_left h2, map_smul, map_smul, smul_smul, smul_smul,
            extFormCast_basis, unionIdx_val, unionIdx_val, wedgePairSign_assoc hIJ hJL]
          congr 2; apply Subtype.ext; exact Finset.union_assoc I.val J.val L.val
        · have h1 : ¬Disjoint (unionIdx I J hIJ).val L.val :=
            fun h => hIL (Finset.disjoint_union_left.mp h).1
          have h2 : ¬Disjoint I.val (unionIdx J L hJL).val :=
            fun h => hIL (Finset.disjoint_union_right.mp h).2
          rw [dite_eq_right h1, dite_eq_right h2, smul_zero, smul_zero, map_zero]
      · have h1 : ¬Disjoint (unionIdx I J hIJ).val L.val :=
          fun h => hJL (Finset.disjoint_union_left.mp h).2
        rw [dite_eq_right h1, dite_eq_right hJL, smul_zero, map_zero, map_zero]
    · rw [dite_eq_right hIJ, map_zero, LinearMap.zero_apply]
      by_cases hJL : Disjoint J.val L.val
      · rw [dite_eq_left hJL, map_smul, wedgeForm_basis]
        have h2 : ¬Disjoint I.val (unionIdx J L hJL).val :=
          fun h => hIJ (Finset.disjoint_union_right.mp h).1
        rw [dite_eq_right h2, smul_zero, map_zero]
      · rw [dite_eq_right hJL, map_zero, map_zero]
  conv_lhs =>
    rw [← (extBasis n p).sum_repr α, ← (extBasis n q).sum_repr β, ← (extBasis n r).sum_repr γ]
  conv_rhs =>
    rw [← (extBasis n p).sum_repr α, ← (extBasis n q).sum_repr β, ← (extBasis n r).sum_repr γ]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun L _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun J _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun I _ => congrArg _ (heq I J L)

theorem wedgeForm_one_left {n q : ℕ} (j : Fin n) (β : ExtForm n q) :
    wedgeForm n 1 q (extBasis n 1 ⟨{j}, Finset.card_singleton j⟩) β =
      extFormCast (Nat.add_comm q 1) (wedgeUnit n q j β) := by
  conv_lhs => rw [← (extBasis n q).sum_repr β]
  conv_rhs => rw [← (extBasis n q).sum_repr β]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun J _ => congrArg _ ?_
  rw [wedgeForm_basis, wedgeUnit_basis]
  by_cases hj : j ∉ J.val
  · have hd : Disjoint ({j} : Finset (Fin n)) J.val := Finset.disjoint_singleton_left.mpr hj
    rw [dite_eq_left hd, dite_eq_left hj, map_smul, extFormCast_basis]
    have hs : wedgePairSign ({j} : Finset (Fin n)) J.val = wedgeSign j J.val := by
      simp [wedgePairSign, wedgeSign, shuffleInv]
    rw [hs]; congr 2
  · have hd : ¬Disjoint ({j} : Finset (Fin n)) J.val :=
      fun h => hj (Finset.disjoint_singleton_left.mp h)
    rw [dite_eq_right hd, dite_eq_right hj, map_zero]

theorem wedgeForm_hodgeStar_inner {n k : ℕ} (hk : k ≤ n) (α β : ExtForm n k) :
    extFormCast (Nat.add_sub_of_le hk) (wedgeForm n k (n - k) α (hodgeStar hk β)) =
      ⟪α, β⟫ • extBasis n n ⟨Finset.univ, by
        change (Finset.univ : Finset (Fin n)).card = n
        rw [Finset.card_univ, Fintype.card_fin]⟩ := by
  let top : FormIdx n n := ⟨Finset.univ, by
    change (Finset.univ : Finset (Fin n)).card = n
    rw [Finset.card_univ, Fintype.card_fin]⟩
  apply (extBasis n n).repr.injective; ext K
  have hKeq : K = top := Subtype.ext (Finset.eq_univ_of_card K.val (by
    have hc : K.val.card = n := K.prop; simp [hc]))
  rw [hKeq, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_eq_same, mul_one,
    extFormCast_repr, wedgeForm_repr]
  rw [← (extBasis n k).repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun I _ => ?_
  let Ic : FormIdx n (n - k) := complIdx (Nat.add_sub_of_le hk) I
  have hsum_eq : ∑ J : FormIdx n (n - k),
      (if Disjoint I.val J.val ∧ I.val ∪ J.val = top.val then
        wedgePairSign I.val J.val * (extBasis n k).repr α I *
          (extBasis n (n - k)).repr (hodgeStar hk β) J
      else 0) =
      wedgePairSign I.val Ic.val * (extBasis n k).repr α I *
        (extBasis n (n - k)).repr (hodgeStar hk β) Ic := by
    rw [Finset.sum_eq_single Ic]
    · have hc : Disjoint I.val Ic.val ∧ I.val ∪ Ic.val = top.val :=
        ⟨disjoint_compl_right, Finset.union_compl I.val⟩
      exact ite_eq_left hc
    · intro J _ hJ
      refine ite_eq_right fun ⟨hd, hu⟩ => hJ (Subtype.ext ?_)
      ext x
      constructor
      · intro hx; exact Finset.mem_compl.mpr fun hI => Finset.disjoint_left.mp hd hI hx
      · intro hx
        have hmem : x ∈ I.val ∪ J.val := by rw [hu]; exact Finset.mem_univ x
        exact (Finset.mem_union.mp hmem).resolve_left (Finset.mem_compl.mp hx)
    · intro h; exact absurd (Finset.mem_univ Ic) h
  rw [hsum_eq, hodgeStar, hodgeStarPair_repr]
  have hsym : (complIdx (Nat.add_sub_of_le hk)).symm Ic = I := Equiv.symm_apply_apply _ _
  have hval : Ic.valᶜ = I.val := compl_compl I.val
  rw [hsym, hval]
  have hsign : wedgePairSign I.val I.valᶜ = hodgeSign I.val := rfl
  change wedgePairSign I.val I.valᶜ * (extBasis n k).repr α I *
      (hodgeSign I.val * (extBasis n k).repr β I) = _
  rw [hsign]
  have hs : hodgeSign I.val * hodgeSign I.val = 1 := hodgeSign_sq I.val
  linear_combination (extBasis n k).repr α I * (extBasis n k).repr β I * hs

/-! ### Part B: Smooth scalar multiplication and smooth wedge product -/

/-- Multiplication on `AllSobolev n` transported from `SmoothPeriodic n`. -/
def allSobolevMul {n : ℕ} (u v : AllSobolev n) : AllSobolev n :=
  smoothToAllSobolev n (allSobolevToSmooth n u * allSobolevToSmooth n v)

/-- Bilinear map version of `allSobolevMul`. -/
def allSobolevMulLM (n : ℕ) : AllSobolev n →ₗ[ℝ] AllSobolev n →ₗ[ℝ] AllSobolev n where
  toFun u :=
    { toFun := fun v => allSobolevMul u v
      map_add' := fun v w => by
        simp only [allSobolevMul, map_add]
        have : allSobolevToSmooth n u * (allSobolevToSmooth n v + allSobolevToSmooth n w) =
            allSobolevToSmooth n u * allSobolevToSmooth n v +
              allSobolevToSmooth n u * allSobolevToSmooth n w := by
          ext x; exact mul_add _ _ _
        rw [this, map_add]
      map_smul' := fun r v => by
        simp only [allSobolevMul, map_smul, RingHom.id_apply]
        have : allSobolevToSmooth n u * (r • allSobolevToSmooth n v) =
            r • (allSobolevToSmooth n u * allSobolevToSmooth n v) := by
          ext x; simp [mul_left_comm]
        rw [this, map_smul] }
  map_add' u w := by
    ext v s m; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, allSobolevMul]
    have : (allSobolevToSmooth n u + allSobolevToSmooth n w) * allSobolevToSmooth n v =
        allSobolevToSmooth n u * allSobolevToSmooth n v +
          allSobolevToSmooth n w * allSobolevToSmooth n v := by
      ext x; exact add_mul _ _ _
    rw [map_add, this, map_add]
  map_smul' r u := by
    ext v s m; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      RingHom.id_apply, allSobolevMul]
    have : (r • allSobolevToSmooth n u) * allSobolevToSmooth n v =
        r • (allSobolevToSmooth n u * allSobolevToSmooth n v) := by
      ext x; simp [mul_assoc]
    rw [map_smul, this, map_smul]

theorem allSobolevMul_comm {n : ℕ} (u v : AllSobolev n) :
    allSobolevMul u v = allSobolevMul v u := by
  simp only [allSobolevMul]
  congr 1; ext x; exact mul_comm _ _

theorem allSobolevMul_assoc {n : ℕ} (u v w : AllSobolev n) :
    allSobolevMul (allSobolevMul u v) w = allSobolevMul u (allSobolevMul v w) := by
  have hl : allSobolevToSmooth n (allSobolevMul u v) =
      allSobolevToSmooth n u * allSobolevToSmooth n v :=
    (smoothPeriodicEquivAllSobolev n).symm_apply_apply _
  have hr : allSobolevToSmooth n (allSobolevMul v w) =
      allSobolevToSmooth n v * allSobolevToSmooth n w :=
    (smoothPeriodicEquivAllSobolev n).symm_apply_apply _
  change smoothToAllSobolev n (allSobolevToSmooth n (allSobolevMul u v) * allSobolevToSmooth n w)
    = smoothToAllSobolev n (allSobolevToSmooth n u * allSobolevToSmooth n (allSobolevMul v w))
  rw [hl, hr]
  congr 1; ext x; exact mul_assoc _ _ _

/-- Partial derivative `∂_j : AllSobolev n →ₗ[ℝ] AllSobolev n` on Fourier levels. -/
def allSobolevPartialDeriv (n : ℕ) (j : Fin n) : AllSobolev n →ₗ[ℝ] AllSobolev n where
  toFun u :=
    { atLevel := fun s => partialDeriv n j s (s + 1) (by linarith) (u.atLevel (s + 1))
      compat := fun {s t} hst => by
        ext m
        have hc := congrArg (fun v => v.coeff m) (u.compat (by linarith : s + 1 ≤ t + 1))
        rw [sobolevEmbed_coeff] at hc
        rw [sobolevEmbed_coeff, partialDeriv_coeff, partialDeriv_coeff, hc] }
  map_add' u v := by
    ext s m
    change (partialDeriv n j s (s + 1) (by linarith)
      (u.atLevel (s + 1) + v.atLevel (s + 1))).coeff m = _
    rw [map_add, SobolevScalar.add_coeff]; rfl
  map_smul' r u := by
    ext s m
    change (partialDeriv n j s (s + 1) (by linarith) (r • u.atLevel (s + 1))).coeff m = _
    rw [map_smul, SobolevScalar.smul_coeff]; rfl

theorem allSobolevPartialDeriv_apply_coeff {n : ℕ} (j : Fin n) (u : AllSobolev n)
    (s : ℝ) (m : Freq n) :
    ((allSobolevPartialDeriv n j u).atLevel s).coeff m =
      ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (u.atLevel (s + 1)).coeff m :=
  partialDeriv_coeff n j s (s + 1) (by linarith) (u.atLevel (s + 1)) m

theorem allSobolevToSmooth_partialDeriv {n : ℕ} (j : Fin n) (u : AllSobolev n) :
    allSobolevToSmooth n (allSobolevPartialDeriv n j u) =
      SmoothPeriodic.partialDeriv n j (allSobolevToSmooth n u) := by
  apply (smoothPeriodicEquivAllSobolev n).injective
  ext s m
  have hl : (smoothPeriodicEquivAllSobolev n (allSobolevToSmooth n
      (allSobolevPartialDeriv n j u))).atLevel s = (allSobolevPartialDeriv n j u).atLevel s := by
    exact congrArg (fun w : AllSobolev n => w.atLevel s)
      ((smoothPeriodicEquivAllSobolev n).apply_symm_apply _)
  rw [hl, allSobolevPartialDeriv_apply_coeff]
  change _ = periodicFourierCoeff n (SmoothPeriodic.partialDeriv n j (allSobolevToSmooth n u)) m
  rw [← periodicFourierCoeff_partialDeriv]
  have hu : periodicFourierCoeff n (allSobolevToSmooth n u) m = (u.atLevel (s + 1)).coeff m := by
    have h := congrArg (fun w : AllSobolev n => (w.atLevel (s + 1)).coeff m)
      ((smoothPeriodicEquivAllSobolev n).apply_symm_apply u)
    exact h
  rw [hu]

/-- Exact scalar Leibniz rule on `AllSobolev n`. -/
theorem allSobolevPartialDeriv_mul {n : ℕ} (j : Fin n) (u v : AllSobolev n) :
    allSobolevPartialDeriv n j (allSobolevMul u v) =
      allSobolevMul (allSobolevPartialDeriv n j u) v +
        allSobolevMul u (allSobolevPartialDeriv n j v) := by
  apply (smoothPeriodicEquivAllSobolev n).symm.injective
  have hL : allSobolevToSmooth n (allSobolevPartialDeriv n j (allSobolevMul u v)) =
      SmoothPeriodic.partialDeriv n j (allSobolevToSmooth n u * allSobolevToSmooth n v) := by
    rw [allSobolevToSmooth_partialDeriv]
    congr 1
    exact (smoothPeriodicEquivAllSobolev n).symm_apply_apply _
  have hR : allSobolevToSmooth n (allSobolevMul (allSobolevPartialDeriv n j u) v +
        allSobolevMul u (allSobolevPartialDeriv n j v)) =
      SmoothPeriodic.partialDeriv n j (allSobolevToSmooth n u) * allSobolevToSmooth n v +
        allSobolevToSmooth n u * SmoothPeriodic.partialDeriv n j (allSobolevToSmooth n v) := by
    rw [map_add]
    have h1 : allSobolevToSmooth n (allSobolevMul (allSobolevPartialDeriv n j u) v) =
        allSobolevToSmooth n (allSobolevPartialDeriv n j u) * allSobolevToSmooth n v :=
      (smoothPeriodicEquivAllSobolev n).symm_apply_apply _
    have h2 : allSobolevToSmooth n (allSobolevMul u (allSobolevPartialDeriv n j v)) =
        allSobolevToSmooth n u * allSobolevToSmooth n (allSobolevPartialDeriv n j v) :=
      (smoothPeriodicEquivAllSobolev n).symm_apply_apply _
    rw [h1, h2, allSobolevToSmooth_partialDeriv, allSobolevToSmooth_partialDeriv]
  change allSobolevToSmooth n _ = allSobolevToSmooth n _
  rw [hL, hR]
  ext x
  change fderiv ℝ ((allSobolevToSmooth n u).toFun * (allSobolevToSmooth n v).toFun) x
      (Pi.single j 1) =
    fderiv ℝ (allSobolevToSmooth n u).toFun x (Pi.single j 1) * (allSobolevToSmooth n v) x +
      (allSobolevToSmooth n u) x * fderiv ℝ (allSobolevToSmooth n v).toFun x (Pi.single j 1)
  have hdu : DifferentiableAt ℝ (allSobolevToSmooth n u).toFun x :=
    ((allSobolevToSmooth n u).smooth.differentiable (by simp)) x
  have hdv : DifferentiableAt ℝ (allSobolevToSmooth n v).toFun x :=
    ((allSobolevToSmooth n v).smooth.differentiable (by simp)) x
  have hfm := fderiv_mul hdu hdv
  rw [hfm]
  change (allSobolevToSmooth n u) x * fderiv ℝ (allSobolevToSmooth n v).toFun x (Pi.single j 1) +
      (allSobolevToSmooth n v) x * fderiv ℝ (allSobolevToSmooth n u).toFun x (Pi.single j 1) = _
  ring

/-- Degree cast `AllSobolevForm n k₁ ≃ₗ[ℝ] AllSobolevForm n k₂` along `k₁ = k₂`. -/
def smoothFormCast {n k₁ k₂ : ℕ} (h : k₁ = k₂) : AllSobolevForm n k₁ ≃ₗ[ℝ] AllSobolevForm n k₂ :=
  h ▸ LinearEquiv.refl ℝ (AllSobolevForm n k₁)

@[simp] theorem smoothFormCast_apply {n k₁ k₂ : ℕ} (h : k₁ = k₂) (α : AllSobolevForm n k₁)
    (K : FormIdx n k₂) : smoothFormCast h α K = α ⟨K.val, h.symm ▸ K.prop⟩ := by
  subst h; rfl

/-- Wedge product on smooth periodic forms `AllSobolevForm n p →ₗ[ℝ] AllSobolevForm n q →ₗ[ℝ]
AllSobolevForm n (p + q)`. -/
def smoothWedge (n p q : ℕ) :
    AllSobolevForm n p →ₗ[ℝ] AllSobolevForm n q →ₗ[ℝ] AllSobolevForm n (p + q) where
  toFun α :=
    { toFun := fun β K =>
        ∑ I : FormIdx n p, ∑ J : FormIdx n q,
          if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
            wedgePairSign I.val J.val • allSobolevMul (α I) (β J)
          else 0
      map_add' := fun β₁ β₂ => by
        funext K
        have hL : (∑ I : FormIdx n p, ∑ J : FormIdx n q,
            if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
              wedgePairSign I.val J.val • allSobolevMul (α I) ((β₁ + β₂) J) else 0) =
          (∑ I : FormIdx n p, ∑ J : FormIdx n q,
            if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
              wedgePairSign I.val J.val • allSobolevMul (α I) (β₁ J) else 0) +
          (∑ I : FormIdx n p, ∑ J : FormIdx n q,
            if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
              wedgePairSign I.val J.val • allSobolevMul (α I) (β₂ J) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun J _ => ?_
          split_ifs with h
          · have : allSobolevMul (α I) (β₁ J + β₂ J) =
                allSobolevMul (α I) (β₁ J) + allSobolevMul (α I) (β₂ J) :=
              (allSobolevMulLM n (α I)).map_add (β₁ J) (β₂ J)
            rw [Pi.add_apply, this, smul_add]
          · exact (add_zero 0).symm
        exact hL
      map_smul' := fun r β => by
        funext K
        have hL : (∑ I : FormIdx n p, ∑ J : FormIdx n q,
            if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
              wedgePairSign I.val J.val • allSobolevMul (α I) ((r • β) J) else 0) =
          r • (∑ I : FormIdx n p, ∑ J : FormIdx n q,
            if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
              wedgePairSign I.val J.val • allSobolevMul (α I) (β J) else 0) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          split_ifs with h
          · have : allSobolevMul (α I) (r • β J) = r • allSobolevMul (α I) (β J) :=
              (allSobolevMulLM n (α I)).map_smul r (β J)
            rw [Pi.smul_apply, this, smul_comm]
          · exact (smul_zero r).symm
        exact hL }
  map_add' α₁ α₂ := by
    apply LinearMap.ext; intro β; funext K
    have hL : (∑ I : FormIdx n p, ∑ J : FormIdx n q,
        if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
          wedgePairSign I.val J.val • allSobolevMul ((α₁ + α₂) I) (β J) else 0) =
      (∑ I : FormIdx n p, ∑ J : FormIdx n q,
        if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
          wedgePairSign I.val J.val • allSobolevMul (α₁ I) (β J) else 0) +
      (∑ I : FormIdx n p, ∑ J : FormIdx n q,
        if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
          wedgePairSign I.val J.val • allSobolevMul (α₂ I) (β J) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs with h
      · have : allSobolevMul (α₁ I + α₂ I) (β J) =
            allSobolevMul (α₁ I) (β J) + allSobolevMul (α₂ I) (β J) :=
          LinearMap.congr_fun ((allSobolevMulLM n).map_add (α₁ I) (α₂ I)) (β J)
        rw [Pi.add_apply, this, smul_add]
      · exact (add_zero 0).symm
    exact hL
  map_smul' r α := by
    apply LinearMap.ext; intro β; funext K
    have hL : (∑ I : FormIdx n p, ∑ J : FormIdx n q,
        if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
          wedgePairSign I.val J.val • allSobolevMul ((r • α) I) (β J) else 0) =
      r • (∑ I : FormIdx n p, ∑ J : FormIdx n q,
        if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
          wedgePairSign I.val J.val • allSobolevMul (α I) (β J) else 0) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs with h
      · have : allSobolevMul (r • α I) (β J) = r • allSobolevMul (α I) (β J) :=
          LinearMap.congr_fun ((allSobolevMulLM n).map_smul r (α I)) (β J)
        rw [Pi.smul_apply, this, smul_comm]
      · exact (smul_zero r).symm
    exact hL

@[simp] theorem smoothWedge_apply {n p q : ℕ} (α : AllSobolevForm n p) (β : AllSobolevForm n q)
    (K : FormIdx n (p + q)) :
    smoothWedge n p q α β K =
      ∑ I : FormIdx n p, ∑ J : FormIdx n q,
        if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
          wedgePairSign I.val J.val • allSobolevMul (α I) (β J)
        else 0 := rfl

theorem smoothWedge_graded_comm {n p q : ℕ} (α : AllSobolevForm n p) (β : AllSobolevForm n q) :
    smoothWedge n q p β α =
      (-1 : ℝ) ^ (p * q) • smoothFormCast (add_comm p q) (smoothWedge n p q α β) := by
  funext K
  rw [Pi.smul_apply, smoothFormCast_apply, smoothWedge_apply, smoothWedge_apply,
    Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases h : Disjoint I.val J.val ∧ I.val ∪ J.val = K.val
  · have h' : Disjoint J.val I.val ∧ J.val ∪ I.val = K.val :=
      ⟨h.1.symm, Finset.union_comm J.val I.val ▸ h.2⟩
    rw [ite_eq_left h', ite_eq_left h, wedgePairSign_comm h.1, I.prop, J.prop,
      allSobolevMul_comm (β J) (α I), smul_smul]
  · have h' : ¬(Disjoint J.val I.val ∧ J.val ∪ I.val = K.val) := fun hc =>
      h ⟨hc.1.symm, Finset.union_comm I.val J.val ▸ hc.2⟩
    rw [ite_eq_right h', ite_eq_right h, smul_zero]

theorem smoothWedge_assoc {n p q r : ℕ}
    (α : AllSobolevForm n p) (β : AllSobolevForm n q) (γ : AllSobolevForm n r) :
    smoothWedge n (p + q) r (smoothWedge n p q α β) γ =
      smoothFormCast (Nat.add_assoc p q r).symm
        (smoothWedge n p (q + r) α (smoothWedge n q r β γ)) := by
  funext K
  rw [smoothFormCast_apply, smoothWedge_apply, smoothWedge_apply]
  have hL : ∑ IJ : FormIdx n (p + q), ∑ L : FormIdx n r,
      (if Disjoint IJ.val L.val ∧ IJ.val ∪ L.val = K.val then
        wedgePairSign IJ.val L.val • allSobolevMul (smoothWedge n p q α β IJ) (γ L)
      else 0) =
      ∑ I : FormIdx n p, ∑ J : FormIdx n q, ∑ L : FormIdx n r,
        if Disjoint I.val J.val ∧ Disjoint (I.val ∪ J.val) L.val ∧
            (I.val ∪ J.val) ∪ L.val = K.val then
          (wedgePairSign I.val J.val * wedgePairSign (I.val ∪ J.val) L.val) •
            allSobolevMul (allSobolevMul (α I) (β J)) (γ L)
        else 0 := by
    have hstep : ∀ IJ : FormIdx n (p + q), ∑ L : FormIdx n r,
        (if Disjoint IJ.val L.val ∧ IJ.val ∪ L.val = K.val then
          wedgePairSign IJ.val L.val • allSobolevMul (smoothWedge n p q α β IJ) (γ L)
        else 0) =
        ∑ I : FormIdx n p, ∑ J : FormIdx n q, ∑ L : FormIdx n r,
          if Disjoint I.val J.val ∧ I.val ∪ J.val = IJ.val ∧
              Disjoint IJ.val L.val ∧ IJ.val ∪ L.val = K.val then
            (wedgePairSign I.val J.val * wedgePairSign IJ.val L.val) •
              allSobolevMul (allSobolevMul (α I) (β J)) (γ L)
          else 0 := fun IJ => by
      have hexp : ∀ L : FormIdx n r,
          (if Disjoint IJ.val L.val ∧ IJ.val ∪ L.val = K.val then
            wedgePairSign IJ.val L.val • allSobolevMul (smoothWedge n p q α β IJ) (γ L)
          else 0) =
          ∑ I : FormIdx n p, ∑ J : FormIdx n q,
            if Disjoint I.val J.val ∧ I.val ∪ J.val = IJ.val ∧
                Disjoint IJ.val L.val ∧ IJ.val ∪ L.val = K.val then
              (wedgePairSign I.val J.val * wedgePairSign IJ.val L.val) •
                allSobolevMul (allSobolevMul (α I) (β J)) (γ L)
            else 0 := fun L => by
        by_cases hL : Disjoint IJ.val L.val ∧ IJ.val ∪ L.val = K.val
        · rw [ite_eq_left hL, smoothWedge_apply]
          have hlin : allSobolevMul (∑ I : FormIdx n p, ∑ J : FormIdx n q,
              if Disjoint I.val J.val ∧ I.val ∪ J.val = IJ.val then
                wedgePairSign I.val J.val • allSobolevMul (α I) (β J) else 0) (γ L) =
              ∑ I : FormIdx n p, ∑ J : FormIdx n q,
                if Disjoint I.val J.val ∧ I.val ∪ J.val = IJ.val then
                  wedgePairSign I.val J.val • allSobolevMul (allSobolevMul (α I) (β J)) (γ L)
                else 0 := by
            have h1 := LinearMap.congr_fun
              (map_sum (allSobolevMulLM n) (fun I : FormIdx n p =>
                ∑ J : FormIdx n q, if Disjoint I.val J.val ∧ I.val ∪ J.val = IJ.val then
                  wedgePairSign I.val J.val • allSobolevMul (α I) (β J) else 0) Finset.univ) (γ L)
            rw [LinearMap.sum_apply] at h1
            change (allSobolevMulLM n _) (γ L) = _
            rw [h1]
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [map_sum, LinearMap.sum_apply]
            refine Finset.sum_congr rfl fun J _ => ?_
            split_ifs with h
            · simp [allSobolevMulLM]
            · exact LinearMap.congr_fun (allSobolevMulLM n).map_zero (γ L)
          rw [hlin, Finset.smul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          by_cases hIJ : Disjoint I.val J.val ∧ I.val ∪ J.val = IJ.val
          · rw [ite_eq_left hIJ, ite_eq_left ⟨hIJ.1, hIJ.2, hL.1, hL.2⟩, smul_smul, mul_comm]
          · rw [ite_eq_right hIJ, ite_eq_right (fun hc => hIJ ⟨hc.1, hc.2.1⟩), smul_zero]
        · rw [ite_eq_right hL]
          exact (Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ =>
            ite_eq_right fun hc => hL ⟨hc.2.2.1, hc.2.2.2⟩).symm
      rw [Finset.sum_congr rfl fun L _ => hexp L, Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun IJ _ => hstep IJ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases h : Disjoint I.val J.val ∧ Disjoint (I.val ∪ J.val) L.val ∧
        (I.val ∪ J.val) ∪ L.val = K.val
    · rw [ite_eq_left h, Finset.sum_eq_single (unionIdx I J h.1)]
      · exact ite_eq_left ⟨h.1, rfl, h.2.1, h.2.2⟩
      · intro IJ _ hne
        exact ite_eq_right fun hc => hne (Subtype.ext hc.2.1.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun IJ _ => ite_eq_right fun hc => h ?_
      exact ⟨hc.1, hc.2.1 ▸ hc.2.2.1, hc.2.1 ▸ hc.2.2.2⟩
  have hR : ∑ I : FormIdx n p, ∑ JL : FormIdx n (q + r),
      (if Disjoint I.val JL.val ∧ I.val ∪ JL.val = K.val then
        wedgePairSign I.val JL.val • allSobolevMul (α I) (smoothWedge n q r β γ JL)
      else 0) =
      ∑ I : FormIdx n p, ∑ J : FormIdx n q, ∑ L : FormIdx n r,
        if Disjoint J.val L.val ∧ Disjoint I.val (J.val ∪ L.val) ∧
            I.val ∪ (J.val ∪ L.val) = K.val then
          (wedgePairSign J.val L.val * wedgePairSign I.val (J.val ∪ L.val)) •
            allSobolevMul (α I) (allSobolevMul (β J) (γ L))
        else 0 := by
    refine Finset.sum_congr rfl fun I _ => ?_
    have hexp : ∀ JL : FormIdx n (q + r),
        (if Disjoint I.val JL.val ∧ I.val ∪ JL.val = K.val then
          wedgePairSign I.val JL.val • allSobolevMul (α I) (smoothWedge n q r β γ JL)
        else 0) =
        ∑ J : FormIdx n q, ∑ L : FormIdx n r,
          if Disjoint J.val L.val ∧ J.val ∪ L.val = JL.val ∧
              Disjoint I.val JL.val ∧ I.val ∪ JL.val = K.val then
            (wedgePairSign J.val L.val * wedgePairSign I.val JL.val) •
              allSobolevMul (α I) (allSobolevMul (β J) (γ L))
          else 0 := fun JL => by
      by_cases hI : Disjoint I.val JL.val ∧ I.val ∪ JL.val = K.val
      · rw [ite_eq_left hI, smoothWedge_apply]
        have hlin : allSobolevMul (α I) (∑ J : FormIdx n q, ∑ L : FormIdx n r,
            if Disjoint J.val L.val ∧ J.val ∪ L.val = JL.val then
              wedgePairSign J.val L.val • allSobolevMul (β J) (γ L) else 0) =
            ∑ J : FormIdx n q, ∑ L : FormIdx n r,
              if Disjoint J.val L.val ∧ J.val ∪ L.val = JL.val then
                wedgePairSign J.val L.val • allSobolevMul (α I) (allSobolevMul (β J) (γ L))
              else 0 := by
          change allSobolevMulLM n (α I) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          split_ifs with h
          · exact (allSobolevMulLM n (α I)).map_smul _ _
          · exact (allSobolevMulLM n (α I)).map_zero
        rw [hlin, Finset.smul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun L _ => ?_
        by_cases hJL : Disjoint J.val L.val ∧ J.val ∪ L.val = JL.val
        · rw [ite_eq_left hJL, ite_eq_left ⟨hJL.1, hJL.2, hI.1, hI.2⟩, smul_smul, mul_comm]
        · rw [ite_eq_right hJL, ite_eq_right (fun hc => hJL ⟨hc.1, hc.2.1⟩), smul_zero]
      · rw [ite_eq_right hI]
        exact (Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun L _ =>
          ite_eq_right fun hc => hI ⟨hc.2.2.1, hc.2.2.2⟩).symm
    rw [Finset.sum_congr rfl fun JL _ => hexp JL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases h : Disjoint J.val L.val ∧ Disjoint I.val (J.val ∪ L.val) ∧
        I.val ∪ (J.val ∪ L.val) = K.val
    · rw [ite_eq_left h, Finset.sum_eq_single (unionIdx J L h.1)]
      · exact ite_eq_left ⟨h.1, rfl, h.2.1, h.2.2⟩
      · intro JL _ hne
        exact ite_eq_right fun hc => hne (Subtype.ext hc.2.1.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun JL _ => ite_eq_right fun hc => h ?_
      exact ⟨hc.1, hc.2.1 ▸ hc.2.2.1, hc.2.1 ▸ hc.2.2.2⟩
  rw [hL, hR]
  refine Finset.sum_congr rfl fun I _ =>
    Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
  have hiff : (Disjoint I.val J.val ∧ Disjoint (I.val ∪ J.val) L.val ∧
      (I.val ∪ J.val) ∪ L.val = K.val) ↔
      (Disjoint J.val L.val ∧ Disjoint I.val (J.val ∪ L.val) ∧
      I.val ∪ (J.val ∪ L.val) = K.val) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.union_assoc]
    tauto
  by_cases h : Disjoint I.val J.val ∧ Disjoint (I.val ∪ J.val) L.val ∧
      (I.val ∪ J.val) ∪ L.val = K.val
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h),
      wedgePairSign_assoc h.1 (Finset.disjoint_union_left.mp h.2.1).2,
      allSobolevMul_assoc]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mpr hc))]

theorem smoothD_eq_partialDeriv {n k : ℕ} (ω : AllSobolevForm n k) (J : FormIdx n (k + 1)) :
    smoothD n k ω J =
      ∑ j : Fin n, if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) • allSobolevPartialDeriv n j (ω (eraseIdx J j hj))
      else 0 := by
  ext s m
  change (∑ j : Fin n, if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) •
        partialDeriv n j s (s + 1) (by linarith) ((ω (eraseIdx J j hj)).atLevel (s + 1))
    else 0 : SobolevScalar n s).coeff m =
    ((∑ j : Fin n, if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) • allSobolevPartialDeriv n j (ω (eraseIdx J j hj))
    else 0 : AllSobolev n).atLevel s).coeff m
  have hsum_eval : ∀ (f : Fin n → AllSobolev n),
      (∑ j : Fin n, f j).atLevel s = ∑ j : Fin n, (f j).atLevel s := fun f => by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => rfl
    | cons a s' ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  rw [hsum_eval, scalarSumCoeff, scalarSumCoeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff]
    rfl
  · rw [dite_eq_right hj, dite_eq_right hj]
    rfl

/-- **Graded Leibniz rule** on smooth periodic forms `AllSobolevForm`. -/
theorem smoothD_smoothWedge {n p q : ℕ} (α : AllSobolevForm n p) (β : AllSobolevForm n q) :
    smoothD n (p + q) (smoothWedge n p q α β) =
      smoothFormCast (by omega : (p + 1) + q = p + q + 1)
        (smoothWedge n (p + 1) q (smoothD n p α) β)
        + (-1 : ℝ) ^ p • smoothFormCast (by omega : p + (q + 1) = p + q + 1)
            (smoothWedge n p (q + 1) α (smoothD n q β)) := by
  funext K
  rw [Pi.add_apply, Pi.smul_apply, smoothFormCast_apply, smoothFormCast_apply,
    smoothD_eq_partialDeriv]
  have hLHS : ∑ j : Fin n,
      (if hj : j ∈ K.val then
        wedgeSign j (K.val.erase j) •
          allSobolevPartialDeriv n j (smoothWedge n p q α β (eraseIdx K j hj))
      else 0) =
      ∑ j : Fin n, ∑ I : FormIdx n p, ∑ J : FormIdx n q,
        (if Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧ insert j (I.val ∪ J.val) = K.val then
          (wedgeSign j (I.val ∪ J.val) * wedgePairSign I.val J.val) •
            allSobolevMul (allSobolevPartialDeriv n j (α I)) (β J)
        else 0) +
      ∑ j : Fin n, ∑ I : FormIdx n p, ∑ J : FormIdx n q,
        (if Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧ insert j (I.val ∪ J.val) = K.val then
          (wedgeSign j (I.val ∪ J.val) * wedgePairSign I.val J.val) •
            allSobolevMul (α I) (allSobolevPartialDeriv n j (β J))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ K.val
    · rw [dite_eq_left hj, smoothWedge_apply, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      by_cases hIJ : Disjoint I.val J.val ∧ I.val ∪ J.val = K.val.erase j
      · have hjI : j ∉ I.val := fun hm =>
          Finset.notMem_erase j K.val (hIJ.2 ▸ Finset.mem_union_left _ hm)
        have hjJ : j ∉ J.val := fun hm =>
          Finset.notMem_erase j K.val (hIJ.2 ▸ Finset.mem_union_right _ hm)
        have hins : insert j (I.val ∪ J.val) = K.val := by
          rw [hIJ.2, Finset.insert_erase hj]
        rw [eraseIdx_val, ite_eq_left hIJ, ite_eq_left ⟨hIJ.1, hjI, hjJ, hins⟩,
          ite_eq_left ⟨hIJ.1, hjI, hjJ, hins⟩,
          map_smul, allSobolevPartialDeriv_mul, hIJ.2.symm, smul_smul, smul_add]
      · have hnot : ¬(Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧
            insert j (I.val ∪ J.val) = K.val) := fun ⟨hd, hjI, hjJ, hins⟩ =>
          hIJ ⟨hd, by
            have := congrArg (fun S => S.erase j) hins
            have hnotmem : j ∉ I.val ∪ J.val := by simp [hjI, hjJ]
            simpa [Finset.erase_insert hnotmem] using this⟩
        rw [eraseIdx_val, ite_eq_right hIJ, map_zero, smul_zero, ite_eq_right hnot,
          ite_eq_right hnot, add_zero]
    · rw [dite_eq_right hj]
      have hz1 : ∑ I : FormIdx n p, ∑ J : FormIdx n q,
            (if Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧
                insert j (I.val ∪ J.val) = K.val then
              (wedgeSign j (I.val ∪ J.val) * wedgePairSign I.val J.val) •
                allSobolevMul (allSobolevPartialDeriv n j (α I)) (β J)
            else 0) = 0 :=
        Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ =>
          ite_eq_right fun hc => hj (by rw [← hc.2.2.2]; exact Finset.mem_insert_self _ _)
      have hz2 : ∑ I : FormIdx n p, ∑ J : FormIdx n q,
            (if Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧
                insert j (I.val ∪ J.val) = K.val then
              (wedgeSign j (I.val ∪ J.val) * wedgePairSign I.val J.val) •
                allSobolevMul (α I) (allSobolevPartialDeriv n j (β J))
            else 0) = 0 :=
        Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ =>
          ite_eq_right fun hc => hj (by rw [← hc.2.2.2]; exact Finset.mem_insert_self _ _)
      rw [hz1, hz2, add_zero]
  have hT1 : smoothWedge n (p + 1) q (smoothD n p α) β
      ⟨K.val, (by omega : (p + 1) + q = p + q + 1).symm ▸ K.prop⟩ =
      ∑ j : Fin n, ∑ I : FormIdx n p, ∑ J : FormIdx n q,
        (if Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧ insert j (I.val ∪ J.val) = K.val then
          (wedgeSign j (I.val ∪ J.val) * wedgePairSign I.val J.val) •
            allSobolevMul (allSobolevPartialDeriv n j (α I)) (β J)
        else 0) := by
    rw [smoothWedge_apply]
    have hstep : ∀ I' : FormIdx n (p + 1), ∑ J : FormIdx n q,
        (if Disjoint I'.val J.val ∧ I'.val ∪ J.val = K.val then
          wedgePairSign I'.val J.val • allSobolevMul (smoothD n p α I') (β J) else 0) =
        ∑ j : Fin n, ∑ J : FormIdx n q,
          if hj : j ∈ I'.val then
            if Disjoint I'.val J.val ∧ I'.val ∪ J.val = K.val then
              (wedgeSign j (I'.val.erase j) * wedgePairSign I'.val J.val) •
                allSobolevMul (allSobolevPartialDeriv n j (α (eraseIdx I' j hj))) (β J)
            else 0
          else 0 := fun I' => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      by_cases h : Disjoint I'.val J.val ∧ I'.val ∪ J.val = K.val
      · rw [ite_eq_left h, smoothD_eq_partialDeriv]
        have hlin : allSobolevMul (∑ j : Fin n, if hj : j ∈ I'.val then
            wedgeSign j (I'.val.erase j) • allSobolevPartialDeriv n j (α (eraseIdx I' j hj))
          else 0) (β J) =
            ∑ j : Fin n, if hj : j ∈ I'.val then
              wedgeSign j (I'.val.erase j) •
                allSobolevMul (allSobolevPartialDeriv n j (α (eraseIdx I' j hj))) (β J)
            else 0 := by
          have h1 := LinearMap.congr_fun
            (map_sum (allSobolevMulLM n) (fun j : Fin n => if hj : j ∈ I'.val then
              wedgeSign j (I'.val.erase j) • allSobolevPartialDeriv n j (α (eraseIdx I' j hj))
            else 0) Finset.univ) (β J)
          rw [LinearMap.sum_apply] at h1
          change (allSobolevMulLM n _) (β J) = _
          rw [h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ I'.val
          · rw [dite_eq_left hj, dite_eq_left hj]
            simp [allSobolevMulLM]
          · rw [dite_eq_right hj, dite_eq_right hj]
            exact LinearMap.congr_fun (allSobolevMulLM n).map_zero (β J)
        rw [hlin, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ I'.val
        · rw [dite_eq_left hj, dite_eq_left hj, ite_eq_left h, smul_smul, mul_comm]
        · simp [hj]
      · rw [ite_eq_right h]
        exact (Finset.sum_eq_zero fun j _ => by split_ifs <;> simp_all).symm
    rw [Finset.sum_congr rfl fun I' _ => hstep I', Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    symm
    have hbij : ∀ I : FormIdx n p,
        (if Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧ insert j (I.val ∪ J.val) = K.val then
          (wedgeSign j (I.val ∪ J.val) * wedgePairSign I.val J.val) •
            allSobolevMul (allSobolevPartialDeriv n j (α I)) (β J)
        else 0) =
        ∑ I' : FormIdx n (p + 1),
          if hj : j ∈ I'.val then
            if I'.val.erase j = I.val ∧ Disjoint I'.val J.val ∧ I'.val ∪ J.val = K.val then
              (wedgeSign j (I'.val.erase j) * wedgePairSign I'.val J.val) •
                allSobolevMul (allSobolevPartialDeriv n j (α (eraseIdx I' j hj))) (β J)
            else 0
          else 0 := fun I => by
      by_cases h : Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧ insert j (I.val ∪ J.val) = K.val
      · rw [ite_eq_left h, Finset.sum_eq_single (insertIdx I j h.2.1)]
        · have hj' : j ∈ (insertIdx I j h.2.1).val := Finset.mem_insert_self j I.val
          have hd' : Disjoint (insertIdx I j h.2.1).val J.val :=
            Finset.disjoint_insert_left.mpr ⟨h.2.2.1, h.1⟩
          have hu' : (insertIdx I j h.2.1).val ∪ J.val = K.val := by
            change insert j I.val ∪ J.val = K.val
            rw [Finset.insert_union, h.2.2.2]
          rw [dite_eq_left hj', ite_eq_left ⟨Finset.erase_insert h.2.1, hd', hu'⟩,
            eraseIdx_insertIdx, insertIdx_val, Finset.erase_insert h.2.1,
            wedgePairSign_insert_left_leibniz h.2.1 h.1]
        · intro I' _ hne
          by_cases hj' : j ∈ I'.val
          · rw [dite_eq_left hj']
            refine ite_eq_right fun hc => hne (Subtype.ext ?_)
            change I'.val = insert j I.val
            rw [← hc.1, Finset.insert_erase hj']
          · rw [dite_eq_right hj']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right h]
        refine (Finset.sum_eq_zero fun I' _ => ?_).symm
        by_cases hj' : j ∈ I'.val
        · rw [dite_eq_left hj']
          refine ite_eq_right fun ⟨her, hd', hu'⟩ => h ?_
          have hdisj : Disjoint I.val J.val :=
            her ▸ hd'.mono_left (Finset.erase_subset j I'.val)
          have hjI : j ∉ I.val := her ▸ Finset.notMem_erase j I'.val
          have hjJ : j ∉ J.val := fun hm => Finset.disjoint_left.mp hd' hj' hm
          have hins : insert j (I.val ∪ J.val) = K.val := by
            rw [← her, ← Finset.insert_union, Finset.insert_erase hj', hu']
          exact ⟨hdisj, hjI, hjJ, hins⟩
        · rw [dite_eq_right hj']
    rw [Finset.sum_congr rfl fun I _ => hbij I, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I' _ => ?_
    by_cases hj' : j ∈ I'.val
    · rw [dite_eq_left hj', Finset.sum_eq_single (eraseIdx I' j hj')]
      · by_cases h : Disjoint I'.val J.val ∧ I'.val ∪ J.val = K.val
        · rw [ite_eq_left h, dite_eq_left hj',
            ite_eq_left (⟨rfl, h.1, h.2⟩ : (I'.val.erase j) = (eraseIdx I' j hj').val ∧
              Disjoint I'.val J.val ∧ I'.val ∪ J.val = K.val)]
        · rw [ite_eq_right h, dite_eq_left hj',
            ite_eq_right (fun hc : (I'.val.erase j) = (eraseIdx I' j hj').val ∧
              Disjoint I'.val J.val ∧ I'.val ∪ J.val = K.val => h ⟨hc.2.1, hc.2.2⟩)]
      · intro I _ hne
        rw [dite_eq_left hj']
        exact ite_eq_right fun hc => hne (Subtype.ext hc.1.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hj']; exact Finset.sum_eq_zero fun _ _ => dite_eq_right hj'
  let K₂ : FormIdx n (p + (q + 1)) := ⟨K.val, by
    have hc : K.val.card = p + q + 1 := K.prop
    change K.val.card = p + (q + 1); omega⟩
  have hT2 : (-1 : ℝ) ^ p • smoothWedge n p (q + 1) α (smoothD n q β) K₂ =
      ∑ j : Fin n, ∑ I : FormIdx n p, ∑ J : FormIdx n q,
        (if Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧ insert j (I.val ∪ J.val) = K.val then
          (wedgeSign j (I.val ∪ J.val) * wedgePairSign I.val J.val) •
            allSobolevMul (α I) (allSobolevPartialDeriv n j (β J))
        else 0) := by
    rw [smoothWedge_apply, Finset.smul_sum]
    have hstep : ∀ I : FormIdx n p, (-1 : ℝ) ^ p • ∑ J' : FormIdx n (q + 1),
        (if Disjoint I.val J'.val ∧ I.val ∪ J'.val = K.val then
          wedgePairSign I.val J'.val • allSobolevMul (α I) (smoothD n q β J') else 0) =
        ∑ j : Fin n, ∑ J' : FormIdx n (q + 1),
          if hj : j ∈ J'.val then
            if Disjoint I.val J'.val ∧ I.val ∪ J'.val = K.val then
              ((-1 : ℝ) ^ p * (wedgeSign j (J'.val.erase j) * wedgePairSign I.val J'.val)) •
                allSobolevMul (α I) (allSobolevPartialDeriv n j (β (eraseIdx J' j hj)))
            else 0
          else 0 := fun I => by
      rw [Finset.smul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun J' _ => ?_
      by_cases h : Disjoint I.val J'.val ∧ I.val ∪ J'.val = K.val
      · rw [ite_eq_left h, smoothD_eq_partialDeriv]
        have hlin : allSobolevMul (α I) (∑ j : Fin n, if hj : j ∈ J'.val then
            wedgeSign j (J'.val.erase j) • allSobolevPartialDeriv n j (β (eraseIdx J' j hj))
          else 0) =
            ∑ j : Fin n, if hj : j ∈ J'.val then
              wedgeSign j (J'.val.erase j) •
                allSobolevMul (α I) (allSobolevPartialDeriv n j (β (eraseIdx J' j hj)))
            else 0 := by
          change allSobolevMulLM n (α I) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ J'.val
          · rw [dite_eq_left hj, dite_eq_left hj]
            exact (allSobolevMulLM n (α I)).map_smul _ _
          · rw [dite_eq_right hj, dite_eq_right hj]
            exact (allSobolevMulLM n (α I)).map_zero
        rw [hlin, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ J'.val
        · rw [dite_eq_left hj, dite_eq_left hj, ite_eq_left h, smul_smul, smul_smul]
          congr 1; ring
        · simp [hj]
      · rw [ite_eq_right h, smul_zero]
        exact (Finset.sum_eq_zero fun j _ => by split_ifs <;> simp_all).symm
    rw [Finset.sum_congr rfl fun I _ => hstep I, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    symm
    have hbij : ∀ J : FormIdx n q,
        (if Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧ insert j (I.val ∪ J.val) = K.val then
          (wedgeSign j (I.val ∪ J.val) * wedgePairSign I.val J.val) •
            allSobolevMul (α I) (allSobolevPartialDeriv n j (β J))
        else 0) =
        ∑ J' : FormIdx n (q + 1),
          if hj : j ∈ J'.val then
            if J'.val.erase j = J.val ∧ Disjoint I.val J'.val ∧ I.val ∪ J'.val = K.val then
              ((-1 : ℝ) ^ p * (wedgeSign j (J'.val.erase j) * wedgePairSign I.val J'.val)) •
                allSobolevMul (α I) (allSobolevPartialDeriv n j (β (eraseIdx J' j hj)))
            else 0
          else 0 := fun J => by
      by_cases h : Disjoint I.val J.val ∧ j ∉ I.val ∧ j ∉ J.val ∧ insert j (I.val ∪ J.val) = K.val
      · rw [ite_eq_left h, Finset.sum_eq_single (insertIdx J j h.2.2.1)]
        · have hj' : j ∈ (insertIdx J j h.2.2.1).val := Finset.mem_insert_self j J.val
          have hd' : Disjoint I.val (insertIdx J j h.2.2.1).val :=
            Finset.disjoint_insert_right.mpr ⟨h.2.1, h.1⟩
          have hu' : I.val ∪ (insertIdx J j h.2.2.1).val = K.val := by
            change I.val ∪ insert j J.val = K.val
            rw [Finset.union_insert, h.2.2.2]
          rw [dite_eq_left hj', ite_eq_left ⟨Finset.erase_insert h.2.2.1, hd', hu'⟩,
            eraseIdx_insertIdx, insertIdx_val, Finset.erase_insert h.2.2.1]
          have hcard : I.val.card = p := I.prop
          have hsign := wedgePairSign_insert_right_leibniz h.2.1 h.2.2.1 h.1
          rw [hcard] at hsign
          rw [hsign]
        · intro J' _ hne
          by_cases hj' : j ∈ J'.val
          · rw [dite_eq_left hj']
            refine ite_eq_right fun hc => hne (Subtype.ext ?_)
            change J'.val = insert j J.val
            rw [← hc.1, Finset.insert_erase hj']
          · rw [dite_eq_right hj']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right h]
        refine (Finset.sum_eq_zero fun J' _ => ?_).symm
        by_cases hj' : j ∈ J'.val
        · rw [dite_eq_left hj']
          refine ite_eq_right fun ⟨her, hd', hu'⟩ => h ?_
          have hdisj : Disjoint I.val J.val :=
            her ▸ hd'.mono_right (Finset.erase_subset j J'.val)
          have hjJ : j ∉ J.val := her ▸ Finset.notMem_erase j J'.val
          have hjI : j ∉ I.val := fun hm => Finset.disjoint_left.mp hd' hm hj'
          have hins : insert j (I.val ∪ J.val) = K.val := by
            rw [← her, ← Finset.union_insert, Finset.insert_erase hj', hu']
          exact ⟨hdisj, hjI, hjJ, hins⟩
        · rw [dite_eq_right hj']
    rw [Finset.sum_congr rfl fun J _ => hbij J, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases hj' : j ∈ J'.val
    · rw [dite_eq_left hj', Finset.sum_eq_single (eraseIdx J' j hj')]
      · by_cases h : Disjoint I.val J'.val ∧ I.val ∪ J'.val = K.val
        · rw [ite_eq_left h, dite_eq_left hj',
            ite_eq_left (⟨rfl, h.1, h.2⟩ : (J'.val.erase j) = (eraseIdx J' j hj').val ∧
              Disjoint I.val J'.val ∧ I.val ∪ J'.val = K.val)]
        · rw [ite_eq_right h, dite_eq_left hj',
            ite_eq_right (fun hc : (J'.val.erase j) = (eraseIdx J' j hj').val ∧
              Disjoint I.val J'.val ∧ I.val ∪ J'.val = K.val => h ⟨hc.2.1, hc.2.2⟩)]
      · intro J _ hne
        rw [dite_eq_left hj']
        exact ite_eq_right fun hc => hne (Subtype.ext hc.1.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hj']; exact Finset.sum_eq_zero fun _ _ => dite_eq_right hj'
  rw [hLHS, hT1, hT2]

/-- If `ω` is closed (`dω = 0`), then `d(ω ∧ α) = (-1)^p ω ∧ dα`. -/
theorem smoothD_smoothWedge_closed_left {n p q : ℕ} {ω : AllSobolevForm n p}
    (hω : smoothD n p ω = 0) (α : AllSobolevForm n q) :
    smoothD n (p + q) (smoothWedge n p q ω α) =
      (-1 : ℝ) ^ p • smoothFormCast (by omega : p + (q + 1) = p + q + 1)
        (smoothWedge n p (q + 1) ω (smoothD n q α)) := by
  rw [smoothD_smoothWedge, hω, map_zero, LinearMap.zero_apply, map_zero, zero_add]

/-- A closed smooth `2`-form commutes strictly with `d` under wedging (`[d, L] = 0`). -/
theorem smoothD_smoothWedge_closed_two_left {n q : ℕ} {ω : AllSobolevForm n 2}
    (hω : smoothD n 2 ω = 0) (α : AllSobolevForm n q) :
    smoothD n (2 + q) (smoothWedge n 2 q ω α) =
      smoothFormCast (by omega : 2 + (q + 1) = 2 + q + 1)
        (smoothWedge n 2 (q + 1) ω (smoothD n q α)) := by
  rw [smoothD_smoothWedge_closed_left hω α]
  norm_num

end BotgeAnalysis2Lean.Flat
