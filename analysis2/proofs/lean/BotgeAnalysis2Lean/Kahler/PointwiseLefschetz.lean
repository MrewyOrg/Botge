/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.ComplexHodgeStar
public import BotgeAnalysis2Lean.Kahler.SL2Lefschetz

/-!
# Standard Kähler form and pointwise Lefschetz `𝔰𝔩₂(ℂ)` algebra on `ℂᵐ`

Extends `Kahler.ComplexHodgeStar` with:

* `kahlerForm0 m : ExtForm (2 * m) 2` (`ω₀ = ∑_a dx_a ∧ dy_a`) and Lefschetz operators
  `lefschetzOpReal`, `lefschetzOp`, `dualLefschetzOp`.
* Equivalence with `ω₀ ∧ ·` and with `(i/2) ∑_a dz_a ∧ dz̄_a ∧ ·`, and `(p, q)`-bidegree shift
  properties (`lefschetzOp` has bidegree `(1, 1)`, `dualLefschetzOp` has bidegree `(-1, -1)`).
* Exact pointwise `𝔰𝔩₂(ℂ)` commutator relations `[Λ, L] = (m - k) id` (`pointwiseSL2Rep m`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part A: Standard Kähler form and Lefschetz operators -/

/-- The 2-index `{x_a, y_a} ∈ FormIdx (2 * m) 2`. -/
def pairFormIdx {m : ℕ} (a : Fin m) : FormIdx (2 * m) 2 :=
  ⟨{xIdx a, yIdx a}, by
    change ({xIdx a, yIdx a} : Finset (Fin (2 * m))).card = 2
    rw [Finset.card_pair (xIdx_ne_yIdx a a)]⟩

/-- Standard Euclidean Kähler form `ω₀ = ∑_a dx_a ∧ dy_a ∈ ExtForm (2 * m) 2`. -/
def kahlerForm0 (m : ℕ) : ExtForm (2 * m) 2 :=
  ∑ a : Fin m, extBasis (2 * m) 2 (pairFormIdx a)

/-- Complexified standard Kähler form `ω₀ ∈ CExtForm m 2`. -/
def cKahlerForm0 (m : ℕ) : CExtForm m 2 :=
  Complexify.ofReal (kahlerForm0 m)

/-- Real Lefschetz operator `L = ∑_a (dx_a ∧ dy_a ∧ ·)` on `ExtForm (2 * m) k`. -/
def lefschetzOpReal (m k : ℕ) : ExtForm (2 * m) k →L[ℝ] ExtForm (2 * m) (k + 2) :=
  ∑ a : Fin m, (wedgeUnit (2 * m) (k + 1) (xIdx a)).comp (wedgeUnit (2 * m) k (yIdx a))

/-- `lefschetzOpReal m k` equals left exterior multiplication by `kahlerForm0 m`. -/
theorem lefschetzOpReal_eq_wedge (m k : ℕ) (α : ExtForm (2 * m) k) :
    lefschetzOpReal m k α =
      extFormCast (Nat.add_comm 2 k) (wedgeForm (2 * m) 2 k (kahlerForm0 m) α) := by
  simp only [lefschetzOpReal, kahlerForm0, sum_apply,
    comp_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [← (extBasis (2 * m) k).sum_repr α]
  conv_rhs => rw [← (extBasis (2 * m) k).sum_repr α]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun I _ => congrArg _ ?_
  rw [wedgeForm_basis, wedgeUnit_basis]
  by_cases hy : yIdx a ∉ I.val
  · rw [dite_eq_left hy, map_smul, wedgeUnit_basis]
    by_cases hx : xIdx a ∉ I.val
    · have hx' : xIdx a ∉ (insertIdx I (yIdx a) hy).val := by
        change xIdx a ∉ insert (yIdx a) I.val
        simp [xIdx_ne_yIdx a a, hx]
      have hd : Disjoint (pairFormIdx a).val I.val := by
        change Disjoint {xIdx a, yIdx a} I.val
        rw [Finset.disjoint_left]
        intro j hj hI
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> contradiction
      rw [dite_eq_left hx', dite_eq_left hd, smul_smul, map_smul, extFormCast_basis]
      have hsign : wedgeSign (yIdx a) I.val * wedgeSign (xIdx a) (insert (yIdx a) I.val) =
          wedgePairSign (pairFormIdx a).val I.val := by
        have h1 : wedgeSign (xIdx a) (insert (yIdx a) I.val) = wedgeSign (xIdx a) I.val :=
          wedgeSign_insert_of_not_lt (not_lt.mpr (xIdx_lt_yIdx a).le)
        rw [h1, wedgeSign, wedgeSign, wedgePairSign, ← pow_add, add_comm]
        congr 1
        change (I.val.filter (· < xIdx a)).card + (I.val.filter (· < yIdx a)).card =
          shuffleInv {xIdx a, yIdx a} I.val
        rw [shuffleInv, Finset.sum_pair (xIdx_ne_yIdx a a)]
      rw [show (insertIdx I (yIdx a) hy).val = insert (yIdx a) I.val from rfl, hsign]
      congr 2
      apply Subtype.ext
      change insert (xIdx a) (insert (yIdx a) I.val) = {xIdx a, yIdx a} ∪ I.val
      ext j; simp
    · have hx' : ¬(xIdx a ∉ (insertIdx I (yIdx a) hy).val) := by
        change ¬(xIdx a ∉ insert (yIdx a) I.val)
        push Not; exact Finset.mem_insert_of_mem (not_not.mp hx)
      have hd : ¬Disjoint (pairFormIdx a).val I.val := fun h =>
        hx (fun hmem => Finset.disjoint_left.mp h (by simp [pairFormIdx]) hmem)
      rw [dite_eq_right hx', dite_eq_right hd, smul_zero, map_zero]
  · have hd : ¬Disjoint (pairFormIdx a).val I.val := fun h =>
      hy (fun hmem => Finset.disjoint_left.mp h (by simp [pairFormIdx]) hmem)
    rw [dite_eq_right hy, dite_eq_right hd, map_zero, map_zero]

/-- Complex Lefschetz operator `L = ω₀ ∧ · : CExtForm m k →L[ℂ] CExtForm m (k + 2)`. -/
def lefschetzOp (m k : ℕ) : CExtForm m k →L[ℂ] CExtForm m (k + 2) :=
  Complexify.mapCLM (lefschetzOpReal m k)

/-- Dual Lefschetz operator `Λ = L* : CExtForm m (k + 2) →L[ℂ] CExtForm m k`. -/
def dualLefschetzOp (m k : ℕ) : CExtForm m (k + 2) →L[ℂ] CExtForm m k :=
  (lefschetzOp m k).adjoint

theorem lefschetzOp_eq_sum (m k : ℕ) :
    lefschetzOp m k =
      ∑ a : Fin m, (cWedgeUnit m (k + 1) (xIdx a)).comp (cWedgeUnit m k (yIdx a)) := by
  refine ContinuousLinearMap.ext fun x => Complexify.ext ?_ ?_
  · rw [sum_apply, complexify_re_sum]
    change (lefschetzOpReal m k) x.re = _
    rw [lefschetzOpReal, sum_apply]; rfl
  · rw [sum_apply, complexify_im_sum]
    change (lefschetzOpReal m k) x.im = _
    rw [lefschetzOpReal, sum_apply]; rfl

theorem dualLefschetzOp_eq_sum (m k : ℕ) :
    dualLefschetzOp m k =
      ∑ a : Fin m, (cInteriorUnit m k (yIdx a)).comp (cInteriorUnit m (k + 1) (xIdx a)) := by
  rw [dualLefschetzOp, lefschetzOp_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ContinuousLinearMap.adjoint_comp, cWedgeUnit_adjoint, cWedgeUnit_adjoint]

theorem lefschetzOp_eq_holo (m k : ℕ) :
    lefschetzOp m k =
      (Complex.I / 2 : ℂ) • ∑ a : Fin m, (dzOp m (k + 1) a).comp (dzbarOp m k a) := by
  rw [lefschetzOp_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine ContinuousLinearMap.ext fun α => ?_
  simp only [comp_apply, smul_apply, dzOp, dzbarOp,
    add_apply, sub_apply, map_sub, map_smul,
    smul_add, smul_sub, smul_smul]
  have hxx : cWedgeUnit m (k + 1) (xIdx a) (cWedgeUnit m k (xIdx a) α) = 0 := by
    have h := cWedgeUnit_anticomm m k (xIdx a) (xIdx a) α
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have hyy : cWedgeUnit m (k + 1) (yIdx a) (cWedgeUnit m k (yIdx a) α) = 0 := by
    have h := cWedgeUnit_anticomm m k (yIdx a) (yIdx a) α
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have hyx : cWedgeUnit m (k + 1) (yIdx a) (cWedgeUnit m k (xIdx a) α) =
      -cWedgeUnit m (k + 1) (xIdx a) (cWedgeUnit m k (yIdx a) α) :=
    eq_neg_of_add_eq_zero_right (cWedgeUnit_anticomm m k (xIdx a) (yIdx a) α)
  rw [hxx, hyy, hyx]
  set v := cWedgeUnit m (k + 1) (xIdx a) (cWedgeUnit m k (yIdx a) α)
  simp only [smul_zero, add_zero, zero_add, smul_neg]
  rw [← neg_smul, ← sub_smul]
  have hcoef : -(Complex.I / 2 * Complex.I) - Complex.I / 2 * Complex.I = 1 := by
    ring_nf; simp [Complex.I_sq]
  rw [hcoef, one_smul]

theorem dualLefschetzOp_eq_holo (m k : ℕ) :
    dualLefschetzOp m k =
      (-Complex.I / 2 : ℂ) • ∑ a : Fin m, (dzbarAdjoint m k a).comp (dzAdjoint m (k + 1) a) := by
  rw [dualLefschetzOp, lefschetzOp_eq_holo, ContinuousLinearMap.adjoint.map_smulₛₗ,
    map_sum]
  have hconj : starRingEnd ℂ (Complex.I / 2 : ℂ) = (-Complex.I / 2 : ℂ) := by
    simp [map_div₀, Complex.conj_I, map_ofNat]
  change (starRingEnd ℂ (Complex.I / 2 : ℂ)) • _ = _
  rw [hconj]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ContinuousLinearMap.adjoint_comp, dzOp_adjoint, dzbarOp_adjoint]

/-! ### Part B: Action on `holoBasisVec` and pointwise `𝔰𝔩₂(ℂ)` relations -/

/-- Exact coordinate action of `L` on `holoBasisVec`: maps `a ∉ P ∪ Q` to `a ∈ P ∩ Q` with
coefficient `+i`. -/
theorem lefschetzOp_holoBasisVec (m p q : ℕ) (P : FormIdx m p) (Q : FormIdx m q) :
    lefschetzOp m (p + q) (holoBasisVec m p q P Q) =
      ∑ a : Fin m,
        if ha : a ∉ P.val ∧ a ∉ Q.val then
          Complex.I • cExtFormCast (show (p + 1) + (q + 1) = (p + q) + 2 by omega)
            (holoBasisVec m (p + 1) (q + 1) (insertIdx P a ha.1) (insertIdx Q a ha.2))
        else 0 := by
  rw [lefschetzOp_eq_sum, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply (cExtBasis m (p + q + 2)).repr.injective; ext K
  rw [comp_apply, cWedgeUnit_repr]
  by_cases hx : xIdx a ∈ K.val
  · rw [dite_eq_left hx, cWedgeUnit_repr]
    by_cases hy : yIdx a ∈ (eraseIdx K (xIdx a) hx).val
    · have hyK : yIdx a ∈ K.val := Finset.mem_of_mem_erase hy
      rw [dite_eq_left hy, holoBasisVec_repr]
      have hsign : ((wedgeSign (xIdx a) (K.val.erase (xIdx a)) : ℝ) : ℂ) *
          ((wedgeSign (yIdx a) ((eraseIdx K (xIdx a) hx).val.erase (yIdx a)) : ℝ) : ℂ) = 1 := by
        have h1 : wedgeSign (xIdx a) (K.val.erase (xIdx a)) = wedgeSign (xIdx a) K.val :=
          wedgeSign_erase_self _ _
        have h2 : wedgeSign (yIdx a) ((K.val.erase (xIdx a)).erase (yIdx a)) =
            wedgeSign (yIdx a) (K.val.erase (xIdx a)) := wedgeSign_erase_self _ _
        have h3 : wedgeSign (yIdx a) (K.val.erase (xIdx a)) = -wedgeSign (yIdx a) K.val := by
          have := wedgeSign_insert_of_lt (xIdx_lt_yIdx a) (Finset.notMem_erase (xIdx a) K.val)
          rw [Finset.insert_erase hx] at this; linarith
        have h4 : wedgeSign (yIdx a) K.val = -wedgeSign (xIdx a) K.val := by
          have hfilt : K.val.filter (· < yIdx a) =
              insert (xIdx a) (K.val.filter (· < xIdx a)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hjK, hlt⟩
              by_cases hje : j = xIdx a
              · exact Or.inl hje
              · exact Or.inr ⟨hjK, by
                  change j.1 < 2 * a.1
                  have hne : j.1 ≠ 2 * a.1 := Fin.val_ne_of_ne hje
                  have hlt' : j.1 < 2 * a.1 + 1 := hlt
                  omega⟩
            · rintro (rfl | ⟨hjK, hlt⟩)
              · exact ⟨hx, xIdx_lt_yIdx a⟩
              · exact ⟨hjK, lt_trans hlt (xIdx_lt_yIdx a)⟩
          rw [wedgeSign, wedgeSign, hfilt, Finset.card_insert_of_notMem (by simp), pow_succ]
          ring
        have hr : wedgeSign (xIdx a) (K.val.erase (xIdx a)) *
            wedgeSign (yIdx a) ((eraseIdx K (xIdx a) hx).val.erase (yIdx a)) = 1 := by
          rw [h1, eraseIdx_val, h2, h3, h4, neg_neg, wedgeSign_sq]
        exact_mod_cast hr
      rw [← mul_assoc, hsign, one_mul]
      by_cases ha : a ∉ P.val ∧ a ∉ Q.val
      · rw [dite_eq_left ha, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          cExtFormCast_repr, holoBasisVec_repr]
        have hsplit : ∀ f : Fin m → ℂ, ∏ b : Fin m, f b = f a * ∏ b ∈ Finset.univ.erase a, f b :=
          fun f => (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)).symm
        rw [hsplit, hsplit, mul_left_comm]
        have hhead : slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
            (decide (xIdx a ∈ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val))
            (decide (yIdx a ∈ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val)) =
            Complex.I * slotCoeff (decide (a ∈ (insertIdx P a ha.1).val))
              (decide (a ∈ (insertIdx Q a ha.2).val))
              (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) := by
          have hnx : xIdx a ∉ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val := by
            simp [eraseIdx_val]
          have hny : yIdx a ∉ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val := by
            simp [eraseIdx_val]
          simp [slotCoeff, ha.1, ha.2, hx, hyK, insertIdx_val]
        rw [hhead, mul_assoc]
        have htail :
            (∏ b ∈ Finset.univ.erase a,
              slotCoeff (decide (b ∈ P.val)) (decide (b ∈ Q.val))
                (decide (xIdx b ∈ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val))
                (decide (yIdx b ∈ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val))) =
            (∏ b ∈ Finset.univ.erase a,
              slotCoeff (decide (b ∈ (insertIdx P a ha.1).val))
                (decide (b ∈ (insertIdx Q a ha.2).val))
                (decide (xIdx b ∈ K.val)) (decide (yIdx b ∈ K.val))) :=
          Finset.prod_congr rfl fun b hb => by
            have hba : b ≠ a := Finset.ne_of_mem_erase hb
            have hxb : xIdx b ∈ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val ↔
                xIdx b ∈ K.val := by
              simp [eraseIdx_val, (show xIdx b ≠ xIdx a from fun h => hba (xIdx_injective h)),
                xIdx_ne_yIdx b a]
            have hyb : yIdx b ∈ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val ↔
                yIdx b ∈ K.val := by
              simp [eraseIdx_val, (show yIdx b ≠ yIdx a from fun h => hba (yIdx_injective h)),
                (xIdx_ne_yIdx a b).symm]
            simp only [insertIdx_val, Finset.mem_insert, hba, false_or, hxb, hyb]
        rw [htail]
        ring
      · rw [dite_eq_right ha, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
        have hnx : xIdx a ∉ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val := by
          simp [eraseIdx_val]
        have hny : yIdx a ∉ (eraseIdx (eraseIdx K (xIdx a) hx) (yIdx a) hy).val := by
          simp [eraseIdx_val]
        refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        by_cases hP : a ∈ P.val <;> by_cases hQ : a ∈ Q.val <;>
          simp [slotCoeff, hP, hQ] at ha ⊢
    · rw [dite_eq_right hy, mul_zero]
      have hyK : yIdx a ∉ K.val := fun hm =>
        hy (Finset.mem_erase.mpr ⟨(xIdx_ne_yIdx a a).symm, hm⟩)
      by_cases ha : a ∉ P.val ∧ a ∉ Q.val
      · rw [dite_eq_left ha, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          cExtFormCast_repr, holoBasisVec_repr]
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [slotCoeff, insertIdx_val, hx, hyK]),
          mul_zero]
      · rw [dite_eq_right ha, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
  · rw [dite_eq_right hx]
    by_cases ha : a ∉ P.val ∧ a ∉ Q.val
    · rw [dite_eq_left ha, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        cExtFormCast_repr, holoBasisVec_repr]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [slotCoeff, insertIdx_val, hx]),
        mul_zero]
    · rw [dite_eq_right ha, map_zero, WithLp.ofLp_zero, Pi.zero_apply]

/-- `L` maps `FormPQ m p q` into `FormPQ m (p + 1) (q + 1)`. -/
theorem lefschetzOp_mem_formPQ {m p q : ℕ} {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    cExtFormCast (show (p + q) + 2 = (p + 1) + (q + 1) by omega) (lefschetzOp m (p + q) α) ∈
      FormPQ m (p + 1) (q + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro _ ⟨⟨P, Q⟩, rfl⟩
    rw [lefschetzOp_holoBasisVec, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : a ∉ P.val ∧ a ∉ Q.val
    · rw [dite_eq_left ha, map_smul, cExtFormCast_cExtFormCast, cExtFormCast_refl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩)
    · rw [dite_eq_right ha, map_zero]; exact Submodule.zero_mem _
  · simp
  · intro u v _ _ hu hv; rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
  · intro z u _ hu; rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hu

/-- Exact coordinate action of `Λ` on `holoBasisVec`: maps `a ∈ P ∩ Q` to `a ∉ P ∪ Q` with
coefficient `-i`. -/
theorem dualLefschetzOp_holoBasisVec {m p q : ℕ} (P : FormIdx m (p + 1)) (Q : FormIdx m (q + 1)) :
    dualLefschetzOp m (p + q)
      (cExtFormCast (show (p + 1) + (q + 1) = (p + q) + 2 by omega)
        (holoBasisVec m (p + 1) (q + 1) P Q)) =
      ∑ a : Fin m,
        if ha : a ∈ P.val ∧ a ∈ Q.val then
          (-Complex.I) • cExtFormCast (rfl : p + q = p + q)
            (holoBasisVec m p q (eraseIdx P a ha.1) (eraseIdx Q a ha.2))
        else 0 := by
  have hcast_id : ∀ x : CExtForm m (p + q), cExtFormCast (rfl : p + q = p + q) x = x :=
    fun x => by ext <;> rfl
  simp_rw [hcast_id]
  apply (cExtBasis m (p + q)).repr.injective; ext K
  rw [dualLefschetzOp_eq_sum, sum_apply, map_sum,
    map_sum, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  -- Use adjointness against `lefschetzOp_holoBasisVec` on the single basis term `a`!
  rw [OrthonormalBasis.repr_apply_apply, comp_apply]
  rw [← cWedgeUnit_adjoint, ← cWedgeUnit_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hpair : cWedgeUnit m (p + q + 1) (xIdx a) (cWedgeUnit m (p + q) (yIdx a)
      (cExtBasis m (p + q) K)) =
      if hx : xIdx a ∉ K.val ∧ yIdx a ∉ K.val then
        cExtBasis m (p + q + 2) (insertIdx (insertIdx K (yIdx a) hx.2) (xIdx a) (by
          change xIdx a ∉ insert (yIdx a) K.val; simp [xIdx_ne_yIdx a a, hx.1]))
      else 0 := by
    apply (cExtBasis m (p + q + 2)).repr.injective; ext J
    rw [cWedgeUnit_repr]
    by_cases hxJ : xIdx a ∈ J.val
    · rw [dite_eq_left hxJ, cWedgeUnit_repr]
      by_cases hyJ : yIdx a ∈ (eraseIdx J (xIdx a) hxJ).val
      · rw [dite_eq_left hyJ, OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply]
        have hyJ' : yIdx a ∈ J.val := Finset.mem_of_mem_erase hyJ
        have hsign : ((wedgeSign (xIdx a) (J.val.erase (xIdx a)) : ℝ) : ℂ) *
            ((wedgeSign (yIdx a) ((eraseIdx J (xIdx a) hxJ).val.erase (yIdx a)) : ℝ) : ℂ) = 1 := by
          have h1 := wedgeSign_erase_self (xIdx a) J.val
          have h2 := wedgeSign_erase_self (yIdx a) (J.val.erase (xIdx a))
          have h3 : wedgeSign (yIdx a) (J.val.erase (xIdx a)) = -wedgeSign (yIdx a) J.val := by
            have := wedgeSign_insert_of_lt (xIdx_lt_yIdx a) (Finset.notMem_erase (xIdx a) J.val)
            rw [Finset.insert_erase hxJ] at this; linarith
          have h4 : wedgeSign (yIdx a) J.val = -wedgeSign (xIdx a) J.val := by
            have hfilt : J.val.filter (· < yIdx a) =
                insert (xIdx a) (J.val.filter (· < xIdx a)) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hrJ, hlt⟩
                by_cases hre : r = xIdx a
                · exact Or.inl hre
                · exact Or.inr ⟨hrJ, by
                    change r.1 < 2 * a.1
                    have hne : r.1 ≠ 2 * a.1 := Fin.val_ne_of_ne hre
                    have hlt' : r.1 < 2 * a.1 + 1 := hlt
                    omega⟩
              · rintro (rfl | ⟨hrJ, hlt⟩)
                · exact ⟨hxJ, xIdx_lt_yIdx a⟩
                · exact ⟨hrJ, lt_trans hlt (xIdx_lt_yIdx a)⟩
            rw [wedgeSign, wedgeSign, hfilt, Finset.card_insert_of_notMem (by simp), pow_succ]
            ring
          have hr : wedgeSign (xIdx a) (J.val.erase (xIdx a)) *
              wedgeSign (yIdx a) ((eraseIdx J (xIdx a) hxJ).val.erase (yIdx a)) = 1 := by
            rw [h1, eraseIdx_val, h2, h3, h4, neg_neg, wedgeSign_sq]
          exact_mod_cast hr
        rw [← mul_assoc, hsign, one_mul]
        by_cases hK : eraseIdx (eraseIdx J (xIdx a) hxJ) (yIdx a) hyJ = K
        · have hxK : xIdx a ∉ K.val ∧ yIdx a ∉ K.val := by
            rw [← hK]; simp [eraseIdx_val]
          have hJK : J = insertIdx (insertIdx K (yIdx a) hxK.2) (xIdx a) (by
              change xIdx a ∉ insert (yIdx a) K.val; simp [xIdx_ne_yIdx a a, hxK.1]) := by
            apply Subtype.ext
            have hval := congrArg Subtype.val hK
            change (J.val.erase (xIdx a)).erase (yIdx a) = K.val at hval
            change J.val = insert (xIdx a) (insert (yIdx a) K.val)
            have hy_mem : yIdx a ∈ J.val.erase (xIdx a) := hyJ
            rw [← hval, Finset.insert_erase hy_mem, Finset.insert_erase hxJ]
          rw [ite_eq_left hK, dite_eq_left hxK, OrthonormalBasis.repr_self, PiLp.ofLp_single,
            Pi.single_apply, ite_eq_left hJK]
        · by_cases hxK : xIdx a ∉ K.val ∧ yIdx a ∉ K.val
          · have hJK : J ≠ insertIdx (insertIdx K (yIdx a) hxK.2) (xIdx a) (by
                change xIdx a ∉ insert (yIdx a) K.val; simp [xIdx_ne_yIdx a a, hxK.1]) := by
              intro heq; apply hK; apply Subtype.ext
              have hval := congrArg Subtype.val heq
              change J.val = insert (xIdx a) (insert (yIdx a) K.val) at hval
              change (J.val.erase (xIdx a)).erase (yIdx a) = K.val
              rw [hval, Finset.erase_insert (by simp [xIdx_ne_yIdx a a, hxK.1]),
                Finset.erase_insert hxK.2]
            rw [ite_eq_right hK, dite_eq_left hxK, OrthonormalBasis.repr_self, PiLp.ofLp_single,
              Pi.single_apply, ite_eq_right hJK]
          · rw [ite_eq_right hK, dite_eq_right hxK, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
      · rw [dite_eq_right hyJ, mul_zero]
        by_cases hxK : xIdx a ∉ K.val ∧ yIdx a ∉ K.val
        · have hJK : J ≠ insertIdx (insertIdx K (yIdx a) hxK.2) (xIdx a) (by
              change xIdx a ∉ insert (yIdx a) K.val; simp [xIdx_ne_yIdx a a, hxK.1]) := by
            intro heq; apply hyJ
            have hval := congrArg Subtype.val heq
            change J.val = insert (xIdx a) (insert (yIdx a) K.val) at hval
            rw [eraseIdx_val, hval, Finset.erase_insert (by simp [xIdx_ne_yIdx a a, hxK.1])]
            exact Finset.mem_insert_self _ _
          rw [dite_eq_left hxK, OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply,
            ite_eq_right hJK]
        · rw [dite_eq_right hxK, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
    · rw [dite_eq_right hxJ]
      by_cases hxK : xIdx a ∉ K.val ∧ yIdx a ∉ K.val
      · have hJK : J ≠ insertIdx (insertIdx K (yIdx a) hxK.2) (xIdx a) (by
            change xIdx a ∉ insert (yIdx a) K.val; simp [xIdx_ne_yIdx a a, hxK.1]) := by
          intro heq; apply hxJ
          have hval := congrArg Subtype.val heq
          change J.val = insert (xIdx a) (insert (yIdx a) K.val) at hval
          rw [hval]; exact Finset.mem_insert_self _ _
        rw [dite_eq_left hxK, OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply,
          ite_eq_right hJK]
      · rw [dite_eq_right hxK, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
  rw [hpair]
  by_cases ha : a ∈ P.val ∧ a ∈ Q.val
  · rw [dite_eq_left ha, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, holoBasisVec_repr]
    by_cases hxK : xIdx a ∉ K.val ∧ yIdx a ∉ K.val
    · rw [dite_eq_left hxK, ← OrthonormalBasis.repr_apply_apply, cExtFormCast_repr,
        holoBasisVec_repr]
      have hsplit : ∀ f : Fin m → ℂ, ∏ b : Fin m, f b = f a * ∏ b ∈ Finset.univ.erase a, f b :=
        fun f => (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)).symm
      rw [hsplit, hsplit]
      have hhead : slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
          (decide (xIdx a ∈ (insertIdx (insertIdx K (yIdx a) hxK.2) (xIdx a)
            (by change xIdx a ∉ insert (yIdx a) K.val; simp [xIdx_ne_yIdx a a, hxK.1])).val))
          (decide (yIdx a ∈ (insertIdx (insertIdx K (yIdx a) hxK.2) (xIdx a)
            (by change xIdx a ∉ insert (yIdx a) K.val; simp [xIdx_ne_yIdx a a, hxK.1])).val)) =
          (-Complex.I) * slotCoeff (decide (a ∈ (eraseIdx P a ha.1).val))
            (decide (a ∈ (eraseIdx Q a ha.2).val))
            (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) := by
        simp [slotCoeff, ha.1, ha.2, hxK.1, hxK.2, insertIdx_val, eraseIdx_val]
      rw [hhead, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun b hb => ?_
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      have hxb : xIdx b ∈ insert (xIdx a) (insert (yIdx a) K.val) ↔ xIdx b ∈ K.val := by
        simp [(show xIdx b ≠ xIdx a from fun h => hba (xIdx_injective h)), xIdx_ne_yIdx b a]
      have hyb : yIdx b ∈ insert (xIdx a) (insert (yIdx a) K.val) ↔ yIdx b ∈ K.val := by
        simp [(show yIdx b ≠ yIdx a from fun h => hba (yIdx_injective h)), (xIdx_ne_yIdx a b).symm]
      simp [insertIdx_val, eraseIdx_val, hba, hxb, hyb]
    · rw [dite_eq_right hxK, inner_zero_left]
      have hz : slotCoeff (decide (a ∈ (eraseIdx P a ha.1).val))
          (decide (a ∈ (eraseIdx Q a ha.2).val))
          (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) = 0 := by
        by_cases hx : xIdx a ∈ K.val <;> by_cases hy : yIdx a ∈ K.val <;>
          simp [slotCoeff, eraseIdx_val, hx, hy] at hxK ⊢
      rw [Finset.prod_eq_zero (Finset.mem_univ a) hz, mul_zero]
  · rw [dite_eq_right ha, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
    by_cases hxK : xIdx a ∉ K.val ∧ yIdx a ∉ K.val
    · rw [dite_eq_left hxK, ← OrthonormalBasis.repr_apply_apply, cExtFormCast_repr,
        holoBasisVec_repr]
      have hxm : xIdx a ∈ (insertIdx (insertIdx K (yIdx a) hxK.2) (xIdx a)
          (by change xIdx a ∉ insert (yIdx a) K.val; simp [xIdx_ne_yIdx a a, hxK.1])).val := by
        simp [insertIdx_val]
      have hym : yIdx a ∈ (insertIdx (insertIdx K (yIdx a) hxK.2) (xIdx a)
          (by change xIdx a ∉ insert (yIdx a) K.val; simp [xIdx_ne_yIdx a a, hxK.1])).val := by
        simp [insertIdx_val]
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      by_cases hP : a ∈ P.val <;> by_cases hQ : a ∈ Q.val <;>
        simp [slotCoeff, hP, hQ] at ha ⊢
    · rw [dite_eq_right hxK, inner_zero_left]

/-- Exact pointwise `𝔰𝔩₂(ℂ)` commutator on `holoBasisVec m p q P Q`. -/
theorem lefschetz_comm_holoBasisVec {m p q : ℕ} (P : FormIdx m p) (Q : FormIdx m q) :
    dualLefschetzOp m (p + q) (lefschetzOp m (p + q) (holoBasisVec m p q P Q)) -
      (match p, q with
        | p' + 1, q' + 1 =>
          cExtFormCast (show (p' + q') + 2 = (p' + 1) + (q' + 1) by omega)
            (lefschetzOp m (p' + q')
              (dualLefschetzOp m (p' + q')
                (cExtFormCast (show (p' + 1) + (q' + 1) = (p' + q') + 2 by omega)
                  (holoBasisVec m (p' + 1) (q' + 1) P Q))))
        | _, _ => 0) =
      ((m : ℂ) - ((p + q : ℕ) : ℂ)) • holoBasisVec m p q P Q := by
  have hLΛ_pair : ∀ (a b : Fin m) (ha : a ∉ P.val ∧ a ∉ Q.val) (hb : b ∈ P.val ∧ b ∈ Q.val),
      b ≠ a := fun a b ha hb heq => ha.1 (heq ▸ hb.1)
  have hterm_diag : ∀ (a : Fin m),
      (if a ∉ P.val ∧ a ∉ Q.val then (1 : ℂ) else 0) -
      (if a ∈ P.val ∧ a ∈ Q.val then (1 : ℂ) else 0) =
      (1 : ℂ) - (if a ∈ P.val then 1 else 0) - (if a ∈ Q.val then 1 else 0) := by
    intro a
    by_cases hP : a ∈ P.val <;> by_cases hQ : a ∈ Q.val <;> simp [hP, hQ]
  have hsum_coef :
      (∑ a : Fin m, if a ∉ P.val ∧ a ∉ Q.val then (1 : ℂ) else 0) -
      (∑ a : Fin m, if a ∈ P.val ∧ a ∈ Q.val then (1 : ℂ) else 0) =
      (m : ℂ) - ((p + q : ℕ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm_diag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hP : ∑ a : Fin m, (if a ∈ P.val then (1 : ℂ) else 0) = (p : ℂ) := by
      simp
    have hQ : ∑ a : Fin m, (if a ∈ Q.val then (1 : ℂ) else 0) = (q : ℂ) := by
      simp
    rw [hP, hQ]; push_cast; ring
  have hΛL : dualLefschetzOp m (p + q) (lefschetzOp m (p + q) (holoBasisVec m p q P Q)) =
      (∑ a : Fin m, if a ∉ P.val ∧ a ∉ Q.val then (1 : ℂ) else 0) • holoBasisVec m p q P Q +
      ∑ a : Fin m, ∑ b : Fin m,
        if h : a ∉ P.val ∧ a ∉ Q.val ∧ b ∈ P.val ∧ b ∈ Q.val then
          cExtFormCast (rfl : p + q = p + q)
            (holoBasisVec m p q
              (eraseIdx (insertIdx P a h.1) b
                (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem h.2.2.1))
              (eraseIdx (insertIdx Q a h.2.1) b
                (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem h.2.2.2)))
        else 0 := by
    rw [lefschetzOp_holoBasisVec, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∉ P.val ∧ a ∉ Q.val
    · rw [dite_eq_left ha, map_smul, dualLefschetzOp_holoBasisVec, Finset.smul_sum, ite_eq_left ha,
        one_smul]
      conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hself :
          Complex.I • (if h : a ∈ (insertIdx P a ha.1).val ∧ a ∈ (insertIdx Q a ha.2).val then
            (-Complex.I) • cExtFormCast (rfl : p + q = p + q)
              (holoBasisVec m p q (eraseIdx (insertIdx P a ha.1) a h.1)
                (eraseIdx (insertIdx Q a ha.2) a h.2))
          else 0) = holoBasisVec m p q P Q := by
        have hm : a ∈ (insertIdx P a ha.1).val ∧ a ∈ (insertIdx Q a ha.2).val :=
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        rw [dite_eq_left hm, smul_smul, show Complex.I * (-Complex.I) = 1 by simp,
          one_smul, eraseIdx_insertIdx, eraseIdx_insertIdx]
        ext <;> rfl
      rw [hself, dite_eq_right (fun h : a ∉ P.val ∧ a ∉ Q.val ∧ a ∈ P.val ∧ a ∈ Q.val =>
        h.1 h.2.2.1), zero_add]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      by_cases hbq : b ∈ P.val ∧ b ∈ Q.val
      · have hbm : b ∈ (insertIdx P a ha.1).val ∧ b ∈ (insertIdx Q a ha.2).val :=
          ⟨Finset.mem_insert_of_mem hbq.1, Finset.mem_insert_of_mem hbq.2⟩
        rw [dite_eq_left hbm, dite_eq_left ⟨ha.1, ha.2, hbq.1, hbq.2⟩, smul_smul,
          show Complex.I * (-Complex.I) = 1 by simp, one_smul]
      · have hbm : ¬(b ∈ (insertIdx P a ha.1).val ∧ b ∈ (insertIdx Q a ha.2).val) := by
          intro ⟨h1, h2⟩
          exact hbq ⟨(Finset.mem_insert.mp h1).resolve_left hba,
            (Finset.mem_insert.mp h2).resolve_left hba⟩
        rw [dite_eq_right hbm, smul_zero, dite_eq_right (fun h => hbq ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [dite_eq_right ha, map_zero, ite_eq_right ha, zero_smul, zero_add]
      symm
      exact Finset.sum_eq_zero fun b _ => dite_eq_right (fun h => ha ⟨h.1, h.2.1⟩)
  rw [hΛL]
  cases p with
  | zero =>
    have hno : ∀ b : Fin m, b ∉ P.val := by
      rw [Finset.card_eq_zero.mp P.prop]; exact fun b => Finset.notMem_empty b
    have hrest : ∑ a : Fin m, ∑ b : Fin m,
        (if h : a ∉ P.val ∧ a ∉ Q.val ∧ b ∈ P.val ∧ b ∈ Q.val then
          cExtFormCast (rfl : 0 + q = 0 + q)
            (holoBasisVec m 0 q
              (eraseIdx (insertIdx P a h.1) b
                (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem h.2.2.1))
              (eraseIdx (insertIdx Q a h.2.1) b
                (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem h.2.2.2)))
        else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        dite_eq_right (fun h => hno b h.2.2.1)
    have hsub0 : ∑ a : Fin m, (if a ∈ P.val ∧ a ∈ Q.val then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => hno a h.1)
    rw [hrest, add_zero, sub_zero, ← hsum_coef, hsub0, sub_zero]
  | succ p' =>
    cases q with
    | zero =>
      have hno : ∀ b : Fin m, b ∉ Q.val := by
        rw [Finset.card_eq_zero.mp Q.prop]; exact fun b => Finset.notMem_empty b
      have hrest : ∑ a : Fin m, ∑ b : Fin m,
          (if h : a ∉ P.val ∧ a ∉ Q.val ∧ b ∈ P.val ∧ b ∈ Q.val then
            cExtFormCast (rfl : (p' + 1) + 0 = (p' + 1) + 0)
              (holoBasisVec m (p' + 1) 0
                (eraseIdx (insertIdx P a h.1) b
                  (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem h.2.2.1))
                (eraseIdx (insertIdx Q a h.2.1) b
                  (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem h.2.2.2)))
          else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          dite_eq_right (fun h => hno b h.2.2.2)
      have hsub0 : ∑ a : Fin m, (if a ∈ P.val ∧ a ∈ Q.val then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => hno a h.2)
      rw [hrest]
      change (∑ a : Fin m, if a ∉ P.val ∧ a ∉ Q.val then (1 : ℂ) else 0) •
          holoBasisVec m (p' + 1) 0 P Q + 0 - 0 = _
      have h0z : ∀ x : CExtForm m (p' + 1 + 0), x + 0 - 0 = x := fun x => by abel
      rw [h0z]
      exact congrArg (· • holoBasisVec m (p' + 1) 0 P Q) (by rw [← hsum_coef, hsub0, sub_zero])
    | succ q' =>
      have hLΛ : cExtFormCast (show (p' + q') + 2 = (p' + 1) + (q' + 1) by omega)
          (lefschetzOp m (p' + q') (dualLefschetzOp m (p' + q')
            (cExtFormCast (show (p' + 1) + (q' + 1) = (p' + q') + 2 by omega)
              (holoBasisVec m (p' + 1) (q' + 1) P Q)))) =
          (∑ b : Fin m, if b ∈ P.val ∧ b ∈ Q.val then (1 : ℂ) else 0) •
            holoBasisVec m (p' + 1) (q' + 1) P Q +
          ∑ a : Fin m, ∑ b : Fin m,
            if h : a ∉ P.val ∧ a ∉ Q.val ∧ b ∈ P.val ∧ b ∈ Q.val then
              cExtFormCast (rfl : (p' + 1) + (q' + 1) = (p' + 1) + (q' + 1))
                (holoBasisVec m (p' + 1) (q' + 1)
                  (eraseIdx (insertIdx P a h.1) b
                    (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem h.2.2.1))
                  (eraseIdx (insertIdx Q a h.2.1) b
                    (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem h.2.2.2)))
            else 0 := by
        rw [dualLefschetzOp_holoBasisVec, map_sum, map_sum, Finset.sum_smul]
        conv_rhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ P.val ∧ b ∈ Q.val
        · rw [dite_eq_left hb, map_smul, map_smul, cExtFormCast_refl,
            lefschetzOp_holoBasisVec, map_sum, Finset.smul_sum, ite_eq_left hb, one_smul]
          conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
          conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
          have hself :
              (-Complex.I) • cExtFormCast (show (p' + q') + 2 = (p' + 1) + (q' + 1) by omega)
                (if ha : b ∉ (eraseIdx P b hb.1).val ∧ b ∉ (eraseIdx Q b hb.2).val then
                  Complex.I • cExtFormCast (show (p' + 1) + (q' + 1) = (p' + q') + 2 by omega)
                    (holoBasisVec m (p' + 1) (q' + 1) (insertIdx (eraseIdx P b hb.1) b ha.1)
                      (insertIdx (eraseIdx Q b hb.2) b ha.2))
                else 0) = holoBasisVec m (p' + 1) (q' + 1) P Q := by
            have hm : b ∉ (eraseIdx P b hb.1).val ∧ b ∉ (eraseIdx Q b hb.2).val :=
              ⟨Finset.notMem_erase _ _, Finset.notMem_erase _ _⟩
            rw [dite_eq_left hm, map_smul, smul_smul,
              show (-Complex.I) * Complex.I = 1 by simp, one_smul,
              insertIdx_eraseIdx, insertIdx_eraseIdx,
              cExtFormCast_cExtFormCast, cExtFormCast_refl]
          rw [hself, dite_eq_right (fun h : b ∉ P.val ∧ b ∉ Q.val ∧ b ∈ P.val ∧ b ∈ Q.val =>
            h.1 h.2.2.1), zero_add]
          congr 1
          refine Finset.sum_congr rfl fun a ha => ?_
          have hab : a ≠ b := Finset.ne_of_mem_erase ha
          by_cases haq : a ∉ P.val ∧ a ∉ Q.val
          · have ham : a ∉ (eraseIdx P b hb.1).val ∧ a ∉ (eraseIdx Q b hb.2).val :=
              ⟨fun h => haq.1 (Finset.mem_of_mem_erase h),
               fun h => haq.2 (Finset.mem_of_mem_erase h)⟩
            rw [dite_eq_left ham, dite_eq_left ⟨haq.1, haq.2, hb.1, hb.2⟩, map_smul, smul_smul,
              show (-Complex.I) * Complex.I = 1 by simp, one_smul]
            have hPeq : insertIdx (eraseIdx P b hb.1) a ham.1 =
                eraseIdx (insertIdx P a haq.1) b
                  (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem hb.1) := by
              apply Subtype.ext; change insert a (P.val.erase b) = (insert a P.val).erase b
              rw [Finset.erase_insert_of_ne hab]
            have hQeq : insertIdx (eraseIdx Q b hb.2) a ham.2 =
                eraseIdx (insertIdx Q a haq.2) b
                  (by rw [insertIdx_val]; exact Finset.mem_insert_of_mem hb.2) := by
              apply Subtype.ext; change insert a (Q.val.erase b) = (insert a Q.val).erase b
              rw [Finset.erase_insert_of_ne hab]
            rw [hPeq, hQeq, cExtFormCast_cExtFormCast, cExtFormCast_refl]
          · have ham : ¬(a ∉ (eraseIdx P b hb.1).val ∧ a ∉ (eraseIdx Q b hb.2).val) := by
              intro ⟨h1, h2⟩
              exact haq ⟨fun h => h1 (Finset.mem_erase.mpr ⟨hab, h⟩),
                fun h => h2 (Finset.mem_erase.mpr ⟨hab, h⟩)⟩
            rw [dite_eq_right ham, map_zero, smul_zero,
              dite_eq_right (fun h => haq ⟨h.1, h.2.1⟩)]
        · rw [dite_eq_right hb, map_zero, map_zero, ite_eq_right hb, zero_smul, zero_add]
          symm
          exact Finset.sum_eq_zero fun a _ => dite_eq_right (fun h => hb ⟨h.2.2.1, h.2.2.2⟩)
      dsimp only
      rw [hLΛ, add_sub_add_right_eq_sub, ← sub_smul, hsum_coef]

private theorem eq_zero_of_holoBasisVec {m k : ℕ} (T : CExtForm m k →L[ℂ] CExtForm m k)
    (hT : ∀ (p q : ℕ) (h : p + q = k) (P : FormIdx m p) (Q : FormIdx m q),
      T (cExtFormCast h (holoBasisVec m p q P Q)) = 0) (α : CExtForm m k) : T α = 0 := by
  rw [← sum_projPQ_eq_id m k α, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [projPQ_apply, map_sum, map_sum]
  refine Finset.sum_eq_zero fun pq _ => ?_
  rw [map_smul, map_smul, hT p.1 (k - p.1) (by omega) pq.1 pq.2, smul_zero]

/-- Universal pointwise `𝔰𝔩₂(ℂ)` commutator `[Λ, L] = m id` on `CExtForm m 0`. -/
theorem lefschetz_comm_zero (m : ℕ) (α : CExtForm m 0) :
    dualLefschetzOp m 0 (lefschetzOp m 0 α) = (m : ℂ) • α := by
  let T : CExtForm m 0 →L[ℂ] CExtForm m 0 :=
    (dualLefschetzOp m 0).comp (lefschetzOp m 0) - (m : ℂ) • ContinuousLinearMap.id ℂ _
  refine sub_eq_zero.mp (eq_zero_of_holoBasisVec T ?_ α)
  intro p q h P Q
  have hp0 : p = 0 := by omega
  have hq0 : q = 0 := by omega
  subst hp0; subst hq0
  change dualLefschetzOp m 0 (lefschetzOp m 0 (cExtFormCast rfl (holoBasisVec m 0 0 P Q))) -
    (m : ℂ) • cExtFormCast rfl (holoBasisVec m 0 0 P Q) = 0
  rw [cExtFormCast_refl]
  have hc := lefschetz_comm_holoBasisVec P Q
  rw [sub_zero] at hc
  simpa [sub_eq_zero] using hc

/-- Universal pointwise `𝔰𝔩₂(ℂ)` commutator `[Λ, L] = (m - 1) id` on `CExtForm m 1`. -/
theorem lefschetz_comm_one (m : ℕ) (α : CExtForm m 1) :
    dualLefschetzOp m 1 (lefschetzOp m 1 α) = ((m : ℂ) - 1) • α := by
  let T : CExtForm m 1 →L[ℂ] CExtForm m 1 :=
    (dualLefschetzOp m 1).comp (lefschetzOp m 1) - ((m : ℂ) - 1) • ContinuousLinearMap.id ℂ _
  refine sub_eq_zero.mp (eq_zero_of_holoBasisVec T ?_ α)
  intro p q h P Q
  have hcases : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change dualLefschetzOp m 1 (lefschetzOp m 1 (cExtFormCast rfl (holoBasisVec m 0 1 P Q))) -
      ((m : ℂ) - 1) • cExtFormCast rfl (holoBasisVec m 0 1 P Q) = 0
    rw [cExtFormCast_refl]
    have hc := lefschetz_comm_holoBasisVec P Q
    rw [sub_zero] at hc
    simpa [sub_eq_zero] using hc
  · change dualLefschetzOp m 1 (lefschetzOp m 1 (cExtFormCast rfl (holoBasisVec m 1 0 P Q))) -
      ((m : ℂ) - 1) • cExtFormCast rfl (holoBasisVec m 1 0 P Q) = 0
    rw [cExtFormCast_refl]
    have hc := lefschetz_comm_holoBasisVec P Q
    rw [sub_zero] at hc
    simpa [sub_eq_zero] using hc

private theorem dualLefschetzOp_holoBasisVec_zero_left {m k : ℕ}
    (P : FormIdx m 0) (Q : FormIdx m (k + 2)) :
    dualLefschetzOp m k
      (cExtFormCast (show 0 + (k + 2) = k + 2 by omega) (holoBasisVec m 0 (k + 2) P Q)) = 0 := by
  rw [dualLefschetzOp_eq_sum, sum_apply, Finset.sum_eq_zero]
  intro a _
  apply (cExtBasis m k).repr.injective; ext K
  rw [comp_apply, cInteriorUnit_repr]
  by_cases hy : yIdx a ∉ K.val
  · rw [dite_eq_left hy, cInteriorUnit_repr]
    by_cases hx : xIdx a ∉ (insertIdx K (yIdx a) hy).val
    · rw [dite_eq_left hx, cExtFormCast_repr, holoBasisVec_repr,
        Finset.prod_eq_zero (Finset.mem_univ a)]
      · simp
      · have hno : a ∉ P.val := by
          rw [Finset.card_eq_zero.mp P.prop]; exact Finset.notMem_empty a
        have hxm : xIdx a ∈ (insertIdx (insertIdx K (yIdx a) hy) (xIdx a) hx).val := by
          simp [insertIdx_val]
        have hym : yIdx a ∈ (insertIdx (insertIdx K (yIdx a) hy) (xIdx a) hx).val := by
          simp [insertIdx_val]
        simp [slotCoeff, hno]
    · rw [dite_eq_right hx]; simp
  · rw [dite_eq_right hy]; simp

private theorem dualLefschetzOp_holoBasisVec_zero_right {m k : ℕ}
    (P : FormIdx m (k + 2)) (Q : FormIdx m 0) :
    dualLefschetzOp m k
      (cExtFormCast (show (k + 2) + 0 = k + 2 by omega) (holoBasisVec m (k + 2) 0 P Q)) = 0 := by
  rw [dualLefschetzOp_eq_sum, sum_apply, Finset.sum_eq_zero]
  intro a _
  apply (cExtBasis m k).repr.injective; ext K
  rw [comp_apply, cInteriorUnit_repr]
  by_cases hy : yIdx a ∉ K.val
  · rw [dite_eq_left hy, cInteriorUnit_repr]
    by_cases hx : xIdx a ∉ (insertIdx K (yIdx a) hy).val
    · rw [dite_eq_left hx, cExtFormCast_repr, holoBasisVec_repr,
        Finset.prod_eq_zero (Finset.mem_univ a)]
      · simp
      · have hno : a ∉ Q.val := by
          rw [Finset.card_eq_zero.mp Q.prop]; exact Finset.notMem_empty a
        have hxm : xIdx a ∈ (insertIdx (insertIdx K (yIdx a) hy) (xIdx a) hx).val := by
          simp [insertIdx_val]
        have hym : yIdx a ∈ (insertIdx (insertIdx K (yIdx a) hy) (xIdx a) hx).val := by
          simp [insertIdx_val]
        simp [slotCoeff, hno]
    · rw [dite_eq_right hx]; simp
  · rw [dite_eq_right hy]; simp

private theorem lefschetz_comm_succ_succ_basis (m p q k : ℕ) (h : p + q = k + 2)
    (P : FormIdx m p) (Q : FormIdx m q) :
    dualLefschetzOp m (k + 2) (lefschetzOp m (k + 2) (cExtFormCast h (holoBasisVec m p q P Q))) -
      lefschetzOp m k (dualLefschetzOp m k (cExtFormCast h (holoBasisVec m p q P Q))) =
      ((m : ℂ) - ((k + 2 : ℕ) : ℂ)) • cExtFormCast h (holoBasisVec m p q P Q) := by
  have hcast_L : ∀ {a b : ℕ} (hab : a = b) (x : CExtForm m a),
      cExtFormCast (show a + 2 = b + 2 by omega) (lefschetzOp m a x) =
      lefschetzOp m b (cExtFormCast hab x) := by intro a b hab x; subst hab; rfl
  have hcast_Λ : ∀ {a b : ℕ} (hab : a = b) (x : CExtForm m (a + 2)),
      cExtFormCast hab (dualLefschetzOp m a x) =
      dualLefschetzOp m b (cExtFormCast (show a + 2 = b + 2 by omega) x) := by
    intro a b hab x; subst hab; rfl
  cases p with
  | zero =>
    have hq : q = k + 2 := by omega
    subst hq
    rw [dualLefschetzOp_holoBasisVec_zero_left P Q, map_zero, sub_zero,
      ← hcast_L h, ← hcast_Λ h]
    have hc := lefschetz_comm_holoBasisVec P Q
    rw [sub_zero] at hc
    rw [hc, map_smul]; simp
  | succ p' =>
    cases q with
    | zero =>
      have hp : p' + 1 = k + 2 := by omega
      let hP_cast : FormIdx m (k + 2) := ⟨P.val, by
        change P.val.card = k + 2; rw [P.prop, hp]⟩
      have heq_v : cExtFormCast h (holoBasisVec m (p' + 1) 0 P Q) =
          cExtFormCast (show (k + 2) + 0 = k + 2 by omega)
            (holoBasisVec m (k + 2) 0 hP_cast Q) := by
        apply (cExtBasis m (k + 2)).repr.injective; ext K
        rw [cExtFormCast_repr, cExtFormCast_repr, holoBasisVec_repr, holoBasisVec_repr]
      have hΛ0 : dualLefschetzOp m k (cExtFormCast h (holoBasisVec m (p' + 1) 0 P Q)) = 0 := by
        rw [heq_v]; exact dualLefschetzOp_holoBasisVec_zero_right hP_cast Q
      rw [hΛ0, map_zero, sub_zero, ← hcast_L h, ← hcast_Λ h]
      have hc := lefschetz_comm_holoBasisVec P Q
      rw [sub_zero] at hc
      rw [hc, map_smul]; congr 1
      have : ((p' + 1 + 0 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) := by
        exact_mod_cast (show p' + 1 + 0 = k + 2 by omega)
      rw [this]
    | succ q' =>
      have hkq : p' + q' = k := by omega
      subst hkq
      have hcast_eq : cExtFormCast h (holoBasisVec m (p' + 1) (q' + 1) P Q) =
          cExtFormCast (show (p' + 1) + (q' + 1) = (p' + q') + 2 by omega)
            (holoBasisVec m (p' + 1) (q' + 1) P Q) := rfl
      rw [hcast_eq, ← hcast_L (show (p' + 1) + (q' + 1) = (p' + q') + 2 by omega),
        ← hcast_Λ (show (p' + 1) + (q' + 1) = (p' + q') + 2 by omega)]
      have hc := lefschetz_comm_holoBasisVec P Q
      have hmap := congrArg (cExtFormCast (show (p' + 1) + (q' + 1) = (p' + q') + 2 by omega)) hc
      rw [map_sub, map_smul] at hmap
      simpa [cExtFormCast_cExtFormCast, cExtFormCast_refl, hcast_L, hcast_Λ,
        show (p' + 1) + (q' + 1) = (p' + q') + 2 by omega] using hmap

/-- Universal pointwise `𝔰𝔩₂(ℂ)` commutator `[Λ, L] = (m - (k + 2)) id` on `CExtForm m (k + 2)`. -/
theorem lefschetz_comm_succ_succ (m k : ℕ) (α : CExtForm m (k + 2)) :
    dualLefschetzOp m (k + 2) (lefschetzOp m (k + 2) α) -
      lefschetzOp m k (dualLefschetzOp m k α) =
      ((m : ℂ) - ((k + 2 : ℕ) : ℂ)) • α := by
  let T : CExtForm m (k + 2) →L[ℂ] CExtForm m (k + 2) :=
    (dualLefschetzOp m (k + 2)).comp (lefschetzOp m (k + 2)) -
      (lefschetzOp m k).comp (dualLefschetzOp m k) -
      ((m : ℂ) - ((k + 2 : ℕ) : ℂ)) • ContinuousLinearMap.id ℂ _
  refine sub_eq_zero.mp (eq_zero_of_holoBasisVec T ?_ α)
  intro p q h P Q
  exact sub_eq_zero.mpr (lefschetz_comm_succ_succ_basis m p q k h P Q)

/-- Pointwise `𝔰𝔩₂(ℂ)` representation on `CExtForm m`. -/
def pointwiseSL2Rep (m : ℕ) : SL2Rep m (fun k => CExtForm m k) where
  zero_above k hk := by
    have : IsEmpty (FormIdx (2 * m) k) := ⟨fun I => by
      have h1 : I.val.card = k := I.prop
      have h2 : I.val.card ≤ 2 * m := by simpa using Finset.card_le_univ I.val
      omega⟩
    refine ⟨fun a b => ?_⟩
    apply (cExtBasis m k).repr.injective; ext I; exact isEmptyElim I
  L k := (lefschetzOp m k).toLinearMap
  Λ k := (dualLefschetzOp m k).toLinearMap
  comm_zero := lefschetz_comm_zero m
  comm_one := lefschetz_comm_one m
  comm_succ_succ := lefschetz_comm_succ_succ m

end BotgeAnalysis2Lean.Kahler
