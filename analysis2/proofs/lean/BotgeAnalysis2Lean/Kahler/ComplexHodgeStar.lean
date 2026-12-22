/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.ComplexExterior

/-!
# Complex Hodge star action on `(p, q)`-forms

Proves the exact inter-pair/intra-pair factorization of `hodgeSign` and computes the action of
`cHodgeStar` and `barHodgeStar` on the orthonormal `(p, q)`-basis `holoBasisVec m p q P Q`:

* `pairDeg`, `hodgeSign_pair_factor`.
* `cHodgeStar_holoBasisVec`.
* `cHodgeStar_mem_formPQ`: `⋆ : FormPQ m p q → FormPQ m (m - q) (m - p)`.
* `barHodgeStar_mem_formPQ`: `⋆̄ : FormPQ m p q → FormPQ m (m - p) (m - q)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat

namespace BotgeAnalysis2Lean.Kahler

/-- Pair degree `|K ∩ {x_a, y_a}| = 1_{a ∈ P} + 1_{a ∈ Q}` at slot `a`. -/
def pairDeg {m : ℕ} (P Q : Finset (Fin m)) (a : Fin m) : ℕ :=
  (if a ∈ P then 1 else 0) + (if a ∈ Q then 1 else 0)

/-- Exact inter-pair + intra-pair factorization of `hodgeSign K`. -/
theorem hodgeSign_pair_factor {m : ℕ} (K : Finset (Fin (2 * m))) :
    hodgeSign K =
      (∏ a : Fin m, if xIdx a ∉ K ∧ yIdx a ∈ K then (-1 : ℝ) else 1) *
      ((-1 : ℝ) ^ ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
        ((if xIdx a ∈ K then 1 else 0) + (if yIdx a ∈ K then 1 else 0)) *
        ((if xIdx b ∈ K then 1 else 0) + (if yIdx b ∈ K then 1 else 0))) := by
  let d : Fin m → ℕ := fun a => (if xIdx a ∈ K then 1 else 0) + (if yIdx a ∈ K then 1 else 0)
  have hsum_pair : ∀ f : Fin (2 * m) → ℕ,
      ∑ j : Fin (2 * m), f j = ∑ a : Fin m, (f (xIdx a) + f (yIdx a)) := by
    intro f
    have hsplit : (Finset.univ : Finset (Fin (2 * m))) =
        (Finset.univ.image xIdx) ∪ (Finset.univ.image yIdx) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      rcases fin2m_eq_xIdx_or_yIdx j with h | h
      · exact Or.inl ⟨pairIdx j, h.symm⟩
      · exact Or.inr ⟨pairIdx j, h.symm⟩
    have hdisj : Disjoint (Finset.univ.image (xIdx (m := m))) (Finset.univ.image yIdx) := by
      rw [Finset.disjoint_left]
      rintro _ hx hy
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, hb⟩
      exact xIdx_ne_yIdx a b hb.symm
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => xIdx_injective h),
      Finset.sum_image (fun _ _ _ _ h => yIdx_injective h),
      Finset.sum_add_distrib]
  have hcard_lt : ∀ i : Fin (2 * m), (Kᶜ.filter (· < i)).card =
      ∑ j : Fin (2 * m), if j < i ∧ j ∉ K then 1 else 0 := fun i => by
    have : Kᶜ.filter (· < i) = Finset.univ.filter (fun j => j < i ∧ j ∉ K) := by
      ext j; simp [and_comm]
    rw [this, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  have hlt_x : ∀ a : Fin m,
      (Kᶜ.filter (· < xIdx a)).card =
        ∑ b ∈ Finset.univ.filter (· < a), (2 - d b) := by
    intro a
    rw [hcard_lt, hsum_pair]
    have hterm : ∀ b : Fin m,
        ((if xIdx b < xIdx a ∧ xIdx b ∉ K then 1 else 0) +
          (if yIdx b < xIdx a ∧ yIdx b ∉ K then 1 else 0)) =
        if b < a then 2 - d b else 0 := fun b => by
      by_cases hba : b < a
      · have h1 : xIdx b < xIdx a := by change 2 * b.1 < 2 * a.1; omega
        have h2 : yIdx b < xIdx a := by change 2 * b.1 + 1 < 2 * a.1; omega
        simp only [h1, h2, hba, true_and, ite_true, d]
        by_cases hx : xIdx b ∈ K <;> by_cases hy : yIdx b ∈ K <;> simp [hx, hy]
      · have h1 : ¬(xIdx b < xIdx a) := by change ¬(2 * b.1 < 2 * a.1); omega
        have h2 : ¬(yIdx b < xIdx a) := by change ¬(2 * b.1 + 1 < 2 * a.1); omega
        simp [h1, h2, hba]
    simp_rw [hterm, Finset.sum_filter]
  have hlt_y : ∀ a : Fin m,
      (Kᶜ.filter (· < yIdx a)).card =
        (if xIdx a ∉ K then 1 else 0) + ∑ b ∈ Finset.univ.filter (· < a), (2 - d b) := by
    intro a
    rw [hcard_lt, hsum_pair]
    have hterm : ∀ b : Fin m,
        ((if xIdx b < yIdx a ∧ xIdx b ∉ K then 1 else 0) +
          (if yIdx b < yIdx a ∧ yIdx b ∉ K then 1 else 0)) =
        (if b = a then (if xIdx a ∉ K then 1 else 0) else 0) +
        (if b < a then 2 - d b else 0) := fun b => by
      by_cases hba : b = a
      · subst hba
        have h1 : xIdx b < yIdx b := xIdx_lt_yIdx b
        have h2 : ¬(yIdx b < yIdx b) := lt_irrefl _
        simp [h1]
      · by_cases hlt : b < a
        · have h1 : xIdx b < yIdx a := by change 2 * b.1 < 2 * a.1 + 1; omega
          have h2 : yIdx b < yIdx a := by change 2 * b.1 + 1 < 2 * a.1 + 1; omega
          simp only [h1, h2, hba, hlt, true_and, ite_true, ite_false, zero_add, d]
          by_cases hx : xIdx b ∈ K <;> by_cases hy : yIdx b ∈ K <;> simp [hx, hy]
        · have h1 : ¬(xIdx b < yIdx a) := by
            change ¬(2 * b.1 < 2 * a.1 + 1); have := Fin.val_ne_of_ne hba; omega
          have h2 : ¬(yIdx b < yIdx a) := by
            change ¬(2 * b.1 + 1 < 2 * a.1 + 1); omega
          simp [h1, h2, hba, hlt]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_filter]
  have hshuf : shuffleInv K Kᶜ =
      (∑ a : Fin m, if xIdx a ∉ K ∧ yIdx a ∈ K then 1 else 0) +
      (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a), d a * (2 - d b)) := by
    rw [shuffleInv]
    have h1 : ∑ i ∈ K, (Kᶜ.filter (· < i)).card =
        ∑ i : Fin (2 * m), if i ∈ K then (Kᶜ.filter (· < i)).card else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [h1, hsum_pair]
    simp_rw [hlt_x, hlt_y]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hx : xIdx a ∈ K <;> by_cases hy : yIdx a ∈ K
    · simp only [hx, hy, d, not_true_eq_false, false_and, ite_true, ite_false,
        zero_add, one_add_one_eq_two, two_mul, Finset.sum_add_distrib]
    · simp only [hx, hy, d, not_true_eq_false, and_false, ite_true, ite_false,
        add_zero, zero_add, one_mul]
    · simp only [hx, hy, d, not_false_eq_true, and_self, ite_true, ite_false,
        zero_add, one_mul]
    · simp only [hx, hy, d, not_false_eq_true, and_false, ite_true, ite_false,
        add_zero, zero_mul, Finset.sum_const_zero]
  rw [hodgeSign, hshuf, pow_add]
  congr 1
  · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Finset.sum_boole, Nat.cast_id]
  · have hpar : ∀ a b : Fin m, (-1 : ℝ) ^ (d a * (2 - d b)) = (-1 : ℝ) ^ (d a * d b) := by
      intro a b
      have hdb : d b ≤ 2 := by
        dsimp only [d]; by_cases hx : xIdx b ∈ K <;> by_cases hy : yIdx b ∈ K <;> simp [hx, hy]
      calc (-1 : ℝ) ^ (d a * (2 - d b))
          = (-1 : ℝ) ^ (d a * (2 - d b) + 2 * (d a * d b)) := by
              rw [pow_add, pow_mul]; norm_num
        _ = (-1 : ℝ) ^ (d a * d b + 2 * d a) := by
              congr 1
              have : d a * (2 - d b) + d a * d b = 2 * d a := by
                rw [← mul_add, Nat.sub_add_cancel hdb]; ring
              omega
        _ = (-1 : ℝ) ^ (d a * d b) := by
              rw [pow_add, pow_mul]; norm_num
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => hpar a b

/-- Complex Hodge star acts on every `holoBasisVec m p q P Q` by a unit phase times
`holoBasisVec m (m - q) (m - p) Qᶜ Pᶜ`. -/
theorem cHodgeStar_holoBasisVec {m p q : ℕ} (hpq : p + q ≤ 2 * m)
    (P : FormIdx m p) (Q : FormIdx m q) :
    cHodgeStar hpq (holoBasisVec m p q P Q) =
      (((-1 : ℂ) ^ p) * Complex.I ^ m *
        ((-1 : ℂ) ^ ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
          pairDeg P.val Q.val a * pairDeg P.val Q.val b)) •
        cExtFormCast (show (m - q) + (m - p) = 2 * m - (p + q) by
          have hp : p ≤ m := by
            have := P.prop; have := Finset.card_le_univ P.val; simp at this; omega
          have hq : q ≤ m := by
            have := Q.prop; have := Finset.card_le_univ Q.val; simp at this; omega
          omega)
          (holoBasisVec m (m - q) (m - p)
            (complIdx (show q + (m - q) = m by
              have := Q.prop; have := Finset.card_le_univ Q.val; simp at this; omega) Q)
            (complIdx (show p + (m - p) = m by
              have := P.prop; have := Finset.card_le_univ P.val; simp at this; omega) P)) := by
  have hp_le : p ≤ m := by
    have := P.prop; have := Finset.card_le_univ P.val; simp at this; omega
  have hq_le : q ≤ m := by
    have := Q.prop; have := Finset.card_le_univ Q.val; simp at this; omega
  apply (cExtBasis m (2 * m - (p + q))).repr.injective; ext L
  set K : FormIdx (2 * m) (p + q) := (complIdx (Nat.add_sub_of_le hpq)).symm L
  have hstar_repr : (cExtBasis m (2 * m - (p + q))).repr
      (cHodgeStar hpq (holoBasisVec m p q P Q)) L =
      ((hodgeSign K.val : ℝ) : ℂ) * (cExtBasis m (p + q)).repr (holoBasisVec m p q P Q) K := by
    rw [cExtBasis_repr_eq, cExtBasis_repr_eq]
    have hre := hodgeStarPair_repr (Nat.add_sub_of_le hpq) (holoBasisVec m p q P Q).re L
    have him := hodgeStarPair_repr (Nat.add_sub_of_le hpq) (holoBasisVec m p q P Q).im L
    apply Complex.ext
    · simpa [cHodgeStar, hodgeStar, K, complIdx, mapLinearIsometryEquiv_re] using hre
    · simpa [cHodgeStar, hodgeStar, K, complIdx, mapLinearIsometryEquiv_im] using him
  rw [hstar_repr, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, cExtFormCast_repr,
    holoBasisVec_repr, holoBasisVec_repr]
  have hKval : ∀ j : Fin (2 * m), j ∈ K.val ↔ j ∉ L.val := fun j => by
    change j ∈ L.valᶜ ↔ j ∉ L.val; simp
  have hdeg_check : (∀ a : Fin m,
      (decide (a ∈ P.val)).toNat + (decide (a ∈ Q.val)).toNat =
      (decide (xIdx a ∈ K.val)).toNat + (decide (yIdx a ∈ K.val)).toNat) ∨
      (∏ a : Fin m, slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
        (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) = 0) := by
    by_cases hall : ∀ a : Fin m,
        (decide (a ∈ P.val)).toNat + (decide (a ∈ Q.val)).toNat =
        (decide (xIdx a ∈ K.val)).toNat + (decide (yIdx a ∈ K.val)).toNat
    · exact Or.inl hall
    · push Not at hall; rcases hall with ⟨a, ha⟩
      exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ a)
        (slotCoeff_zero_of_deg_ne _ _ _ _ ha))
  rcases hdeg_check with hall | hzero
  · have hphase_p : ((-1 : ℂ) ^ p) = ∏ a : Fin m, if a ∈ P.val then (-1 : ℂ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter, P.prop]
    have hphase_i : (Complex.I : ℂ) ^ m = ∏ _a : Fin m, Complex.I := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsign_inter :
        (((-1 : ℝ) ^ ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
          ((if xIdx a ∈ K.val then 1 else 0) + (if yIdx a ∈ K.val then 1 else 0)) *
          ((if xIdx b ∈ K.val then 1 else 0) + (if yIdx b ∈ K.val then 1 else 0)) : ℝ) : ℂ) =
        (-1 : ℂ) ^ ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
          pairDeg P.val Q.val a * pairDeg P.val Q.val b := by
      have hd : ∀ a : Fin m,
          (if xIdx a ∈ K.val then 1 else 0) + (if yIdx a ∈ K.val then 1 else 0) =
          pairDeg P.val Q.val a := fun a => by
        have := hall a
        dsimp only [pairDeg]
        by_cases hP : a ∈ P.val <;> by_cases hQ : a ∈ Q.val <;>
          by_cases hX : xIdx a ∈ K.val <;> by_cases hY : yIdx a ∈ K.val <;>
          simp [hP, hQ, hX, hY] at this ⊢
      simp_rw [hd]; push_cast; rfl
    rw [hodgeSign_pair_factor K.val, Complex.ofReal_mul, hsign_inter, Complex.ofReal_prod,
      hphase_p, hphase_i, ← Finset.prod_mul_distrib]
    have hlocal : ∀ a : Fin m,
        (((if xIdx a ∉ K.val ∧ yIdx a ∈ K.val then (-1 : ℝ) else 1 : ℝ) : ℂ) *
          slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
            (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val))) =
        ((if a ∈ P.val then (-1 : ℂ) else 1) * Complex.I) *
          slotCoeff (decide (a ∉ Q.val)) (decide (a ∉ P.val))
            (decide (xIdx a ∈ L.val)) (decide (yIdx a ∈ L.val)) := fun a => by
      have hx : xIdx a ∈ K.val ↔ xIdx a ∉ L.val := hKval (xIdx a)
      have hy : yIdx a ∈ K.val ↔ yIdx a ∉ L.val := hKval (yIdx a)
      by_cases hP : a ∈ P.val <;> by_cases hQ : a ∈ Q.val <;>
        by_cases hX : xIdx a ∈ L.val <;> by_cases hY : yIdx a ∈ L.val <;>
        simp [slotCoeff, hP, hQ, hX, hY, hx, hy, ← mul_assoc, Complex.I_mul_I]
    calc (∏ a : Fin m, (((if xIdx a ∉ K.val ∧ yIdx a ∈ K.val then (-1 : ℝ) else 1 : ℝ) : ℂ))) *
          ((-1 : ℂ) ^ ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
            pairDeg P.val Q.val a * pairDeg P.val Q.val b) *
          (∏ a : Fin m, slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
            (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)))
        = ((-1 : ℂ) ^ ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
            pairDeg P.val Q.val a * pairDeg P.val Q.val b) *
          ∏ a : Fin m,
            (((if xIdx a ∉ K.val ∧ yIdx a ∈ K.val then (-1 : ℝ) else 1 : ℝ) : ℂ) *
              slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
                (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val))) := by
            rw [Finset.prod_mul_distrib]; ring
      _ = ((-1 : ℂ) ^ ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
            pairDeg P.val Q.val a * pairDeg P.val Q.val b) *
          ∏ a : Fin m,
            (((if a ∈ P.val then (-1 : ℂ) else 1) * Complex.I) *
              slotCoeff (decide (a ∉ Q.val)) (decide (a ∉ P.val))
                (decide (xIdx a ∈ L.val)) (decide (yIdx a ∈ L.val))) := by
            congr 1; exact Finset.prod_congr rfl fun a _ => hlocal a
      _ = (∏ a : Fin m,
            ((if a ∈ P.val then (-1 : ℂ) else 1) * Complex.I *
              ((-1 : ℂ) ^ ∑ b ∈ Finset.univ.filter (· < a),
                pairDeg P.val Q.val a * pairDeg P.val Q.val b) *
              slotCoeff (decide (a ∉ Q.val)) (decide (a ∉ P.val))
                (decide (xIdx a ∈ L.val)) (decide (yIdx a ∈ L.val)))) := by
            simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
      _ = _ := by
            have hc1 : ∀ a : Fin m,
                decide (a ∈ (complIdx (show q + (m - q) = m by omega) Q).val) =
                  decide (a ∉ Q.val) := fun a => by simp [complIdx_val]
            have hc2 : ∀ a : Fin m,
                decide (a ∈ (complIdx (show p + (m - p) = m by omega) P).val) =
                  decide (a ∉ P.val) := fun a => by simp [complIdx_val]
            simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hc1, hc2]
  · rw [hzero, mul_zero]
    have hzero_rhs :
        ∏ a : Fin m, slotCoeff (decide (a ∈ (complIdx (show q + (m - q) = m by omega) Q).val))
          (decide (a ∈ (complIdx (show p + (m - p) = m by omega) P).val))
          (decide (xIdx a ∈ L.val)) (decide (yIdx a ∈ L.val)) = 0 := by
      by_contra hne
      have hne' : ∀ a : Fin m,
          slotCoeff (decide (a ∉ Q.val)) (decide (a ∉ P.val))
            (decide (xIdx a ∈ L.val)) (decide (yIdx a ∈ L.val)) ≠ 0 := by
        intro a hz
        apply hne
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simpa [complIdx_val] using hz)
      have hneq : ∃ a : Fin m,
          slotCoeff (decide (a ∈ P.val)) (decide (a ∈ Q.val))
            (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) = 0 :=
        (Finset.prod_eq_zero_iff.mp hzero).imp fun _ ha => ha.2
      rcases hneq with ⟨a, ha⟩
      have hnz := hne' a
      have hx : xIdx a ∈ K.val ↔ xIdx a ∉ L.val := hKval (xIdx a)
      have hy : yIdx a ∈ K.val ↔ yIdx a ∉ L.val := hKval (yIdx a)
      by_cases hP : a ∈ P.val <;> by_cases hQ : a ∈ Q.val <;>
        by_cases hX : xIdx a ∈ L.val <;> by_cases hY : yIdx a ∈ L.val <;>
        simp [slotCoeff, hP, hQ, hX, hY, hx, hy] at ha hnz
    rw [hzero_rhs, mul_zero]

/-- Complex Hodge star maps `FormPQ m p q` into `FormPQ m (m - q) (m - p)`. -/
theorem cHodgeStar_mem_formPQ {m p q : ℕ} (hp : p ≤ m) (hq : q ≤ m)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    cExtFormCast (show 2 * m - (p + q) = (m - q) + (m - p) by omega)
      (cHodgeStar (by omega : p + q ≤ 2 * m) α) ∈ FormPQ m (m - q) (m - p) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro _ ⟨⟨P, Q⟩, rfl⟩
    rw [cHodgeStar_holoBasisVec (by omega : p + q ≤ 2 * m) P Q, map_smul,
      cExtFormCast_cExtFormCast, cExtFormCast_refl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩)
  · simp
  · intro u v _ _ hu hv
    rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
  · intro z u _ hu
    rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hu

/-- Conjugate-linear Hodge star maps `FormPQ m p q` into `FormPQ m (m - p) (m - q)`. -/
theorem barHodgeStar_mem_formPQ {m p q : ℕ} (hp : p ≤ m) (hq : q ≤ m)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    cExtFormCast (show 2 * m - (p + q) = (m - p) + (m - q) by omega)
      (barHodgeStar (by omega) α) ∈ FormPQ m (m - p) (m - q) := by
  have hs := cHodgeStar_mem_formPQ hp hq hα
  have hc := cconj_mem_formPQ hs
  have heq : cExtFormCast (show 2 * m - (p + q) = (m - p) + (m - q) by omega)
      (barHodgeStar (by omega) α) =
      cExtFormCast (Nat.add_comm (m - q) (m - p))
        (Complexify.cconj (cExtFormCast (show 2 * m - (p + q) = (m - q) + (m - p) by omega)
          (cHodgeStar (by omega) α))) := by
    rw [barHodgeStar]
    have h1 : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : CExtForm m a),
        cExtFormCast h2 (Complexify.cconj (cExtFormCast h1 x)) =
        cExtFormCast (h1.trans h2) (Complexify.cconj x) := by
      intro a b c h1 h2 x; subst h1; subst h2; rfl
    exact (h1 _ _ _).symm
  rw [heq]; exact hc

end BotgeAnalysis2Lean.Kahler
