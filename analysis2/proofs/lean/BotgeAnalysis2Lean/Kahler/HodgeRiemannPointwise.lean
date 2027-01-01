/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.CurvedKahlerAlgebra
public import BotgeAnalysis2Lean.Kahler.PointwiseLefschetz

/-!
# Pointwise Weil operator and primitive Hodge star identity (Theorem 4.5, Part A)

Proves the exact Weil primitive Hodge star identity on `CExtForm m k` (`p + q = k ≤ m`)
via a direct combinatorial telescoping argument on `holoBasisVec` (avoiding tensor-product
decompositions entirely):

* `weilFactor p q`: `i^{p - q} = i^p * (-i)^q`.
* `primitiveStarSign k`: `(-1)^{k(k+1)/2}`.
* `disjoint_sum_eq_neg_one_pow`: for any finite set `W`, `j : ℕ`, and `f : {A ⊆ W | |A| = j} → ℂ`
  satisfying `∑_{a ∈ W \ B} f(B ∪ {a}) = 0` for every `|B| = j - 1`, we have
  `∑_{C ⊆ W, |C| = j, Disjoint C A} f(C) = (-1)^j f(A)`.
* `iterL_holoBasisVec`: exact coordinate expansion of `L^r / r!` on `holoBasisVec`.
* `flatPointwise_weil_primitive_star`: for every primitive `α ∈ FormPQ m p q` (`p + q = k ≤ m`),
  `cHodgeStar hk α = (primitiveStarSign k * weilFactor p q / (m - k)!) • L^{m - k} α`.
* `curvedPointwise_weil_primitive_star`: transported pointwise to any Hermitian SPD matrix `A`
  via unitary conjugation `spdSqrt A`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part A: Weil scalar factors and sign identities -/

/-- Weil scalar factor `i^{p - q} = i^p * (-i)^q ∈ ℂ`. -/
def weilFactor (p q : ℕ) : ℂ := Complex.I ^ p * (-Complex.I) ^ q

/-- Primitive Hodge star sign `(-1)^{k(k + 1)/2} ∈ ℂ`. -/
def primitiveStarSign (k : ℕ) : ℂ := (-1 : ℂ) ^ (k * (k + 1) / 2)

/-- Hodge–Riemann bilinear form sign `(-1)^{k(k - 1)/2} ∈ ℂ`. -/
def hodgeRiemannSign (k : ℕ) : ℂ := (-1 : ℂ) ^ (k * (k - 1) / 2)

theorem weilFactor_conj (p q : ℕ) :
    starRingEnd ℂ (weilFactor p q) = weilFactor q p := by
  simp only [weilFactor, map_mul, map_pow, map_neg, Complex.conj_I, neg_neg]
  exact mul_comm _ _

theorem weilFactor_mul_swap (p q : ℕ) :
    weilFactor p q * weilFactor q p = 1 := by
  simp only [weilFactor]
  have h : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
  calc Complex.I ^ p * (-Complex.I) ^ q * (Complex.I ^ q * (-Complex.I) ^ p)
      = (Complex.I * (-Complex.I)) ^ p * (Complex.I * (-Complex.I)) ^ q := by
        rw [mul_pow, mul_pow]; ring
    _ = 1 := by simp [h]

theorem pairDeg_inter_sum_parity {m : ℕ} (P Q : Finset (Fin m)) :
    (-1 : ℂ) ^ (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
        pairDeg P Q a * pairDeg P Q b) =
      (-1 : ℂ) ^ ((P.card + Q.card) * (P.card + Q.card - 1) / 2) *
        (-1 : ℂ) ^ (P ∩ Q).card := by
  let S : Finset (Fin m) := symmDiff P Q
  let j : ℕ := (P ∩ Q).card
  have hcard : P.card + Q.card = S.card + 2 * j := by
    have h1 := Finset.card_union_add_card_inter P Q
    have h2 : P ∪ Q = S ∪ (P ∩ Q) := by
      ext a; simp only [S, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
    have h3 : Disjoint S (P ∩ Q) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      simp only [S, Finset.mem_symmDiff, Finset.mem_inter] at ha1 ha2; tauto
    rw [h2, Finset.card_union_of_disjoint h3] at h1
    omega
  have hpar_term : ∀ a b : Fin m,
      (-1 : ℂ) ^ (pairDeg P Q a * pairDeg P Q b) =
        (-1 : ℂ) ^ ((if a ∈ S then 1 else 0) * (if b ∈ S then 1 else 0)) := fun a b => by
    have hmod : ∀ x : Fin m, pairDeg P Q x % 2 = (if x ∈ S then 1 else 0) := fun x => by
      dsimp only [pairDeg, S]
      by_cases hxP : x ∈ P <;> by_cases hxQ : x ∈ Q <;>
        simp [Finset.mem_symmDiff, hxP, hxQ]
    have hmul : (pairDeg P Q a * pairDeg P Q b) % 2 =
        ((if a ∈ S then 1 else 0) * (if b ∈ S then 1 else 0)) % 2 := by
      rw [Nat.mul_mod, hmod a, hmod b]
    exact by
      rw [← Nat.div_add_mod (pairDeg P Q a * pairDeg P Q b) 2,
        ← Nat.div_add_mod ((if a ∈ S then 1 else 0) * (if b ∈ S then 1 else 0)) 2,
        pow_add, pow_add, pow_mul, pow_mul, hmul]
      norm_num
  have hlhs : (-1 : ℂ) ^ (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
        pairDeg P Q a * pairDeg P Q b) =
      (-1 : ℂ) ^ (S.card * (S.card - 1) / 2) := by
    simp_rw [← Finset.prod_pow_eq_pow_sum, hpar_term, Finset.prod_pow_eq_pow_sum]
    have hcnt : ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
        (if a ∈ S then 1 else 0) * (if b ∈ S then 1 else 0) =
        S.card * (S.card - 1) / 2 := by
      have h1 : ∀ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
          (if a ∈ S then 1 else 0) * (if b ∈ S then 1 else 0) =
          if a ∈ S then (S.filter (· < a)).card else 0 := fun a => by
        by_cases ha : a ∈ S
        · simp only [ha, ite_true, one_mul, Finset.sum_boole, Nat.cast_id]
          congr 1; ext b; simp [and_comm]
        · simp [ha]
      simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      -- `∑ a ∈ S, (S.filter (· < a)).card = S.card.choose 2`.
      have hcard_sum : ∀ (T : Finset (Fin m)),
          ∑ a ∈ T, (T.filter (· < a)).card = T.card * (T.card - 1) / 2 := by
        intro T
        induction T using Finset.strongInduction with
        | H T ih =>
          by_cases hne : T.Nonempty
          · let mx := T.max' hne
            let T' := T.erase mx
            have hT_eq : T = insert mx T' := (Finset.insert_erase (T.max'_mem hne)).symm
            have hmx_not : mx ∉ T' := Finset.notMem_erase mx T
            have hlt_all : ∀ b ∈ T', b < mx := fun b hb =>
              lt_of_le_of_ne (T.le_max' b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)
            have hstep : ∑ a ∈ T, (T.filter (· < a)).card =
                T'.card + ∑ a ∈ T', (T'.filter (· < a)).card := by
              conv_lhs => rw [hT_eq]
              rw [Finset.sum_insert hmx_not]
              congr 1
              · congr 1; ext b
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hb, hlt⟩
                  · exact absurd hlt (lt_irrefl _)
                  · exact hb
                · intro hb; exact ⟨Or.inr hb, hlt_all b hb⟩
              · refine Finset.sum_congr rfl fun a ha => ?_
                congr 1; ext b
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hb, hlt⟩
                  · exact absurd (lt_trans hlt (hlt_all a ha)) (lt_irrefl _)
                  · exact ⟨hb, hlt⟩
                · rintro ⟨hb, hlt⟩; exact ⟨Or.inr hb, hlt⟩
            rw [hstep, ih T' (Finset.erase_ssubset (T.max'_mem hne))]
            have hc : T.card = T'.card + 1 := by
              rw [Finset.card_erase_of_mem (T.max'_mem hne)]
              exact (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm
            rw [hc]
            cases hc' : T'.card with
            | zero => simp
            | succ r =>
              have hsub : r + 1 + 1 - 1 = r + 1 := by omega
              have hsub2 : r + 1 - 1 = r := by omega
              have heq : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
              rw [hsub, hsub2, heq, Nat.add_mul_div_left _ _ (by norm_num)]
              omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      exact hcard_sum S
    rw [hcnt]
  rw [hlhs, hcard, ← pow_add]
  have hdiff_mod : ((S.card + 2 * j) * (S.card + 2 * j - 1) / 2 + j) % 2 =
      (S.card * (S.card - 1) / 2) % 2 := by
    cases hs : S.card with
    | zero =>
      cases j with
      | zero => simp
      | succ j' =>
        have h1 : 2 * (j' + 1) * (2 * (j' + 1) - 1) / 2 = (j' + 1) * (2 * j' + 1) := by
          have : 2 * (j' + 1) - 1 = 2 * j' + 1 := by omega
          rw [this, mul_assoc, Nat.mul_div_right _ (by norm_num)]
        have h2 : (j' + 1) * (2 * j' + 1) + (j' + 1) = 2 * ((j' + 1) * (j' + 1)) := by ring
        rw [zero_add, h1, h2, Nat.mul_mod_right]
    | succ s' =>
      have h1 : (s' + 1 + 2 * j) * (s' + 1 + 2 * j - 1) / 2 =
          (s' + 1) * s' / 2 + j * (2 * s' + 2 * j + 1) := by
        have hsub : s' + 1 + 2 * j - 1 = s' + 2 * j := by omega
        rw [hsub]
        have heq : (s' + 1 + 2 * j) * (s' + 2 * j) =
            (s' + 1) * s' + 2 * (j * (2 * s' + 2 * j + 1)) := by ring
        rw [heq, Nat.add_mul_div_left _ _ (by norm_num)]
      have h2 : (s' + 1) * s' / 2 + j * (2 * s' + 2 * j + 1) + j =
          (s' + 1) * s' / 2 + 2 * (j * (s' + j + 1)) := by ring
      rw [Nat.add_sub_cancel, h1, h2, Nat.add_mul_mod_self_left]
  rw [← Nat.div_add_mod (S.card * (S.card - 1) / 2) 2,
    ← Nat.div_add_mod ((S.card + 2 * j) * (S.card + 2 * j - 1) / 2 + j) 2,
    pow_add, pow_add, pow_mul, pow_mul, hdiff_mod]
  norm_num

theorem cHodgeStar_holoBasisVec_weil {m p q : ℕ} (hkm : p + q ≤ m)
    (P : FormIdx m p) (Q : FormIdx m q) :
    cHodgeStar (by omega : p + q ≤ 2 * m) (holoBasisVec m p q P Q) =
      (primitiveStarSign (p + q) * weilFactor p q * Complex.I ^ (m - (p + q)) *
        (-1 : ℂ) ^ (P.val ∩ Q.val).card) •
        cExtFormCast (show (m - q) + (m - p) = 2 * m - (p + q) by
          have hp : p ≤ m := by omega
          have hq : q ≤ m := by omega
          omega)
          (holoBasisVec m (m - q) (m - p)
            (complIdx (show q + (m - q) = m by omega) Q)
            (complIdx (show p + (m - p) = m by omega) P)) := by
  rw [cHodgeStar_holoBasisVec (by omega : p + q ≤ 2 * m) P Q]
  congr 1
  rw [pairDeg_inter_sum_parity P.val Q.val, P.prop, Q.prop]
  have hIm : Complex.I ^ m = Complex.I ^ (p + q) * Complex.I ^ (m - (p + q)) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [hIm]
  have hsign : (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (-1 : ℂ) ^ (p + q) =
      primitiveStarSign (p + q) := by
    rw [primitiveStarSign, ← pow_add]
    have : (p + q) * (p + q - 1) / 2 + (p + q) = (p + q) * (p + q + 1) / 2 := by
      cases h : p + q with
      | zero => simp
      | succ k =>
        have : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [Nat.add_sub_cancel, this, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [this]
  have hI : (-1 : ℂ) ^ p * Complex.I ^ (p + q) = (-1 : ℂ) ^ (p + q) * weilFactor p q := by
    rw [weilFactor, pow_add, pow_add]
    have h1 : (-Complex.I) ^ q = (-1 : ℂ) ^ q * Complex.I ^ q := by
      rw [show -Complex.I = (-1 : ℂ) * Complex.I by ring, mul_pow]
    have h2 : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
      rw [← mul_pow]; norm_num
    rw [h1]
    linear_combination (Complex.I ^ p * Complex.I ^ q * (-1 : ℂ) ^ p) * h2.symm
  calc (-1 : ℂ) ^ p * (Complex.I ^ (p + q) * Complex.I ^ (m - (p + q))) *
        ((-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (-1 : ℂ) ^ (P.val ∩ Q.val).card)
      = ((-1 : ℂ) ^ p * Complex.I ^ (p + q)) * (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) *
          Complex.I ^ (m - (p + q)) * (-1 : ℂ) ^ (P.val ∩ Q.val).card := by ring
    _ = ((-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * (-1 : ℂ) ^ (p + q)) *
          weilFactor p q * Complex.I ^ (m - (p + q)) * (-1 : ℂ) ^ (P.val ∩ Q.val).card := by
          rw [hI]; ring
    _ = _ := by rw [hsign]

/-! ### Part B: Combinatorial telescoping lemma for primitive forms -/

/-- **Combinatorial primitive telescoping identity**: for any finite set `W`, `j : ℕ`, and
`f : Finset α → ℂ` supported on `j`-element subsets of `W`, if `∑_{a ∈ W \ B} f(insert a B) = 0`
for every `(j - 1)`-element subset `B ⊆ W`, then for every `j`-element subset `A ⊆ W`:
`∑_{C ⊆ W, |C| = j, Disjoint C A} f(C) = (-1)^j * f(A)`. -/
theorem disjoint_sum_eq_neg_one_pow {α : Type*} [DecidableEq α]
    (W : Finset α) (j : ℕ) (f : Finset α → ℂ)
    (hprim : ∀ B ∈ W.powersetCard (j - 1),
      j ≠ 0 → ∑ a ∈ W \ B, f (insert a B) = 0)
    (A : Finset α) (hA : A ∈ W.powersetCard j) :
    ∑ C ∈ (W.powersetCard j).filter (fun C => Disjoint C A), f C =
      (-1 : ℂ) ^ j * f A := by
  cases j with
  | zero =>
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hA).2
    subst hA0
    have hfilt : (W.powersetCard 0).filter (fun C => Disjoint C ∅) = {∅} := by
      ext C; simp
    rw [hfilt, Finset.sum_singleton, pow_zero, one_mul]
  | succ j' =>
    let S : ℕ → ℂ := fun t =>
      ∑ C ∈ (W.powersetCard (j' + 1)).filter (fun C => (C ∩ A).card = t), f C
    have hrec : ∀ t : ℕ, t ≤ j' →
        ((t + 1 : ℕ) : ℂ) * S (t + 1) + ((j' + 1 - t : ℕ) : ℂ) * S t = 0 := by
      intro t ht
      have h0 : ∑ B ∈ (W.powersetCard j').filter (fun B => (B ∩ A).card = t),
          ∑ a ∈ W \ B, f (insert a B) = 0 :=
        Finset.sum_eq_zero fun B hB =>
          hprim B (Finset.mem_filter.mp hB).1 (Nat.succ_ne_zero j')
      have hsplit : ∀ B ∈ (W.powersetCard j').filter (fun B => (B ∩ A).card = t),
          ∑ a ∈ W \ B, f (insert a B) =
            (∑ a ∈ A \ B, f (insert a B)) + (∑ a ∈ (W \ A) \ B, f (insert a B)) := by
        intro B _
        have hAW : A ⊆ W := (Finset.mem_powersetCard.mp hA).1
        rw [← Finset.sum_union]
        · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨haW, haB⟩ => by by_cases haA : a ∈ A <;> simp [haW, haB, haA],
            fun h => by
              rcases h with ⟨haA, haB⟩ | ⟨⟨haW, _⟩, haB⟩
              · exact ⟨hAW haA, haB⟩
              · exact ⟨haW, haB⟩⟩
        · rw [Finset.disjoint_left]; intro a ha1 ha2
          simp only [Finset.mem_sdiff] at ha1 ha2; exact ha2.1.2 ha1.1
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at h0
      have hd1 : ∑ B ∈ (W.powersetCard j').filter (fun B => (B ∩ A).card = t),
          ∑ a ∈ A \ B, f (insert a B) = ((t + 1 : ℕ) : ℂ) * S (t + 1) := by
        let L := ((W.powersetCard j').filter (fun B => (B ∩ A).card = t)).sigma (fun B => A \ B)
        let R := ((W.powersetCard (j' + 1)).filter (fun C => (C ∩ A).card = t + 1)).sigma
          (fun C => C ∩ A)
        calc ∑ B ∈ (W.powersetCard j').filter (fun B => (B ∩ A).card = t),
              ∑ a ∈ A \ B, f (insert a B)
            = ∑ p ∈ L, f (insert p.2 p.1) := by
              exact (Finset.sum_sigma
                ((W.powersetCard j').filter (fun B => (B ∩ A).card = t))
                (fun B => A \ B) (fun p => f (insert p.2 p.1))).symm
          _ = ∑ p ∈ R, f p.1 := by
              refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
              · rintro ⟨B, a⟩ hp
                simp only [L, R, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
                  Finset.mem_sdiff, Finset.mem_inter] at hp ⊢
                rcases hp with ⟨⟨⟨hBW, hBc⟩, hBA⟩, haA, haB⟩
                refine ⟨⟨⟨Finset.insert_subset ((Finset.mem_powersetCard.mp hA).1 haA) hBW, by
                    rw [Finset.card_insert_of_notMem haB, hBc]⟩, by
                    rw [Finset.insert_inter_of_mem haA,
                      Finset.card_insert_of_notMem (by simp [haB]), hBA]⟩,
                  Finset.mem_insert_self a B, haA⟩
              · rintro ⟨B₁, a₁⟩ hp₁ ⟨B₂, a₂⟩ hp₂ heq
                have ha : a₁ = a₂ := congrArg Sigma.snd heq; subst ha
                simp only [L, Finset.mem_sigma, Finset.mem_sdiff] at hp₁ hp₂
                have hB : B₁ = B₂ := by
                  have := congrArg (fun X => X.erase a₁) (congrArg Sigma.fst heq)
                  rwa [Finset.erase_insert hp₁.2.2, Finset.erase_insert hp₂.2.2] at this
                subst hB; rfl
              · rintro ⟨C, a⟩ hp
                simp only [L, R, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
                  Finset.mem_inter, Finset.mem_sdiff] at hp ⊢
                rcases hp with ⟨⟨⟨hCW, hCc⟩, hCA⟩, haC, haA⟩
                refine ⟨⟨C.erase a, a⟩, ⟨⟨⟨(Finset.erase_subset a C).trans hCW, by
                    rw [Finset.card_erase_of_mem haC, hCc]; omega⟩, by
                    have he : C.erase a ∩ A = (C ∩ A).erase a := by
                      ext x; simp
                    rw [he, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haC, haA⟩), hCA]
                    omega⟩, haA, Finset.notMem_erase a C⟩,
                  Sigma.ext (Finset.insert_erase haC) (heq_of_eq rfl)⟩
          _ = ∑ C ∈ (W.powersetCard (j' + 1)).filter (fun C => (C ∩ A).card = t + 1),
                ((C ∩ A).card : ℂ) * f C := by
              rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl fun C _ => by
                change ∑ _a ∈ C ∩ A, f C = _
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((t + 1 : ℕ) : ℂ) * S (t + 1) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun C hC => by rw [(Finset.mem_filter.mp hC).2]
      have hd2 : ∑ B ∈ (W.powersetCard j').filter (fun B => (B ∩ A).card = t),
          ∑ a ∈ (W \ A) \ B, f (insert a B) = ((j' + 1 - t : ℕ) : ℂ) * S t := by
        let L := ((W.powersetCard j').filter (fun B => (B ∩ A).card = t)).sigma
          (fun B => (W \ A) \ B)
        let R := ((W.powersetCard (j' + 1)).filter (fun C => (C ∩ A).card = t)).sigma
          (fun C => C \ A)
        calc ∑ B ∈ (W.powersetCard j').filter (fun B => (B ∩ A).card = t),
              ∑ a ∈ (W \ A) \ B, f (insert a B)
            = ∑ p ∈ L, f (insert p.2 p.1) := by
              refine (Finset.sum_sigma
                ((W.powersetCard j').filter (fun B => (B ∩ A).card = t))
                (fun B => (W \ A) \ B) (fun p => f (insert p.2 p.1))).symm
          _ = ∑ p ∈ R, f p.1 := by
              refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
              · rintro ⟨B, a⟩ hp
                simp only [L, R, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
                  Finset.mem_sdiff] at hp ⊢
                rcases hp with ⟨⟨⟨hBW, hBc⟩, hBA⟩, ⟨haW, haA⟩, haB⟩
                refine ⟨⟨⟨Finset.insert_subset haW hBW, by
                    rw [Finset.card_insert_of_notMem haB, hBc]⟩, by
                    rw [Finset.insert_inter_of_notMem haA, hBA]⟩,
                  Finset.mem_insert_self a B, haA⟩
              · rintro ⟨B₁, a₁⟩ hp₁ ⟨B₂, a₂⟩ hp₂ heq
                have ha : a₁ = a₂ := congrArg Sigma.snd heq; subst ha
                simp only [L, Finset.mem_sigma, Finset.mem_sdiff] at hp₁ hp₂
                have hB : B₁ = B₂ := by
                  have := congrArg (fun X => X.erase a₁) (congrArg Sigma.fst heq)
                  rwa [Finset.erase_insert hp₁.2.2, Finset.erase_insert hp₂.2.2] at this
                subst hB; rfl
              · rintro ⟨C, a⟩ hp
                simp only [L, R, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
                  Finset.mem_sdiff] at hp ⊢
                rcases hp with ⟨⟨⟨hCW, hCc⟩, hCA⟩, haC, haA⟩
                refine ⟨⟨C.erase a, a⟩, ⟨⟨⟨(Finset.erase_subset a C).trans hCW, by
                    rw [Finset.card_erase_of_mem haC, hCc]; omega⟩, by
                    have he : C.erase a ∩ A = C ∩ A := by
                      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
                      exact ⟨fun ⟨⟨_, hxC⟩, hxA⟩ => ⟨hxC, hxA⟩,
                        fun ⟨hxC, hxA⟩ => ⟨⟨fun h => haA (h ▸ hxA), hxC⟩, hxA⟩⟩
                    rw [he, hCA]⟩, ⟨hCW haC, haA⟩, Finset.notMem_erase a C⟩,
                  Sigma.ext (Finset.insert_erase haC) (heq_of_eq rfl)⟩
          _ = ∑ C ∈ (W.powersetCard (j' + 1)).filter (fun C => (C ∩ A).card = t),
                ((C \ A).card : ℂ) * f C := by
              rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl fun C _ => by
                change ∑ _a ∈ C \ A, f C = _
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((j' + 1 - t : ℕ) : ℂ) * S t := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun C hC => ?_
              rcases Finset.mem_filter.mp hC with ⟨hCW, hCA⟩
              have hcard_s : (C \ A).card = j' + 1 - t := by
                have := Finset.card_sdiff_add_card_inter C A
                rw [(Finset.mem_powersetCard.mp hCW).2, hCA] at this; omega
              rw [hcard_s]
      rw [hd1, hd2] at h0
      exact h0
    have htele : ∀ r : ℕ, r ≤ j' + 1 →
        S (j' + 1 - r) = (-1 : ℂ) ^ r * ((j' + 1).choose r : ℂ) * S (j' + 1) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep := hrec (j' - r) (by omega)
        have h1 : j' - r + 1 = j' + 1 - r := by omega
        have h2 : j' + 1 - (j' - r) = r + 1 := by omega
        have h3 : j' - r = j' + 1 - (r + 1) := by omega
        rw [h1, h2, h3, ih (by omega)] at hstep
        have hch : ((r + 1 : ℕ) : ℂ) * ((j' + 1).choose (r + 1) : ℂ) =
            ((j' + 1 - r : ℕ) : ℂ) * ((j' + 1).choose r : ℂ) := by
          have := Nat.choose_succ_right_eq (j' + 1) r
          exact_mod_cast (by linarith : (r + 1) * (j' + 1).choose (r + 1) =
            (j' + 1 - r) * (j' + 1).choose r)
        have hr_ne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        refine mul_left_cancel₀ hr_ne ?_
        have hmul : ((r + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (r + 1) * ((j' + 1).choose (r + 1) : ℂ) *
            S (j' + 1)) =
            (-1 : ℂ) ^ (r + 1) * (((j' + 1 - r : ℕ) : ℂ) * ((j' + 1).choose r : ℂ)) *
              S (j' + 1) := by
          rw [← hch]; ring
        rw [hmul, pow_succ]
        linear_combination hstep
    have h0_eq : S 0 = (-1 : ℂ) ^ (j' + 1) * S (j' + 1) := by
      have := htele (j' + 1) le_rfl
      simpa using this
    have hS0 : S 0 = ∑ C ∈ (W.powersetCard (j' + 1)).filter (fun C => Disjoint C A), f C := by
      dsimp only [S]; congr 1; ext C
      simp [Finset.disjoint_iff_inter_eq_empty, Finset.card_eq_zero]
    have hSfull : S (j' + 1) = f A := by
      have hfilt : (W.powersetCard (j' + 1)).filter (fun C => (C ∩ A).card = j' + 1) = {A} := by
        ext C; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hCc⟩, hCA⟩
          have hsub : C ∩ A = C :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have hsub2 : C ∩ A = A :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [hCA, (Finset.mem_powersetCard.mp hA).2])
          exact hsub.symm.trans hsub2
        · rintro rfl
          exact ⟨Finset.mem_powersetCard.mp hA, by
            rw [Finset.inter_self, (Finset.mem_powersetCard.mp hA).2]⟩
      dsimp only [S]; rw [hfilt, Finset.sum_singleton]
    rw [← hS0, h0_eq, hSfull]

/-! ### Part C: Exact `L^r / r!` expansion and pointwise Weil primitive Hodge star identity -/

/-- Helper forming `holoBasisVec (P ∪ S) (Q ∪ S)` in degree `p + q + 2r` when
`S ⊆ (P ∪ Q)ᶜ` and `|S| = r`, and `0` otherwise. -/
def holoBasisUnion {m p q : ℕ} (P : FormIdx m p) (Q : FormIdx m q) (r : ℕ)
    (S : Finset (Fin m)) : CExtForm m (p + q + 2 * r) :=
  if h : S ⊆ (P.val ∪ Q.val)ᶜ ∧ S.card = r then
    have hdP : Disjoint P.val S :=
      Finset.disjoint_left.mpr fun _ haP haS =>
        Finset.mem_compl.mp (h.1 haS) (Finset.mem_union_left _ haP)
    have hdQ : Disjoint Q.val S :=
      Finset.disjoint_left.mpr fun _ haQ haS =>
        Finset.mem_compl.mp (h.1 haS) (Finset.mem_union_right _ haQ)
    cExtFormCast (show (p + r) + (q + r) = p + q + 2 * r by omega)
      (holoBasisVec m (p + r) (q + r)
        ⟨P.val ∪ S, by change (P.val ∪ S).card = p + r
                       rw [Finset.card_union_of_disjoint hdP, P.prop, h.2]⟩
        ⟨Q.val ∪ S, by change (Q.val ∪ S).card = q + r
                       rw [Finset.card_union_of_disjoint hdQ, Q.prop, h.2]⟩)
  else 0

theorem holoBasisUnion_eq_cast {m p q r : ℕ} (P : FormIdx m p) (Q : FormIdx m q)
    (S : Finset (Fin m)) (hS : S ⊆ (P.val ∪ Q.val)ᶜ) (hcard : S.card = r)
    (P' : FormIdx m (p + r)) (Q' : FormIdx m (q + r))
    (hP' : P'.val = P.val ∪ S) (hQ' : Q'.val = Q.val ∪ S) :
    holoBasisUnion P Q r S =
      cExtFormCast (show (p + r) + (q + r) = p + q + 2 * r by omega)
        (holoBasisVec m (p + r) (q + r) P' Q') := by
  dsimp only [holoBasisUnion]
  rw [dite_eq_left ⟨hS, hcard⟩]
  congr 1; congr 1
  · exact Subtype.ext hP'.symm
  · exact Subtype.ext hQ'.symm

/-- Double-counting helper for `iterL_holoBasisVec`. -/
private theorem sum_powersetCard_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    [Module ℂ β] (W : Finset α) (r : ℕ) (g : Finset α → β) :
    ∑ S ∈ W.powersetCard r, ∑ a ∈ W \ S, g (insert a S) =
      ((r + 1 : ℕ) : ℂ) • ∑ T ∈ W.powersetCard (r + 1), g T := by
  let L := (W.powersetCard r).sigma (fun S => W \ S)
  let R := (W.powersetCard (r + 1)).sigma (fun T => T)
  calc ∑ S ∈ W.powersetCard r, ∑ a ∈ W \ S, g (insert a S)
      = ∑ p ∈ L, g (insert p.2 p.1) := by
          exact (Finset.sum_sigma (W.powersetCard r) (fun S => W \ S)
            (fun p => g (insert p.2 p.1))).symm
    _ = ∑ p ∈ R, g p.1 := by
        refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨S, a⟩ hp
          simp only [L, R, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
          exact ⟨⟨Finset.insert_subset hp.2.1 hp.1.1, by
            rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]⟩, Finset.mem_insert_self a S⟩
        · rintro ⟨S₁, a₁⟩ hp₁ ⟨S₂, a₂⟩ hp₂ heq
          have ha : a₁ = a₂ := congrArg Sigma.snd heq; subst ha
          simp only [L, Finset.mem_sigma, Finset.mem_sdiff] at hp₁ hp₂
          have hS : S₁ = S₂ := by
            have := congrArg (fun X => X.erase a₁) (congrArg Sigma.fst heq)
            rwa [Finset.erase_insert hp₁.2.2, Finset.erase_insert hp₂.2.2] at this
          subst hS; rfl
        · rintro ⟨T, a⟩ hp
          simp only [L, R, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
          exact ⟨⟨T.erase a, a⟩, ⟨⟨(Finset.erase_subset a T).trans hp.1.1, by
              rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega⟩,
            hp.1.1 hp.2, Finset.notMem_erase a T⟩,
            Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)⟩
    _ = ∑ T ∈ W.powersetCard (r + 1), T.card • g T := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun T _ => ?_
        change ∑ _s ∈ T, g T = T.card • g T
        rw [Finset.sum_const]
    _ = ((r + 1 : ℕ) : ℂ) • ∑ T ∈ W.powersetCard (r + 1), g T := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [(Finset.mem_powersetCard.mp hT).2, ← Nat.cast_smul_eq_nsmul ℂ]

/-- Exact expansion of `L^r` on a holomorphic basis vector `holoBasisVec m p q P Q`. -/
theorem iterL_holoBasisVec {m p q : ℕ} (P : FormIdx m p) (Q : FormIdx m q) (r : ℕ) :
    (pointwiseSL2Rep m).iterL (p + q) r (holoBasisVec m p q P Q) =
      (Complex.I ^ r * (r.factorial : ℂ)) •
        ∑ S ∈ ((P.val ∪ Q.val)ᶜ).powersetCard r, holoBasisUnion P Q r S := by
  induction r with
  | zero =>
    simp only [SL2Rep.iterL_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_smul,
      Finset.powersetCard_zero, Finset.sum_singleton]
    have h := holoBasisUnion_eq_cast P Q ∅ (Finset.empty_subset _)
      (show (∅ : Finset (Fin m)).card = 0 from rfl) P Q (by simp) (by simp)
    rw [h, cExtFormCast_refl]; rfl
  | succ r ih =>
    rw [SL2Rep.iterL_succ, ih, map_smul, map_sum]
    change (Complex.I ^ r * (r.factorial : ℂ)) •
        ∑ S ∈ ((P.val ∪ Q.val)ᶜ).powersetCard r,
          lefschetzOp m (p + q + 2 * r) (holoBasisUnion P Q r S) = _
    have hterm : ∀ S ∈ ((P.val ∪ Q.val)ᶜ).powersetCard r,
        lefschetzOp m (p + q + 2 * r) (holoBasisUnion P Q r S) =
          Complex.I • ∑ a ∈ (P.val ∪ Q.val)ᶜ \ S, holoBasisUnion P Q (r + 1) (insert a S) := by
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      have hdP : Disjoint P.val S :=
        Finset.disjoint_left.mpr fun _ haP haS =>
          Finset.mem_compl.mp (hSsub haS) (Finset.mem_union_left _ haP)
      have hdQ : Disjoint Q.val S :=
        Finset.disjoint_left.mpr fun _ haQ haS =>
          Finset.mem_compl.mp (hSsub haS) (Finset.mem_union_right _ haQ)
      let PS : FormIdx m (p + r) :=
        ⟨P.val ∪ S, by change (P.val ∪ S).card = p + r
                       rw [Finset.card_union_of_disjoint hdP, P.prop, hScard]⟩
      let QS : FormIdx m (q + r) :=
        ⟨Q.val ∪ S, by change (Q.val ∪ S).card = q + r
                       rw [Finset.card_union_of_disjoint hdQ, Q.prop, hScard]⟩
      have hcast_L : ∀ {a b : ℕ} (hab : a = b) (x : CExtForm m a),
          lefschetzOp m b (cExtFormCast hab x) =
            cExtFormCast (show a + 2 = b + 2 by omega) (lefschetzOp m a x) := by
        intro a b hab x; subst hab; rfl
      rw [holoBasisUnion_eq_cast P Q S hSsub hScard PS QS rfl rfl,
        hcast_L, lefschetzOp_holoBasisVec, map_sum, Finset.smul_sum]
      have hfilt : ∑ a : Fin m,
          cExtFormCast (show ((p + r) + (q + r)) + 2 = p + q + 2 * (r + 1) by omega)
            (if ha : a ∉ PS.val ∧ a ∉ QS.val then
              Complex.I • cExtFormCast (show ((p + r) + 1) + ((q + r) + 1) =
                  ((p + r) + (q + r)) + 2 by omega)
                (holoBasisVec m ((p + r) + 1) ((q + r) + 1)
                  (insertIdx PS a ha.1) (insertIdx QS a ha.2))
            else 0) =
          ∑ a ∈ (P.val ∪ Q.val)ᶜ \ S,
            cExtFormCast (show ((p + r) + (q + r)) + 2 = p + q + 2 * (r + 1) by omega)
              (if ha : a ∉ PS.val ∧ a ∉ QS.val then
                Complex.I • cExtFormCast (show ((p + r) + 1) + ((q + r) + 1) =
                    ((p + r) + (q + r)) + 2 by omega)
                  (holoBasisVec m ((p + r) + 1) ((q + r) + 1)
                    (insertIdx PS a ha.1) (insertIdx QS a ha.2))
              else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
        have hnot : ¬(a ∉ PS.val ∧ a ∉ QS.val) := by
          intro ⟨h1, h2⟩; apply ha
          simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
          have h1' : ¬(a ∈ P.val ∨ a ∈ Q.val) := by
            rintro (hP | hQ)
            · exact h1 (Finset.mem_union_left _ hP)
            · exact h2 (Finset.mem_union_left _ hQ)
          exact ⟨h1', fun haS => h1 (Finset.mem_union_right _ haS)⟩
        rw [dite_eq_right hnot, map_zero]
      rw [hfilt]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union] at ha
      have haPQ : a ∉ PS.val ∧ a ∉ QS.val := by
        simp only [PS, QS, Finset.mem_union]; tauto
      rw [dite_eq_left haPQ, map_smul, cExtFormCast_cExtFormCast]
      congr 1
      have hsub' : insert a S ⊆ (P.val ∪ Q.val)ᶜ :=
        Finset.insert_subset (Finset.mem_compl.mpr (by simp [ha.1])) hSsub
      have hcard' : (insert a S).card = r + 1 := by
        rw [Finset.card_insert_of_notMem ha.2, hScard]
      exact (holoBasisUnion_eq_cast P Q (insert a S) hsub' hcard'
        (insertIdx PS a haPQ.1) (insertIdx QS a haPQ.2)
        (by simp [insertIdx_val, PS, Finset.union_insert])
        (by simp [insertIdx_val, QS, Finset.union_insert])).symm
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_smul,
      sum_powersetCard_insert ((P.val ∪ Q.val)ᶜ) r (holoBasisUnion P Q (r + 1)), smul_smul]
    congr 1
    rw [pow_succ, Nat.factorial_succ]
    push_cast; ring

/-- Helper forming the inner product of `α` with `holoBasisVec m p q P Q`. -/
def holoCoeff {m p q : ℕ} (α : CExtForm m (p + q)) (P : FormIdx m p) (Q : FormIdx m q) : ℂ :=
  ⟪holoBasisVec m p q P Q, α⟫_ℂ

/-- Coordinate expansion of `α ∈ FormPQ m p q` in `holoBasisVec m p q`. -/
theorem eq_sum_holoCoeff {m p q : ℕ} {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    α = ∑ pq : FormIdx m p × FormIdx m q, holoCoeff α pq.1 pq.2 • holoBasisVec m p q pq.1 pq.2 := by
  conv_lhs => rw [← projPQ_eq_self_of_mem hα]
  rw [projPQ_apply]
  rfl

/-- Primitivity condition `Λ α = 0` in coordinates: for every disjoint pair `(R, T)` and every
`(j - 1)`-subset `B ⊆ (R ∪ T)ᶜ`,
`∑_{a ∈ (R ∪ T)ᶜ \ B} c(R ∪ (insert a B), T ∪ (insert a B)) = 0`. -/
theorem holoCoeff_primitive_sum_zero {m p q : ℕ}
    {α : CExtForm m ((p + 1) + (q + 1))}
    (hα : α ∈ FormPQ m (p + 1) (q + 1))
    (hprim : dualLefschetzOp m (p + q)
      (cExtFormCast (show (p + 1) + (q + 1) = (p + q) + 2 by omega) α) = 0)
    (R T : Finset (Fin m)) (j : ℕ) (_hRT : Disjoint R T)
    (hR : R.card + j = p + 1) (hT : T.card + j = q + 1) (hj : j ≠ 0)
    (B : Finset (Fin m)) (hB : B ∈ ((R ∪ T)ᶜ).powersetCard (j - 1)) :
    let f : Finset (Fin m) → ℂ := fun C =>
      if hC : C ⊆ (R ∪ T)ᶜ ∧ C.card = j then
        have hdR : Disjoint R C := Finset.disjoint_left.mpr fun _ h1 h2 =>
          Finset.mem_compl.mp (hC.1 h2) (Finset.mem_union_left _ h1)
        have hdT : Disjoint T C := Finset.disjoint_left.mpr fun _ h1 h2 =>
          Finset.mem_compl.mp (hC.1 h2) (Finset.mem_union_right _ h1)
        holoCoeff α
          ⟨R ∪ C, by change (R ∪ C).card = p + 1
                     rw [Finset.card_union_of_disjoint hdR, ← hR, hC.2]⟩
          ⟨T ∪ C, by change (T ∪ C).card = q + 1
                     rw [Finset.card_union_of_disjoint hdT, ← hT, hC.2]⟩
      else 0
    ∑ a ∈ (R ∪ T)ᶜ \ B, f (insert a B) = 0 := by
  intro f
  rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
  have hdRB : Disjoint R B := Finset.disjoint_left.mpr fun _ h1 h2 =>
    Finset.mem_compl.mp (hBsub h2) (Finset.mem_union_left _ h1)
  have hdTB : Disjoint T B := Finset.disjoint_left.mpr fun _ h1 h2 =>
    Finset.mem_compl.mp (hBsub h2) (Finset.mem_union_right _ h1)
  let P₀ : FormIdx m p := ⟨R ∪ B, by
    change (R ∪ B).card = p; rw [Finset.card_union_of_disjoint hdRB, hBcard]; omega⟩
  let Q₀ : FormIdx m q := ⟨T ∪ B, by
    change (T ∪ B).card = q; rw [Finset.card_union_of_disjoint hdTB, hBcard]; omega⟩
  have hzero : ⟪holoBasisVec m p q P₀ Q₀,
      dualLefschetzOp m (p + q)
        (cExtFormCast (show (p + 1) + (q + 1) = (p + q) + 2 by omega) α)⟫_ℂ = 0 := by
    rw [hprim, inner_zero_right]
  rw [eq_sum_holoCoeff hα, map_sum, map_sum, inner_sum] at hzero
  have hterm : ∀ pq : FormIdx m (p + 1) × FormIdx m (q + 1),
      ⟪holoBasisVec m p q P₀ Q₀,
        dualLefschetzOp m (p + q)
          (cExtFormCast (show (p + 1) + (q + 1) = (p + q) + 2 by omega)
            (holoCoeff α pq.1 pq.2 • holoBasisVec m (p + 1) (q + 1) pq.1 pq.2))⟫_ℂ =
      if ∃ a ∈ (R ∪ T)ᶜ \ B,
          pq.1.val = R ∪ insert a B ∧ pq.2.val = T ∪ insert a B then
        (-Complex.I) * holoCoeff α pq.1 pq.2
      else 0 := by
    intro ⟨P, Q⟩
    rw [map_smul, map_smul, inner_smul_right, dualLefschetzOp_holoBasisVec, inner_sum]
    have hinner_a : ∀ a : Fin m,
        ⟪holoBasisVec m p q P₀ Q₀,
          if ha : a ∈ P.val ∧ a ∈ Q.val then
            (-Complex.I) • cExtFormCast (rfl : p + q = p + q)
              (holoBasisVec m p q (eraseIdx P a ha.1) (eraseIdx Q a ha.2))
          else 0⟫_ℂ =
        if a ∈ (R ∪ T)ᶜ \ B ∧ P.val = R ∪ insert a B ∧ Q.val = T ∪ insert a B then
          -Complex.I
        else 0 := fun a => by
      by_cases ha : a ∈ P.val ∧ a ∈ Q.val
      · rw [dite_eq_left ha, inner_smul_right, cExtFormCast_refl]
        have hi := holoBasisVec_inner (rfl : p + q = p + q) (rfl : p + q = p + q)
          P₀ Q₀ (eraseIdx P a ha.1) (eraseIdx Q a ha.2)
        rw [cExtFormCast_refl, cExtFormCast_refl] at hi
        rw [hi]
        have hiff : (P₀.val = (eraseIdx P a ha.1).val ∧ Q₀.val = (eraseIdx Q a ha.2).val) ↔
            (a ∈ (R ∪ T)ᶜ \ B ∧ P.val = R ∪ insert a B ∧ Q.val = T ∪ insert a B) := by
          simp only [P₀, Q₀, eraseIdx_val, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
          constructor
          · rintro ⟨hPeq, hQeq⟩
            have ha_not_RB : a ∉ R ∪ B := hPeq ▸ Finset.notMem_erase a P.val
            have ha_not_TB : a ∉ T ∪ B := hQeq ▸ Finset.notMem_erase a Q.val
            simp only [Finset.mem_union, not_or] at ha_not_RB ha_not_TB
            refine ⟨⟨by tauto, ha_not_RB.2⟩, ?_, ?_⟩
            · rw [← Finset.insert_erase ha.1, ← hPeq, Finset.union_insert]
            · rw [← Finset.insert_erase ha.2, ← hQeq, Finset.union_insert]
          · rintro ⟨⟨haRT, haB⟩, hPeq, hQeq⟩
            push Not at haRT
            have haR : a ∉ R := haRT.1
            have haT : a ∉ T := haRT.2
            refine ⟨?_, ?_⟩
            · rw [hPeq, Finset.union_insert,
                Finset.erase_insert (by simp [haR, haB])]
            · rw [hQeq, Finset.union_insert,
                Finset.erase_insert (by simp [haT, haB])]
        by_cases hcond : P₀.val = (eraseIdx P a ha.1).val ∧ Q₀.val = (eraseIdx Q a ha.2).val
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond), mul_one]
        · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond), mul_zero]
      · rw [dite_eq_right ha, inner_zero_right]
        symm; refine ite_eq_right fun ⟨_, hPeq, hQeq⟩ => ha ?_
        rw [hPeq, hQeq]
        exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
               Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
    simp_rw [hinner_a]
    by_cases hex : ∃ a ∈ (R ∪ T)ᶜ \ B, P.val = R ∪ insert a B ∧ Q.val = T ∪ insert a B
    · rcases hex with ⟨a₀, ha₀, hP₀, hQ₀⟩
      rw [ite_eq_left ⟨a₀, ha₀, hP₀, hQ₀⟩, Finset.sum_eq_single a₀]
      · rw [ite_eq_left ⟨ha₀, hP₀, hQ₀⟩, mul_comm]
      · intro a _ hne
        refine ite_eq_right fun ⟨ha, hPa, _⟩ => hne ?_
        have hmem : a ∈ R ∪ insert a₀ B :=
          hP₀ ▸ hPa ▸ Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union] at ha
        simp only [Finset.mem_union, Finset.mem_insert] at hmem
        rcases hmem with h1 | rfl | h2
        · exact absurd (Or.inl h1) ha.1
        · rfl
        · exact absurd h2 ha.2
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · rw [ite_eq_right hex, Finset.sum_eq_zero (fun a _ => ite_eq_right fun h => hex ⟨a, h⟩),
        mul_zero]
  simp_rw [hterm] at hzero
  have hsum_eq : ∑ pq : FormIdx m (p + 1) × FormIdx m (q + 1),
      (if ∃ a ∈ (R ∪ T)ᶜ \ B, pq.1.val = R ∪ insert a B ∧ pq.2.val = T ∪ insert a B then
        (-Complex.I) * holoCoeff α pq.1 pq.2 else 0) =
      (-Complex.I) * ∑ a ∈ (R ∪ T)ᶜ \ B, f (insert a B) := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun a ha =>
      let hsub : insert a B ⊆ (R ∪ T)ᶜ :=
        Finset.insert_subset (Finset.mem_sdiff.mp ha).1 hBsub
      let hcard : (insert a B).card = j := by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ha).2, hBcard]; omega
      let hdR : Disjoint R (insert a B) := Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.mem_compl.mp (hsub h2) (Finset.mem_union_left _ h1)
      let hdT : Disjoint T (insert a B) := Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.mem_compl.mp (hsub h2) (Finset.mem_union_right _ h1)
      (⟨R ∪ insert a B, by change (R ∪ insert a B).card = p + 1
                           rw [Finset.card_union_of_disjoint hdR, ← hR, hcard]⟩,
       ⟨T ∪ insert a B, by change (T ∪ insert a B).card = q + 1
                           rw [Finset.card_union_of_disjoint hdT, ← hT, hcard]⟩)) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, rfl, rfl⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have hP : R ∪ insert a₁ B = R ∪ insert a₂ B := congrArg (fun x => x.1.val) heq
      have hmem : a₁ ∈ R ∪ insert a₂ B := by
        rw [← hP]; exact Finset.mem_union_right _ (Finset.mem_insert_self a₁ B)
      simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union] at ha₁
      simp only [Finset.mem_union, Finset.mem_insert] at hmem
      rcases hmem with h1 | rfl | h2
      · exact absurd (Or.inl h1) ha₁.1
      · rfl
      · exact absurd h2 ha₁.2
    · intro pq hpq
      rcases (Finset.mem_filter.mp hpq).2 with ⟨a, ha, hP, hQ⟩
      exact ⟨a, ha, Prod.ext (Subtype.ext hP.symm) (Subtype.ext hQ.symm)⟩
    · intro a ha
      have hsub : insert a B ⊆ (R ∪ T)ᶜ :=
        Finset.insert_subset (Finset.mem_sdiff.mp ha).1 hBsub
      have hcard : (insert a B).card = j := by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ha).2, hBcard]; omega
      dsimp only [f]
      rw [dite_eq_left ⟨hsub, hcard⟩]
  rw [hsum_eq] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

/-- Helper casting `holoBasisUnion P Q r S` into `holoBasisVec m (m - q) (m - p)`. -/
private theorem cExtFormCast_holoBasisUnion {m p q r : ℕ} (hkm : p + q ≤ m)
    (hr : r = m - (p + q)) (P : FormIdx m p) (Q : FormIdx m q)
    (S : Finset (Fin m)) (hSsub : S ⊆ (P.val ∪ Q.val)ᶜ) (hScard : S.card = r)
    (P' : FormIdx m (m - q)) (Q' : FormIdx m (m - p))
    (hP' : P'.val = P.val ∪ S) (hQ' : Q'.val = Q.val ∪ S) :
    cExtFormCast (show (m - q) + (m - p) = 2 * m - (p + q) by omega).symm
      (cExtFormCast (show (p + q) + 2 * r = 2 * m - (p + q) by omega) (holoBasisUnion P Q r S)) =
      holoBasisVec m (m - q) (m - p) P' Q' := by
  have hdP : Disjoint P.val S := Finset.disjoint_left.mpr fun _ h1 h2 =>
    Finset.mem_compl.mp (hSsub h2) (Finset.mem_union_left _ h1)
  have hdQ : Disjoint Q.val S := Finset.disjoint_left.mpr fun _ h1 h2 =>
    Finset.mem_compl.mp (hSsub h2) (Finset.mem_union_right _ h1)
  rw [holoBasisUnion_eq_cast P Q S hSsub hScard
    ⟨P.val ∪ S, by change (P.val ∪ S).card = p + r
                   rw [Finset.card_union_of_disjoint hdP, P.prop, hScard]⟩
    ⟨Q.val ∪ S, by change (Q.val ∪ S).card = q + r
                   rw [Finset.card_union_of_disjoint hdQ, Q.prop, hScard]⟩ rfl rfl]
  apply (cExtBasis m ((m - q) + (m - p))).repr.injective; ext K
  simp only [cExtFormCast_repr, holoBasisVec_repr]
  have : ∀ (a₁ a₂ b₁ b₂ : ℕ) (_ : a₁ = a₂) (_ : b₁ = b₂)
      (PA : FormIdx m a₁) (PB : FormIdx m b₁)
      (PA' : FormIdx m a₂) (PB' : FormIdx m b₂),
      PA.val = PA'.val → PB.val = PB'.val →
      ∏ a : Fin m, slotCoeff (decide (a ∈ PA.val)) (decide (a ∈ PB.val))
        (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) =
      ∏ a : Fin m, slotCoeff (decide (a ∈ PA'.val)) (decide (a ∈ PB'.val))
        (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) := by
    intro _ _ _ _ _ _ _ _ _ _ h1 h2; rw [h1, h2]
  exact this _ _ _ _ (by omega) (by omega) _ _ P' Q' hP'.symm hQ'.symm

/-- `iterL` of a `FormPQ m p q` form cast into `(m - q) + (m - p)` lands in
`FormPQ m (m - q) (m - p)`. -/
private theorem flatPointwise_iterL_mem_formPQ {m p q : ℕ} (hkm : p + q ≤ m)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) (c : ℂ) :
    cExtFormCast (show (m - q) + (m - p) = 2 * m - (p + q) by omega).symm
      (c • cExtFormCast (show (p + q) + 2 * (m - (p + q)) = 2 * m - (p + q) by omega)
        ((pointwiseSL2Rep m).iterL (p + q) (m - (p + q)) α)) ∈
      FormPQ m (m - q) (m - p) := by
  let r := m - (p + q)
  rw [eq_sum_holoCoeff hα, map_sum, map_sum, Finset.smul_sum, map_sum]
  refine Submodule.sum_mem _ fun ⟨P, Q⟩ _ => ?_
  rw [map_smul, map_smul, map_smul, iterL_holoBasisVec P Q r, map_smul, map_smul, map_smul]
  refine Submodule.smul_mem (FormPQ m (m - q) (m - p)) _ ?_
  refine Submodule.smul_mem (FormPQ m (m - q) (m - p)) _ ?_
  refine Submodule.smul_mem (FormPQ m (m - q) (m - p)) _ ?_
  rw [map_sum, map_sum]
  refine Submodule.sum_mem _ fun S hS => ?_
  rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
  have hdP : Disjoint P.val S := Finset.disjoint_left.mpr fun _ h1 h2 =>
    Finset.mem_compl.mp (hSsub h2) (Finset.mem_union_left _ h1)
  have hdQ : Disjoint Q.val S := Finset.disjoint_left.mpr fun _ h1 h2 =>
    Finset.mem_compl.mp (hSsub h2) (Finset.mem_union_right _ h1)
  let P' : FormIdx m (m - q) := ⟨P.val ∪ S, by
    change (P.val ∪ S).card = m - q
    rw [Finset.card_union_of_disjoint hdP, P.prop, hScard]; omega⟩
  let Q' : FormIdx m (m - p) := ⟨Q.val ∪ S, by
    change (Q.val ∪ S).card = m - p
    rw [Finset.card_union_of_disjoint hdQ, Q.prop, hScard]; omega⟩
  rw [cExtFormCast_holoBasisUnion hkm rfl P Q S hSsub hScard P' Q' rfl rfl]
  exact Submodule.subset_span ⟨(P', Q'), rfl⟩

/-- Flat pointwise Weil primitive Hodge star identity helper evaluating the RHS coefficient. -/
private theorem flatPointwise_weil_rhs_coeff {m p q : ℕ} (hkm : p + q ≤ m)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q)
    (Pstar : FormIdx m (m - q)) (Qstar : FormIdx m (m - p)) :
    let k := p + q
    let r := m - k
    let R := Pstar.val \ Qstar.val
    let T := Qstar.val \ Pstar.val
    let A' := Pstar.val ∩ Qstar.val
    let W := (R ∪ T)ᶜ
    let A := W \ A'
    let j := A.card
    ∀ (_hA'_card : A'.card = j + r) (hRj : R.card + j = p) (hTj : T.card + j = q)
      (_hPstar_eq : Pstar.val = R ∪ A') (_hQstar_eq : Qstar.val = T ∪ A')
      (_hA'_sub_W : A' ⊆ W),
    let f : Finset (Fin m) → ℂ := fun C =>
      if hC : C ⊆ W ∧ C.card = j then
        have hdR : Disjoint R C := Finset.disjoint_left.mpr fun _ h1 h2 =>
          Finset.mem_compl.mp (hC.1 h2) (Finset.mem_union_left _ h1)
        have hdT : Disjoint T C := Finset.disjoint_left.mpr fun _ h1 h2 =>
          Finset.mem_compl.mp (hC.1 h2) (Finset.mem_union_right _ h1)
        holoCoeff α
          ⟨R ∪ C, by change (R ∪ C).card = p
                     rw [Finset.card_union_of_disjoint hdR, ← hRj, hC.2]⟩
          ⟨T ∪ C, by change (T ∪ C).card = q
                     rw [Finset.card_union_of_disjoint hdT, ← hTj, hC.2]⟩
      else 0
    holoCoeff (cExtFormCast (show (m - q) + (m - p) = 2 * m - k by omega).symm
        ((primitiveStarSign k * weilFactor p q / (r.factorial : ℂ)) •
          cExtFormCast (show k + 2 * r = 2 * m - k by omega)
            ((pointwiseSL2Rep m).iterL k r α))) Pstar Qstar =
      primitiveStarSign k * weilFactor p q * Complex.I ^ r *
        ∑ C ∈ (W.powersetCard j).filter (fun C => Disjoint C A), f C := by
  intro k r R T A' W A j hA'_card hRj hTj hPstar_eq hQstar_eq hA'_sub_W f
  have hfac_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hcoeff_simp :
      (primitiveStarSign k * weilFactor p q / (r.factorial : ℂ)) *
        (Complex.I ^ r * (r.factorial : ℂ)) =
      primitiveStarSign k * weilFactor p q * Complex.I ^ r := by
    field_simp [hfac_ne]
  dsimp only [holoCoeff]
  rw [eq_sum_holoCoeff hα, map_sum, map_sum, Finset.smul_sum, map_sum, inner_sum]
  have hterm : ∀ pq : FormIdx m p × FormIdx m q,
      ⟪holoBasisVec m (m - q) (m - p) Pstar Qstar,
        cExtFormCast (show (m - q) + (m - p) = 2 * m - k by omega).symm
          ((primitiveStarSign k * weilFactor p q / (r.factorial : ℂ)) •
            cExtFormCast (show k + 2 * r = 2 * m - k by omega)
              ((pointwiseSL2Rep m).iterL k r
                (holoCoeff α pq.1 pq.2 • holoBasisVec m p q pq.1 pq.2)))⟫_ℂ =
      if ∃ C ∈ (W.powersetCard j).filter (fun C => Disjoint C A),
          pq.1.val = R ∪ C ∧ pq.2.val = T ∪ C then
        primitiveStarSign k * weilFactor p q * Complex.I ^ r * holoCoeff α pq.1 pq.2
      else 0 := by
    intro ⟨P, Q⟩
    rw [map_smul, map_smul, map_smul, map_smul, inner_smul_right,
      iterL_holoBasisVec P Q r, map_smul, map_smul, smul_comm (holoCoeff α P Q),
      inner_smul_right, inner_smul_right, ← mul_assoc, hcoeff_simp,
      map_sum, map_sum, inner_sum]
    have hS_inner : ∀ S ∈ ((P.val ∪ Q.val)ᶜ).powersetCard r,
        ⟪holoBasisVec m (m - q) (m - p) Pstar Qstar,
          cExtFormCast (show (m - q) + (m - p) = 2 * m - k by omega).symm
            (cExtFormCast (show k + 2 * r = 2 * m - k by omega)
              (holoBasisUnion P Q r S))⟫_ℂ =
        if P.val ∪ S = Pstar.val ∧ Q.val ∪ S = Qstar.val then 1 else 0 := fun S hS => by
      rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      have hdP : Disjoint P.val S := Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.mem_compl.mp (hSsub h2) (Finset.mem_union_left _ h1)
      have hdQ : Disjoint Q.val S := Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.mem_compl.mp (hSsub h2) (Finset.mem_union_right _ h1)
      let P' : FormIdx m (m - q) := ⟨P.val ∪ S, by
        change (P.val ∪ S).card = m - q
        rw [Finset.card_union_of_disjoint hdP, P.prop, hScard]; omega⟩
      let Q' : FormIdx m (m - p) := ⟨Q.val ∪ S, by
        change (Q.val ∪ S).card = m - p
        rw [Finset.card_union_of_disjoint hdQ, Q.prop, hScard]; omega⟩
      rw [cExtFormCast_holoBasisUnion hkm rfl P Q S hSsub hScard P' Q' rfl rfl]
      have hi := holoBasisVec_inner (rfl : (m - q) + (m - p) = (m - q) + (m - p))
        (rfl : (m - q) + (m - p) = (m - q) + (m - p)) Pstar Qstar P' Q'
      rw [cExtFormCast_refl, cExtFormCast_refl] at hi
      rw [hi]; simp only [P', Q', eq_comm]
    rw [Finset.sum_congr rfl hS_inner]
    have huniq : ∀ S₁ S₂ : Finset (Fin m),
        S₁ ⊆ (P.val ∪ Q.val)ᶜ → P.val ∪ S₁ = Pstar.val →
        S₂ ⊆ (P.val ∪ Q.val)ᶜ → P.val ∪ S₂ = Pstar.val → S₁ = S₂ := by
      intro S₁ S₂ h1 e1 h2 e2
      ext a; constructor <;> intro ha
      · have hm : a ∈ P.val ∪ S₂ := e2.symm ▸ e1 ▸ Finset.mem_union_right _ ha
        exact (Finset.mem_union.mp hm).resolve_left fun hP =>
          Finset.mem_compl.mp (h1 ha) (Finset.mem_union_left _ hP)
      · have hm : a ∈ P.val ∪ S₁ := e1.symm ▸ e2 ▸ Finset.mem_union_right _ ha
        exact (Finset.mem_union.mp hm).resolve_left fun hP =>
          Finset.mem_compl.mp (h2 ha) (Finset.mem_union_left _ hP)
    by_cases hex : ∃ C ∈ (W.powersetCard j).filter (fun C => Disjoint C A),
        P.val = R ∪ C ∧ Q.val = T ∪ C
    · rcases hex with ⟨C, hC, hPC, hQC⟩
      rcases Finset.mem_filter.mp hC with ⟨hCW, hCdisj⟩
      rcases Finset.mem_powersetCard.mp hCW with ⟨hCsub, hCcard⟩
      let S₀ := A' \ C
      have hC_sub_A' : C ⊆ A' := fun a ha => by
        have h1 : a ∈ W := hCsub ha
        have h2 : a ∉ A := Finset.disjoint_left.mp hCdisj ha
        simp only [A, Finset.mem_sdiff] at h2; tauto
      have hS₀_mem : S₀ ∈ ((P.val ∪ Q.val)ᶜ).powersetCard r := by
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro a ha
          simp only [S₀, Finset.mem_sdiff] at ha
          rw [hPC, hQC]; simp only [Finset.mem_compl, Finset.mem_union]
          rintro ((hR | hC') | (hT | hC'))
          · exact Finset.mem_compl.mp (hA'_sub_W ha.1) (Finset.mem_union_left _ hR)
          · exact ha.2 hC'
          · exact Finset.mem_compl.mp (hA'_sub_W ha.1) (Finset.mem_union_right _ hT)
          · exact ha.2 hC'
        · have hc : S₀.card + C.card = A'.card := Finset.card_sdiff_add_card_eq_card hC_sub_A'
          rw [hA'_card, hCcard] at hc; omega
      have hS₀_eq : P.val ∪ S₀ = Pstar.val ∧ Q.val ∪ S₀ = Qstar.val :=
        ⟨by rw [hPC, hPstar_eq, Finset.union_assoc, Finset.union_sdiff_of_subset hC_sub_A'],
         by rw [hQC, hQstar_eq, Finset.union_assoc, Finset.union_sdiff_of_subset hC_sub_A']⟩
      rw [ite_eq_left ⟨C, hC, hPC, hQC⟩, Finset.sum_eq_single S₀]
      · rw [ite_eq_left hS₀_eq, mul_one]
      · intro S hS hne
        exact ite_eq_right fun ⟨h1, _⟩ => hne (huniq S S₀
          (Finset.mem_powersetCard.mp hS).1 h1
          (Finset.mem_powersetCard.mp hS₀_mem).1 hS₀_eq.1)
      · intro h; exact absurd hS₀_mem h
    · rw [ite_eq_right hex, Finset.sum_eq_zero, mul_zero, mul_zero]
      intro S hS
      refine ite_eq_right fun ⟨hPS, hQS⟩ => hex ?_
      rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, _⟩
      let C := P.val ∩ Q.val
      have hP_diff_Q : P.val \ Q.val = R := by
        dsimp only [R]; rw [← hPS, ← hQS]; ext a
        have hdisj : a ∈ S → a ∉ P.val ∧ a ∉ Q.val := fun ha => by
          have := Finset.mem_compl.mp (hSsub ha); simp only [Finset.mem_union] at this; tauto
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hP, hQ⟩ => ⟨Or.inl hP, fun h => h.elim hQ fun ha => (hdisj ha).1 hP⟩,
          fun ⟨hPS', hnot⟩ => ⟨hPS'.resolve_right fun ha => hnot (Or.inr ha),
            fun hQ => hnot (Or.inl hQ)⟩⟩
      have hQ_diff_P : Q.val \ P.val = T := by
        dsimp only [T]; rw [← hPS, ← hQS]; ext a
        have hdisj : a ∈ S → a ∉ P.val ∧ a ∉ Q.val := fun ha => by
          have := Finset.mem_compl.mp (hSsub ha); simp only [Finset.mem_union] at this; tauto
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hQ, hP⟩ => ⟨Or.inl hQ, fun h => h.elim hP fun ha => (hdisj ha).2 hQ⟩,
          fun ⟨hQS', hnot⟩ => ⟨hQS'.resolve_right fun ha => hnot (Or.inr ha),
            fun hP => hnot (Or.inl hP)⟩⟩
      have hPC : P.val = R ∪ C := by rw [← hP_diff_Q, Finset.sdiff_union_inter]
      have hQC : Q.val = T ∪ C := by
        dsimp only [C]; rw [← hQ_diff_P, Finset.inter_comm, Finset.sdiff_union_inter]
      have hC_sub_A' : C ⊆ A' := fun a ha => by
        simp only [C, A', Finset.mem_inter] at ha ⊢
        exact ⟨hPS ▸ Finset.mem_union_left _ ha.1, hQS ▸ Finset.mem_union_left _ ha.2⟩
      have hC_disj : Disjoint C A := Finset.disjoint_left.mpr fun _ ha1 ha2 =>
        (Finset.mem_sdiff.mp ha2).2 (hC_sub_A' ha1)
      have hC_sub_W : C ⊆ W := hC_sub_A'.trans hA'_sub_W
      have hC_card : C.card = j := by
        have hdR : Disjoint R C := Finset.disjoint_left.mpr fun _ h1 h2 =>
          Finset.mem_compl.mp (hC_sub_W h2) (Finset.mem_union_left _ h1)
        have h1 : P.val.card = R.card + C.card := by
          rw [hPC, Finset.card_union_of_disjoint hdR]
        rw [P.prop] at h1; omega
      exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hC_sub_W, hC_card⟩, hC_disj⟩,
        hPC, hQC⟩
  simp_rw [hterm]
  rw [Finset.mul_sum, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun C hC =>
    have hCW := (Finset.mem_filter.mp hC).1
    have hCsub := (Finset.mem_powersetCard.mp hCW).1
    have hCcard := (Finset.mem_powersetCard.mp hCW).2
    have hdR : Disjoint R C := Finset.disjoint_left.mpr fun _ h1 h2 =>
      Finset.mem_compl.mp (hCsub h2) (Finset.mem_union_left _ h1)
    have hdT : Disjoint T C := Finset.disjoint_left.mpr fun _ h1 h2 =>
      Finset.mem_compl.mp (hCsub h2) (Finset.mem_union_right _ h1)
    (⟨R ∪ C, by
        change (R ∪ C).card = p
        rw [Finset.card_union_of_disjoint hdR, ← hRj, hCcard]⟩,
     ⟨T ∪ C, by
        change (T ∪ C).card = q
        rw [Finset.card_union_of_disjoint hdT, ← hTj, hCcard]⟩)) ?_ ?_ ?_ ?_
  · intro C hC
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hC, rfl, rfl⟩
  · intro C₁ hC₁ C₂ hC₂ heq
    have hP : R ∪ C₁ = R ∪ C₂ := congrArg (fun x => x.1.val) heq
    have hsub1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC₁).1).1
    have hsub2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC₂).1).1
    ext a; constructor <;> intro ha
    · have hm : a ∈ R ∪ C₂ := hP ▸ Finset.mem_union_right _ ha
      exact (Finset.mem_union.mp hm).resolve_left fun hR =>
        Finset.mem_compl.mp (hsub1 ha) (Finset.mem_union_left _ hR)
    · have hm : a ∈ R ∪ C₁ := hP.symm ▸ Finset.mem_union_right _ ha
      exact (Finset.mem_union.mp hm).resolve_left fun hR =>
        Finset.mem_compl.mp (hsub2 ha) (Finset.mem_union_left _ hR)
  · intro pq hpq
    rcases (Finset.mem_filter.mp hpq).2 with ⟨C, hC, hPC, hQC⟩
    exact ⟨C, hC, Prod.ext (Subtype.ext hPC.symm) (Subtype.ext hQC.symm)⟩
  · intro C hC
    dsimp only [f]
    rw [dite_eq_left (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC).1)]

/-- **Flat pointwise Weil primitive Hodge star identity**: for every primitive
`α ∈ FormPQ m p q` (`p + q = k ≤ m`, with `Λ α = 0` when `k ≥ 2`),
`⋆ α = (primitiveStarSign k * weilFactor p q / (m - k)!) • L^{m - k} α`. -/
theorem flatPointwise_weil_primitive_star {m p q : ℕ} (hkm : p + q ≤ m)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q)
    (hprim : α ∈ (pointwiseSL2Rep m).primitive (p + q)) :
    cHodgeStar (by omega : p + q ≤ 2 * m) α =
      (primitiveStarSign (p + q) * weilFactor p q / ((m - (p + q)).factorial : ℂ)) •
        cExtFormCast (show (p + q) + 2 * (m - (p + q)) = 2 * m - (p + q) by omega)
          ((pointwiseSL2Rep m).iterL (p + q) (m - (p + q)) α) := by
  let k := p + q
  let r := m - k
  have hcast_eq : (m - q) + (m - p) = 2 * m - k := by omega
  have hmem_lhs : cExtFormCast hcast_eq.symm (cHodgeStar (by omega : k ≤ 2 * m) α) ∈
      FormPQ m (m - q) (m - p) := by
    rw [eq_sum_holoCoeff hα, map_sum, map_sum]
    refine Submodule.sum_mem _ fun ⟨P, Q⟩ _ => ?_
    rw [map_smul, map_smul, cHodgeStar_holoBasisVec_weil hkm P Q, map_smul,
      cExtFormCast_cExtFormCast, cExtFormCast_refl]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩))
  have hmem_rhs : cExtFormCast hcast_eq.symm
      ((primitiveStarSign k * weilFactor p q / (r.factorial : ℂ)) •
        cExtFormCast (show k + 2 * r = 2 * m - k by omega)
          ((pointwiseSL2Rep m).iterL k r α)) ∈
      FormPQ m (m - q) (m - p) :=
    flatPointwise_iterL_mem_formPQ hkm hα _
  apply (cExtFormCast hcast_eq.symm).injective
  rw [eq_sum_holoCoeff hmem_lhs, eq_sum_holoCoeff hmem_rhs]
  refine Finset.sum_congr rfl fun ⟨Pstar, Qstar⟩ _ => congrArg (· • holoBasisVec _ _ _ _ _) ?_
  let R := Pstar.val \ Qstar.val
  let T := Qstar.val \ Pstar.val
  let A' := Pstar.val ∩ Qstar.val
  let W := (R ∪ T)ᶜ
  let A := W \ A'
  have hRT : Disjoint R T := Finset.disjoint_left.mpr fun a h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hPstar_eq : Pstar.val = R ∪ A' := (Finset.sdiff_union_inter Pstar.val Qstar.val).symm
  have hQstar_eq : Qstar.val = T ∪ A' := by
    dsimp only [T, A']; rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter Qstar.val Pstar.val).symm
  have hA'_sub_W : A' ⊆ W := fun a ha => by
    simp only [W, R, T, A', Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter] at ha ⊢
    tauto
  let j := A.card
  have hA'_card : A'.card = j + r := by
    have h1' : (Pstar.val ∪ Qstar.val).card + A'.card = Pstar.val.card + Qstar.val.card :=
      Finset.card_union_add_card_inter Pstar.val Qstar.val
    have h2 : Pstar.val ∪ Qstar.val = R ∪ T ∪ A' := by
      ext a; simp only [R, T, A', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h3 : j + A'.card = W.card := Finset.card_sdiff_add_card_eq_card hA'_sub_W
    have h4 : W.card = m - (R ∪ T).card := by rw [Finset.card_compl, Fintype.card_fin]
    have h5 : (R ∪ T).card + A'.card = (Pstar.val ∪ Qstar.val).card := by
      rw [h2, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
        Finset.mem_compl.mp (hA'_sub_W h2) h1)]
    have h6 : Pstar.val.card = m - q := Pstar.prop
    have h7 : Qstar.val.card = m - p := Qstar.prop
    have h8 : (R ∪ T).card ≤ m := by
      have := Finset.card_le_univ (R ∪ T); simpa using this
    omega
  have hRj : R.card + j = p := by
    have h1 : Pstar.val.card = R.card + A'.card := by
      rw [hPstar_eq, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
    rw [Pstar.prop, hA'_card] at h1; omega
  have hTj : T.card + j = q := by
    have h1 : Qstar.val.card = T.card + A'.card := by
      rw [hQstar_eq, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1)]
    rw [Qstar.prop, hA'_card] at h1; omega
  have hA_mem : A ∈ W.powersetCard j := Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, rfl⟩
  let f : Finset (Fin m) → ℂ := fun C =>
    if hC : C ⊆ W ∧ C.card = j then
      have hdR : Disjoint R C := Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.mem_compl.mp (hC.1 h2) (Finset.mem_union_left _ h1)
      have hdT : Disjoint T C := Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.mem_compl.mp (hC.1 h2) (Finset.mem_union_right _ h1)
      holoCoeff α
        ⟨R ∪ C, by change (R ∪ C).card = p
                   rw [Finset.card_union_of_disjoint hdR, ← hRj, hC.2]⟩
        ⟨T ∪ C, by change (T ∪ C).card = q
                   rw [Finset.card_union_of_disjoint hdT, ← hTj, hC.2]⟩
    else 0
  have hprim_f : ∀ B ∈ W.powersetCard (j - 1), j ≠ 0 → ∑ a ∈ W \ B, f (insert a B) = 0 := by
    intro B hB hj
    cases p with
    | zero => omega
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        have hΛ0 : dualLefschetzOp m (p' + q')
            (cExtFormCast (show (p' + 1) + (q' + 1) = (p' + q') + 2 by omega) α) = 0 := by
          have he : (p' + 1) + (q' + 1) = (p' + q') + 2 := by omega
          have hcd : ∀ {a b : ℕ} (h : a = b) (x : CExtForm m a),
              cExtFormCast h x = degCast (V := fun k => CExtForm m k) h x := by
            intro a b h x; subst h; rfl
          rw [hcd]
          exact (pointwiseSL2Rep m).mem_primitive_succ_succ.mp
            ((pointwiseSL2Rep m).mem_primitive_cast he hprim)
        exact holoCoeff_primitive_sum_zero hα hΛ0 R T j hRT hRj hTj hj B hB
  have hlhs : holoCoeff (cExtFormCast hcast_eq.symm (cHodgeStar (by omega : k ≤ 2 * m) α))
      Pstar Qstar =
      primitiveStarSign k * weilFactor p q * Complex.I ^ r * ((-1 : ℂ) ^ j * f A) := by
    dsimp only [holoCoeff]
    rw [eq_sum_holoCoeff hα, map_sum, map_sum, inner_sum]
    have hterm : ∀ pq : FormIdx m p × FormIdx m q,
        ⟪holoBasisVec m (m - q) (m - p) Pstar Qstar,
          cExtFormCast hcast_eq.symm (cHodgeStar (by omega : k ≤ 2 * m)
            (holoCoeff α pq.1 pq.2 • holoBasisVec m p q pq.1 pq.2))⟫_ℂ =
        if pq.1.val = R ∪ A ∧ pq.2.val = T ∪ A then
          primitiveStarSign k * weilFactor p q * Complex.I ^ r *
            ((-1 : ℂ) ^ j * holoCoeff α pq.1 pq.2)
        else 0 := by
      intro ⟨P, Q⟩
      rw [map_smul, map_smul, inner_smul_right, cHodgeStar_holoBasisVec_weil hkm P Q,
        map_smul, cExtFormCast_cExtFormCast, cExtFormCast_refl, inner_smul_right]
      have hi := holoBasisVec_inner (rfl : (m - q) + (m - p) = (m - q) + (m - p))
        (rfl : (m - q) + (m - p) = (m - q) + (m - p)) Pstar Qstar
        (complIdx (show q + (m - q) = m by omega) Q)
        (complIdx (show p + (m - p) = m by omega) P)
      rw [cExtFormCast_refl, cExtFormCast_refl] at hi
      rw [hi]
      have hiff : (Pstar.val = (complIdx (show q + (m - q) = m by omega) Q).val ∧
          Qstar.val = (complIdx (show p + (m - p) = m by omega) P).val) ↔
          (P.val = R ∪ A ∧ Q.val = T ∪ A) := by
        have hmem_RA : ∀ a : Fin m, a ∈ R ∪ A ↔ a ∉ Qstar.val := fun a => by
          simp only [R, A, W, T, A', Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl,
            Finset.mem_inter]
          by_cases hP : a ∈ Pstar.val <;> by_cases hQ : a ∈ Qstar.val <;> simp [hP, hQ]
        have hmem_TA : ∀ a : Fin m, a ∈ T ∪ A ↔ a ∉ Pstar.val := fun a => by
          simp only [R, A, W, T, A', Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl,
            Finset.mem_inter]
          by_cases hP : a ∈ Pstar.val <;> by_cases hQ : a ∈ Qstar.val <;> simp [hP, hQ]
        simp only [complIdx_val]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨Finset.ext fun a => ?_, Finset.ext fun a => ?_⟩
          · have h2a : (a ∈ Qstar.val) = (a ∉ P.val) := by
              have := congrArg (fun S => a ∈ S) h2
              simpa [Finset.mem_compl] using this
            rw [hmem_RA a, h2a, not_not]
          · have h1a : (a ∈ Pstar.val) = (a ∉ Q.val) := by
              have := congrArg (fun S => a ∈ S) h1
              simpa [Finset.mem_compl] using this
            rw [hmem_TA a, h1a, not_not]
        · rintro ⟨h1, h2⟩
          refine ⟨Finset.ext fun a => ?_, Finset.ext fun a => ?_⟩
          · rw [Finset.mem_compl, h2, hmem_TA, not_not]
          · rw [Finset.mem_compl, h1, hmem_RA, not_not]
      by_cases hcond : Pstar.val = (complIdx (show q + (m - q) = m by omega) Q).val ∧
          Qstar.val = (complIdx (show p + (m - p) = m by omega) P).val
      · rcases hiff.mp hcond with ⟨hPA, hQA⟩
        have hinter_card : (P.val ∩ Q.val).card = j := by
          congr 1; ext a; rw [hPA, hQA]
          simp only [A, W, R, T, A', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_compl]
          by_cases hP : a ∈ Pstar.val <;> by_cases hQ : a ∈ Qstar.val <;> simp [hP, hQ]
        rw [ite_eq_left hcond, ite_eq_left ⟨hPA, hQA⟩, mul_one, hinter_card]; ring
      · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond), mul_zero, mul_zero]
    simp_rw [hterm]
    have hdRA : Disjoint R A := Finset.disjoint_left.mpr fun _ h1 h2 =>
      Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1 (Finset.mem_union_left _ h1)
    have hdTA : Disjoint T A := Finset.disjoint_left.mpr fun _ h1 h2 =>
      Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1 (Finset.mem_union_right _ h1)
    let PA : FormIdx m p := ⟨R ∪ A, by
      change (R ∪ A).card = p; rw [Finset.card_union_of_disjoint hdRA, hRj]⟩
    let QA : FormIdx m q := ⟨T ∪ A, by
      change (T ∪ A).card = q; rw [Finset.card_union_of_disjoint hdTA, hTj]⟩
    rw [Finset.sum_eq_single (PA, QA)]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
      dsimp only [f]; rw [dite_eq_left ⟨Finset.sdiff_subset, rfl⟩]
    · intro ⟨P, Q⟩ _ hne
      exact ite_eq_right fun ⟨h1, h2⟩ => hne (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs := flatPointwise_weil_rhs_coeff hkm hα Pstar Qstar
    hA'_card hRj hTj hPstar_eq hQstar_eq hA'_sub_W
  rw [hlhs, hrhs, disjoint_sum_eq_neg_one_pow W j f hprim_f A hA_mem]

/-! ### Part D: Transport to arbitrary Hermitian SPD metrics via `spdSqrt A` -/

/-- Real matrix of the curved Hodge star `⋆_A = ⋆_0 ∘ M_k(A)` on `Λ^k(ℝ^{2m})`. -/
def curvedHodgeStarMatrix {m k : ℕ} (hk : k ≤ 2 * m)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    Matrix (FormIdx (2 * m) (2 * m - k)) (FormIdx (2 * m) k) ℝ :=
  hodgeStarMatrix (2 * m) k hk * metricWeightMatrix k A

/-- Exact unitary-similarity intertwining of the curved Hodge star via `S = spdSqrt A`:
`⋆_A = Λ^{2m - k}(S) ∘ ⋆_0 ∘ Λ^k(S⁻¹)`. -/
theorem curvedHodgeStarMatrix_eq_conj {m k : ℕ} (hk : k ≤ 2 * m)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) :
    let S := spdSqrt A h.2.2.1
    curvedHodgeStarMatrix hk A =
      compoundMatrix (2 * m - k) S * hodgeStarMatrix (2 * m) k hk * compoundMatrix k S⁻¹ := by
  intro S
  have hS := spdSqrt_isSpectralBounded h
  have hSt : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.2.2.1.eq
  have hSinv_t : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hSinv_sq : S⁻¹ * S⁻¹ = A⁻¹ := by
    have heq : S⁻¹ = spdInvSqrt A h.2.2.1 :=
      Matrix.inv_eq_right_inv (spdSqrt_mul_spdInvSqrt h)
    rw [heq]; exact spdInvSqrt_mul_self h
  have hS_Sinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS)
  have hdet_pos : 0 < S.det := det_pos_of_spectral hS
  have hsqrt_det : Real.sqrt A.det = S.det := by
    have hsq : S.det * S.det = A.det := by rw [← Matrix.det_mul, spdSqrt_mul_self h]
    rw [← hsq, ← sq, Real.sqrt_sq hdet_pos.le]
  have hcomp_star : compoundMatrix (2 * m - k) S⁻¹ * hodgeStarMatrix (2 * m) k hk *
      compoundMatrix k S⁻¹ = S.det⁻¹ • hodgeStarMatrix (2 * m) k hk := by
    have hi := jacobi_complementary_minor hk S⁻¹
    rw [hSinv_t, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hi
    exact hi
  have hmul : hodgeStarMatrix (2 * m) k hk * compoundMatrix k S⁻¹ =
      S.det⁻¹ • (compoundMatrix (2 * m - k) S * hodgeStarMatrix (2 * m) k hk) := by
    have := congrArg (fun M => compoundMatrix (2 * m - k) S * M) hcomp_star
    simp only [← Matrix.mul_assoc, ← compoundMatrix_mul, hS_Sinv, compoundMatrix_one,
      Matrix.one_mul, Matrix.mul_smul] at this
    exact this
  rw [curvedHodgeStarMatrix, metricWeightMatrix, hsqrt_det, ← hSinv_sq, compoundMatrix_mul,
    Matrix.mul_smul, ← Matrix.mul_assoc, hmul, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ hdet_pos.ne', one_smul]

/-- Complexified action of `curvedHodgeStarMatrix hk A` on `CExtForm m k`. -/
def cCurvedHodgeStar {m k : ℕ} (hk : k ≤ 2 * m)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    CExtForm m k →L[ℂ] CExtForm m (2 * m - k) :=
  cMatrixOp (curvedHodgeStarMatrix hk A)

/-- Complexified action of `curvedLefschetzMatrix k A` on `CExtForm m k`. -/
def cCurvedLefschetzOp {m : ℕ} (k : ℕ)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    CExtForm m k →L[ℂ] CExtForm m (k + 2) :=
  cMatrixOp (curvedLefschetzMatrix k A)

/-- Complexified action of `curvedDualLefschetzMatrix k A` on `CExtForm m (k + 2)`. -/
def cCurvedDualLefschetzOp {m : ℕ} (k : ℕ)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    CExtForm m (k + 2) →L[ℂ] CExtForm m k :=
  cMatrixOp (curvedDualLefschetzMatrix k A)

/-- Iterated curved Lefschetz raising map `L_A^r : CExtForm m k →L[ℂ] CExtForm m (k + 2r)`. -/
def cCurvedIterL {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (k : ℕ) :
    ∀ r : ℕ, CExtForm m k →L[ℂ] CExtForm m (k + 2 * r)
  | 0 => ContinuousLinearMap.id ℂ _
  | r + 1 => (cCurvedLefschetzOp (k + 2 * r) A).comp (cCurvedIterL A k r)

theorem cCurvedIterL_eq_conj {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A)
    (k r : ℕ) (α : CExtForm m k) :
    let S := spdSqrt A h.2.2.1
    cCurvedIterL A k r α =
      compoundCExtOp m (k + 2 * r) S
        ((pointwiseSL2Rep m).iterL k r (compoundCExtOp m k S⁻¹ α)) := by
  intro S
  have hS := spdSqrt_isSpectralBounded h
  have hSinv_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_det_of_spectral hS)
  have hcL1 : ∀ j (v : CExtForm m j),
      cMatrixOp (curvedLefschetzMatrix j (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)) v =
        lefschetzOp m j v := fun j v => by
    rw [curvedLefschetzMatrix_one, lefschetzOp_eq_sum, sum_apply]
    apply (cExtBasis m (j + 2)).repr.injective; ext I
    rw [cMatrixOp_repr, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Matrix.sum_apply, Finset.sum_mul, Matrix.mul_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ContinuousLinearMap.comp_apply, wedgeUnitMatrix_mul_cExt]
    simp_rw [wedgeUnitMatrix_mul_cExt, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => by ring
  induction r with
  | zero =>
    change α = compoundCExtOp m k S (compoundCExtOp m k S⁻¹ α)
    rw [compoundCExtOp, compoundCExtOp, ← ContinuousLinearMap.comp_apply,
      ← cMatrixOp_mul, ← compoundMatrix_mul,
      Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS), compoundMatrix_one, cMatrixOp_one]
    rfl
  | succ r ih =>
    rw [cCurvedIterL.eq_def]
    simp only [ContinuousLinearMap.comp_apply]
    rw [ih, SL2Rep.iterL_succ]
    change cMatrixOp (curvedLefschetzMatrix (k + 2 * r) A)
        (compoundCExtOp m (k + 2 * r) S
          ((pointwiseSL2Rep m).iterL k r (compoundCExtOp m k S⁻¹ α))) =
      compoundCExtOp m (k + 2 * r + 2) S
        (lefschetzOp m (k + 2 * r)
          ((pointwiseSL2Rep m).iterL k r (compoundCExtOp m k S⁻¹ α)))
    rw [curvedLefschetzMatrix_eq_conj h hH,
      compoundCExtOp, compoundCExtOp, ← ContinuousLinearMap.comp_apply,
      ← cMatrixOp_mul]
    have hmat_simp :
        compoundMatrix (k + 2 * r + 2) (spdSqrt A h.2.2.1) *
          curvedLefschetzMatrix (m := m) (k + 2 * r) 1 *
          compoundMatrix (k + 2 * r) (spdSqrt A h.2.2.1)⁻¹ *
          compoundMatrix (k + 2 * r) S =
        compoundMatrix (k + 2 * r + 2) S * curvedLefschetzMatrix (m := m) (k + 2 * r) 1 := by
      change compoundMatrix (k + 2 * r + 2) S * curvedLefschetzMatrix (m := m) (k + 2 * r) 1 *
          compoundMatrix (k + 2 * r) S⁻¹ * compoundMatrix (k + 2 * r) S = _
      calc compoundMatrix (k + 2 * r + 2) S * curvedLefschetzMatrix (m := m) (k + 2 * r) 1 *
            compoundMatrix (k + 2 * r) S⁻¹ * compoundMatrix (k + 2 * r) S
          = compoundMatrix (k + 2 * r + 2) S * curvedLefschetzMatrix (m := m) (k + 2 * r) 1 *
            (compoundMatrix (k + 2 * r) S⁻¹ * compoundMatrix (k + 2 * r) S) :=
              Matrix.mul_assoc _ _ _
        _ = compoundMatrix (k + 2 * r + 2) S * curvedLefschetzMatrix (m := m) (k + 2 * r) 1 := by
              rw [← compoundMatrix_mul, hSinv_S, compoundMatrix_one, Matrix.mul_one]
    rw [hmat_simp, cMatrixOp_mul, ContinuousLinearMap.comp_apply, hcL1]; rfl

theorem cHodgeStar_eq_cMatrixOp {m k : ℕ} (hk : k ≤ 2 * m) (α : CExtForm m k) :
    cHodgeStar hk α = cMatrixOp (hodgeStarMatrix (2 * m) k hk) α := by
  apply (cExtBasis m (2 * m - k)).repr.injective; ext I
  rw [cMatrixOp_repr]
  have hreal : ∀ β : ExtForm (2 * m) k,
      (extBasis (2 * m) (2 * m - k)).repr (hodgeStar hk β) I =
        ∑ J : FormIdx (2 * m) k, hodgeStarMatrix (2 * m) k hk I J *
          (extBasis (2 * m) k).repr β J := fun β => by
    conv_lhs => rw [← (extBasis (2 * m) k).sum_repr β]
    rw [map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_smul, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hsb : hodgeStar (n := 2 * m) hk (extBasis (2 * m) k J) = hodgeSign J.val •
        extBasis (2 * m) (2 * m - k) (complIdx (Nat.add_sub_of_le hk) J) :=
      hodgeStarLM_basis (Nat.add_sub_of_le hk) J
    have hcoeff : (extBasis (2 * m) (2 * m - k)).repr
        (hodgeStar (n := 2 * m) hk (extBasis (2 * m) k J)) I =
        hodgeStarMatrix (2 * m) k hk I J := by
      rw [hsb, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply, hodgeStarMatrix]
      by_cases hI : I = complIdx (Nat.add_sub_of_le hk) J <;> simp [hI]
    change (extBasis (2 * m) k).repr β J *
        (extBasis (2 * m) (2 * m - k)).repr (hodgeStar (n := 2 * m) hk (extBasis (2 * m) k J)) I =
      hodgeStarMatrix (2 * m) k hk I J * (extBasis (2 * m) k).repr β J
    rw [hcoeff]; exact mul_comm _ _
  rw [cExtBasis_repr_eq]
  apply Complex.ext
  · change (extBasis (2 * m) (2 * m - k)).repr (hodgeStar hk α.re) I = _
    rw [hreal, Complex.re_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [cExtBasis_repr_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · change (extBasis (2 * m) (2 * m - k)).repr (hodgeStar hk α.im) I = _
    rw [hreal, Complex.im_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [cExtBasis_repr_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- **Curved pointwise Weil primitive Hodge star identity**: for ANY Hermitian SPD matrix `A`
on `ℝ^{2m}` and ANY `A`-primitive `(p, q)`-form `α` (`p + q = k ≤ m`),
`⋆_A α = (primitiveStarSign k * weilFactor p q / (m - k)!) • L_A^{m - k} α`. -/
theorem curvedPointwise_weil_primitive_star {m p q : ℕ} (hkm : p + q ≤ m)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q)
    (hprim : ∀ k' : ℕ, (hk : p + q = k' + 2) →
      cCurvedDualLefschetzOp k' A (cExtFormCast hk α) = 0) :
    cCurvedHodgeStar (by omega : p + q ≤ 2 * m) A α =
      (primitiveStarSign (p + q) * weilFactor p q / ((m - (p + q)).factorial : ℂ)) •
        cExtFormCast (show (p + q) + 2 * (m - (p + q)) = 2 * m - (p + q) by omega)
          (cCurvedIterL A (p + q) (m - (p + q)) α) := by
  let S := spdSqrt A h.2.2.1
  have hS := spdSqrt_isSpectralBounded h
  have hSinv_H : IsHermitianMatrix S⁻¹ :=
    isHermitianMatrix_inv hS (isHermitianMatrix_spdSqrt h hH)
  let β : CExtForm m (p + q) := compoundCExtOp m (p + q) S⁻¹ α
  have hβ_pq : β ∈ FormPQ m p q :=
    compoundCExtOp_mem_formPQ ((isHermitianMatrix_iff_comm _).mp hSinv_H) hα
  have hβ_prim : β ∈ (pointwiseSL2Rep m).primitive (p + q) := by
    have hΛ_eq : ∀ (k' : ℕ) (v : CExtForm m (k' + 2)),
        cMatrixOp (curvedDualLefschetzMatrix k' (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ))
          v = dualLefschetzOp m k' v := fun k' v => by
      rw [curvedDualLefschetzMatrix_one, dualLefschetzOp_eq_sum, sum_apply]
      apply (cExtBasis m k').repr.injective; ext I
      rw [cMatrixOp_repr, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [Matrix.sum_apply, Finset.sum_mul, Matrix.mul_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ContinuousLinearMap.comp_apply, interiorUnitMatrix_mul_cExt]
      simp_rw [interiorUnitMatrix_mul_cExt, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => by ring
    have hprim_cast : ∀ (d : ℕ) (hd : p + q = d) (v : CExtForm m d),
        v = cExtFormCast hd β →
        (∀ k' (hk : d = k' + 2),
          cCurvedDualLefschetzOp k' A (cExtFormCast (hd.trans hk) α) = 0) →
        v ∈ (pointwiseSL2Rep m).primitive d := by
      intro d hd v hv hp
      cases d with
      | zero => exact (pointwiseSL2Rep m).mem_primitive_zero _
      | succ d1 =>
        cases d1 with
        | zero => exact (pointwiseSL2Rep m).mem_primitive_one _
        | succ k' =>
          rw [(pointwiseSL2Rep m).mem_primitive_succ_succ]
          change dualLefschetzOp m k' v = 0
          rw [← hΛ_eq]
          have hconj := curvedDualLefschetzMatrix_eq_conj (k := k') h hH
          have hcc : ∀ {a b : ℕ} (hab : a = b) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
              (w : CExtForm m a),
              compoundCExtOp m b B (cExtFormCast hab w) =
                cExtFormCast hab (compoundCExtOp m a B w) := by
            intro _ _ hab _ _; subst hab; rfl
          have h1 : compoundCExtOp m k' S
              (cMatrixOp (curvedDualLefschetzMatrix k' 1) v) = 0 := by
            rw [hv, ← hcc hd S⁻¹ α]
            have : cCurvedDualLefschetzOp k' A (cExtFormCast hd α) =
                compoundCExtOp m k' S (cMatrixOp (curvedDualLefschetzMatrix k' 1)
                  (compoundCExtOp m (k' + 2) S⁻¹ (cExtFormCast hd α))) := by
              rw [cCurvedDualLefschetzOp, hconj, compoundCExtOp, compoundCExtOp,
                ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
                ← cMatrixOp_mul, ← cMatrixOp_mul]
            rw [← this]; exact hp k' rfl
          have h2 := congrArg (compoundCExtOp m k' S⁻¹) h1
          rw [map_zero, compoundCExtOp, compoundCExtOp, ← ContinuousLinearMap.comp_apply,
            ← cMatrixOp_mul, ← compoundMatrix_mul,
            Matrix.nonsing_inv_mul S (isUnit_det_of_spectral hS), compoundMatrix_one,
            cMatrixOp_one] at h2
          exact h2
    exact hprim_cast (p + q) rfl β rfl hprim
  have hflat := flatPointwise_weil_primitive_star hkm hβ_pq hβ_prim
  rw [cCurvedHodgeStar, curvedHodgeStarMatrix_eq_conj (by omega : p + q ≤ 2 * m) h,
    cMatrixOp_mul, cMatrixOp_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change compoundCExtOp m (2 * m - (p + q)) S
      (cMatrixOp (hodgeStarMatrix (2 * m) (p + q) (by omega)) β) = _
  rw [← cHodgeStar_eq_cMatrixOp, hflat, map_smul, cCurvedIterL_eq_conj h hH]
  congr 1
  have hcast_comm : ∀ {a b : ℕ} (hab : a = b) (v : CExtForm m a),
      compoundCExtOp m b S (cExtFormCast hab v) = cExtFormCast hab (compoundCExtOp m a S v) := by
    intro a b hab v; subst hab; rfl
  rw [hcast_comm]

end BotgeAnalysis2Lean.Kahler
