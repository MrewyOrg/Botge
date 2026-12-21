/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeChemLean.Projection
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
# Exact pushforward distribution of `projectBase` (`thm:proj-single`, `thm:proj-two`)

Under a uniform hash `h ∈ {0, ..., M_b - 1}` with `M_b ≥ 3`, computes the exact fiber cardinalities
of `projectBase`, the exact total-variation distance `d_TV` from uniform over the remaining
`M_b - k` slots (`k ∈ {1, 2}`), and the exact collision probability `∑ p(y)^2`.
-/

namespace BotgeChemLean

@[expose] public section

/-- Exact number of uniform hash inputs `h ∈ [0, mb)` mapping to slot `y` under `projectBase`. -/
def fiberCard (mb cnt e1 e2 y : ℕ) : ℕ :=
  ((Finset.range mb).filter (fun h => projectBase h mb cnt e1 e2 = y)).card

/-- Total variation distance over `ℚ` between the `projectBase` pushforward and uniform on
`[0, mb) \ E`. -/
def projTV (mb cnt e1 e2 : ℕ) (k : ℕ) : ℚ :=
  (1 / 2 : ℚ) * ∑ y ∈ Finset.range mb,
    |(fiberCard mb cnt e1 e2 y : ℚ) / (mb : ℚ) -
      (if (cnt ≥ 1 ∧ y = e1) ∨ (cnt ≥ 2 ∧ y = e2) then 0 else (1 : ℚ) / ((mb - k : ℕ) : ℚ))|

/-- Exact collision probability `∑_{y < mb} P(projectBase = y)^2`. -/
def projCollision (mb cnt e1 e2 : ℕ) : ℚ :=
  ∑ y ∈ Finset.range mb, ((fiberCard mb cnt e1 e2 y : ℚ) / (mb : ℚ)) ^ 2

private theorem succ_mod_lt {x mb : ℕ} (hmb : 0 < mb) : (x + 1) % mb < mb :=
  Nat.mod_lt _ hmb

private theorem succ_mod_ne' {x mb : ℕ} (hx : x < mb) (hmb : 2 ≤ mb) : (x + 1) % mb ≠ x := by
  intro h
  by_cases h1 : x + 1 < mb
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · have : x + 1 = mb := by omega
    rw [this, Nat.mod_self] at h; omega

private theorem succ_two_mod_ne' {x mb : ℕ} (hx : x < mb) (hmb : 3 ≤ mb) :
    ((x + 1) % mb + 1) % mb ≠ x := by
  intro h
  by_cases h1 : x + 1 < mb
  · rw [Nat.mod_eq_of_lt h1] at h
    by_cases h2 : x + 2 < mb
    · rw [Nat.mod_eq_of_lt h2] at h; omega
    · have : x + 2 = mb := by omega
      rw [this, Nat.mod_self] at h; omega
  · have : x + 1 = mb := by omega
    rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Swapping the two excluded indices does not change `projectBase`. -/
theorem projectBase_swap_excluded (hb mb e1 e2 : ℕ) :
    projectBase hb mb 2 e1 e2 = projectBase hb mb 2 e2 e1 := by
  have hstep : ∀ x : ℕ, avoidStep x mb 2 e1 e2 = avoidStep x mb 2 e2 e1 := by
    intro x
    dsimp only [avoidStep]
    by_cases h1 : x = e1 <;> by_cases h2 : x = e2 <;> simp [h1, h2]
  simp only [projectBase, hstep]

private theorem projectBase_single_eq {h mb e1 : ℕ} (hh : h < mb) (hmb : 3 ≤ mb) :
    projectBase h mb 1 e1 0 = if h = e1 then (e1 + 1) % mb else h := by
  have hlt : ¬(mb < 3) := by omega
  simp only [projectBase, hlt, ↓reduceIte, Nat.mod_eq_of_lt hh]
  by_cases h1 : h = e1
  · subst h1
    have hne : (h + 1) % mb ≠ h := succ_mod_ne' hh (by omega)
    simp [avoidStep, hne]
  · simp [avoidStep, h1]

private theorem fiberCard_single_eq {mb e1 y : ℕ} (hmb : 3 ≤ mb) (he1 : e1 < mb) (hy : y < mb) :
    fiberCard mb 1 e1 0 y =
      if y = e1 then 0 else if y = (e1 + 1) % mb then 2 else 1 := by
  have hmb0 : 0 < mb := by omega
  have hsucc_lt : (e1 + 1) % mb < mb := succ_mod_lt hmb0
  have hsucc_ne : (e1 + 1) % mb ≠ e1 := succ_mod_ne' he1 (by omega)
  dsimp only [fiberCard]
  by_cases hye1 : y = e1
  · subst hye1
    simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh
    rw [Finset.mem_range] at hh
    rw [projectBase_single_eq hh hmb]
    split_ifs with heq
    · exact hsucc_ne
    · exact heq
  · by_cases hys : y = (e1 + 1) % mb
    · subst hys
      have hset : (Finset.range mb).filter (fun h => projectBase h mb 1 e1 0 = (e1 + 1) % mb) =
          {e1, (e1 + 1) % mb} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hh, heq⟩
          rw [projectBase_single_eq hh hmb] at heq
          split_ifs at heq with hhe1
          · exact Or.inl hhe1
          · exact Or.inr heq
        · rintro (rfl | rfl)
          · exact ⟨he1, by simp [projectBase_single_eq he1 hmb]⟩
          · exact ⟨hsucc_lt, by simp [projectBase_single_eq hsucc_lt hmb, hsucc_ne]⟩
      rw [hset, ite_eq_right hye1, ite_eq_left rfl, Finset.card_pair (Ne.symm hsucc_ne)]
    · have hset : (Finset.range mb).filter (fun h => projectBase h mb 1 e1 0 = y) = {y} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hh, heq⟩
          rw [projectBase_single_eq hh hmb] at heq
          split_ifs at heq with hhe1
          · exact absurd heq.symm hys
          · exact heq
        · rintro rfl
          exact ⟨hy, by simp [projectBase_single_eq hy hmb, hye1]⟩
      rw [hset, ite_eq_right hye1, ite_eq_right hys, Finset.card_singleton]

/-- Theorem (`thm:proj-single`): for `M_b ≥ 3` and one excluded slot `e1 < M_b`, the pushforward
of `projectBase` concentrates mass `2/M_b` on `(e1+1) mod M_b`, achieves exact
`d_TV = (M_b - 2) / (M_b (M_b - 1)) ≤ 1 / M_b`, and has exact collision probability
`(M_b + 2) / M_b^2`. -/
theorem thm_projection_pushforward_single (mb e1 : ℕ) (hmb : 3 ≤ mb) (he1 : e1 < mb) :
    (∀ y < mb, fiberCard mb 1 e1 0 y =
      if y = e1 then 0 else if y = (e1 + 1) % mb then 2 else 1) ∧
    projTV mb 1 e1 0 1 = ((mb : ℚ) - 2) / ((mb : ℚ) * ((mb : ℚ) - 1)) ∧
    projTV mb 1 e1 0 1 ≤ 1 / (mb : ℚ) ∧
    projCollision mb 1 e1 0 = ((mb : ℚ) + 2) / (mb : ℚ) ^ 2 := by
  have hmb0 : 0 < mb := by omega
  have hmbQ : (0 : ℚ) < (mb : ℚ) := by positivity
  have hm1Q : (0 : ℚ) < (mb : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (mb : ℚ) := by exact_mod_cast hmb
    linarith
  have hsucc_lt : (e1 + 1) % mb < mb := succ_mod_lt hmb0
  have hsucc_ne : (e1 + 1) % mb ≠ e1 := succ_mod_ne' he1 (by omega)
  have hsub_cast : ((mb - 1 : ℕ) : ℚ) = (mb : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hfib : ∀ y < mb, fiberCard mb 1 e1 0 y =
      if y = e1 then 0 else if y = (e1 + 1) % mb then 2 else 1 :=
    fun y hy => fiberCard_single_eq hmb he1 hy
  have hmem_e1 : e1 ∈ Finset.range mb := Finset.mem_range.mpr he1
  let s1 := (Finset.range mb).erase e1
  have hmem_succ : (e1 + 1) % mb ∈ s1 :=
    Finset.mem_erase.mpr ⟨hsucc_ne, Finset.mem_range.mpr hsucc_lt⟩
  let s2 := s1.erase ((e1 + 1) % mb)
  have hs2_card : s2.card = mb - 2 := by
    have c1 : s1.card = mb - 1 := by
      rw [Finset.card_erase_of_mem hmem_e1, Finset.card_range]
    rw [Finset.card_erase_of_mem hmem_succ, c1]
    omega
  have htv : projTV mb 1 e1 0 1 = ((mb : ℚ) - 2) / ((mb : ℚ) * ((mb : ℚ) - 1)) := by
    dsimp only [projTV]
    rw [← Finset.add_sum_erase _ _ hmem_e1, ← Finset.add_sum_erase _ _ hmem_succ]
    have ht_e1 : |(fiberCard mb 1 e1 0 e1 : ℚ) / (mb : ℚ) - 0| = 0 := by
      rw [hfib e1 he1]; simp
    have ht_s : |(fiberCard mb 1 e1 0 ((e1 + 1) % mb) : ℚ) / (mb : ℚ) -
        (1 : ℚ) / ((mb - 1 : ℕ) : ℚ)| =
        ((mb : ℚ) - 2) / ((mb : ℚ) * ((mb : ℚ) - 1)) := by
      rw [hfib _ hsucc_lt, ite_eq_right hsucc_ne, ite_eq_left rfl, hsub_cast]
      have hdiff : (2 : ℚ) / (mb : ℚ) - 1 / ((mb : ℚ) - 1) =
          ((mb : ℚ) - 2) / ((mb : ℚ) * ((mb : ℚ) - 1)) := by
        field_simp [ne_of_gt hmbQ, ne_of_gt hm1Q]; ring
      rw [Nat.cast_ofNat, hdiff, abs_of_nonneg]
      have h3 : (3 : ℚ) ≤ (mb : ℚ) := by exact_mod_cast hmb
      exact div_nonneg (by linarith) (by positivity)
    have hrest : ∀ y ∈ s2,
        |(fiberCard mb 1 e1 0 y : ℚ) / (mb : ℚ) -
          (if (1 ≥ 1 ∧ y = e1) ∨ (1 ≥ 2 ∧ y = 0) then 0 else (1 : ℚ) / ((mb - 1 : ℕ) : ℚ))| =
        1 / ((mb : ℚ) * ((mb : ℚ) - 1)) := by
      intro y hy
      have hy_s : y ≠ (e1 + 1) % mb := (Finset.mem_erase.mp hy).1
      have hy_e1 : y ≠ e1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      have hy_lt : y < mb := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      rw [hfib y hy_lt, ite_eq_right hy_e1, ite_eq_right hy_s, hsub_cast]
      have hne_cond : ¬((1 ≥ 1 ∧ y = e1) ∨ (1 ≥ 2 ∧ y = 0)) := by simp [hy_e1]
      rw [ite_eq_right hne_cond, Nat.cast_one]
      have hdiff : (1 : ℚ) / (mb : ℚ) - 1 / ((mb : ℚ) - 1) =
          -(1 / ((mb : ℚ) * ((mb : ℚ) - 1))) := by
        field_simp [ne_of_gt hmbQ, ne_of_gt hm1Q]; ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    have hcond_e1 : (1 ≥ 1 ∧ e1 = e1) ∨ (1 ≥ 2 ∧ e1 = 0) := by simp
    have hcond_s : ¬((1 ≥ 1 ∧ (e1 + 1) % mb = e1) ∨ (1 ≥ 2 ∧ (e1 + 1) % mb = 0)) := by
      simp [hsucc_ne]
    rw [ite_eq_left hcond_e1, ht_e1, ite_eq_right hcond_s, ht_s, Finset.sum_congr rfl hrest,
      Finset.sum_const, hs2_card, nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    field_simp [ne_of_gt hmbQ, ne_of_gt hm1Q]
    ring
  have hcol : projCollision mb 1 e1 0 = ((mb : ℚ) + 2) / (mb : ℚ) ^ 2 := by
    dsimp only [projCollision]
    rw [← Finset.add_sum_erase _ _ hmem_e1, ← Finset.add_sum_erase _ _ hmem_succ]
    rw [hfib e1 he1, ite_eq_left rfl, hfib _ hsucc_lt, ite_eq_right hsucc_ne, ite_eq_left rfl]
    have hrest : ∀ y ∈ s2, ((fiberCard mb 1 e1 0 y : ℚ) / (mb : ℚ)) ^ 2 = (1 / (mb : ℚ)) ^ 2 := by
      intro y hy
      have hy_s : y ≠ (e1 + 1) % mb := (Finset.mem_erase.mp hy).1
      have hy_e1 : y ≠ e1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      have hy_lt : y < mb := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      rw [hfib y hy_lt, ite_eq_right hy_e1, ite_eq_right hy_s, Nat.cast_one]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, hs2_card, nsmul_eq_mul,
      Nat.cast_sub (by omega)]
    push_cast
    field_simp [ne_of_gt hmbQ]
    ring
  refine ⟨hfib, htv, ?_, hcol⟩
  rw [htv, div_le_div_iff₀ (by positivity) hmbQ]
  nlinarith [hmbQ, hm1Q]

private theorem projectBase_two_adj {h mb e1 : ℕ} (hh : h < mb) (he1 : e1 < mb) (hmb : 3 ≤ mb) :
    projectBase h mb 2 e1 ((e1 + 1) % mb) =
      if h = e1 ∨ h = (e1 + 1) % mb then (((e1 + 1) % mb) + 1) % mb else h := by
  have hlt : ¬(mb < 3) := by omega
  have hs1_ne_e1 : (e1 + 1) % mb ≠ e1 := succ_mod_ne' he1 (by omega)
  have hs2_ne_e1 : ((e1 + 1) % mb + 1) % mb ≠ e1 := succ_two_mod_ne' he1 hmb
  have hs2_ne_s1 : ((e1 + 1) % mb + 1) % mb ≠ (e1 + 1) % mb :=
    succ_mod_ne' (succ_mod_lt (by omega)) (by omega)
  simp only [projectBase, hlt, ↓reduceIte, Nat.mod_eq_of_lt hh]
  by_cases h1 : h = e1
  · subst h1
    have hstep1 : avoidStep h mb 2 h ((h + 1) % mb) = (h + 1) % mb := by simp [avoidStep]
    have hstep2 : avoidStep ((h + 1) % mb) mb 2 h ((h + 1) % mb) =
        ((h + 1) % mb + 1) % mb := by simp [avoidStep]
    rw [hstep1, hstep2]
    simp
  · by_cases h2 : h = (e1 + 1) % mb
    · subst h2
      have hstep1 : avoidStep ((e1 + 1) % mb) mb 2 e1 ((e1 + 1) % mb) =
          ((e1 + 1) % mb + 1) % mb := by simp [avoidStep]
      have hstep2 : avoidStep (((e1 + 1) % mb + 1) % mb) mb 2 e1 ((e1 + 1) % mb) =
          ((e1 + 1) % mb + 1) % mb := by
        dsimp only [avoidStep]
        have hcond : ¬((2 ≥ 1 ∧ ((e1 + 1) % mb + 1) % mb = e1) ∨
            (2 ≥ 2 ∧ ((e1 + 1) % mb + 1) % mb = (e1 + 1) % mb)) := by
          rintro (⟨_, ha⟩ | ⟨_, hb⟩)
          · exact hs2_ne_e1 ha
          · exact hs2_ne_s1 hb
        exact ite_eq_right hcond
      rw [hstep1, hstep2]
      simp
    · simp [avoidStep, h1, h2]

private theorem fiberCard_two_adj {mb e1 y : ℕ} (hmb : 3 ≤ mb) (he1 : e1 < mb) (hy : y < mb) :
    fiberCard mb 2 e1 ((e1 + 1) % mb) y =
      if y = e1 ∨ y = (e1 + 1) % mb then 0
      else if y = (((e1 + 1) % mb) + 1) % mb then 3 else 1 := by
  let e2 := (e1 + 1) % mb
  let t := (e2 + 1) % mb
  have he2_lt : e2 < mb := succ_mod_lt (by omega)
  have ht_lt : t < mb := succ_mod_lt (by omega)
  have h12 : e2 ≠ e1 := succ_mod_ne' he1 (by omega)
  have h2t : t ≠ e2 := succ_mod_ne' he2_lt (by omega)
  have h1t : t ≠ e1 := succ_two_mod_ne' he1 hmb
  dsimp only [fiberCard]
  by_cases hye : y = e1 ∨ y = e2
  · simp only [show y = e1 ∨ y = (e1 + 1) % mb from hye, ↓reduceIte,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh
    rw [Finset.mem_range] at hh
    rw [projectBase_two_adj hh he1 hmb]
    split_ifs with hh_e
    · rcases hye with rfl | rfl
      · exact h1t
      · exact h2t
    · intro heq; subst heq; exact hh_e hye
  · by_cases hyt : y = t
    · subst hyt
      have hset : (Finset.range mb).filter (fun h => projectBase h mb 2 e1 e2 = t) =
          {e1, e2, t} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hh, heq⟩
          rw [projectBase_two_adj hh he1 hmb] at heq
          split_ifs at heq with hh_e
          · rcases hh_e with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr heq)
        · rintro (rfl | rfl | rfl)
          · exact ⟨he1, by rw [projectBase_two_adj he1 he1 hmb]; simp [e2, t]⟩
          · exact ⟨he2_lt, by rw [projectBase_two_adj he2_lt he1 hmb]; simp [e2, t]⟩
          · exact ⟨ht_lt, by
              change projectBase t mb 2 e1 ((e1 + 1) % mb) = t
              rw [projectBase_two_adj ht_lt he1 hmb, ite_eq_right (by push Not; exact ⟨h1t, h2t⟩)]⟩
      rw [hset, ite_eq_right (show ¬(t = e1 ∨ t = (e1 + 1) % mb) by push Not; exact ⟨h1t, h2t⟩),
        ite_eq_left rfl]
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm h2t)]
      simp [Ne.symm h12, Ne.symm h1t]
    · have hset : (Finset.range mb).filter (fun h => projectBase h mb 2 e1 e2 = y) = {y} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hh, heq⟩
          rw [projectBase_two_adj hh he1 hmb] at heq
          split_ifs at heq with hh_e
          · exact absurd heq.symm hyt
          · exact heq
        · rintro rfl
          exact ⟨hy, by rw [projectBase_two_adj hy he1 hmb, ite_eq_right hye]⟩
      rw [hset, ite_eq_right hye, ite_eq_right hyt, Finset.card_singleton]

private theorem projectBase_two_nonadj {h mb e1 e2 : ℕ} (hh : h < mb) (hmb : 3 ≤ mb)
    (hne : e1 ≠ e2) (hn12 : e2 ≠ (e1 + 1) % mb) (hn21 : e1 ≠ (e2 + 1) % mb) :
    projectBase h mb 2 e1 e2 =
      if h = e1 then (e1 + 1) % mb else if h = e2 then (e2 + 1) % mb else h := by
  have hlt : ¬(mb < 3) := by omega
  simp only [projectBase, hlt, ↓reduceIte, Nat.mod_eq_of_lt hh]
  by_cases h1 : h = e1
  · subst h1
    have hs_ne1 : (h + 1) % mb ≠ h := succ_mod_ne' hh (by omega)
    have hs_ne2 : (h + 1) % mb ≠ e2 := Ne.symm hn12
    simp [avoidStep, hs_ne1, hs_ne2]
  · by_cases h2 : h = e2
    · subst h2
      have hs_ne1 : (h + 1) % mb ≠ e1 := Ne.symm hn21
      have hs_ne2 : (h + 1) % mb ≠ h := succ_mod_ne' hh (by omega)
      simp [avoidStep, h1, hs_ne1, hs_ne2]
    · simp [avoidStep, h1, h2]

private lemma succ_mod_inj_of_lt {mb e1 e2 : ℕ} (he1 : e1 < mb) (he2 : e2 < mb)
    (heq : (e1 + 1) % mb = (e2 + 1) % mb) : e1 = e2 := by
  by_cases h1 : e1 + 1 < mb <;> by_cases h2 : e2 + 1 < mb
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
  · have : e2 + 1 = mb := by omega
    rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at heq; omega
  · have : e1 + 1 = mb := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
  · omega

private theorem fiberCard_two_nonadj {mb e1 e2 y : ℕ} (hmb : 3 ≤ mb) (he1 : e1 < mb) (he2 : e2 < mb)
    (hne : e1 ≠ e2) (hn12 : e2 ≠ (e1 + 1) % mb) (hn21 : e1 ≠ (e2 + 1) % mb) (hy : y < mb) :
    fiberCard mb 2 e1 e2 y =
      if y = e1 ∨ y = e2 then 0
      else if y = (e1 + 1) % mb ∨ y = (e2 + 1) % mb then 2 else 1 := by
  let s1 := (e1 + 1) % mb
  let s2 := (e2 + 1) % mb
  have hs1_lt : s1 < mb := succ_mod_lt (by omega)
  have hs2_lt : s2 < mb := succ_mod_lt (by omega)
  have hs1_ne1 : s1 ≠ e1 := succ_mod_ne' he1 (by omega)
  have hs2_ne2 : s2 ≠ e2 := succ_mod_ne' he2 (by omega)
  have hs1_ne2 : s1 ≠ e2 := Ne.symm hn12
  have hs2_ne1 : s2 ≠ e1 := Ne.symm hn21
  have hs12 : s1 ≠ s2 := fun heq => hne (succ_mod_inj_of_lt he1 he2 heq)
  dsimp only [fiberCard]
  by_cases hye : y = e1 ∨ y = e2
  · simp only [hye, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh
    rw [Finset.mem_range] at hh
    rw [projectBase_two_nonadj hh hmb hne hn12 hn21]
    rcases hye with rfl | rfl
    · split_ifs with h1 h2
      · exact hs1_ne1
      · exact hs2_ne1
      · exact h1
    · split_ifs with h1 h2
      · exact hs1_ne2
      · exact hs2_ne2
      · exact h2
  · by_cases hys1 : y = s1
    · subst hys1
      have hset : (Finset.range mb).filter (fun h => projectBase h mb 2 e1 e2 = s1) = {e1, s1} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hh, heq⟩
          rw [projectBase_two_nonadj hh hmb hne hn12 hn21] at heq
          split_ifs at heq with h1 h2
          · exact Or.inl h1
          · exact absurd heq.symm hs12
          · exact Or.inr heq
        · rintro (rfl | rfl)
          · exact ⟨he1, by simp [projectBase_two_nonadj he1 hmb hne hn12 hn21, s1]⟩
          · exact ⟨hs1_lt, by
              simp [projectBase_two_nonadj hs1_lt hmb hne hn12 hn21, hs1_ne1, hs1_ne2]⟩
      rw [hset, ite_eq_right hye, ite_eq_left (Or.inl rfl), Finset.card_pair (Ne.symm hs1_ne1)]
    · by_cases hys2 : y = s2
      · subst hys2
        have hset : (Finset.range mb).filter (fun h => projectBase h mb 2 e1 e2 = s2) =
            {e2, s2} := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro ⟨hh, heq⟩
            rw [projectBase_two_nonadj hh hmb hne hn12 hn21] at heq
            split_ifs at heq with h1 h2
            · exact absurd heq hs12
            · exact Or.inl h2
            · exact Or.inr heq
          · rintro (rfl | rfl)
            · exact ⟨he2, by
                simp [projectBase_two_nonadj he2 hmb hne hn12 hn21, Ne.symm hne, s2]⟩
            · exact ⟨hs2_lt, by
                simp [projectBase_two_nonadj hs2_lt hmb hne hn12 hn21, hs2_ne1, hs2_ne2]⟩
        rw [hset, ite_eq_right hye, ite_eq_left (Or.inr rfl), Finset.card_pair (Ne.symm hs2_ne2)]
      · have hset : (Finset.range mb).filter (fun h => projectBase h mb 2 e1 e2 = y) = {y} := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · intro ⟨hh, heq⟩
            rw [projectBase_two_nonadj hh hmb hne hn12 hn21] at heq
            split_ifs at heq with h1 h2
            · exact absurd heq.symm hys1
            · exact absurd heq.symm hys2
            · exact heq
          · rintro rfl
            push Not at hye
            exact ⟨hy, by simp [projectBase_two_nonadj hy hmb hne hn12 hn21, hye.1, hye.2]⟩
        rw [hset, ite_eq_right hye, ite_eq_right (by push Not; exact ⟨hys1, hys2⟩),
          Finset.card_singleton]

/-- Theorem (`thm:proj-two`): exact pushforward TV distance and collision probability for two
distinct excluded slots `e1 ≠ e2` in `[0, M_b)` with `M_b ≥ 3`, split into adjacent and
non-adjacent cases, giving the uniform bound `d_TV ≤ 2 / M_b` and collision probability
`≤ (M_b + 6) / M_b^2`. -/
theorem thm_projection_pushforward_two (mb e1 e2 : ℕ) (hmb : 3 ≤ mb)
    (he1 : e1 < mb) (he2 : e2 < mb) (hne : e1 ≠ e2) :
    projTV mb 2 e1 e2 2 ≤ 2 / (mb : ℚ) ∧
      projCollision mb 2 e1 e2 ≤ ((mb : ℚ) + 6) / (mb : ℚ) ^ 2 ∧
      ((e2 = (e1 + 1) % mb →
          projTV mb 2 e1 e2 2 = 2 * ((mb : ℚ) - 3) / ((mb : ℚ) * ((mb : ℚ) - 2)) ∧
            projCollision mb 2 e1 e2 = ((mb : ℚ) + 6) / (mb : ℚ) ^ 2) ∧
       (e2 ≠ (e1 + 1) % mb → e1 ≠ (e2 + 1) % mb →
          projTV mb 2 e1 e2 2 = 2 * ((mb : ℚ) - 4) / ((mb : ℚ) * ((mb : ℚ) - 2)) ∧
            projCollision mb 2 e1 e2 = ((mb : ℚ) + 4) / (mb : ℚ) ^ 2)) := by
  have hmbQ : (0 : ℚ) < (mb : ℚ) := by positivity
  have hm2Q : (0 : ℚ) < (mb : ℚ) - 2 := by
    have : (3 : ℚ) ≤ (mb : ℚ) := by exact_mod_cast hmb
    linarith
  have hsub2 : ((mb - 2 : ℕ) : ℚ) = (mb : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hadj_exact : ∀ x : ℕ, x < mb →
      projTV mb 2 x ((x + 1) % mb) 2 = 2 * ((mb : ℚ) - 3) / ((mb : ℚ) * ((mb : ℚ) - 2)) ∧
        projCollision mb 2 x ((x + 1) % mb) = ((mb : ℚ) + 6) / (mb : ℚ) ^ 2 := by
    intro x hx
    let y := (x + 1) % mb
    let t := (y + 1) % mb
    have hy_lt : y < mb := succ_mod_lt (by omega)
    have ht_lt : t < mb := succ_mod_lt (by omega)
    have hxy : y ≠ x := succ_mod_ne' hx (by omega)
    have hyt : t ≠ y := succ_mod_ne' hy_lt (by omega)
    have hxt : t ≠ x := succ_two_mod_ne' hx hmb
    have hfib (z : ℕ) (hz : z < mb) := fiberCard_two_adj hmb hx hz
    have hmx : x ∈ Finset.range mb := Finset.mem_range.mpr hx
    let r1 := (Finset.range mb).erase x
    have hmy : y ∈ r1 := Finset.mem_erase.mpr ⟨hxy, Finset.mem_range.mpr hy_lt⟩
    let r2 := r1.erase y
    have hmt : t ∈ r2 := Finset.mem_erase.mpr ⟨hyt, Finset.mem_erase.mpr
      ⟨hxt, Finset.mem_range.mpr ht_lt⟩⟩
    let r3 := r2.erase t
    have hr3_card : r3.card = mb - 3 := by
      have c1 : r1.card = mb - 1 := by rw [Finset.card_erase_of_mem hmx, Finset.card_range]
      have c2 : r2.card = mb - 2 := by rw [Finset.card_erase_of_mem hmy, c1]; omega
      rw [Finset.card_erase_of_mem hmt, c2]; omega
    constructor
    · dsimp only [projTV]
      rw [← Finset.add_sum_erase _ _ hmx, ← Finset.add_sum_erase _ _ hmy,
        ← Finset.add_sum_erase _ _ hmt]
      rw [hfib x hx, hfib y hy_lt, hfib t ht_lt]
      have hx_hit : x = x ∨ x = y := Or.inl rfl
      have hy_hit : y = x ∨ y = y := Or.inr rfl
      have ht_miss : ¬(t = x ∨ t = y) := by push Not; exact ⟨hxt, hyt⟩
      have hx_c : (2 ≥ 1 ∧ x = x) ∨ (2 ≥ 2 ∧ x = y) := by simp
      have hy_c : (2 ≥ 1 ∧ y = x) ∨ (2 ≥ 2 ∧ y = y) := by simp
      have ht_c : ¬((2 ≥ 1 ∧ t = x) ∨ (2 ≥ 2 ∧ t = y)) := by simp [hxt, hyt]
      rw [ite_eq_left hx_hit, ite_eq_left hy_hit, ite_eq_right ht_miss, ite_eq_left rfl,
        ite_eq_left hx_c, ite_eq_left hy_c, ite_eq_right ht_c, hsub2]
      have hrest : ∀ z ∈ r3,
          |(fiberCard mb 2 x y z : ℚ) / (mb : ℚ) -
            (if (2 ≥ 1 ∧ z = x) ∨ (2 ≥ 2 ∧ z = y) then 0 else (1 : ℚ) / ((mb : ℚ) - 2))| =
          2 / ((mb : ℚ) * ((mb : ℚ) - 2)) := by
        intro z hz
        have hzt : z ≠ t := (Finset.mem_erase.mp hz).1
        have hzy : z ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp hz).2).2).1
        have hz_lt : z < mb := Finset.mem_range.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
        rw [hfib z hz_lt, ite_eq_right (by push Not; exact ⟨hzx, hzy⟩), ite_eq_right hzt,
          ite_eq_right (by simp [hzx, hzy]), Nat.cast_one]
        have hd : (1 : ℚ) / (mb : ℚ) - 1 / ((mb : ℚ) - 2) =
            -(2 / ((mb : ℚ) * ((mb : ℚ) - 2))) := by
          field_simp [ne_of_gt hmbQ, ne_of_gt hm2Q]; ring
        rw [hd, abs_neg, abs_of_pos (by positivity)]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, hr3_card, nsmul_eq_mul,
        Nat.cast_sub (by omega)]
      have hdt : |(3 : ℚ) / (mb : ℚ) - 1 / ((mb : ℚ) - 2)| =
          2 * ((mb : ℚ) - 3) / ((mb : ℚ) * ((mb : ℚ) - 2)) := by
        have hd : (3 : ℚ) / (mb : ℚ) - 1 / ((mb : ℚ) - 2) =
            2 * ((mb : ℚ) - 3) / ((mb : ℚ) * ((mb : ℚ) - 2)) := by
          field_simp [ne_of_gt hmbQ, ne_of_gt hm2Q]; ring
        rw [hd, abs_of_nonneg]
        have h3 : (3 : ℚ) ≤ (mb : ℚ) := by exact_mod_cast hmb
        exact div_nonneg (by linarith) (by positivity)
      simp only [Nat.cast_zero, zero_div, sub_self, abs_zero, zero_add]
      rw [show ((3 : ℕ) : ℚ) = 3 by norm_num, hdt]
      field_simp [ne_of_gt hmbQ, ne_of_gt hm2Q]
      ring
    · dsimp only [projCollision]
      rw [← Finset.add_sum_erase _ _ hmx, ← Finset.add_sum_erase _ _ hmy,
        ← Finset.add_sum_erase _ _ hmt]
      rw [hfib x hx, hfib y hy_lt, hfib t ht_lt]
      have hx_hit : x = x ∨ x = y := Or.inl rfl
      have hy_hit : y = x ∨ y = y := Or.inr rfl
      have ht_miss : ¬(t = x ∨ t = y) := by push Not; exact ⟨hxt, hyt⟩
      rw [ite_eq_left hx_hit, ite_eq_left hy_hit, ite_eq_right ht_miss, ite_eq_left rfl]
      simp only [Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      rw [show ((3 : ℕ) : ℚ) = 3 by norm_num]
      have hrest : ∀ z ∈ r3, ((fiberCard mb 2 x y z : ℚ) / (mb : ℚ)) ^ 2 = (1 / (mb : ℚ)) ^ 2 := by
        intro z hz
        have hzt : z ≠ t := (Finset.mem_erase.mp hz).1
        have hzy : z ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp hz).2).2).1
        have hz_lt : z < mb := Finset.mem_range.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
        rw [hfib z hz_lt, ite_eq_right (by push Not; exact ⟨hzx, hzy⟩), ite_eq_right hzt,
          Nat.cast_one]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, hr3_card, nsmul_eq_mul,
        Nat.cast_sub (by omega)]
      push_cast
      field_simp [ne_of_gt hmbQ]
      ring
  have hnonadj_exact : e2 ≠ (e1 + 1) % mb → e1 ≠ (e2 + 1) % mb →
      projTV mb 2 e1 e2 2 = 2 * ((mb : ℚ) - 4) / ((mb : ℚ) * ((mb : ℚ) - 2)) ∧
        projCollision mb 2 e1 e2 = ((mb : ℚ) + 4) / (mb : ℚ) ^ 2 := by
    intro hn12 hn21
    have hmb4 : 4 ≤ mb := by
      by_contra hlt
      have hmb3 : mb = 3 := by omega
      subst hmb3
      omega
    let s1 := (e1 + 1) % mb
    let s2 := (e2 + 1) % mb
    have hs1_lt : s1 < mb := succ_mod_lt (by omega)
    have hs2_lt : s2 < mb := succ_mod_lt (by omega)
    have hs1_ne1 : s1 ≠ e1 := succ_mod_ne' he1 (by omega)
    have hs2_ne2 : s2 ≠ e2 := succ_mod_ne' he2 (by omega)
    have hs1_ne2 : s1 ≠ e2 := Ne.symm hn12
    have hs2_ne1 : s2 ≠ e1 := Ne.symm hn21
    have hs12 : s1 ≠ s2 := fun heq => hne (succ_mod_inj_of_lt he1 he2 heq)
    have hfib (z : ℕ) (hz : z < mb) := fiberCard_two_nonadj hmb he1 he2 hne hn12 hn21 hz
    have hm1 : e1 ∈ Finset.range mb := Finset.mem_range.mpr he1
    let r1 := (Finset.range mb).erase e1
    have hm2 : e2 ∈ r1 := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_range.mpr he2⟩
    let r2 := r1.erase e2
    have hms1 : s1 ∈ r2 := Finset.mem_erase.mpr ⟨hs1_ne2, Finset.mem_erase.mpr
      ⟨hs1_ne1, Finset.mem_range.mpr hs1_lt⟩⟩
    let r3 := r2.erase s1
    have hms2 : s2 ∈ r3 := Finset.mem_erase.mpr ⟨Ne.symm hs12, Finset.mem_erase.mpr
      ⟨hs2_ne2, Finset.mem_erase.mpr ⟨hs2_ne1, Finset.mem_range.mpr hs2_lt⟩⟩⟩
    let r4 := r3.erase s2
    have hr4_card : r4.card = mb - 4 := by
      have c1 : r1.card = mb - 1 := by rw [Finset.card_erase_of_mem hm1, Finset.card_range]
      have c2 : r2.card = mb - 2 := by rw [Finset.card_erase_of_mem hm2, c1]; omega
      have c3 : r3.card = mb - 3 := by rw [Finset.card_erase_of_mem hms1, c2]; omega
      rw [Finset.card_erase_of_mem hms2, c3]; omega
    constructor
    · dsimp only [projTV]
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
        ← Finset.add_sum_erase _ _ hms1, ← Finset.add_sum_erase _ _ hms2]
      rw [hfib e1 he1, hfib e2 he2, hfib s1 hs1_lt, hfib s2 hs2_lt]
      have h1_hit : e1 = e1 ∨ e1 = e2 := Or.inl rfl
      have h2_hit : e2 = e1 ∨ e2 = e2 := Or.inr rfl
      have hs1_miss : ¬(s1 = e1 ∨ s1 = e2) := by push Not; exact ⟨hs1_ne1, hs1_ne2⟩
      have hs2_miss : ¬(s2 = e1 ∨ s2 = e2) := by push Not; exact ⟨hs2_ne1, hs2_ne2⟩
      have hs1_hit : s1 = s1 ∨ s1 = s2 := Or.inl rfl
      have hs2_hit : s2 = s1 ∨ s2 = s2 := Or.inr rfl
      have hc1 : (2 ≥ 1 ∧ e1 = e1) ∨ (2 ≥ 2 ∧ e1 = e2) := by simp
      have hc2 : (2 ≥ 1 ∧ e2 = e1) ∨ (2 ≥ 2 ∧ e2 = e2) := by simp
      have hcs1 : ¬((2 ≥ 1 ∧ s1 = e1) ∨ (2 ≥ 2 ∧ s1 = e2)) := by simp [hs1_ne1, hs1_ne2]
      have hcs2 : ¬((2 ≥ 1 ∧ s2 = e1) ∨ (2 ≥ 2 ∧ s2 = e2)) := by simp [hs2_ne1, hs2_ne2]
      rw [ite_eq_left h1_hit, ite_eq_left h2_hit, ite_eq_right hs1_miss, ite_eq_right hs2_miss,
        ite_eq_left hs1_hit, ite_eq_left hs2_hit, ite_eq_left hc1, ite_eq_left hc2,
        ite_eq_right hcs1, ite_eq_right hcs2, hsub2]
      simp only [Nat.cast_zero, zero_div, sub_self, abs_zero, zero_add]
      rw [show ((2 : ℕ) : ℚ) = 2 by norm_num]
      have hrest : ∀ z ∈ r4,
          |(fiberCard mb 2 e1 e2 z : ℚ) / (mb : ℚ) -
            (if (2 ≥ 1 ∧ z = e1) ∨ (2 ≥ 2 ∧ z = e2) then 0 else (1 : ℚ) / ((mb : ℚ) - 2))| =
          2 / ((mb : ℚ) * ((mb : ℚ) - 2)) := by
        intro z hz
        have hzs2 : z ≠ s2 := (Finset.mem_erase.mp hz).1
        have hzs1 : z ≠ s1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        have hze2 : z ≠ e2 := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp hz).2).2).1
        have hze1 : z ≠ e1 := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2).1
        have hz_lt : z < mb := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2).2
        rw [hfib z hz_lt, ite_eq_right (by push Not; exact ⟨hze1, hze2⟩),
          ite_eq_right (by push Not; exact ⟨hzs1, hzs2⟩), ite_eq_right (by simp [hze1, hze2]),
          Nat.cast_one]
        have hd : (1 : ℚ) / (mb : ℚ) - 1 / ((mb : ℚ) - 2) =
            -(2 / ((mb : ℚ) * ((mb : ℚ) - 2))) := by
          field_simp [ne_of_gt hmbQ, ne_of_gt hm2Q]; ring
        rw [hd, abs_neg, abs_of_pos (by positivity)]
      have hds : |(2 : ℚ) / (mb : ℚ) - 1 / ((mb : ℚ) - 2)| =
          ((mb : ℚ) - 4) / ((mb : ℚ) * ((mb : ℚ) - 2)) := by
        have hd : (2 : ℚ) / (mb : ℚ) - 1 / ((mb : ℚ) - 2) =
            ((mb : ℚ) - 4) / ((mb : ℚ) * ((mb : ℚ) - 2)) := by
          field_simp [ne_of_gt hmbQ, ne_of_gt hm2Q]; ring
        rw [hd, abs_of_nonneg]
        have h4 : (4 : ℚ) ≤ (mb : ℚ) := by exact_mod_cast hmb4
        exact div_nonneg (by linarith) (by positivity)
      rw [hds, Finset.sum_congr rfl hrest, Finset.sum_const, hr4_card, nsmul_eq_mul,
        Nat.cast_sub hmb4]
      push_cast
      field_simp [ne_of_gt hmbQ, ne_of_gt hm2Q]
      ring
    · dsimp only [projCollision]
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
        ← Finset.add_sum_erase _ _ hms1, ← Finset.add_sum_erase _ _ hms2]
      rw [hfib e1 he1, hfib e2 he2, hfib s1 hs1_lt, hfib s2 hs2_lt]
      have h1_hit : e1 = e1 ∨ e1 = e2 := Or.inl rfl
      have h2_hit : e2 = e1 ∨ e2 = e2 := Or.inr rfl
      have hs1_miss : ¬(s1 = e1 ∨ s1 = e2) := by push Not; exact ⟨hs1_ne1, hs1_ne2⟩
      have hs2_miss : ¬(s2 = e1 ∨ s2 = e2) := by push Not; exact ⟨hs2_ne1, hs2_ne2⟩
      have hs1_hit : s1 = s1 ∨ s1 = s2 := Or.inl rfl
      have hs2_hit : s2 = s1 ∨ s2 = s2 := Or.inr rfl
      rw [ite_eq_left h1_hit, ite_eq_left h2_hit, ite_eq_right hs1_miss, ite_eq_right hs2_miss,
        ite_eq_left hs1_hit, ite_eq_left hs2_hit]
      simp only [Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      rw [show ((2 : ℕ) : ℚ) = 2 by norm_num]
      have hrest : ∀ z ∈ r4,
          ((fiberCard mb 2 e1 e2 z : ℚ) / (mb : ℚ)) ^ 2 = (1 / (mb : ℚ)) ^ 2 := by
        intro z hz
        have hzs2 : z ≠ s2 := (Finset.mem_erase.mp hz).1
        have hzs1 : z ≠ s1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        have hze2 : z ≠ e2 := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp hz).2).2).1
        have hze1 : z ≠ e1 := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2).1
        have hz_lt : z < mb := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2).2
        rw [hfib z hz_lt, ite_eq_right (by push Not; exact ⟨hze1, hze2⟩),
          ite_eq_right (by push Not; exact ⟨hzs1, hzs2⟩), Nat.cast_one]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, hr4_card, nsmul_eq_mul,
        Nat.cast_sub hmb4]
      push_cast
      field_simp [ne_of_gt hmbQ]
      ring
  have hswap_tv : projTV mb 2 e1 e2 2 = projTV mb 2 e2 e1 2 := by
    dsimp only [projTV, fiberCard]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    have hf : ((Finset.range mb).filter (fun h => projectBase h mb 2 e1 e2 = y)) =
        ((Finset.range mb).filter (fun h => projectBase h mb 2 e2 e1 = y)) := by
      ext h; simp [projectBase_swap_excluded]
    rw [hf]
    congr 2
    by_cases h1 : y = e1 <;> by_cases h2 : y = e2 <;> simp [h1, h2]
  have hswap_col : projCollision mb 2 e1 e2 = projCollision mb 2 e2 e1 := by
    dsimp only [projCollision, fiberCard]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hf : ((Finset.range mb).filter (fun h => projectBase h mb 2 e1 e2 = y)) =
        ((Finset.range mb).filter (fun h => projectBase h mb 2 e2 e1 = y)) := by
      ext h; simp [projectBase_swap_excluded]
    rw [hf]
  have hbd_tv : projTV mb 2 e1 e2 2 ≤ 2 / (mb : ℚ) := by
    by_cases h12 : e2 = (e1 + 1) % mb
    · subst h12
      rw [(hadj_exact e1 he1).1, div_le_div_iff₀ (by positivity) hmbQ]
      nlinarith [hmbQ, hm2Q]
    · by_cases h21 : e1 = (e2 + 1) % mb
      · rw [hswap_tv, h21, (hadj_exact e2 he2).1, div_le_div_iff₀ (by positivity) hmbQ]
        nlinarith [hmbQ, hm2Q]
      · rw [(hnonadj_exact h12 h21).1, div_le_div_iff₀ (by positivity) hmbQ]
        nlinarith [hmbQ, hm2Q]
  have hbd_col : projCollision mb 2 e1 e2 ≤ ((mb : ℚ) + 6) / (mb : ℚ) ^ 2 := by
    by_cases h12 : e2 = (e1 + 1) % mb
    · subst h12; exact le_of_eq (hadj_exact e1 he1).2
    · by_cases h21 : e1 = (e2 + 1) % mb
      · rw [hswap_col, h21]; exact le_of_eq (hadj_exact e2 he2).2
      · rw [(hnonadj_exact h12 h21).2, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hmbQ]
  exact ⟨hbd_tv, hbd_col, fun h12 => h12 ▸ hadj_exact e1 he1, hnonadj_exact⟩

end

end BotgeChemLean
