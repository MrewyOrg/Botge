/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module
public import BotgeLean.Acceptance
public import BotgeLean.Pair97Bounds
public import BotgeLean.Kernel73C
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.IntervalCases
/-!
# Acceptance and least point mass at `(9, 7, 3)`
Level 3 uses shift `3/10`. The retained rectangle has wide order `512` and narrow
order `128`. Each residue's copy count is a closed form, and the weights are the
bounds already proved for that shift.
-/
namespace BotgeLean
@[expose] public section
theorem filter_card_insert {α : Type} [DecidableEq α] (pred : α → Prop) [DecidablePred pred]
    (a : α) (s : Finset α) (ha : a ∉ s) :
    ((insert a s).filter pred).card = (s.filter pred).card + if pred a then 1 else 0 := by
  by_cases hpa : pred a
  · have hnot : a ∉ s.filter pred := fun hmem => ha (Finset.mem_of_mem_filter a hmem)
    have heq : (insert a s).filter pred = insert a (s.filter pred) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hxs, hx⟩
        rcases hxs with rfl | hxs
        · exact Or.inl rfl
        · exact Or.inr ⟨hxs, hx⟩
      · rintro (rfl | ⟨hxs, hx⟩)
        · exact ⟨Or.inl rfl, hpa⟩
        · exact ⟨Or.inr hxs, hx⟩
    rw [heq, Finset.card_insert_of_notMem hnot, ite_eq_left hpa]
  · have heq : (insert a s).filter pred = s.filter pred := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hxs, hx⟩
        rcases hxs with rfl | hxs
        · exact absurd hx hpa
        · exact ⟨hxs, hx⟩
      · rintro ⟨hxs, hx⟩
        exact ⟨Or.inr hxs, hx⟩
    rw [heq, ite_eq_right hpa, Nat.add_zero]
/-- A negative offset is the same Fejer weight one cycle higher. -/
theorem fejer_index (n o b : ℕ) (shift : ℝ) (hn : 0 < n) (ho : o < n) (hb : b < n) :
    fejer n (((o : ℝ) - (b : ℝ)) - shift) =
      fejer n ((((o + n - b) % n : ℕ) : ℝ) - shift) := by
  by_cases hle : b ≤ o
  · have hres : (o + n - b) % n = o - b := by
      have hsplit : o + n - b = o - b + n := by omega
      rw [hsplit, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : o - b < n)]
    have hcast : ((o - b : ℕ) : ℝ) = (o : ℝ) - (b : ℝ) := Nat.cast_sub hle
    rw [hres]
    congr 1
    rw [hcast]
  · have hres : (o + n - b) % n = o + n - b :=
      Nat.mod_eq_of_lt (by omega : o + n - b < n)
    have hcast : ((o + n - b : ℕ) : ℝ) = (o : ℝ) + (n : ℝ) - (b : ℝ) := by
      rw [Nat.cast_sub (by omega : b ≤ o + n), Nat.cast_add]
    have harg :
        ((o : ℝ) - (b : ℝ)) - shift =
          ((((o + n - b) % n : ℕ) : ℝ) - shift) - (n : ℝ) := by
      rw [hres, hcast]
      ring
    rw [harg]
    exact fejer_sub_size n ((((o + n - b) % n : ℕ) : ℝ) - shift)
theorem sum_residue (n : ℕ) (s : Finset (ℕ × ℕ)) (shift : ℝ) (hn : 0 < n)
    (hs : ∀ p ∈ s, p.1 < n ∧ p.2 < n) :
    ∑ p ∈ s, fejer n ((Nat.cast p.1 - Nat.cast p.2) - shift) =
      ∑ r ∈ Finset.range n,
        (((s.filter fun p => (p.1 + n - p.2) % n = r).card : ℕ) : ℝ) *
          fejer n ((r : ℝ) - shift) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [Finset.sum_empty, Finset.filter_empty, Finset.card_empty, zero_mul,
        Finset.sum_const_zero]
  | insert p s hnin ih =>
      have hp := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.1 < n ∧ q.2 < n :=
        fun q hq => hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.sum_insert hnin, ih hs', fejer_index n p.1 p.2 shift hn hp.1 hp.2]
      set r0 : ℕ := (p.1 + n - p.2) % n
      have hr0 : r0 ∈ Finset.range n := by
        rw [Finset.mem_range]
        exact Nat.mod_lt _ hn
      have hcard (r : ℕ) :
          ((insert p s).filter fun q => (q.1 + n - q.2) % n = r).card =
            (s.filter fun q => (q.1 + n - q.2) % n = r).card + if r0 = r then 1 else 0 := by
        simpa [r0] using
          filter_card_insert (fun q => (q.1 + n - q.2) % n = r) p s hnin
      have hcast (r : ℕ) :
          (((insert p s).filter fun q => (q.1 + n - q.2) % n = r).card : ℝ) =
            ((s.filter fun q => (q.1 + n - q.2) % n = r).card : ℝ) +
              if r0 = r then 1 else 0 := by
        rw [hcard r, Nat.cast_add]
        by_cases hr : r0 = r
        · simp [hr]
        · simp [hr]
      have hnew :
          ∑ r ∈ Finset.range n,
              (((insert p s).filter fun q => (q.1 + n - q.2) % n = r).card : ℝ) *
                fejer n ((r : ℝ) - shift) =
            ∑ r ∈ Finset.range n,
                ((s.filter fun q => (q.1 + n - q.2) % n = r).card : ℝ) *
                  fejer n ((r : ℝ) - shift) +
              ∑ r ∈ Finset.range n, if r0 = r then fejer n ((r : ℝ) - shift) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hcast r, add_mul, ite_mul, one_mul, zero_mul]
      rw [hnew, Finset.sum_ite_eq, ite_eq_left hr0, add_comm]
/-- Copies of a residue in the strict lower half of one narrow row. -/
def bulk97 (r : ℕ) : ℕ :=
  ((Finset.range 65 ×ˢ Finset.range 64).filter
    fun p => (p.1 + 128 - p.2) % 128 = r).card
/-- Copies of a residue on the single edge index `b = 64`. -/
def edge97 (r : ℕ) : ℕ :=
  ((Finset.range 65).filter fun o => (o + 64) % 128 = r).card
def bulkClosed (r : ℕ) : ℕ :=
  if r = 0 then 64
  else if r ≤ 63 then 65 - r
  else if r = 64 then 1
  else if r < 128 then r - 64
  else 0
def edgeClosed (r : ℕ) : ℕ :=
  if r = 0 then 1 else if r ≤ 63 then 0 else if r < 128 then 1 else 0
/-- `257` at residue `0`, then `260 - 4 r` through `63`, `5` at `64`, then `4 r - 255`. -/
def coeffClosed (r : ℕ) : ℕ :=
  if r = 0 then 257
  else if r ≤ 63 then 260 - 4 * r
  else if r = 64 then 5
  else if r < 128 then 4 * r - 255
  else 0
theorem bulk_sum (r : ℕ) :
    bulk97 r =
      ∑ o ∈ Finset.range 65, ∑ b ∈ Finset.range 64,
        if (o + 128 - b) % 128 = r then 1 else 0 := by
  unfold bulk97
  rw [Finset.card_filter, Finset.sum_product]

theorem hit_iff (o r b : ℕ) (ho : o < 65) (hb : b < 64) (hr : r < 128) :
    (o + 128 - b) % 128 = r ↔
      (r ≤ o ∧ b = o - r) ∨ (64 ≤ r ∧ b = o + 128 - r) := by
  constructor
  · intro h
    by_cases hle : b ≤ o
    · have hval : o + 128 - b = o - b + 128 := by omega
      rw [hval, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : o - b < 128)] at h
      left
      omega
    · rw [Nat.mod_eq_of_lt (by omega : o + 128 - b < 128)] at h
      right
      omega
  · rintro (⟨hro, rfl⟩ | ⟨_, rfl⟩)
    · have hval : o + 128 - (o - r) = r + 128 := by omega
      rw [hval, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hr
    · rw [show o + 128 - (o + 128 - r) = r by omega]
      exact Nat.mod_eq_of_lt hr

theorem inner_sum (o r : ℕ) (ho : o < 65) (hr : r < 128) :
    (∑ b ∈ Finset.range 64, if (o + 128 - b) % 128 = r then 1 else 0) =
      (if r ≤ o ∧ o - r < 64 then 1 else 0) +
        (if 64 ≤ r ∧ o + 128 - r < 64 then 1 else 0) := by
  rw [← Finset.card_filter]
  by_cases h1 : r ≤ o ∧ o - r < 64
  · have h2 : ¬(64 ≤ r ∧ o + 128 - r < 64) := by
      intro h2
      omega
    have hcard :
        ((Finset.range 64).filter fun b => (o + 128 - b) % 128 = r) = {o - r} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro hb
        rcases (hit_iff o r b ho hb.1 hr).mp hb.2 with ⟨_, hb⟩ | ⟨hge, hb⟩
        · exact hb
        · exact absurd ⟨hge, by omega⟩ h2
      · intro hb
        rw [hb]
        exact ⟨by omega, (hit_iff o r (o - r) ho (by omega) hr).mpr (Or.inl ⟨h1.1, rfl⟩)⟩
    rw [hcard, Finset.card_singleton]
    simp [h1, h2]
  · by_cases h2 : 64 ≤ r ∧ o + 128 - r < 64
    · have hcard :
          ((Finset.range 64).filter fun b => (o + 128 - b) % 128 = r) =
            {o + 128 - r} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro hb
          rcases (hit_iff o r b ho hb.1 hr).mp hb.2 with ⟨hro, hb⟩ | ⟨_, hb⟩
          · exact absurd ⟨hro, by omega⟩ h1
          · exact hb
        · intro hb
          rw [hb]
          exact ⟨h2.2, (hit_iff o r (o + 128 - r) ho h2.2 hr).mpr (Or.inr ⟨h2.1, rfl⟩)⟩
      rw [hcard, Finset.card_singleton]
      simp [h1, h2]
    · have hcard :
          ((Finset.range 64).filter fun b => (o + 128 - b) % 128 = r) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        intro hb
        rcases (hit_iff o r b ho hb.1 hr).mp hb.2 with ⟨hro, hb⟩ | ⟨hge, hb⟩
        · exact h1 ⟨hro, by omega⟩
        · exact h2 ⟨hge, by omega⟩
      rw [hcard, Finset.card_empty]
      simp [h1, h2]

theorem bulk_bits (r : ℕ) (hr : r < 128) :
    bulk97 r =
      ∑ o ∈ Finset.range 65,
        ((if r ≤ o ∧ o - r < 64 then 1 else 0) +
          (if 64 ≤ r ∧ o + 128 - r < 64 then 1 else 0)) := by
  rw [bulk_sum]
  refine Finset.sum_congr rfl fun o ho => ?_
  exact inner_sum o r (Finset.mem_range.mp ho) hr

theorem bulk97_zero : bulk97 0 = 64 := by
  rw [bulk_bits 0 (by omega)]
  decide

theorem bulk97_mid (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 63) : bulk97 r = 65 - r := by
  interval_cases r <;> rw [bulk_bits _ (by omega)] <;> decide

theorem bulk97_64 : bulk97 64 = 1 := by
  rw [bulk_bits 64 (by omega)]
  decide

theorem bulk97_high (r : ℕ) (hlo : 65 ≤ r) (hhi : r < 128) : bulk97 r = r - 64 := by
  interval_cases r <;> rw [bulk_bits _ (by omega)] <;> decide

theorem bulk_eq (r : ℕ) (hr : r < 128) : bulk97 r = bulkClosed r := by
  unfold bulkClosed
  split_ifs with h0 hle h64
  · rw [h0]; exact bulk97_zero
  · exact bulk97_mid r (by omega) hle
  · rw [h64]; exact bulk97_64
  · exact bulk97_high r (by omega) hr

theorem edge97_zero : edge97 0 = 1 := by
  decide

theorem edge97_low (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 63) : edge97 r = 0 := by
  interval_cases r <;> decide

theorem edge97_high (r : ℕ) (hlo : 64 ≤ r) (hhi : r < 128) : edge97 r = 1 := by
  interval_cases r <;> decide

theorem edge_eq (r : ℕ) (hr : r < 128) : edge97 r = edgeClosed r := by
  unfold edgeClosed
  split_ifs with h0 hle
  · rw [h0]; exact edge97_zero
  · exact edge97_low r (by omega) hle
  · exact edge97_high r (by omega) hr

theorem coeff_arith (r : ℕ) : 4 * bulkClosed r + edgeClosed r = coeffClosed r := by
  unfold bulkClosed edgeClosed coeffClosed
  split_ifs <;> omega

theorem edge_fejer (shift : ℝ) :
    ∑ o ∈ Finset.range 65, fejer 128 (((o : ℝ) - (64 : ℝ)) - shift) =
      ∑ r ∈ Finset.range 128, (edge97 r : ℝ) * fejer 128 ((r : ℝ) - shift) := by
  have hterm : ∀ o ∈ Finset.range 65,
      fejer 128 (((o : ℝ) - (64 : ℝ)) - shift) =
        ∑ r ∈ Finset.range 128,
          (if (o + 64) % 128 = r then (1 : ℝ) else 0) *
            fejer 128 ((r : ℝ) - shift) := by
    intro o ho
    have ho' : o < 128 := Nat.lt_trans (Finset.mem_range.mp ho) (by decide)
    have hidx := fejer_index 128 o 64 shift (by decide) ho' (by decide)
    have h64 : o + 128 - 64 = o + 64 := by omega
    rw [h64] at hidx
    simp only [Nat.cast_ofNat] at hidx
    rw [hidx]
    have hmem : (o + 64) % 128 ∈ Finset.range 128 :=
      Finset.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 128))
    have hsum := Finset.sum_ite_eq (Finset.range 128) ((o + 64) % 128)
      (fun r => fejer 128 ((r : ℝ) - shift))
    rw [ite_eq_left hmem] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r = (o + 64) % 128
    · simp [hr, one_mul]
    · simp [zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul]
  unfold edge97
  rw [Finset.card_filter, Nat.cast_sum]
  refine congrArg (fun t => t * fejer 128 ((r : ℝ) - shift)) ?_
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h : (o + 64) % 128 = r
  · simp [h, Nat.cast_one]
  · simp [h]

theorem bulk_fejer (shift : ℝ) :
    ∑ o ∈ Finset.range 65, ∑ b ∈ Finset.range 64,
        fejer 128 (((o : ℝ) - (b : ℝ)) - shift) =
      ∑ r ∈ Finset.range 128, (bulk97 r : ℝ) * fejer 128 ((r : ℝ) - shift) := by
  have hterm : ∀ o ∈ Finset.range 65, ∀ b ∈ Finset.range 64,
      fejer 128 (((o : ℝ) - (b : ℝ)) - shift) =
        ∑ r ∈ Finset.range 128,
          (if (o + 128 - b) % 128 = r then (1 : ℝ) else 0) *
            fejer 128 ((r : ℝ) - shift) := by
    intro o ho b hb
    have ho' : o < 128 := Nat.lt_trans (Finset.mem_range.mp ho) (by decide)
    have hb' : b < 128 := Nat.lt_trans (Finset.mem_range.mp hb) (by decide)
    have hidx := fejer_index 128 o b shift (by decide) ho' hb'
    rw [hidx]
    have hmem : (o + 128 - b) % 128 ∈ Finset.range 128 :=
      Finset.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 128))
    have hsum := Finset.sum_ite_eq (Finset.range 128) ((o + 128 - b) % 128)
      (fun r => fejer 128 ((r : ℝ) - shift))
    rw [ite_eq_left hmem] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r = (o + 128 - b) % 128
    · simp [hr, one_mul]
    · simp [zero_mul]
  refine Eq.trans (Finset.sum_congr rfl fun o ho =>
    Finset.sum_congr rfl fun b hb => hterm o ho b hb) ?_
  have hinner :
      ∑ o ∈ Finset.range 65, ∑ b ∈ Finset.range 64, ∑ r ∈ Finset.range 128,
          (if (o + 128 - b) % 128 = r then (1 : ℝ) else 0) *
            fejer 128 ((r : ℝ) - shift) =
        ∑ o ∈ Finset.range 65, ∑ r ∈ Finset.range 128, ∑ b ∈ Finset.range 64,
          (if (o + 128 - b) % 128 = r then (1 : ℝ) else 0) *
            fejer 128 ((r : ℝ) - shift) :=
    Finset.sum_congr rfl fun o _ => Finset.sum_comm
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpull :
      ∑ o ∈ Finset.range 65, ∑ b ∈ Finset.range 64,
          (if (o + 128 - b) % 128 = r then (1 : ℝ) else 0) *
            fejer 128 ((r : ℝ) - shift) =
        ∑ o ∈ Finset.range 65,
          (∑ b ∈ Finset.range 64,
              if (o + 128 - b) % 128 = r then (1 : ℝ) else 0) *
            fejer 128 ((r : ℝ) - shift) := by
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Finset.sum_mul]
  rw [hpull, ← Finset.sum_mul, bulk_sum r, Nat.cast_sum]
  refine congrArg (fun t => t * fejer 128 ((r : ℝ) - shift)) ?_
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (o + 128 - b) % 128 = r
  · simp [h, Nat.cast_one]
  · simp [h]

theorem rectangle_9_7_rows (shift : ℝ) :
    rectangleMass 9 7 shift =
      (4 : ℝ) * ∑ o ∈ Finset.range 65,
          ∑ b ∈ Finset.range 64, fejer 128 (((o : ℝ) - (b : ℝ)) - shift) +
        ∑ o ∈ Finset.range 65, fejer 128 (((o : ℝ) - (64 : ℝ)) - shift) := by
  have hrow : mmin 7 = 65 := by decide
  unfold rectangleMass
  rw [hrow, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [row_mass 9 7 shift o (by omega) (by omega)]
  rw [show 2 ^ (9 - 7) = 4 by norm_num, show 2 ^ (7 - 1) = 64 by norm_num,
    show 2 ^ 7 = 128 by norm_num]
  simp only [Nat.cast_ofNat]

theorem rectangle_9_7 (shift : ℝ) :
    rectangleMass 9 7 shift =
      ∑ r ∈ Finset.range 128,
        ((coeffClosed r : ℕ) : ℝ) * fejer 128 ((r : ℝ) - shift) := by
  rw [rectangle_9_7_rows, bulk_fejer, edge_fejer, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r < 128 := Finset.mem_range.mp hr
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, ← mul_assoc, ← Nat.cast_mul, ← add_mul, ← Nat.cast_add, bulk_eq r hr',
    edge_eq r hr', coeff_arith r]

/-- `tab:evaluated`: acceptance at `(9, 7, 3)` rounds to `0.4972`. -/
theorem acceptance_nine_seven_three :
    (49715 / 100000 : ℝ) < rectangleMass 9 7 (3 / 10) / ((2 ^ 9 : ℕ) : ℝ) ∧
      rectangleMass 9 7 (3 / 10) / ((2 ^ 9 : ℕ) : ℝ) < (49725 / 100000 : ℝ) := by
  rw [rectangle_9_7]
  have hden : ((2 ^ 9 : ℕ) : ℝ) = 512 := by norm_num
  rw [hden]
  have hlo :
      ∑ r ∈ Finset.range 128, (coeffClosed r : ℝ) * (lo97 r : ℝ) ≤
        ∑ r ∈ Finset.range 128,
          (coeffClosed r : ℝ) * fejer 128 ((r : ℝ) - (3 / 10 : ℝ)) := by
    refine Finset.sum_le_sum fun r hr => ?_
    exact mul_le_mul_of_nonneg_left (lo_le r (Finset.mem_range.mp hr)) (Nat.cast_nonneg _)
  have hhi :
      ∑ r ∈ Finset.range 128,
          (coeffClosed r : ℝ) * fejer 128 ((r : ℝ) - (3 / 10 : ℝ)) ≤
        ∑ r ∈ Finset.range 128, (coeffClosed r : ℝ) * (hi97 r : ℝ) := by
    refine Finset.sum_le_sum fun r hr => ?_
    exact mul_le_mul_of_nonneg_left (hi_le r (Finset.mem_range.mp hr)) (Nat.cast_nonneg _)
  have hcast_lo :
      ∑ r ∈ Finset.range 128, (coeffClosed r : ℝ) * (lo97 r : ℝ) =
        ↑(∑ r ∈ Finset.range 128, (coeffClosed r : ℚ) * lo97 r) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Rat.cast_natCast (coeffClosed r), ← Rat.cast_mul]
  have hcast_hi :
      ∑ r ∈ Finset.range 128, (coeffClosed r : ℝ) * (hi97 r : ℝ) =
        ↑(∑ r ∈ Finset.range 128, (coeffClosed r : ℚ) * hi97 r) := by
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Rat.cast_natCast (coeffClosed r), ← Rat.cast_mul]
  have hrat_lo :
      ∑ r ∈ Finset.range 128, (coeffClosed r : ℚ) * lo97 r =
        (1272813796303 / 5000000000 : ℚ) := by
    let f : ℕ → ℚ := fun r => (coeffClosed r : ℚ) * lo97 r
    have h0 : ∑ r ∈ Finset.range 16, f r = (471764460893 / 2000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f 0 = 257 * (7368530453 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 0 = 257 by rfl,
          show lo97 0 = 7368530453 / 10000000000 by rfl]; norm_num]
      rw [show f 1 = 256 * (676756131 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 1 = 256 by rfl, show lo97 1 = 676756131 / 5000000000 by rfl]
        norm_num]
      rw [show f 2 = 252 * (114799433 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 2 = 252 by rfl, show lo97 2 = 114799433 / 5000000000 by rfl]
        norm_num]
      rw [show f 3 = 248 * (11387643 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 3 = 248 by rfl, show lo97 3 = 11387643 / 1250000000 by rfl]
        norm_num]
      rw [show f 4 = 244 * (48574267 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 4 = 244 by rfl, show lo97 4 = 48574267 / 10000000000 by rfl]
        norm_num]
      rw [show f 5 = 240 * (30154147 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 5 = 240 by rfl, show lo97 5 = 30154147 / 10000000000 by rfl]
        norm_num]
      rw [show f 6 = 236 * (4108951 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 6 = 236 by rfl, show lo97 6 = 4108951 / 2000000000 by rfl]
        norm_num]
      rw [show f 7 = 232 * (14906789 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 7 = 232 by rfl, show lo97 7 = 14906789 / 10000000000 by rfl]
        norm_num]
      rw [show f 8 = 228 * (11319067 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 8 = 228 by rfl, show lo97 8 = 11319067 / 10000000000 by rfl]
        norm_num]
      rw [show f 9 = 224 * (4447927 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 9 = 224 by rfl, show lo97 9 = 4447927 / 5000000000 by rfl]
        norm_num]
      rw [show f 10 = 220 * (7182783 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 10 = 220 by rfl,
          show lo97 10 = 7182783 / 10000000000 by rfl]; norm_num]
      rw [show f 11 = 216 * (1481819 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 11 = 216 by rfl, show lo97 11 = 1481819 / 2500000000 by rfl]
        norm_num]
      rw [show f 12 = 212 * (4979827 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 12 = 212 by rfl,
          show lo97 12 = 4979827 / 10000000000 by rfl]; norm_num]
      rw [show f 13 = 208 * (2123681 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 13 = 208 by rfl, show lo97 13 = 2123681 / 5000000000 by rfl]
        norm_num]
      rw [show f 14 = 204 * (917369 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 14 = 204 by rfl, show lo97 14 = 917369 / 2500000000 by rfl]
        norm_num]
      rw [show f 15 = 200 * (1602793 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 15 = 200 by rfl, show lo97 15 = 1602793 / 5000000000 by rfl]
        norm_num]
      norm_num
    have h1 : ∑ r ∈ Finset.range 16, f (16 + r) = (266090573 / 625000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (16 + 0) = 196 * (565521 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 16 = 196 by rfl, show lo97 16 = 565521 / 2000000000 by rfl]
        norm_num]
      rw [show f (16 + 1) = 192 * (628899 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 17 = 192 by rfl, show lo97 17 = 628899 / 2500000000 by rfl]
        norm_num]
      rw [show f (16 + 2) = 188 * (140943 / 625000000 : ℚ) by
        unfold f; rw [show coeffClosed 18 = 188 by rfl, show lo97 18 = 140943 / 625000000 by rfl]
        norm_num]
      rw [show f (16 + 3) = 184 * (2035373 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 19 = 184 by rfl,
          show lo97 19 = 2035373 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 4) = 180 * (231049 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 20 = 180 by rfl, show lo97 20 = 231049 / 1250000000 by rfl]
        norm_num]
      rw [show f (16 + 5) = 176 * (1687983 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 21 = 176 by rfl,
          show lo97 21 = 1687983 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 6) = 172 * (1549371 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 22 = 172 by rfl,
          show lo97 22 = 1549371 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 7) = 168 * (1428809 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 23 = 168 by rfl,
          show lo97 23 = 1428809 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 8) = 164 * (661661 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 24 = 164 by rfl, show lo97 24 = 661661 / 5000000000 by rfl]
        norm_num]
      rw [show f (16 + 9) = 160 * (1230529 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 25 = 160 by rfl,
          show lo97 25 = 1230529 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 10) = 156 * (2297 / 20000000 : ℚ) by
        unfold f; rw [show coeffClosed 26 = 156 by rfl, show lo97 26 = 2297 / 20000000 by rfl]
        norm_num]
      rw [show f (16 + 11) = 152 * (1075661 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 27 = 152 by rfl,
          show lo97 27 = 1075661 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 12) = 148 * (505359 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 28 = 148 by rfl, show lo97 28 = 505359 / 5000000000 by rfl]
        norm_num]
      rw [show f (16 + 13) = 144 * (238149 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 29 = 144 by rfl, show lo97 29 = 238149 / 2500000000 by rfl]
        norm_num]
      rw [show f (16 + 14) = 140 * (2251 / 25000000 : ℚ) by
        unfold f; rw [show coeffClosed 30 = 140 by rfl, show lo97 30 = 2251 / 25000000 by rfl]
        norm_num]
      rw [show f (16 + 15) = 136 * (42669 / 500000000 : ℚ) by
        unfold f; rw [show coeffClosed 31 = 136 by rfl, show lo97 31 = 42669 / 500000000 by rfl]
        norm_num]
      norm_num
    have h2 : ∑ r ∈ Finset.range 16, f (32 + r) = (128689737 / 1250000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (32 + 0) = 132 * (810901 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 32 = 132 by rfl, show lo97 32 = 810901 / 10000000000 by rfl]
        norm_num]
      rw [show f (32 + 1) = 128 * (96553 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 33 = 128 by rfl, show lo97 33 = 96553 / 1250000000 by rfl]
        norm_num]
      rw [show f (32 + 2) = 124 * (737489 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 34 = 124 by rfl, show lo97 34 = 737489 / 10000000000 by rfl]
        norm_num]
      rw [show f (32 + 3) = 120 * (705703 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 35 = 120 by rfl, show lo97 35 = 705703 / 10000000000 by rfl]
        norm_num]
      rw [show f (32 + 4) = 116 * (27069 / 400000000 : ℚ) by
        unfold f; rw [show coeffClosed 36 = 116 by rfl, show lo97 36 = 27069 / 400000000 by rfl]
        norm_num]
      rw [show f (32 + 5) = 112 * (81283 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 37 = 112 by rfl, show lo97 37 = 81283 / 1250000000 by rfl]
        norm_num]
      rw [show f (32 + 6) = 108 * (125213 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 38 = 108 by rfl, show lo97 38 = 125213 / 2000000000 by rfl]
        norm_num]
      rw [show f (32 + 7) = 104 * (120781 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 39 = 104 by rfl, show lo97 39 = 120781 / 2000000000 by rfl]
        norm_num]
      rw [show f (32 + 8) = 100 * (583593 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 40 = 100 by rfl, show lo97 40 = 583593 / 10000000000 by rfl]
        norm_num]
      rw [show f (32 + 9) = 96 * (564957 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 41 = 96 by rfl, show lo97 41 = 564957 / 10000000000 by rfl]
        norm_num]
      rw [show f (32 + 10) = 92 * (547849 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 42 = 92 by rfl, show lo97 42 = 547849 / 10000000000 by rfl]
        norm_num]
      rw [show f (32 + 11) = 88 * (532137 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 43 = 88 by rfl, show lo97 43 = 532137 / 10000000000 by rfl]
        norm_num]
      rw [show f (32 + 12) = 84 * (517707 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 44 = 84 by rfl, show lo97 44 = 517707 / 10000000000 by rfl]
        norm_num]
      rw [show f (32 + 13) = 80 * (100891 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 45 = 80 by rfl, show lo97 45 = 100891 / 2000000000 by rfl]
        norm_num]
      rw [show f (32 + 14) = 76 * (492291 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 46 = 76 by rfl, show lo97 46 = 492291 / 10000000000 by rfl]
        norm_num]
      rw [show f (32 + 15) = 72 * (240567 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 47 = 72 by rfl, show lo97 47 = 240567 / 5000000000 by rfl]
        norm_num]
      norm_num
    have h3 : ∑ r ∈ Finset.range 16, f (48 + r) = (66178659 / 2500000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (48 + 0) = 68 * (470913 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 48 = 68 by rfl, show lo97 48 = 470913 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 1) = 64 * (92313 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 49 = 64 by rfl, show lo97 49 = 92313 / 2000000000 by rfl]
        norm_num]
      rw [show f (48 + 2) = 60 * (56629 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 50 = 60 by rfl, show lo97 50 = 56629 / 1250000000 by rfl]
        norm_num]
      rw [show f (48 + 3) = 56 * (89053 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 51 = 56 by rfl, show lo97 51 = 89053 / 2000000000 by rfl]
        norm_num]
      rw [show f (48 + 4) = 52 * (438219 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 52 = 52 by rfl, show lo97 52 = 438219 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 5) = 48 * (86371 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 53 = 48 by rfl, show lo97 53 = 86371 / 2000000000 by rfl]
        norm_num]
      rw [show f (48 + 6) = 44 * (213069 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 54 = 44 by rfl, show lo97 54 = 213069 / 5000000000 by rfl]
        norm_num]
      rw [show f (48 + 7) = 40 * (210519 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 55 = 40 by rfl, show lo97 55 = 210519 / 5000000000 by rfl]
        norm_num]
      rw [show f (48 + 8) = 36 * (416527 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 56 = 36 by rfl, show lo97 56 = 416527 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 9) = 32 * (412583 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 57 = 32 by rfl, show lo97 57 = 412583 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 10) = 28 * (81837 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 58 = 28 by rfl, show lo97 58 = 81837 / 2000000000 by rfl]
        norm_num]
      rw [show f (48 + 11) = 24 * (101579 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 59 = 24 by rfl, show lo97 59 = 101579 / 2500000000 by rfl]
        norm_num]
      rw [show f (48 + 12) = 20 * (403963 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 60 = 20 by rfl, show lo97 60 = 403963 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 13) = 16 * (6283 / 156250000 : ℚ) by
        unfold f; rw [show coeffClosed 61 = 16 by rfl, show lo97 61 = 6283 / 156250000 by rfl]
        norm_num]
      rw [show f (48 + 14) = 12 * (100189 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 62 = 12 by rfl, show lo97 62 = 100189 / 2500000000 by rfl]
        norm_num]
      rw [show f (48 + 15) = 8 * (399887 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 63 = 8 by rfl, show lo97 63 = 399887 / 10000000000 by rfl]
        norm_num]
      norm_num
    have h4 : ∑ r ∈ Finset.range 16, f (64 + r) = (214052707 / 10000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (64 + 0) = 5 * (399501 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 64 = 5 by rfl, show lo97 64 = 399501 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 1) = 5 * (199799 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 65 = 5 by rfl, show lo97 65 = 199799 / 5000000000 by rfl]
        norm_num]
      rw [show f (64 + 2) = 9 * (25011 / 625000000 : ℚ) by
        unfold f; rw [show coeffClosed 66 = 9 by rfl, show lo97 66 = 25011 / 625000000 by rfl]
        norm_num]
      rw [show f (64 + 3) = 13 * (401239 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 67 = 13 by rfl, show lo97 67 = 401239 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 4) = 17 * (50349 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 68 = 17 by rfl, show lo97 68 = 50349 / 1250000000 by rfl]
        norm_num]
      rw [show f (64 + 5) = 21 * (404843 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 69 = 21 by rfl, show lo97 69 = 404843 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 6) = 25 * (407401 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 70 = 25 by rfl, show lo97 70 = 407401 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 7) = 29 * (5131 / 125000000 : ℚ) by
        unfold f; rw [show coeffClosed 71 = 29 by rfl, show lo97 71 = 5131 / 125000000 by rfl]
        norm_num]
      rw [show f (64 + 8) = 33 * (207047 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 72 = 33 by rfl, show lo97 72 = 207047 / 5000000000 by rfl]
        norm_num]
      rw [show f (64 + 9) = 37 * (209131 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 73 = 37 by rfl, show lo97 73 = 209131 / 5000000000 by rfl]
        norm_num]
      rw [show f (64 + 10) = 41 * (211503 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 74 = 41 by rfl, show lo97 74 = 211503 / 5000000000 by rfl]
        norm_num]
      rw [show f (64 + 11) = 45 * (428349 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 75 = 45 by rfl, show lo97 75 = 428349 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 12) = 49 * (434321 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 76 = 49 by rfl, show lo97 76 = 434321 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 13) = 53 * (440953 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 77 = 53 by rfl, show lo97 77 = 440953 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 14) = 57 * (224141 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 78 = 57 by rfl, show lo97 78 = 224141 / 5000000000 by rfl]
        norm_num]
      rw [show f (64 + 15) = 61 * (9127 / 200000000 : ℚ) by
        unfold f; rw [show coeffClosed 79 = 61 by rfl, show lo97 79 = 9127 / 200000000 by rfl]
        norm_num]
      norm_num
    have h5 : ∑ r ∈ Finset.range 16, f (80 + r) = (906695619 / 10000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (80 + 0) = 65 * (465203 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 80 = 65 by rfl, show lo97 80 = 465203 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 1) = 69 * (237447 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 81 = 69 by rfl, show lo97 81 = 237447 / 5000000000 by rfl]
        norm_num]
      rw [show f (80 + 2) = 73 * (485481 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 82 = 73 by rfl, show lo97 82 = 485481 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 3) = 77 * (62129 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 83 = 77 by rfl, show lo97 83 = 62129 / 1250000000 by rfl]
        norm_num]
      rw [show f (80 + 4) = 81 * (509621 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 84 = 81 by rfl, show lo97 84 = 509621 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 5) = 85 * (130833 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 85 = 85 by rfl, show lo97 85 = 130833 / 2500000000 by rfl]
        norm_num]
      rw [show f (80 + 6) = 89 * (269131 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 86 = 89 by rfl, show lo97 86 = 269131 / 5000000000 by rfl]
        norm_num]
      rw [show f (80 + 7) = 93 * (554517 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 87 = 93 by rfl, show lo97 87 = 554517 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 8) = 97 * (28611 / 500000000 : ℚ) by
        unfold f; rw [show coeffClosed 88 = 97 by rfl, show lo97 88 = 28611 / 500000000 by rfl]
        norm_num]
      rw [show f (80 + 9) = 101 * (591507 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 89 = 101 by rfl, show lo97 89 = 591507 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 10) = 105 * (612537 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 90 = 105 by rfl, show lo97 90 = 612537 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 11) = 109 * (19859 / 312500000 : ℚ) by
        unfold f; rw [show coeffClosed 91 = 109 by rfl, show lo97 91 = 19859 / 312500000 by rfl]
        norm_num]
      rw [show f (80 + 12) = 113 * (165141 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 92 = 113 by rfl, show lo97 92 = 165141 / 2500000000 by rfl]
        norm_num]
      rw [show f (80 + 13) = 117 * (687999 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 93 = 117 by rfl, show lo97 93 = 687999 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 14) = 121 * (359031 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 94 = 121 by rfl, show lo97 94 = 359031 / 5000000000 by rfl]
        norm_num]
      rw [show f (80 + 15) = 125 * (93883 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 95 = 125 by rfl, show lo97 95 = 93883 / 1250000000 by rfl]
        norm_num]
      norm_num
    have h6 : ∑ r ∈ Finset.range 16, f (96 + r) = (3560102873 / 10000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (96 + 0) = 129 * (393683 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 96 = 129 by rfl, show lo97 96 = 393683 / 5000000000 by rfl]
        norm_num]
      rw [show f (96 + 1) = 133 * (103423 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 97 = 133 by rfl, show lo97 97 = 103423 / 1250000000 by rfl]
        norm_num]
      rw [show f (96 + 2) = 137 * (87161 / 1000000000 : ℚ) by
        unfold f; rw [show coeffClosed 98 = 137 by rfl, show lo97 98 = 87161 / 1000000000 by rfl]
        norm_num]
      rw [show f (96 + 3) = 141 * (460309 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 99 = 141 by rfl, show lo97 99 = 460309 / 5000000000 by rfl]
        norm_num]
      rw [show f (96 + 4) = 145 * (975087 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 100 = 145 by rfl,
          show lo97 100 = 975087 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 5) = 149 * (1035821 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 101 = 149 by rfl,
          show lo97 101 = 1035821 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 6) = 153 * (1103783 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 102 = 153 by rfl,
          show lo97 102 = 1103783 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 7) = 157 * (36879 / 312500000 : ℚ) by
        unfold f; rw [show coeffClosed 103 = 157 by rfl, show lo97 103 = 36879 / 312500000 by rfl]
        norm_num]
      rw [show f (96 + 8) = 161 * (79141 / 625000000 : ℚ) by
        unfold f; rw [show coeffClosed 104 = 161 by rfl, show lo97 104 = 79141 / 625000000 by rfl]
        norm_num]
      rw [show f (96 + 9) = 165 * (42621 / 312500000 : ℚ) by
        unfold f; rw [show coeffClosed 105 = 165 by rfl, show lo97 105 = 42621 / 312500000 by rfl]
        norm_num]
      rw [show f (96 + 10) = 169 * (1475073 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 106 = 169 by rfl,
          show lo97 106 = 1475073 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 11) = 173 * (80123 / 500000000 : ℚ) by
        unfold f; rw [show coeffClosed 107 = 173 by rfl, show lo97 107 = 80123 / 500000000 by rfl]
        norm_num]
      rw [show f (96 + 12) = 177 * (174929 / 1000000000 : ℚ) by
        unfold f; rw [show coeffClosed 108 = 177 by rfl,
          show lo97 108 = 174929 / 1000000000 by rfl]; norm_num]
      rw [show f (96 + 13) = 181 * (1919687 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 109 = 181 by rfl,
          show lo97 109 = 1919687 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 14) = 185 * (2118929 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 110 = 185 by rfl,
          show lo97 110 = 2118929 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 15) = 189 * (470773 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 111 = 189 by rfl,
          show lo97 111 = 470773 / 2000000000 by rfl]; norm_num]
      norm_num
    have h7 : ∑ r ∈ Finset.range 16, f (112 + r) = (88286377621 / 5000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (112 + 0) = 193 * (658377 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 112 = 193 by rfl,
          show lo97 112 = 658377 / 2500000000 by rfl]; norm_num]
      rw [show f (112 + 1) = 197 * (296991 / 1000000000 : ℚ) by
        unfold f; rw [show coeffClosed 113 = 197 by rfl,
          show lo97 113 = 296991 / 1000000000 by rfl]; norm_num]
      rw [show f (112 + 2) = 201 * (84487 / 250000000 : ℚ) by
        unfold f; rw [show coeffClosed 114 = 201 by rfl, show lo97 114 = 84487 / 250000000 by rfl]
        norm_num]
      rw [show f (112 + 3) = 205 * (3885019 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 115 = 205 by rfl,
          show lo97 115 = 3885019 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 4) = 209 * (1129741 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 116 = 209 by rfl,
          show lo97 116 = 1129741 / 2500000000 by rfl]; norm_num]
      rw [show f (112 + 5) = 213 * (1332179 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 117 = 213 by rfl,
          show lo97 117 = 1332179 / 2500000000 by rfl]; norm_num]
      rw [show f (112 + 6) = 217 * (3192879 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 118 = 217 by rfl,
          show lo97 118 = 3192879 / 5000000000 by rfl]; norm_num]
      rw [show f (112 + 7) = 221 * (3900993 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 119 = 221 by rfl,
          show lo97 119 = 3900993 / 5000000000 by rfl]; norm_num]
      rw [show f (112 + 8) = 225 * (9760571 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 120 = 225 by rfl,
          show lo97 120 = 9760571 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 9) = 229 * (125783 / 100000000 : ℚ) by
        unfold f; rw [show coeffClosed 121 = 229 by rfl, show lo97 121 = 125783 / 100000000 by rfl]
        norm_num]
      rw [show f (112 + 10) = 233 * (16842183 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 122 = 233 by rfl,
          show lo97 122 = 16842183 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 11) = 237 * (11870931 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 123 = 237 by rfl,
          show lo97 123 = 11870931 / 5000000000 by rfl]; norm_num]
      rw [show f (112 + 12) = 241 * (35999101 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 124 = 241 by rfl,
          show lo97 124 = 35999101 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 13) = 245 * (3051459 / 500000000 : ℚ) by
        unfold f; rw [show coeffClosed 125 = 245 by rfl,
          show lo97 125 = 3051459 / 500000000 by rfl]; norm_num]
      rw [show f (112 + 14) = 249 * (125493501 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 126 = 249 by rfl,
          show lo97 126 = 125493501 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 15) = 253 * (392533043 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 127 = 253 by rfl,
          show lo97 127 = 392533043 / 10000000000 by rfl]; norm_num]
      norm_num
    have reindex (g₁ g₂ : ℕ → ℕ) (h : ∀ x, g₁ x = g₂ x) :
        ∑ x ∈ Finset.range 16, f (g₁ x) = ∑ x ∈ Finset.range 16, f (g₂ x) :=
      Finset.sum_congr rfl fun x _ => congrArg f (h x)
    rw [show (128 : ℕ) = 16 + 112 by norm_num, Finset.sum_range_add, h0]
    rw [show (112 : ℕ) = 16 + 96 by norm_num, Finset.sum_range_add, h1]
    rw [show (96 : ℕ) = 16 + 80 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + x)) (fun x => 32 + x) (by intro x; omega), h2]
    rw [show (80 : ℕ) = 16 + 64 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + (16 + x))) (fun x => 48 + x)
      (by intro x; omega), h3]
    rw [show (64 : ℕ) = 16 + 48 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + (16 + (16 + x)))) (fun x => 64 + x)
      (by intro x; omega), h4]
    rw [show (48 : ℕ) = 16 + 32 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + (16 + (16 + (16 + x))))) (fun x => 80 + x)
      (by intro x; omega), h5]
    rw [show (32 : ℕ) = 16 + 16 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + (16 + (16 + (16 + (16 + x))))))
      (fun x => 96 + x) (by intro x; omega), h6]
    rw [reindex (fun x => 16 + (16 + (16 + (16 + (16 + (16 + (16 + x)))))))
      (fun x => 112 + x) (by intro x; omega), h7]
    norm_num
  have hrat_hi :
      ∑ r ∈ Finset.range 128, (coeffClosed r : ℚ) * hi97 r =
        (1272813805041 / 5000000000 : ℚ) := by
    let f : ℕ → ℚ := fun r => (coeffClosed r : ℚ) * hi97 r
    have h0 : ∑ r ∈ Finset.range 16, f r = (2358822308913 / 10000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f 0 = 257 * (7368530457 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 0 = 257 by rfl,
          show hi97 0 = 7368530457 / 10000000000 by rfl]; norm_num]
      rw [show f 1 = 256 * (1353512263 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 1 = 256 by rfl,
          show hi97 1 = 1353512263 / 10000000000 by rfl]; norm_num]
      rw [show f 2 = 252 * (229598867 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 2 = 252 by rfl,
          show hi97 2 = 229598867 / 10000000000 by rfl]; norm_num]
      rw [show f 3 = 248 * (18220229 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 3 = 248 by rfl, show hi97 3 = 18220229 / 2000000000 by rfl]
        norm_num]
      rw [show f 4 = 244 * (12143567 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 4 = 244 by rfl, show hi97 4 = 12143567 / 2500000000 by rfl]
        norm_num]
      rw [show f 5 = 240 * (7538537 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 5 = 240 by rfl, show hi97 5 = 7538537 / 2500000000 by rfl]
        norm_num]
      rw [show f 6 = 236 * (5136189 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 6 = 236 by rfl, show hi97 6 = 5136189 / 2500000000 by rfl]
        norm_num]
      rw [show f 7 = 232 * (1490679 / 1000000000 : ℚ) by
        unfold f; rw [show coeffClosed 7 = 232 by rfl, show hi97 7 = 1490679 / 1000000000 by rfl]
        norm_num]
      rw [show f 8 = 228 * (2829767 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 8 = 228 by rfl, show hi97 8 = 2829767 / 2500000000 by rfl]
        norm_num]
      rw [show f 9 = 224 * (1779171 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 9 = 224 by rfl, show hi97 9 = 1779171 / 2000000000 by rfl]
        norm_num]
      rw [show f 10 = 220 * (112231 / 156250000 : ℚ) by
        unfold f; rw [show coeffClosed 10 = 220 by rfl, show hi97 10 = 112231 / 156250000 by rfl]
        norm_num]
      rw [show f 11 = 216 * (5927277 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 11 = 216 by rfl,
          show hi97 11 = 5927277 / 10000000000 by rfl]; norm_num]
      rw [show f 12 = 212 * (1244957 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 12 = 212 by rfl, show hi97 12 = 1244957 / 2500000000 by rfl]
        norm_num]
      rw [show f 13 = 208 * (4247363 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 13 = 208 by rfl,
          show hi97 13 = 4247363 / 10000000000 by rfl]; norm_num]
      rw [show f 14 = 204 * (3669477 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 14 = 204 by rfl,
          show hi97 14 = 3669477 / 10000000000 by rfl]; norm_num]
      rw [show f 15 = 200 * (3205587 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 15 = 200 by rfl,
          show hi97 15 = 3205587 / 10000000000 by rfl]; norm_num]
      norm_num
    have h1 : ∑ r ∈ Finset.range 16, f (16 + r) = (266090739 / 625000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (16 + 0) = 196 * (1413803 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 16 = 196 by rfl, show hi97 16 = 1413803 / 5000000000 by rfl]
        norm_num]
      rw [show f (16 + 1) = 192 * (2515597 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 17 = 192 by rfl,
          show hi97 17 = 2515597 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 2) = 188 * (2255089 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 18 = 188 by rfl,
          show hi97 18 = 2255089 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 3) = 184 * (1017687 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 19 = 184 by rfl, show hi97 19 = 1017687 / 5000000000 by rfl]
        norm_num]
      rw [show f (16 + 4) = 180 * (1848393 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 20 = 180 by rfl,
          show hi97 20 = 1848393 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 5) = 176 * (105499 / 625000000 : ℚ) by
        unfold f; rw [show coeffClosed 21 = 176 by rfl, show hi97 21 = 105499 / 625000000 by rfl]
        norm_num]
      rw [show f (16 + 6) = 172 * (387343 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 22 = 172 by rfl, show hi97 22 = 387343 / 2500000000 by rfl]
        norm_num]
      rw [show f (16 + 7) = 168 * (142881 / 1000000000 : ℚ) by
        unfold f; rw [show coeffClosed 23 = 168 by rfl, show hi97 23 = 142881 / 1000000000 by rfl]
        norm_num]
      rw [show f (16 + 8) = 164 * (1323323 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 24 = 164 by rfl,
          show hi97 24 = 1323323 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 9) = 160 * (123053 / 1000000000 : ℚ) by
        unfold f; rw [show coeffClosed 25 = 160 by rfl, show hi97 25 = 123053 / 1000000000 by rfl]
        norm_num]
      rw [show f (16 + 10) = 156 * (1148501 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 26 = 156 by rfl,
          show hi97 26 = 1148501 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 11) = 152 * (537831 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 27 = 152 by rfl, show hi97 27 = 537831 / 5000000000 by rfl]
        norm_num]
      rw [show f (16 + 12) = 148 * (1010719 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 28 = 148 by rfl,
          show hi97 28 = 1010719 / 10000000000 by rfl]; norm_num]
      rw [show f (16 + 13) = 144 * (952597 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 29 = 144 by rfl, show hi97 29 = 952597 / 10000000000 by rfl]
        norm_num]
      rw [show f (16 + 14) = 140 * (900401 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 30 = 140 by rfl, show hi97 30 = 900401 / 10000000000 by rfl]
        norm_num]
      rw [show f (16 + 15) = 136 * (853381 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 31 = 136 by rfl, show hi97 31 = 853381 / 10000000000 by rfl]
        norm_num]
      norm_num
    have h2 : ∑ r ∈ Finset.range 16, f (32 + r) = (128689941 / 1250000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (32 + 0) = 132 * (405451 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 32 = 132 by rfl, show hi97 32 = 405451 / 5000000000 by rfl]
        norm_num]
      rw [show f (32 + 1) = 128 * (30897 / 400000000 : ℚ) by
        unfold f; rw [show coeffClosed 33 = 128 by rfl, show hi97 33 = 30897 / 400000000 by rfl]
        norm_num]
      rw [show f (32 + 2) = 124 * (73749 / 1000000000 : ℚ) by
        unfold f; rw [show coeffClosed 34 = 124 by rfl, show hi97 34 = 73749 / 1000000000 by rfl]
        norm_num]
      rw [show f (32 + 3) = 120 * (88213 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 35 = 120 by rfl, show hi97 35 = 88213 / 1250000000 by rfl]
        norm_num]
      rw [show f (32 + 4) = 116 * (338363 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 36 = 116 by rfl, show hi97 36 = 338363 / 5000000000 by rfl]
        norm_num]
      rw [show f (32 + 5) = 112 * (130053 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 37 = 112 by rfl, show hi97 37 = 130053 / 2000000000 by rfl]
        norm_num]
      rw [show f (32 + 6) = 108 * (313033 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 38 = 108 by rfl, show hi97 38 = 313033 / 5000000000 by rfl]
        norm_num]
      rw [show f (32 + 7) = 104 * (301953 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 39 = 104 by rfl, show hi97 39 = 301953 / 5000000000 by rfl]
        norm_num]
      rw [show f (32 + 8) = 100 * (291797 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 40 = 100 by rfl, show hi97 40 = 291797 / 5000000000 by rfl]
        norm_num]
      rw [show f (32 + 9) = 96 * (282479 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 41 = 96 by rfl, show hi97 41 = 282479 / 5000000000 by rfl]
        norm_num]
      rw [show f (32 + 10) = 92 * (10957 / 200000000 : ℚ) by
        unfold f; rw [show coeffClosed 42 = 92 by rfl, show hi97 42 = 10957 / 200000000 by rfl]
        norm_num]
      rw [show f (32 + 11) = 88 * (266069 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 43 = 88 by rfl, show hi97 43 = 266069 / 5000000000 by rfl]
        norm_num]
      rw [show f (32 + 12) = 84 * (129427 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 44 = 84 by rfl, show hi97 44 = 129427 / 2500000000 by rfl]
        norm_num]
      rw [show f (32 + 13) = 80 * (63057 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 45 = 80 by rfl, show hi97 45 = 63057 / 1250000000 by rfl]
        norm_num]
      rw [show f (32 + 14) = 76 * (123073 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 46 = 76 by rfl, show hi97 46 = 123073 / 2500000000 by rfl]
        norm_num]
      rw [show f (32 + 15) = 72 * (96227 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 47 = 72 by rfl, show hi97 47 = 96227 / 2000000000 by rfl]
        norm_num]
      norm_num
    have h3 : ∑ r ∈ Finset.range 16, f (48 + r) = (66178811 / 2500000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (48 + 0) = 68 * (235457 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 48 = 68 by rfl, show hi97 48 = 235457 / 5000000000 by rfl]
        norm_num]
      rw [show f (48 + 1) = 64 * (230783 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 49 = 64 by rfl, show hi97 49 = 230783 / 5000000000 by rfl]
        norm_num]
      rw [show f (48 + 2) = 60 * (453033 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 50 = 60 by rfl, show hi97 50 = 453033 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 3) = 56 * (222633 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 51 = 56 by rfl, show hi97 51 = 222633 / 5000000000 by rfl]
        norm_num]
      rw [show f (48 + 4) = 52 * (21911 / 500000000 : ℚ) by
        unfold f; rw [show coeffClosed 52 = 52 by rfl, show hi97 52 = 21911 / 500000000 by rfl]
        norm_num]
      rw [show f (48 + 5) = 48 * (26991 / 625000000 : ℚ) by
        unfold f; rw [show coeffClosed 53 = 48 by rfl, show hi97 53 = 26991 / 625000000 by rfl]
        norm_num]
      rw [show f (48 + 6) = 44 * (426139 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 54 = 44 by rfl, show hi97 54 = 426139 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 7) = 40 * (421039 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 55 = 40 by rfl, show hi97 55 = 421039 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 8) = 36 * (26033 / 625000000 : ℚ) by
        unfold f; rw [show coeffClosed 56 = 36 by rfl, show hi97 56 = 26033 / 625000000 by rfl]
        norm_num]
      rw [show f (48 + 9) = 32 * (51573 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 57 = 32 by rfl, show hi97 57 = 51573 / 1250000000 by rfl]
        norm_num]
      rw [show f (48 + 10) = 28 * (204593 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 58 = 28 by rfl, show hi97 58 = 204593 / 5000000000 by rfl]
        norm_num]
      rw [show f (48 + 11) = 24 * (406317 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 59 = 24 by rfl, show hi97 59 = 406317 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 12) = 20 * (100991 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 60 = 20 by rfl, show hi97 60 = 100991 / 2500000000 by rfl]
        norm_num]
      rw [show f (48 + 13) = 16 * (402113 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 61 = 16 by rfl, show hi97 61 = 402113 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 14) = 12 * (400757 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 62 = 12 by rfl, show hi97 62 = 400757 / 10000000000 by rfl]
        norm_num]
      rw [show f (48 + 15) = 8 * (24993 / 625000000 : ℚ) by
        unfold f; rw [show coeffClosed 63 = 8 by rfl, show hi97 63 = 24993 / 625000000 by rfl]
        norm_num]
      norm_num
    have h4 : ∑ r ∈ Finset.range 16, f (64 + r) = (214053207 / 10000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (64 + 0) = 5 * (199751 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 64 = 5 by rfl, show hi97 64 = 199751 / 5000000000 by rfl]
        norm_num]
      rw [show f (64 + 1) = 5 * (399599 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 65 = 5 by rfl, show hi97 65 = 399599 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 2) = 9 * (400177 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 66 = 9 by rfl, show hi97 66 = 400177 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 3) = 13 * (10031 / 250000000 : ℚ) by
        unfold f; rw [show coeffClosed 67 = 13 by rfl, show hi97 67 = 10031 / 250000000 by rfl]
        norm_num]
      rw [show f (64 + 4) = 17 * (402793 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 68 = 17 by rfl, show hi97 68 = 402793 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 5) = 21 * (101211 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 69 = 21 by rfl, show hi97 69 = 101211 / 2500000000 by rfl]
        norm_num]
      rw [show f (64 + 6) = 25 * (203701 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 70 = 25 by rfl, show hi97 70 = 203701 / 5000000000 by rfl]
        norm_num]
      rw [show f (64 + 7) = 29 * (410481 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 71 = 29 by rfl, show hi97 71 = 410481 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 8) = 33 * (82819 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 72 = 33 by rfl, show hi97 72 = 82819 / 2000000000 by rfl]
        norm_num]
      rw [show f (64 + 9) = 37 * (418263 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 73 = 37 by rfl, show hi97 73 = 418263 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 10) = 41 * (423007 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 74 = 41 by rfl, show hi97 74 = 423007 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 11) = 45 * (8567 / 200000000 : ℚ) by
        unfold f; rw [show coeffClosed 75 = 45 by rfl, show hi97 75 = 8567 / 200000000 by rfl]
        norm_num]
      rw [show f (64 + 12) = 49 * (217161 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 76 = 49 by rfl, show hi97 76 = 217161 / 5000000000 by rfl]
        norm_num]
      rw [show f (64 + 13) = 53 * (220477 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 77 = 53 by rfl, show hi97 77 = 220477 / 5000000000 by rfl]
        norm_num]
      rw [show f (64 + 14) = 57 * (448283 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 78 = 57 by rfl, show hi97 78 = 448283 / 10000000000 by rfl]
        norm_num]
      rw [show f (64 + 15) = 61 * (456351 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 79 = 61 by rfl, show hi97 79 = 456351 / 10000000000 by rfl]
        norm_num]
      norm_num
    have h5 : ∑ r ∈ Finset.range 16, f (80 + r) = (906697139 / 10000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (80 + 0) = 65 * (116301 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 80 = 65 by rfl, show hi97 80 = 116301 / 2500000000 by rfl]
        norm_num]
      rw [show f (80 + 1) = 69 * (94979 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 81 = 69 by rfl, show hi97 81 = 94979 / 2000000000 by rfl]
        norm_num]
      rw [show f (80 + 2) = 73 * (242741 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 82 = 73 by rfl, show hi97 82 = 242741 / 5000000000 by rfl]
        norm_num]
      rw [show f (80 + 3) = 77 * (497033 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 83 = 77 by rfl, show hi97 83 = 497033 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 4) = 81 * (254811 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 84 = 81 by rfl, show hi97 84 = 254811 / 5000000000 by rfl]
        norm_num]
      rw [show f (80 + 5) = 85 * (523333 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 85 = 85 by rfl, show hi97 85 = 523333 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 6) = 89 * (538263 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 86 = 89 by rfl, show hi97 86 = 538263 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 7) = 93 * (277259 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 87 = 93 by rfl, show hi97 87 = 277259 / 5000000000 by rfl]
        norm_num]
      rw [show f (80 + 8) = 97 * (572221 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 88 = 97 by rfl, show hi97 88 = 572221 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 9) = 101 * (147877 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 89 = 101 by rfl, show hi97 89 = 147877 / 2500000000 by rfl]
        norm_num]
      rw [show f (80 + 10) = 105 * (306269 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 90 = 105 by rfl, show hi97 90 = 306269 / 5000000000 by rfl]
        norm_num]
      rw [show f (80 + 11) = 109 * (635489 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 91 = 109 by rfl, show hi97 91 = 635489 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 12) = 113 * (132113 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 92 = 113 by rfl, show hi97 92 = 132113 / 2000000000 by rfl]
        norm_num]
      rw [show f (80 + 13) = 117 * (43 / 625000 : ℚ) by
        unfold f; rw [show coeffClosed 93 = 117 by rfl, show hi97 93 = 43 / 625000 by rfl]
        norm_num]
      rw [show f (80 + 14) = 121 * (718063 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 94 = 121 by rfl, show hi97 94 = 718063 / 10000000000 by rfl]
        norm_num]
      rw [show f (80 + 15) = 125 * (150213 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 95 = 125 by rfl, show hi97 95 = 150213 / 2000000000 by rfl]
        norm_num]
      norm_num
    have h6 : ∑ r ∈ Finset.range 16, f (96 + r) = (3560105417 / 10000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (96 + 0) = 129 * (787367 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 96 = 129 by rfl, show hi97 96 = 787367 / 10000000000 by rfl]
        norm_num]
      rw [show f (96 + 1) = 133 * (165477 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 97 = 133 by rfl, show hi97 97 = 165477 / 2000000000 by rfl]
        norm_num]
      rw [show f (96 + 2) = 137 * (871611 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 98 = 137 by rfl, show hi97 98 = 871611 / 10000000000 by rfl]
        norm_num]
      rw [show f (96 + 3) = 141 * (920619 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 99 = 141 by rfl, show hi97 99 = 920619 / 10000000000 by rfl]
        norm_num]
      rw [show f (96 + 4) = 145 * (60943 / 625000000 : ℚ) by
        unfold f; rw [show coeffClosed 100 = 145 by rfl, show hi97 100 = 60943 / 625000000 by rfl]
        norm_num]
      rw [show f (96 + 5) = 149 * (517911 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 101 = 149 by rfl,
          show hi97 101 = 517911 / 5000000000 by rfl]; norm_num]
      rw [show f (96 + 6) = 153 * (137973 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 102 = 153 by rfl,
          show hi97 102 = 137973 / 1250000000 by rfl]; norm_num]
      rw [show f (96 + 7) = 157 * (1180129 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 103 = 157 by rfl,
          show hi97 103 = 1180129 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 8) = 161 * (1266257 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 104 = 161 by rfl,
          show hi97 104 = 1266257 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 9) = 165 * (1363873 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 105 = 165 by rfl,
          show hi97 105 = 1363873 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 10) = 169 * (737537 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 106 = 169 by rfl,
          show hi97 106 = 737537 / 5000000000 by rfl]; norm_num]
      rw [show f (96 + 11) = 173 * (1602461 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 107 = 173 by rfl,
          show hi97 107 = 1602461 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 12) = 177 * (1749291 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 108 = 177 by rfl,
          show hi97 108 = 1749291 / 10000000000 by rfl]; norm_num]
      rw [show f (96 + 13) = 181 * (239961 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 109 = 181 by rfl,
          show hi97 109 = 239961 / 1250000000 by rfl]; norm_num]
      rw [show f (96 + 14) = 185 * (211893 / 1000000000 : ℚ) by
        unfold f; rw [show coeffClosed 110 = 185 by rfl,
          show hi97 110 = 211893 / 1000000000 by rfl]; norm_num]
      rw [show f (96 + 15) = 189 * (1176933 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 111 = 189 by rfl,
          show hi97 111 = 1176933 / 5000000000 by rfl]; norm_num]
      norm_num
    have h7 : ∑ r ∈ Finset.range 16, f (112 + r) = (17657275881 / 1000000000 : ℚ) := by
      repeat rw [Finset.sum_range_succ]
      rw [show f (112 + 0) = 193 * (2633509 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 112 = 193 by rfl,
          show hi97 112 = 2633509 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 1) = 197 * (2969911 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 113 = 197 by rfl,
          show hi97 113 = 2969911 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 2) = 201 * (3379481 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 114 = 201 by rfl,
          show hi97 114 = 3379481 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 3) = 205 * (194251 / 500000000 : ℚ) by
        unfold f; rw [show coeffClosed 115 = 205 by rfl, show hi97 115 = 194251 / 500000000 by rfl]
        norm_num]
      rw [show f (112 + 4) = 209 * (903793 / 2000000000 : ℚ) by
        unfold f; rw [show coeffClosed 116 = 209 by rfl,
          show hi97 116 = 903793 / 2000000000 by rfl]; norm_num]
      rw [show f (112 + 5) = 213 * (5328717 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 117 = 213 by rfl,
          show hi97 117 = 5328717 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 6) = 217 * (6385759 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 118 = 217 by rfl,
          show hi97 118 = 6385759 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 7) = 221 * (7801987 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 119 = 221 by rfl,
          show hi97 119 = 7801987 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 8) = 225 * (2440143 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 120 = 225 by rfl,
          show hi97 120 = 2440143 / 2500000000 by rfl]; norm_num]
      rw [show f (112 + 9) = 229 * (12578301 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 121 = 229 by rfl,
          show hi97 121 = 12578301 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 10) = 233 * (2105273 / 1250000000 : ℚ) by
        unfold f; rw [show coeffClosed 122 = 233 by rfl,
          show hi97 122 = 2105273 / 1250000000 by rfl]; norm_num]
      rw [show f (112 + 11) = 237 * (23741863 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 123 = 237 by rfl,
          show hi97 123 = 23741863 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 12) = 241 * (17999551 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 124 = 241 by rfl,
          show hi97 124 = 17999551 / 5000000000 by rfl]; norm_num]
      rw [show f (112 + 13) = 245 * (61029181 / 10000000000 : ℚ) by
        unfold f; rw [show coeffClosed 125 = 245 by rfl,
          show hi97 125 = 61029181 / 10000000000 by rfl]; norm_num]
      rw [show f (112 + 14) = 249 * (62746751 / 5000000000 : ℚ) by
        unfold f; rw [show coeffClosed 126 = 249 by rfl,
          show hi97 126 = 62746751 / 5000000000 by rfl]; norm_num]
      rw [show f (112 + 15) = 253 * (98133261 / 2500000000 : ℚ) by
        unfold f; rw [show coeffClosed 127 = 253 by rfl,
          show hi97 127 = 98133261 / 2500000000 by rfl]; norm_num]
      norm_num
    have reindex (g₁ g₂ : ℕ → ℕ) (h : ∀ x, g₁ x = g₂ x) :
        ∑ x ∈ Finset.range 16, f (g₁ x) = ∑ x ∈ Finset.range 16, f (g₂ x) :=
      Finset.sum_congr rfl fun x _ => congrArg f (h x)
    rw [show (128 : ℕ) = 16 + 112 by norm_num, Finset.sum_range_add, h0]
    rw [show (112 : ℕ) = 16 + 96 by norm_num, Finset.sum_range_add, h1]
    rw [show (96 : ℕ) = 16 + 80 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + x)) (fun x => 32 + x) (by intro x; omega), h2]
    rw [show (80 : ℕ) = 16 + 64 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + (16 + x))) (fun x => 48 + x)
      (by intro x; omega), h3]
    rw [show (64 : ℕ) = 16 + 48 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + (16 + (16 + x)))) (fun x => 64 + x)
      (by intro x; omega), h4]
    rw [show (48 : ℕ) = 16 + 32 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + (16 + (16 + (16 + x))))) (fun x => 80 + x)
      (by intro x; omega), h5]
    rw [show (32 : ℕ) = 16 + 16 by norm_num, Finset.sum_range_add]
    rw [reindex (fun x => 16 + (16 + (16 + (16 + (16 + (16 + x))))))
      (fun x => 96 + x) (by intro x; omega), h6]
    rw [reindex (fun x => 16 + (16 + (16 + (16 + (16 + (16 + (16 + x)))))))
      (fun x => 112 + x) (by intro x; omega), h7]
    norm_num
  have hcut_lo :
      (49715 / 100000 : ℝ) <
        (∑ r ∈ Finset.range 128, (coeffClosed r : ℝ) * (lo97 r : ℝ)) / 512 := by
    rw [hcast_lo, hrat_lo]
    norm_num
  have hcut_hi :
      (∑ r ∈ Finset.range 128, (coeffClosed r : ℝ) * (hi97 r : ℝ)) / 512 <
        (49725 / 100000 : ℝ) := by
    rw [hcast_hi, hrat_hi]
    norm_num
  have hdiv_lo := div_le_div_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 512)
  have hdiv_hi := div_le_div_of_nonneg_right hhi (by norm_num : (0 : ℝ) ≤ 512)
  exact ⟨lt_of_lt_of_le hcut_lo hdiv_lo, lt_of_le_of_lt hdiv_hi hcut_hi⟩

/-- `tab:evaluated`: least point mass at `(9, 7, 3)` rounds to `7.803 × 10⁻⁸`. -/
theorem point_nine_seven_three :
    (78025 / 1000000000000 : ℝ) <
        fejer 128 ((64 : ℝ) - (3 / 10 : ℝ)) / ((2 ^ 9 : ℕ) : ℝ) ∧
      fejer 128 ((64 : ℝ) - (3 / 10 : ℝ)) / ((2 ^ 9 : ℕ) : ℝ) <
        (78035 / 1000000000000 : ℝ) ∧
      ∀ d : ℕ, d < 128 → d ≠ 64 →
        fejer 128 ((64 : ℝ) - (3 / 10 : ℝ)) <
          fejer 128 ((d : ℝ) - (3 / 10 : ℝ)) := by
  have hden : ((2 ^ 9 : ℕ) : ℝ) = 512 := by norm_num
  rw [hden]
  have hmin := fejer_128_3_64
  have hcut_lo :
      (78025 / 1000000000000 : ℝ) < ((399501 / 10000000000 : ℚ) : ℝ) / 512 := by
    norm_num
  have hcut_hi :
      ((199751 / 5000000000 : ℚ) : ℝ) / 512 < (78035 / 1000000000000 : ℝ) := by
    norm_num
  have hdiv_lo := div_le_div_of_nonneg_right hmin.1 (by norm_num : (0 : ℝ) ≤ 512)
  have hdiv_hi := div_le_div_of_nonneg_right hmin.2 (by norm_num : (0 : ℝ) ≤ 512)
  refine ⟨lt_of_lt_of_le hcut_lo hdiv_lo, lt_of_le_of_lt hdiv_hi hcut_hi, ?_⟩
  intro d hd hne
  exact lt_of_le_of_lt hmin.2 (lt_of_lt_of_le (sep97 d hd hne) (lo_le d hd))

end
end BotgeLean
