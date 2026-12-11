/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Acceptance

/-!
# Lower-half quadrant inside the retained rectangle

Both lower halves sit inside `Mmin`. Their joint mass is a full block of wide copies, so the
acceptance probability is at least the quadrant mass `P(Q)`, which does not depend on the wide
width. Differences reindex that quadrant into diagonal and wrapped Fejer weights.
-/

namespace BotgeLean

@[expose] public section

/-- Sum of `g(o - h)` over the square `o, h < H`. -/
def pairSum (H : ℕ) (g : ℤ → ℝ) : ℝ :=
  ∑ o ∈ Finset.range H, ∑ h ∈ Finset.range H, g ((o : ℤ) - (h : ℤ))

theorem sum_row_to_succ (H : ℕ) (g : ℤ → ℝ) :
    ∑ h ∈ Finset.range H, g ((H : ℤ) - h) = ∑ d ∈ Finset.range H, g ((d : ℤ) + 1) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt : j < H := Finset.mem_range.mp hj
  have hidx : (H : ℤ) - ((H - 1 - j : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
  rw [hidx]

theorem sum_col_to_neg (H : ℕ) (g : ℤ → ℝ) :
    ∑ o ∈ Finset.range H, g ((o : ℤ) - H) =
      ∑ k ∈ Finset.Ico 1 (H + 1), g (-(k : ℤ)) := by
  rw [← Finset.sum_range_reflect]
  have hico :=
    Finset.sum_Ico_eq_sum_range (fun k : ℕ => g (-(k : ℤ))) 1 (H + 1)
  rw [show H + 1 - 1 = H by omega] at hico
  have hform :
      ∑ j ∈ Finset.range H, g (((H - 1 - j : ℕ) : ℤ) - (H : ℤ)) =
        ∑ j ∈ Finset.range H, g (-((1 + j : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < H := Finset.mem_range.mp hj
    have hidx : ((H - 1 - j : ℕ) : ℤ) - (H : ℤ) = -((1 + j : ℕ) : ℤ) := by
      omega
    rw [hidx]
  rw [hform, ← hico]

/-- The square splits into nonnegative differences and positive wrapped differences. -/
theorem pairSum_reindex (H : ℕ) (g : ℤ → ℝ) :
    pairSum H g =
      (∑ d ∈ Finset.range H, ((H - d : ℕ) : ℝ) * g d) +
        ∑ k ∈ Finset.Ico 1 H, ((H - k : ℕ) : ℝ) * g (-k) := by
  induction H with
  | zero => simp [pairSum]
  | succ H ih =>
    by_cases hH : H = 0
    · subst hH
      simp [pairSum]
    have hleH : 1 ≤ H := by omega
    have hpair : pairSum (H + 1) g =
        pairSum H g + ∑ o ∈ Finset.range H, g ((o : ℤ) - (H : ℤ)) +
          ∑ h ∈ Finset.range H, g ((H : ℤ) - h) + g 0 := by
      unfold pairSum
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      abel_nf
    rw [hpair, ih, sum_row_to_succ, sum_col_to_neg]
    have hpos : ∑ d ∈ Finset.range H, g ((d : ℤ) + 1) =
        ∑ d ∈ Finset.Ico 1 (H + 1), g d := by
      have hico := Finset.sum_Ico_eq_sum_range (fun d : ℕ => g d) 1 (H + 1)
      rw [show H + 1 - 1 = H by omega] at hico
      have hform : ∑ d ∈ Finset.range H, g ((d : ℤ) + 1) =
          ∑ d ∈ Finset.range H, g ((1 + d : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        have : ((d : ℕ) : ℤ) + 1 = ((1 + d : ℕ) : ℤ) := by omega
        rw [this]
      rw [hform, ← hico]
    have hcoeff (n : ℕ) (hn : n ≤ H) :
        ((H + 1 - n : ℕ) : ℝ) = ((H - n : ℕ) : ℝ) + 1 := by
      have : H + 1 - n = H - n + 1 := by omega
      simp [this, Nat.cast_add]
    have hrange : ∑ d ∈ Finset.range (H + 1), ((H + 1 - d : ℕ) : ℝ) * g d =
        ∑ d ∈ Finset.range H, ((H - d : ℕ) : ℝ) * g d +
          ∑ d ∈ Finset.range H, g d + g H := by
      simp only [Finset.sum_range_succ]
      have hsplit : ∑ d ∈ Finset.range H, ((H + 1 - d : ℕ) : ℝ) * g d =
          ∑ d ∈ Finset.range H, ((H - d : ℕ) : ℝ) * g d +
            ∑ d ∈ Finset.range H, g d := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hle : d ≤ H := by
          have := Finset.mem_range.mp hd
          omega
        rw [hcoeff d hle]
        ring
      have hlast : ((H + 1 - H : ℕ) : ℝ) * g H = g H := by
        have : H + 1 - H = 1 := by omega
        simp [this]
      rw [hsplit, hlast]
    have hico : ∑ k ∈ Finset.Ico 1 (H + 1), ((H + 1 - k : ℕ) : ℝ) * g (-k) =
        ∑ k ∈ Finset.Ico 1 H, ((H - k : ℕ) : ℝ) * g (-k) +
          ∑ k ∈ Finset.Ico 1 H, g (-k) + g (-(H : ℤ)) := by
      have hab : 1 ≤ H := by omega
      rw [Finset.sum_Ico_succ_top hab]
      have hsplit : ∑ k ∈ Finset.Ico 1 H, ((H + 1 - k : ℕ) : ℝ) * g (-k) =
          ∑ k ∈ Finset.Ico 1 H, ((H - k : ℕ) : ℝ) * g (-k) +
            ∑ k ∈ Finset.Ico 1 H, g (-k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k ≤ H := by
          have := (Finset.mem_Ico.mp hk).2
          omega
        rw [hcoeff k hle]
        ring
      have hlast : ((H + 1 - H : ℕ) : ℝ) * g (-(H : ℤ)) = g (-(H : ℤ)) := by
        have : H + 1 - H = 1 := by omega
        simp [this]
      rw [hsplit, hlast]
    rw [hrange, hico, hpos]
    have htail : ∑ d ∈ Finset.range H, g d + g H =
        ∑ d ∈ Finset.Ico 1 (H + 1), g d + g 0 := by
      have hsucc : ∑ d ∈ Finset.range (H + 1), g d =
          ∑ d ∈ Finset.range H, g d + g H := by
        simp [Finset.sum_range_succ]
      have hzero : ∑ d ∈ Finset.range (H + 1), g d =
          g 0 + ∑ d ∈ Finset.Ico 1 (H + 1), g d := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < H + 1)]
        simp
      linarith
    have hwrap : ∑ k ∈ Finset.Ico 1 (H + 1), g (-k) =
        ∑ k ∈ Finset.Ico 1 H, g (-k) + g (-(H : ℤ)) := by
      rw [Finset.sum_Ico_succ_top hleH]
    linarith

/-- Mass of the two lower halves, before dividing by the narrow size. -/
noncomputable def quadrantSum (narrow : ℕ) (shift : ℝ) : ℝ :=
  ∑ o ∈ Finset.range (2 ^ (narrow - 1)),
    ∑ h ∈ Finset.range (2 ^ (narrow - 1)),
      fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)

theorem quadrantSum_pair (narrow : ℕ) (shift : ℝ) :
    quadrantSum narrow shift =
      pairSum (2 ^ (narrow - 1)) fun t => fejer (2 ^ narrow) ((t : ℝ) - shift) := by
  unfold quadrantSum pairSum
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun h _ => ?_
  change fejer (2 ^ narrow) ((o : ℝ) - (h : ℝ) - shift) =
    fejer (2 ^ narrow) ((((o : ℤ) - (h : ℤ) : ℤ) : ℝ) - shift)
  have hcast : (((o : ℤ) - (h : ℤ) : ℤ) : ℝ) = (o : ℝ) - (h : ℝ) := by
    push_cast
    ring
  rw [hcast]

theorem fejer_neg_index (N k : ℕ) (shift : ℝ) (hk : k ≤ N) :
    fejer N (Int.cast (-(k : ℤ)) - shift) =
      fejer N ((((N - k : ℕ) : ℝ)) - shift) := by
  have hmove := fejer_sub_size N ((((N - k : ℕ) : ℝ)) - shift)
  have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have hsign : (Int.cast (-(k : ℤ)) : ℝ) = -((k : ℤ) : ℝ) := Int.cast_neg _
  have harg : Int.cast (-(k : ℤ)) - shift =
      ((((N - k : ℕ) : ℝ)) - shift) - (N : ℝ) := by
    rw [hsign, hsub]
    push_cast
    ring
  rw [harg]
  exact hmove

/-- The quadrant is the diagonal weight plus wrapped pairs off the diagonal. -/
theorem quadrant_split (narrow : ℕ) (shift : ℝ) (hn : 1 ≤ narrow) :
    let H := 2 ^ (narrow - 1)
    let N := 2 ^ narrow
    quadrantSum narrow shift =
      ((H : ℕ) : ℝ) * fejer N ((0 : ℝ) - shift) +
        ∑ d ∈ Finset.Ico 1 H,
          ((H - d : ℕ) : ℝ) *
            (fejer N ((d : ℝ) - shift) +
              fejer N ((((N - d : ℕ) : ℝ)) - shift)) := by
  intro H N
  have hH : 0 < H := by
    unfold H
    exact Nat.two_pow_pos _
  have hpair := quadrantSum_pair narrow shift
  have hre := pairSum_reindex H fun t => fejer N ((t : ℝ) - shift)
  rw [hpair, hre]
  have hzero :
      ∑ d ∈ Finset.range H, ((H - d : ℕ) : ℝ) * fejer N (((d : ℤ) : ℝ) - shift) =
        ((H : ℕ) : ℝ) * fejer N ((0 : ℝ) - shift) +
          ∑ d ∈ Finset.Ico 1 H,
            ((H - d : ℕ) : ℝ) * fejer N ((d : ℝ) - shift) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hH]
    simp only [show (0 : ℕ) + 1 = 1 by omega]
    have hhead : ((H - 0 : ℕ) : ℝ) * fejer N ((((0 : ℕ) : ℤ) : ℝ) - shift) =
        ((H : ℕ) : ℝ) * fejer N ((0 : ℝ) - shift) := by
      simp
    have htail :
        ∑ d ∈ Finset.Ico 1 H,
            ((H - d : ℕ) : ℝ) * fejer N (((d : ℤ) : ℝ) - shift) =
          ∑ d ∈ Finset.Ico 1 H,
            ((H - d : ℕ) : ℝ) * fejer N ((d : ℝ) - shift) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have : ((d : ℤ) : ℝ) = (d : ℝ) := by simp
      rw [this]
    rw [hhead, htail]
  have hneg :
      ∑ k ∈ Finset.Ico 1 H,
          ((H - k : ℕ) : ℝ) * fejer N (Int.cast (-(k : ℤ)) - shift) =
        ∑ k ∈ Finset.Ico 1 H,
          ((H - k : ℕ) : ℝ) * fejer N ((((N - k : ℕ) : ℝ)) - shift) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ N := by
      have hklt : k < H := (Finset.mem_Ico.mp hk).2
      have hHN : H ≤ N := by
        unfold H N
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : narrow - 1 ≤ narrow)
      omega
    rw [fejer_neg_index N k shift hle]
  rw [hzero, hneg, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (fun t => ((H : ℕ) : ℝ) * fejer N ((0 : ℝ) - shift) + t) ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem sum_Ico_1_16 (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Ico 1 16, f d =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
        f 12 + f 13 + f 14 + f 15 := by
  iterate 15 rw [Finset.sum_Ico_succ_top (by omega)]
  simp

/-- Acceptance on the retained rectangle is at least the wide-independent quadrant mass. -/
theorem rectangle_ge_quadrant (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    quadrantSum narrow shift / ((2 ^ narrow : ℕ) : ℝ) ≤
      rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) := by
  let H : ℕ := 2 ^ (narrow - 1)
  let B : ℕ := 2 ^ (wide - narrow)
  let block (o : ℕ) : ℝ :=
    ∑ h ∈ Finset.range H, fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)
  let edge (o : ℕ) : ℝ :=
    fejer (2 ^ narrow) (((o : ℝ) - ((H : ℕ) : ℝ)) - shift)
  have hrow (o : ℕ) :
      ∑ h ∈ Finset.range (2 ^ narrow),
          (highCopies wide narrow h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
        (B : ℝ) * block o + edge o := by
    simpa [block, edge, H, B] using row_mass wide narrow shift o hge hn
  have hmmin : mmin narrow = H + 1 := by
    unfold mmin H
    omega
  have hrows : rectangleMass wide narrow shift =
      ∑ o ∈ Finset.range (H + 1), ((B : ℝ) * block o + edge o) := by
    unfold rectangleMass
    rw [hmmin]
    exact Finset.sum_congr rfl fun o _ => hrow o
  have hmass : rectangleMass wide narrow shift =
      ∑ o ∈ Finset.range H, ((B : ℝ) * block o + edge o) +
        ((B : ℝ) * block H + edge H) := by
    rw [hrows, Finset.sum_range_succ]
  have hedge (o : ℕ) : 0 ≤ edge o := by
    simpa [edge] using cor_sampling (2 ^ narrow) (((o : ℝ) - ((H : ℕ) : ℝ)) - shift)
  have hblock (o : ℕ) : 0 ≤ block o := by
    refine Finset.sum_nonneg fun h _ => ?_
    simpa [block] using cor_sampling (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)
  have hdrop : (B : ℝ) * quadrantSum narrow shift ≤ rectangleMass wide narrow shift := by
    have hquad : quadrantSum narrow shift = ∑ o ∈ Finset.range H, block o := by
      unfold quadrantSum block H
      rfl
    rw [hmass, hquad, Finset.mul_sum]
    have hrows : ∑ o ∈ Finset.range H, (B : ℝ) * block o ≤
        ∑ o ∈ Finset.range H, ((B : ℝ) * block o + edge o) := by
      refine Finset.sum_le_sum fun o _ => ?_
      linarith [hedge o]
    have hlast : 0 ≤ (B : ℝ) * block H + edge H :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg B) (hblock H)) (hedge H)
    linarith
  have hpow : 2 ^ wide = B * 2 ^ narrow := by
    have hsum : (wide - narrow) + narrow = wide := by omega
    calc
      2 ^ wide = 2 ^ ((wide - narrow) + narrow) := by rw [hsum]
      _ = 2 ^ (wide - narrow) * 2 ^ narrow := Nat.pow_add 2 (wide - narrow) narrow
      _ = B * 2 ^ narrow := rfl
  have hden : (0 : ℝ) < ((2 ^ wide : ℕ) : ℝ) := by positivity
  have hnarrow : (0 : ℝ) < ((2 ^ narrow : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hnarrow hden, hpow, Nat.cast_mul]
  have hmul : quadrantSum narrow shift * ((B : ℝ) * ((2 ^ narrow : ℕ) : ℝ)) =
      ((B : ℝ) * quadrantSum narrow shift) * ((2 ^ narrow : ℕ) : ℝ) := by ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hdrop (le_of_lt hnarrow)

private theorem sum_range_two_mul_split (H : ℕ) (hH : 0 < H) (g : ℕ → ℝ) :
    ∑ r ∈ Finset.range (2 * H), g r =
      g 0 + (∑ r ∈ Finset.Ico 1 H, g r) + g H + ∑ r ∈ Finset.Ico (H + 1) (2 * H), g r := by
  have h1 : Finset.range (2 * H) = Finset.range H ∪ Finset.Ico H (2 * H) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hd1 : Disjoint (Finset.range H) (Finset.Ico H (2 * H)) := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_range, Finset.mem_Ico] at hr₁ hr₂
    omega
  rw [h1, Finset.sum_union hd1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hH,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : H < 2 * H)]
  simp only [Nat.zero_add]
  ring

/-- `quadrantSum` equals the weighted Fejér sum with exact coefficients `quadCoeff`. -/
theorem quadrantSum_eq_sum_quadCoeff (narrow : ℕ) (shift : ℝ) (hn : 1 ≤ narrow) :
    quadrantSum narrow shift =
      ∑ r ∈ Finset.range (2 ^ narrow),
        (quadCoeff narrow r : ℝ) * fejer (2 ^ narrow) ((r : ℝ) - shift) := by
  let H : ℕ := 2 ^ (narrow - 1)
  let N : ℕ := 2 ^ narrow
  have hH : 0 < H := Nat.two_pow_pos (narrow - 1)
  have htwo : 2 * H = N := by
    unfold H N
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, show narrow - 1 + 1 = narrow by omega]
  rw [quadrant_split narrow shift hn]
  rw [show 2 ^ narrow = 2 * H from htwo.symm, sum_range_two_mul_split H hH]
  have h0 : (quadCoeff narrow 0 : ℝ) * fejer (2 * H) (((0 : ℕ) : ℝ) - shift) =
      ((H : ℕ) : ℝ) * fejer (2 * H) ((0 : ℝ) - shift) := by
    simp [quadCoeff, H]
  have hmid :
      (∑ r ∈ Finset.Ico 1 H,
          (quadCoeff narrow r : ℝ) * fejer (2 * H) ((r : ℝ) - shift)) =
        ∑ d ∈ Finset.Ico 1 H, ((H - d : ℕ) : ℝ) * fejer (2 * H) ((d : ℝ) - shift) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 := (Finset.mem_Ico.mp hr).1
    have hr2 := (Finset.mem_Ico.mp hr).2
    have hcoeff : quadCoeff narrow r = H - r := by
      unfold quadCoeff
      change (if r == 0 then H
        else if r < H then H - r
        else if r == H then 0
        else if r < 2 * H then r - H
        else 0) = H - r
      simp only [beq_iff_eq]
      split_ifs <;> omega
    rw [hcoeff]
  have hH0 : (quadCoeff narrow H : ℝ) * fejer (2 * H) ((H : ℝ) - shift) = 0 := by
    have hcoeff : quadCoeff narrow H = 0 := by
      unfold quadCoeff
      change (if H == 0 then H
        else if H < H then H - H
        else if H == H then 0
        else if H < 2 * H then H - H
        else 0) = 0
      simp only [beq_iff_eq]
      split_ifs <;> omega
    simp [hcoeff]
  have hhi :
      (∑ r ∈ Finset.Ico (H + 1) (2 * H),
          (quadCoeff narrow r : ℝ) * fejer (2 * H) ((r : ℝ) - shift)) =
        ∑ d ∈ Finset.Ico 1 H,
          ((H - d : ℕ) : ℝ) * fejer (2 * H) (((2 * H - d : ℕ) : ℝ) - shift) := by
    refine Finset.sum_bij' (fun r _ => 2 * H - r) (fun d _ => 2 * H - d) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Ico] at hr ⊢
      omega
    · intro d hd
      simp only [Finset.mem_Ico] at hd ⊢
      omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      omega
    · intro d hd
      simp only [Finset.mem_Ico] at hd
      omega
    · intro r hr
      have hr1 := (Finset.mem_Ico.mp hr).1
      have hr2 := (Finset.mem_Ico.mp hr).2
      have hcoeff : quadCoeff narrow r = r - H := by
        unfold quadCoeff
        change (if r == 0 then H
          else if r < H then H - r
          else if r == H then 0
          else if r < 2 * H then r - H
          else 0) = r - H
        simp only [beq_iff_eq]
        split_ifs <;> omega
      rw [hcoeff]
      have hdiff : H - (2 * H - r) = r - H := by omega
      have harg : 2 * H - (2 * H - r) = r := by omega
      rw [hdiff, harg]
  rw [h0, hmid, hH0, hhi]
  dsimp only [H]
  simp only [mul_add, Finset.sum_add_distrib, add_zero]
  ring

/-- `rectangleMass` equals the weighted Fejér sum with exact coefficients `rectCoeff`. -/
theorem rectangleMass_eq_sum_rectCoeff (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    rectangleMass wide narrow shift =
      ∑ r ∈ Finset.range (2 ^ narrow),
        (rectCoeff wide narrow r : ℝ) * fejer (2 ^ narrow) ((r : ℝ) - shift) := by
  let H : ℕ := 2 ^ (narrow - 1)
  let N : ℕ := 2 ^ narrow
  let B : ℕ := 2 ^ (wide - narrow)
  have hH : 0 < H := Nat.two_pow_pos (narrow - 1)
  have htwo : 2 * H = N := by
    unfold H N
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, show narrow - 1 + 1 = narrow by omega]
  let block (o : ℕ) : ℝ :=
    ∑ h ∈ Finset.range H, fejer N (((o : ℝ) - (h : ℝ)) - shift)
  let edge (o : ℕ) : ℝ :=
    fejer N (((o : ℝ) - ((H : ℕ) : ℝ)) - shift)
  have hmass : rectangleMass wide narrow shift =
      ∑ o ∈ Finset.range (H + 1), ((B : ℝ) * block o + edge o) := by
    unfold rectangleMass
    rw [show mmin narrow = H + 1 from rfl]
    exact Finset.sum_congr rfl fun o _ => row_mass wide narrow shift o hge hn
  have hdecomp : rectangleMass wide narrow shift =
      (B : ℝ) * quadrantSum narrow shift + (B : ℝ) * block H +
        ∑ o ∈ Finset.range (H + 1), edge o := by
    rw [hmass, Finset.sum_add_distrib, Finset.sum_range_succ, ← Finset.mul_sum]
    have hquad : quadrantSum narrow shift = ∑ o ∈ Finset.range H, block o := rfl
    rw [hquad]
  have hblockH : block H = ∑ r ∈ Finset.Ico 1 (H + 1), fejer N ((r : ℝ) - shift) := by
    unfold block
    refine Finset.sum_bij' (fun h _ => H - h) (fun r _ => H - r) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_range, Finset.mem_Ico] at hh ⊢
      omega
    · intro r hr
      simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢
      omega
    · intro h hh
      simp only [Finset.mem_range] at hh
      omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      omega
    · intro h hh
      have hle : h ≤ H := (Finset.mem_range.mp hh).le
      rw [Nat.cast_sub hle]
  have hedgeSum : ∑ o ∈ Finset.range (H + 1), edge o =
      fejer N ((0 : ℝ) - shift) + ∑ r ∈ Finset.Ico H (2 * H), fejer N ((r : ℝ) - shift) := by
    rw [Finset.sum_range_succ]
    have hlast : edge H = fejer N ((0 : ℝ) - shift) := by
      simp [edge]
    have hfront : ∑ o ∈ Finset.range H, edge o =
        ∑ r ∈ Finset.Ico H (2 * H), fejer N ((r : ℝ) - shift) := by
      refine Finset.sum_bij' (fun o _ => H + o) (fun r _ => r - H) ?_ ?_ ?_ ?_ ?_
      · intro o ho
        simp only [Finset.mem_range, Finset.mem_Ico] at ho ⊢
        omega
      · intro r hr
        simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢
        omega
      · intro o _
        omega
      · intro r hr
        simp only [Finset.mem_Ico] at hr
        omega
      · intro o ho
        have hoH : o < H := Finset.mem_range.mp ho
        have hk : H - o ≤ N := by omega
        have hneg := fejer_neg_index N (H - o) shift hk
        have hleft : Int.cast (-((H - o : ℕ) : ℤ)) - shift = ((o : ℝ) - (H : ℝ)) - shift := by
          rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub hoH.le]
          ring
        have hright : N - (H - o) = H + o := by omega
        unfold edge
        rw [← hleft, hneg, hright]
    rw [hfront, hlast]
    ring
  rw [hdecomp, quadrantSum_eq_sum_quadCoeff narrow shift hn, hblockH, hedgeSum]
  change _ = ∑ r ∈ Finset.range N, (rectCoeff wide narrow r : ℝ) * fejer N ((r : ℝ) - shift)
  rw [show N = 2 * H from htwo.symm]
  have hpowN : (2 ^ narrow : ℕ) = 2 * H := htwo.symm
  rw [hpowN]
  have hquadCoeff :
      (∑ r ∈ Finset.range (2 * H),
          (quadCoeff narrow r : ℝ) * fejer (2 * H) ((r : ℝ) - shift)) =
        (H : ℝ) * fejer (2 * H) ((0 : ℝ) - shift) +
          (∑ r ∈ Finset.Ico 1 H, (H - r : ℕ) * fejer (2 * H) ((r : ℝ) - shift)) +
          0 + ∑ r ∈ Finset.Ico (H + 1) (2 * H),
            (r - H : ℕ) * fejer (2 * H) ((r : ℝ) - shift) := by
    rw [sum_range_two_mul_split H hH]
    have h0 : quadCoeff narrow 0 = H := by simp [quadCoeff, H]
    have hH0 : quadCoeff narrow H = 0 := by
      unfold quadCoeff
      change (if H == 0 then H else if H < H then H - H else if H == H then 0
        else if H < 2 * H then H - H else 0) = 0
      simp only [beq_iff_eq]
      split_ifs <;> omega
    have hm : ∑ r ∈ Finset.Ico 1 H,
          (quadCoeff narrow r : ℝ) * fejer (2 * H) ((r : ℝ) - shift) =
        ∑ r ∈ Finset.Ico 1 H, (H - r : ℕ) * fejer (2 * H) ((r : ℝ) - shift) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 := (Finset.mem_Ico.mp hr).1
      have hr2 := (Finset.mem_Ico.mp hr).2
      have hq : quadCoeff narrow r = H - r := by
        unfold quadCoeff
        change (if r == 0 then H else if r < H then H - r else if r == H then 0
          else if r < 2 * H then r - H else 0) = H - r
        simp only [beq_iff_eq]
        split_ifs <;> omega
      rw [hq]
    have hhi : ∑ r ∈ Finset.Ico (H + 1) (2 * H),
          (quadCoeff narrow r : ℝ) * fejer (2 * H) ((r : ℝ) - shift) =
        ∑ r ∈ Finset.Ico (H + 1) (2 * H), (r - H : ℕ) * fejer (2 * H) ((r : ℝ) - shift) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 := (Finset.mem_Ico.mp hr).1
      have hr2 := (Finset.mem_Ico.mp hr).2
      have hq : quadCoeff narrow r = r - H := by
        unfold quadCoeff
        change (if r == 0 then H else if r < H then H - r else if r == H then 0
          else if r < 2 * H then r - H else 0) = r - H
        simp only [beq_iff_eq]
        split_ifs <;> omega
      rw [hq]
    simp [h0, hH0, hm, hhi]
  have hblockH1 :
      ∑ r ∈ Finset.Ico 1 (H + 1), fejer (2 * H) ((r : ℝ) - shift) =
        (∑ r ∈ Finset.Ico 1 H, fejer (2 * H) ((r : ℝ) - shift)) +
          fejer (2 * H) ((H : ℝ) - shift) :=
    Finset.sum_Ico_succ_top (f := fun r => fejer (2 * H) ((r : ℝ) - shift)) (by omega : 1 ≤ H)
  have hedgeH1 :
      ∑ r ∈ Finset.Ico H (2 * H), fejer (2 * H) ((r : ℝ) - shift) =
        fejer (2 * H) ((H : ℝ) - shift) +
          ∑ r ∈ Finset.Ico (H + 1) (2 * H), fejer (2 * H) ((r : ℝ) - shift) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega : H < 2 * H)
      (fun r => fejer (2 * H) ((r : ℝ) - shift))
  have hblockSplit :
      (B : ℝ) * ((H : ℝ) * fejer (2 * H) ((0 : ℝ) - shift) +
          (∑ r ∈ Finset.Ico 1 H, (H - r : ℕ) * fejer (2 * H) ((r : ℝ) - shift)) +
          0 + ∑ r ∈ Finset.Ico (H + 1) (2 * H), (r - H : ℕ) * fejer (2 * H) ((r : ℝ) - shift)) +
        (B : ℝ) * ((∑ r ∈ Finset.Ico 1 H, fejer (2 * H) ((r : ℝ) - shift)) +
          fejer (2 * H) ((H : ℝ) - shift)) +
        (fejer (2 * H) ((0 : ℝ) - shift) +
          (fejer (2 * H) ((H : ℝ) - shift) +
            ∑ r ∈ Finset.Ico (H + 1) (2 * H), fejer (2 * H) ((r : ℝ) - shift))) =
      ((B * H + 1 : ℕ) : ℝ) * fejer (2 * H) ((0 : ℝ) - shift) +
        (∑ r ∈ Finset.Ico 1 H, ((B * (H + 1 - r) : ℕ) : ℝ) * fejer (2 * H) ((r : ℝ) - shift)) +
        ((B + 1 : ℕ) : ℝ) * fejer (2 * H) ((H : ℝ) - shift) +
        ∑ r ∈ Finset.Ico (H + 1) (2 * H),
          ((B * (r - H) + 1 : ℕ) : ℝ) * fejer (2 * H) ((r : ℝ) - shift) := by
    have hm :
        (B : ℝ) * (∑ r ∈ Finset.Ico 1 H, (H - r : ℕ) * fejer (2 * H) ((r : ℝ) - shift)) +
          (B : ℝ) * ∑ r ∈ Finset.Ico 1 H, fejer (2 * H) ((r : ℝ) - shift) =
        ∑ r ∈ Finset.Ico 1 H, ((B * (H + 1 - r) : ℕ) : ℝ) * fejer (2 * H) ((r : ℝ) - shift) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr2 : r < H := (Finset.mem_Ico.mp hr).2
      have hsub : H + 1 - r = (H - r) + 1 := by omega
      rw [hsub, Nat.cast_mul, Nat.cast_add]
      push_cast
      ring
    have hhi :
        (B : ℝ) *
            (∑ r ∈ Finset.Ico (H + 1) (2 * H), (r - H : ℕ) * fejer (2 * H) ((r : ℝ) - shift)) +
          ∑ r ∈ Finset.Ico (H + 1) (2 * H), fejer (2 * H) ((r : ℝ) - shift) =
        ∑ r ∈ Finset.Ico (H + 1) (2 * H),
          ((B * (r - H) + 1 : ℕ) : ℝ) * fejer (2 * H) ((r : ℝ) - shift) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      ring
    have h0' : (B : ℝ) * ((H : ℝ) * fejer (2 * H) ((0 : ℝ) - shift)) +
          fejer (2 * H) ((0 : ℝ) - shift) =
        ((B * H + 1 : ℕ) : ℝ) * fejer (2 * H) ((0 : ℝ) - shift) := by
      push_cast; ring
    have hH' : (B : ℝ) * fejer (2 * H) ((H : ℝ) - shift) + fejer (2 * H) ((H : ℝ) - shift) =
        ((B + 1 : ℕ) : ℝ) * fejer (2 * H) ((H : ℝ) - shift) := by
      push_cast; ring
    linarith
  have hRHS := sum_range_two_mul_split H hH fun r =>
    (rectCoeff wide narrow r : ℝ) * fejer (2 * H) ((r : ℝ) - shift)
  have hr0 : rectCoeff wide narrow 0 = B * H + 1 := by
    simp [rectCoeff, H, B]
  have hrH : rectCoeff wide narrow H = B + 1 := by
    unfold rectCoeff
    change (if H == 0 then B * H + 1 else if H < H then B * (H + 1 - H) else if H == H then B + 1
      else if H < 2 * H then B * (H - H) + 1 else 0) = B + 1
    simp only [beq_iff_eq]
    split_ifs <;> omega
  have hrm : ∑ r ∈ Finset.Ico 1 H, (rectCoeff wide narrow r : ℝ) * fejer (2 * H) ((r : ℝ) - shift) =
      ∑ r ∈ Finset.Ico 1 H, ((B * (H + 1 - r) : ℕ) : ℝ) * fejer (2 * H) ((r : ℝ) - shift) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 := (Finset.mem_Ico.mp hr).1
    have hr2 := (Finset.mem_Ico.mp hr).2
    have hc : rectCoeff wide narrow r = B * (H + 1 - r) := by
      unfold rectCoeff
      change (if r == 0 then B * H + 1 else if r < H then B * (H + 1 - r)
        else if r == H then B + 1 else if r < 2 * H then B * (r - H) + 1 else 0) = B * (H + 1 - r)
      simp only [beq_iff_eq]
      split_ifs <;> omega
    rw [hc]
  have hrhi : ∑ r ∈ Finset.Ico (H + 1) (2 * H),
        (rectCoeff wide narrow r : ℝ) * fejer (2 * H) ((r : ℝ) - shift) =
      ∑ r ∈ Finset.Ico (H + 1) (2 * H),
        ((B * (r - H) + 1 : ℕ) : ℝ) * fejer (2 * H) ((r : ℝ) - shift) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 := (Finset.mem_Ico.mp hr).1
    have hr2 := (Finset.mem_Ico.mp hr).2
    have hc : rectCoeff wide narrow r = B * (r - H) + 1 := by
      unfold rectCoeff
      change (if r == 0 then B * H + 1 else if r < H then B * (H + 1 - r)
        else if r == H then B + 1 else if r < 2 * H then B * (r - H) + 1 else 0) = B * (r - H) + 1
      simp only [beq_iff_eq]
      split_ifs <;> omega
    rw [hc]
  rw [hquadCoeff, hblockH1, hedgeH1, hblockSplit, hRHS]
  simp only [Nat.cast_zero, hr0, hrH, hrm, hrhi]

end

end BotgeLean
