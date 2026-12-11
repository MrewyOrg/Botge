/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Entropy76D
public import BotgeLean.WideCut

/-!
# Printed rows that close from existing enclosures

`pq_one_six` is the width-one level-six quadrant `0.345671`.
`information_one_six` is the information `0.108381`.
`conditional_one_seven_six` is `H(O|B) ≈ 6.891619` at `(1, 7, 6)`.
`accept_10_2_6_rectangle`, `exp_tau_window`, and `tail_window` are the
`(10, 2, 6)` window, the mean `2.132055`, and the `4.147 × 10⁻⁷¹` tail.
This module adds the six-decimal `(7, 6)` entropy and information, and
`p_A = 1` when both registers have width one.
-/

namespace BotgeLean

@[expose] public section

/-- `tab:evaluated`: `max H(q_{s_L})` at `(7, 6)` rounds to `1.981016`. -/
theorem kernel_max_seven_six :
    (19810155 / 10000000 : ℝ) < kernelEntropy76 ∧
      kernelEntropy76 < (19810165 / 10000000 : ℝ) := by
  have hL := entropy_nine_seven_six_low
  have hB := entropy_nine_seven_six_b
  have hC := entropy_nine_seven_six_c
  have hD := entropy_nine_seven_six_d
  have hsum_lo :=
    add_lt_add (add_lt_add (add_lt_add hL.1 hB.1) hC.1) hD.1
  have hsum_hi :=
    add_lt_add (add_lt_add (add_lt_add hL.2 hB.2) hC.2) hD.2
  have hbin_lo : (19810155 / 10000000 : ℝ) <
      ((17260551 / 12500000 + 599431 / 20000000) + 1442799 / 50000000) +
        27067217 / 50000000 := by
    norm_num
  have hbin_hi :
      ((34521103 / 25000000 + 74929 / 2500000) + 2885603 / 100000000) +
          27067219 / 50000000 <
        (19810165 / 10000000 : ℝ) := by
    norm_num
  refine ⟨?_, ?_⟩
  · unfold kernelEntropy76
    exact lt_trans hbin_lo hsum_lo
  · unfold kernelEntropy76
    exact lt_trans hsum_hi hbin_hi

/-- `tab:evaluated`: `I(B;O)` at `(9, 7, 6)` rounds to `5.018984`. -/
theorem information_nine_seven_six_long :
    (50189835 / 10000000 : ℝ) < 7 - kernelEntropy76 ∧
      7 - kernelEntropy76 < (50189845 / 10000000 : ℝ) := by
  have hH := kernel_max_seven_six
  have hlo : (7 : ℝ) - 19810165 / 10000000 = 50189835 / 10000000 := by
    norm_num
  have hhi : (7 : ℝ) - 19810155 / 10000000 = 50189845 / 10000000 := by
    norm_num
  refine ⟨?_, ?_⟩
  · rw [← hlo]
    exact sub_lt_sub_left hH.2 7
  · rw [← hhi]
    exact sub_lt_sub_left hH.1 7

/-- Both width-one registers are retained in full, so the rectangle is the group. -/
theorem acceptance_one_one {shift : ℝ} (hs0 : 0 < shift) (hs1 : shift < 1) :
    rectangleMass 1 1 shift / ((2 ^ 1 : ℕ) : ℝ) = 1 := by
  have hcopy0 : highCopies 1 1 0 = 1 := by decide
  have hcopy1 : highCopies 1 1 1 = 1 := by decide
  have hm : mmin 1 = 2 := by decide
  have hpow : (2 : ℕ) ^ 1 = 2 := by decide
  unfold rectangleMass
  rw [hm, hpow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hcopy0, hcopy1]
  simp only [Nat.cast_one, one_mul]
  have h00 : ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - shift = (0 : ℝ) - shift := by
    push_cast
    ring
  have h01 : ((0 : ℕ) : ℝ) - 1 - shift = (1 - shift) - 2 := by
    push_cast
    ring
  have h10 : (1 : ℝ) - ((0 : ℕ) : ℝ) - shift = (1 : ℝ) - shift := by
    push_cast
    ring
  have h11 : (1 : ℝ) - 1 - shift = (0 : ℝ) - shift := by
    ring
  rw [h00, h01, h10, h11]
  have hper : fejer 2 (1 - shift - 2) = fejer 2 (1 - shift) := by
    have harg : 1 - shift - 2 = (1 - shift) - ((2 : ℕ) : ℝ) := by
      norm_num
    rw [harg]
    exact fejer_sub_size 2 (1 - shift)
  rw [hper]
  have hpair := fejer_two_sum hs0 hs1
  have hmass :
      fejer 2 ((0 : ℝ) - shift) + fejer 2 ((1 : ℝ) - shift) +
          (fejer 2 ((1 : ℝ) - shift) + fejer 2 ((0 : ℝ) - shift)) =
        2 := by
    linarith
  rw [hmass]
  norm_num

/-- `tab:evaluated`: `p_A = 1` at `(1, 1, 3)`. -/
theorem acceptance_one_three :
    rectangleMass 1 1 (3 / 10) / ((2 ^ 1 : ℕ) : ℝ) = 1 :=
  acceptance_one_one (by norm_num) (by norm_num)

end

end BotgeLean
