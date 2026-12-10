/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.KernelW6_0
public import BotgeLean.KernelW6_1
public import BotgeLean.KernelW6_2
public import BotgeLean.KernelW6_3
public import BotgeLean.Quadrant

/-!
# Width 6 clears the `(10, 2, 6)` window.

The first few differences of each scheduled quadrant already exceed
`0.4690309924`, and the remaining weights are nonnegative.
-/

namespace BotgeLean

@[expose] public section

theorem quad_above_6_1 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 6 (1 / 4) / ((2 ^ 6 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 6 (1 / 4) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (6 - 1) = 32 := by norm_num
  have hsize : 2 ^ 6 = 64 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((64 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((32 - d : ℕ) : ℝ) *
      (fejer 64 ((d : ℝ) - (1 / 4)) +
        fejer 64 ((((64 - d : ℕ) : ℝ)) - (1 / 4)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 32 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 32) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 32).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 32).erase 1) f m2
  have hrest : 0 ≤ ∑ d ∈ ((Finset.Ico 1 32).erase 1).erase 2, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 ≤
      ∑ d ∈ Finset.Ico 1 32, f d := by
    linarith [s1, s2, hrest]
  have h0 : ↑32 * (8106101603 / 10000000000 : ℝ) ≤
      ↑32 * fejer 64 ((0 : ℝ) - (1 / 4)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_64_1_0.1)
      (by positivity)
  have p1 : ↑31 * ((450519877 / 5000000000 : ℝ) + (64926999 / 2000000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑31 * (fejer 64 (↑1 - (1 / 4)) +
          fejer 64 (↑63 - (1 / 4))) := by
      simp [f,
        show (32 - 1 : ℕ) = 31 by norm_num,
        show (64 - 1 : ℕ) = 63 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_1_1.1
    · simpa using fejer_64_1_63.1
  have p2 : ↑30 * ((82914921 / 5000000000 : ℝ) + (502391 / 50000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑30 * (fejer 64 (↑2 - (1 / 4)) +
          fejer 64 (↑62 - (1 / 4))) := by
      simp [f,
        show (32 - 2 : ℕ) = 30 by norm_num,
        show (64 - 2 : ℕ) = 62 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_1_2.1
    · simpa using fejer_64_1_62.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 64 <
      ↑32 * (8106101603 / 10000000000 : ℝ)
      + ↑31 * ((450519877 / 5000000000 : ℝ) + (64926999 / 2000000000 : ℝ))
      + ↑30 * ((82914921 / 5000000000 : ℝ) + (502391 / 50000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2]

theorem quad_above_6_2 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 6 (11 / 40) / ((2 ^ 6 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 6 (11 / 40) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (6 - 1) = 32 := by norm_num
  have hsize : 2 ^ 6 = 64 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((64 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((32 - d : ℕ) : ℝ) *
      (fejer 64 ((d : ℝ) - (11 / 40)) +
        fejer 64 ((((64 - d : ℕ) : ℝ)) - (11 / 40)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 32 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 32) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 32).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 32).erase 1) f m2
  have hrest : 0 ≤ ∑ d ∈ ((Finset.Ico 1 32).erase 1).erase 2, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 ≤
      ∑ d ∈ Finset.Ico 1 32, f d := by
    linarith [s1, s2, hrest]
  have h0 : ↑32 * (7747333963 / 10000000000 : ℝ) ≤
      ↑32 * fejer 64 ((0 : ℝ) - (11 / 40)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_64_2_0.1)
      (by positivity)
  have p1 : ↑31 * ((1115061007 / 10000000000 : ℝ) + (45107427 / 1250000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑31 * (fejer 64 (↑1 - (11 / 40)) +
          fejer 64 (↑63 - (11 / 40))) := by
      simp [f,
        show (32 - 1 : ℕ) = 31 by norm_num,
        show (64 - 1 : ℕ) = 63 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_2_1.1
    · simpa using fejer_64_2_63.1
  have p2 : ↑30 * ((49339109 / 2500000000 : ℝ) + (113667053 / 10000000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑30 * (fejer 64 (↑2 - (11 / 40)) +
          fejer 64 (↑62 - (11 / 40))) := by
      simp [f,
        show (32 - 2 : ℕ) = 30 by norm_num,
        show (64 - 2 : ℕ) = 62 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_2_2.1
    · simpa using fejer_64_2_62.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 64 <
      ↑32 * (7747333963 / 10000000000 : ℝ)
      + ↑31 * ((1115061007 / 10000000000 : ℝ) + (45107427 / 1250000000 : ℝ))
      + ↑30 * ((49339109 / 2500000000 : ℝ) + (113667053 / 10000000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2]

theorem quad_above_6_3 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 6 (3 / 10) / ((2 ^ 6 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 6 (3 / 10) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (6 - 1) = 32 := by norm_num
  have hsize : 2 ^ 6 = 64 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((64 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((32 - d : ℕ) : ℝ) *
      (fejer 64 ((d : ℝ) - (3 / 10)) +
        fejer 64 ((((64 - d : ℕ) : ℝ)) - (3 / 10)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 32 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 32) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 32).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 32).erase 1) f m2
  have m3 : (3 : ℕ) ∈ ((Finset.Ico 1 32).erase 1).erase 2 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s3 := Finset.sum_erase_add (((Finset.Ico 1 32).erase 1).erase 2) f m3
  have hrest : 0 ≤ ∑ d ∈ (((Finset.Ico 1 32).erase 1).erase 2).erase 3, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 + f 3 ≤
      ∑ d ∈ Finset.Ico 1 32, f d := by
    linarith [s1, s2, s3, hrest]
  have h0 : ↑32 * (1473785991 / 2000000000 : ℝ) ≤
      ↑32 * fejer 64 ((0 : ℝ) - (3 / 10)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_64_3_0.1)
      (by positivity)
  have p1 : ↑31 * ((67695593 / 500000000 : ℝ) + (39293293 / 1000000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑31 * (fejer 64 (↑1 - (3 / 10)) +
          fejer 64 (↑63 - (3 / 10))) := by
      simp [f,
        show (32 - 1 : ℕ) = 31 by norm_num,
        show (64 - 1 : ℕ) = 63 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_3_1.1
    · simpa using fejer_64_3_63.1
  have p2 : ↑30 * ((114999521 / 5000000000 : ℝ) + (125894257 / 10000000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑30 * (fejer 64 (↑2 - (3 / 10)) +
          fejer 64 (↑62 - (3 / 10))) := by
      simp [f,
        show (32 - 2 : ℕ) = 30 by norm_num,
        show (64 - 2 : ℕ) = 62 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_3_2.1
    · simpa using fejer_64_3_62.1
  have p3 : ↑29 * ((5718899 / 625000000 : ℝ) + (15357823 / 2500000000 : ℝ)) ≤
      f 3 := by
    have hid : f 3 =
        ↑29 * (fejer 64 (↑3 - (3 / 10)) +
          fejer 64 (↑61 - (3 / 10))) := by
      simp [f,
        show (32 - 3 : ℕ) = 29 by norm_num,
        show (64 - 3 : ℕ) = 61 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_3_3.1
    · simpa using fejer_64_3_61.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 64 <
      ↑32 * (1473785991 / 2000000000 : ℝ)
      + ↑31 * ((67695593 / 500000000 : ℝ) + (39293293 / 1000000000 : ℝ))
      + ↑30 * ((114999521 / 5000000000 : ℝ) + (125894257 / 10000000000 : ℝ))
      + ↑29 * ((5718899 / 625000000 : ℝ) + (15357823 / 2500000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2, p3]

theorem quad_above_6_4 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 6 (13 / 40) / ((2 ^ 6 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 6 (13 / 40) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (6 - 1) = 32 := by norm_num
  have hsize : 2 ^ 6 = 64 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((64 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((32 - d : ℕ) : ℝ) *
      (fejer 64 ((d : ℝ) - (13 / 40)) +
        fejer 64 ((((64 - d : ℕ) : ℝ)) - (13 / 40)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 32 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 32) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 32).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 32).erase 1) f m2
  have m3 : (3 : ℕ) ∈ ((Finset.Ico 1 32).erase 1).erase 2 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s3 := Finset.sum_erase_add (((Finset.Ico 1 32).erase 1).erase 2) f m3
  have hrest : 0 ≤ ∑ d ∈ (((Finset.Ico 1 32).erase 1).erase 2).erase 3, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 + f 3 ≤
      ∑ d ∈ Finset.Ico 1 32, f d := by
    linarith [s1, s2, s3, hrest]
  have h0 : ↑32 * (6974321289 / 10000000000 : ℝ) ≤
      ↑32 * fejer 64 ((0 : ℝ) - (13 / 40)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_64_4_0.1)
      (by positivity)
  have p1 : ↑31 * ((808636283 / 5000000000 : ℝ) + (210078961 / 5000000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑31 * (fejer 64 (↑1 - (13 / 40)) +
          fejer 64 (↑63 - (13 / 40))) := by
      simp [f,
        show (32 - 1 : ℕ) = 31 by norm_num,
        show (64 - 1 : ℕ) = 63 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_4_1.1
    · simpa using fejer_64_4_63.1
  have p2 : ↑30 * ((52627299 / 2000000000 : ℝ) + (68429337 / 5000000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑30 * (fejer 64 (↑2 - (13 / 40)) +
          fejer 64 (↑62 - (13 / 40))) := by
      simp [f,
        show (32 - 2 : ℕ) = 30 by norm_num,
        show (64 - 2 : ℕ) = 62 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_4_2.1
    · simpa using fejer_64_4_62.1
  have p3 : ↑29 * ((103533697 / 10000000000 : ℝ) + (6722153 / 1000000000 : ℝ)) ≤
      f 3 := by
    have hid : f 3 =
        ↑29 * (fejer 64 (↑3 - (13 / 40)) +
          fejer 64 (↑61 - (13 / 40))) := by
      simp [f,
        show (32 - 3 : ℕ) = 29 by norm_num,
        show (64 - 3 : ℕ) = 61 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_4_3.1
    · simpa using fejer_64_4_61.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 64 <
      ↑32 * (6974321289 / 10000000000 : ℝ)
      + ↑31 * ((808636283 / 5000000000 : ℝ) + (210078961 / 5000000000 : ℝ))
      + ↑30 * ((52627299 / 2000000000 : ℝ) + (68429337 / 5000000000 : ℝ))
      + ↑29 * ((103533697 / 10000000000 : ℝ) + (6722153 / 1000000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2, p3]

theorem quad_above_6_5 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 6 (7 / 20) / ((2 ^ 6 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 6 (7 / 20) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (6 - 1) = 32 := by norm_num
  have hsize : 2 ^ 6 = 64 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((64 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((32 - d : ℕ) : ℝ) *
      (fejer 64 ((d : ℝ) - (7 / 20)) +
        fejer 64 ((((64 - d : ℕ) : ℝ)) - (7 / 20)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 32 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 32) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 32).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 32).erase 1) f m2
  have m3 : (3 : ℕ) ∈ ((Finset.Ico 1 32).erase 1).erase 2 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s3 := Finset.sum_erase_add (((Finset.Ico 1 32).erase 1).erase 2) f m3
  have hrest : 0 ≤ ∑ d ∈ (((Finset.Ico 1 32).erase 1).erase 2).erase 3, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 + f 3 ≤
      ∑ d ∈ Finset.Ico 1 32, f d := by
    linarith [s1, s2, s3, hrest]
  have h0 : ↑32 * (656702493 / 1000000000 : ℝ) ≤
      ↑32 * fejer 64 ((0 : ℝ) - (7 / 20)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_64_5_0.1)
      (by positivity)
  have p1 : ↑31 * ((952253759 / 5000000000 : ℝ) + (221004089 / 5000000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑31 * (fejer 64 (↑1 - (7 / 20)) +
          fejer 64 (↑63 - (7 / 20))) := by
      simp [f,
        show (32 - 1 : ℕ) = 31 by norm_num,
        show (64 - 1 : ℕ) = 63 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_5_1.1
    · simpa using fejer_64_5_63.1
  have p2 : ↑30 * ((148051909 / 5000000000 : ℝ) + (18287887 / 1250000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑30 * (fejer 64 (↑2 - (7 / 20)) +
          fejer 64 (↑62 - (7 / 20))) := by
      simp [f,
        show (32 - 2 : ℕ) = 30 by norm_num,
        show (64 - 2 : ℕ) = 62 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_5_2.1
    · simpa using fejer_64_5_62.1
  have p3 : ↑29 * ((115191717 / 10000000000 : ℝ) + (72325357 / 10000000000 : ℝ)) ≤
      f 3 := by
    have hid : f 3 =
        ↑29 * (fejer 64 (↑3 - (7 / 20)) +
          fejer 64 (↑61 - (7 / 20))) := by
      simp [f,
        show (32 - 3 : ℕ) = 29 by norm_num,
        show (64 - 3 : ℕ) = 61 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_5_3.1
    · simpa using fejer_64_5_61.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 64 <
      ↑32 * (656702493 / 1000000000 : ℝ)
      + ↑31 * ((952253759 / 5000000000 : ℝ) + (221004089 / 5000000000 : ℝ))
      + ↑30 * ((148051909 / 5000000000 : ℝ) + (18287887 / 1250000000 : ℝ))
      + ↑29 * ((115191717 / 10000000000 : ℝ) + (72325357 / 10000000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2, p3]

theorem quad_above_6_6 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 6 (3 / 8) / ((2 ^ 6 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 6 (3 / 8) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (6 - 1) = 32 := by norm_num
  have hsize : 2 ^ 6 = 64 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((64 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((32 - d : ℕ) : ℝ) *
      (fejer 64 ((d : ℝ) - (3 / 8)) +
        fejer 64 ((((64 - d : ℕ) : ℝ)) - (3 / 8)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 32 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 32) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 32).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 32).erase 1) f m2
  have m3 : (3 : ℕ) ∈ ((Finset.Ico 1 32).erase 1).erase 2 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s3 := Finset.sum_erase_add (((Finset.Ico 1 32).erase 1).erase 2) f m3
  have m4 : (4 : ℕ) ∈ (((Finset.Ico 1 32).erase 1).erase 2).erase 3 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s4 := Finset.sum_erase_add ((((Finset.Ico 1 32).erase 1).erase 2).erase 3) f m4
  have hrest : 0 ≤ ∑ d ∈ ((((Finset.Ico 1 32).erase 1).erase 2).erase 3).erase 4, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 + f 3 + f 4 ≤
      ∑ d ∈ Finset.Ico 1 32, f d := by
    linarith [s1, s2, s3, s4, hrest]
  have h0 : ↑32 * (246023989 / 400000000 : ℝ) ≤
      ↑32 * fejer 64 ((0 : ℝ) - (3 / 8)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_64_6_0.1)
      (by positivity)
  have p1 : ↑31 * ((1107330287 / 5000000000 : ℝ) + (458126211 / 10000000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑31 * (fejer 64 (↑1 - (3 / 8)) +
          fejer 64 (↑63 - (3 / 8))) := by
      simp [f,
        show (32 - 1 : ℕ) = 31 by norm_num,
        show (64 - 1 : ℕ) = 63 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_6_1.1
    · simpa using fejer_64_6_63.1
  have p2 : ↑30 * ((65641049 / 2000000000 : ℝ) + (19252281 / 1250000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑30 * (fejer 64 (↑2 - (3 / 8)) +
          fejer 64 (↑62 - (3 / 8))) := by
      simp [f,
        show (32 - 2 : ℕ) = 30 by norm_num,
        show (64 - 2 : ℕ) = 62 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_6_2.1
    · simpa using fejer_64_6_62.1
  have p3 : ↑29 * ((63102601 / 5000000000 : ℝ) + (38311603 / 5000000000 : ℝ)) ≤
      f 3 := by
    have hid : f 3 =
        ↑29 * (fejer 64 (↑3 - (3 / 8)) +
          fejer 64 (↑61 - (3 / 8))) := by
      simp [f,
        show (32 - 3 : ℕ) = 29 by norm_num,
        show (64 - 3 : ℕ) = 61 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_6_3.1
    · simpa using fejer_64_6_61.1
  have p4 : ↑28 * ((13302507 / 2000000000 : ℝ) + (45884053 / 10000000000 : ℝ)) ≤
      f 4 := by
    have hid : f 4 =
        ↑28 * (fejer 64 (↑4 - (3 / 8)) +
          fejer 64 (↑60 - (3 / 8))) := by
      simp [f,
        show (32 - 4 : ℕ) = 28 by norm_num,
        show (64 - 4 : ℕ) = 60 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_64_6_4.1
    · simpa using fejer_64_6_60.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 64 <
      ↑32 * (246023989 / 400000000 : ℝ)
      + ↑31 * ((1107330287 / 5000000000 : ℝ) + (458126211 / 10000000000 : ℝ))
      + ↑30 * ((65641049 / 2000000000 : ℝ) + (19252281 / 1250000000 : ℝ))
      + ↑29 * ((63102601 / 5000000000 : ℝ) + (38311603 / 5000000000 : ℝ))
      + ↑28 * ((13302507 / 2000000000 : ℝ) + (45884053 / 10000000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2, p3, p4]

end

end BotgeLean
