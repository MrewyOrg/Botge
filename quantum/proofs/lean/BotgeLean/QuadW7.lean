/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.KernelW7_0
public import BotgeLean.KernelW7_1
public import BotgeLean.KernelW7_2
public import BotgeLean.Quadrant

/-!
# Width 7 clears the `(10, 2, 6)` window.

The first few differences of each scheduled quadrant already exceed
`0.4690309924`, and the remaining weights are nonnegative.
-/

namespace BotgeLean

@[expose] public section

theorem quad_above_7_1 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 7 (1 / 4) / ((2 ^ 7 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 7 (1 / 4) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (7 - 1) = 64 := by norm_num
  have hsize : 2 ^ 7 = 128 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((128 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((64 - d : ℕ) : ℝ) *
      (fejer 128 ((d : ℝ) - (1 / 4)) +
        fejer 128 ((((128 - d : ℕ) : ℝ)) - (1 / 4)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 64 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 64) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 64).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 64).erase 1) f m2
  have hrest : 0 ≤ ∑ d ∈ ((Finset.Ico 1 64).erase 1).erase 2, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 ≤
      ∑ d ∈ Finset.Ico 1 64, f d := by
    linarith [s1, s2, hrest]
  have h0 : ↑64 * (4052898207 / 5000000000 : ℝ) ≤
      ↑64 * fejer 128 ((0 : ℝ) - (1 / 4)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_128_1_0.1)
      (by positivity)
  have p1 : ↑63 * ((36029379 / 400000000 : ℝ) + (81082383 / 2500000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑63 * (fejer 128 (↑1 - (1 / 4)) +
          fejer 128 (↑127 - (1 / 4))) := by
      simp [f,
        show (64 - 1 : ℕ) = 63 by norm_num,
        show (128 - 1 : ℕ) = 127 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_1_1.1
    · simpa using fejer_128_1_127.1
  have p2 : ↑62 * ((165524103 / 10000000000 : ℝ) + (25043023 / 2500000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑62 * (fejer 128 (↑2 - (1 / 4)) +
          fejer 128 (↑126 - (1 / 4))) := by
      simp [f,
        show (64 - 2 : ℕ) = 62 by norm_num,
        show (128 - 2 : ℕ) = 126 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_1_2.1
    · simpa using fejer_128_1_126.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 128 <
      ↑64 * (4052898207 / 5000000000 : ℝ)
      + ↑63 * ((36029379 / 400000000 : ℝ) + (81082383 / 2500000000 : ℝ))
      + ↑62 * ((165524103 / 10000000000 : ℝ) + (25043023 / 2500000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2]

theorem quad_above_7_2 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 7 (11 / 40) / ((2 ^ 7 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 7 (11 / 40) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (7 - 1) = 64 := by norm_num
  have hsize : 2 ^ 7 = 128 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((128 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((64 - d : ℕ) : ℝ) *
      (fejer 128 ((d : ℝ) - (11 / 40)) +
        fejer 128 ((((128 - d : ℕ) : ℝ)) - (11 / 40)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 64 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 64) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 64).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 64).erase 1) f m2
  have hrest : 0 ≤ ∑ d ∈ ((Finset.Ico 1 64).erase 1).erase 2, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 ≤
      ∑ d ∈ Finset.Ico 1 64, f d := by
    linarith [s1, s2, hrest]
  have h0 : ↑64 * (1936745257 / 2500000000 : ℝ) ≤
      ↑64 * fejer 128 ((0 : ℝ) - (11 / 40)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_128_2_0.1)
      (by positivity)
  have p1 : ↑63 * ((1114707979 / 10000000000 : ℝ) + (180253077 / 5000000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑63 * (fejer 128 (↑1 - (11 / 40)) +
          fejer 128 (↑127 - (11 / 40))) := by
      simp [f,
        show (64 - 1 : ℕ) = 63 by norm_num,
        show (128 - 1 : ℕ) = 127 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_2_1.1
    · simpa using fejer_128_2_127.1
  have p2 : ↑62 * ((197002887 / 10000000000 : ℝ) + (22662607 / 2000000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑62 * (fejer 128 (↑2 - (11 / 40)) +
          fejer 128 (↑126 - (11 / 40))) := by
      simp [f,
        show (64 - 2 : ℕ) = 62 by norm_num,
        show (128 - 2 : ℕ) = 126 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_2_2.1
    · simpa using fejer_128_2_126.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 128 <
      ↑64 * (1936745257 / 2500000000 : ℝ)
      + ↑63 * ((1114707979 / 10000000000 : ℝ) + (180253077 / 5000000000 : ℝ))
      + ↑62 * ((197002887 / 10000000000 : ℝ) + (22662607 / 2000000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2]

theorem quad_above_7_3 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 7 (3 / 10) / ((2 ^ 7 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 7 (3 / 10) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (7 - 1) = 64 := by norm_num
  have hsize : 2 ^ 7 = 128 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((128 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((64 - d : ℕ) : ℝ) *
      (fejer 128 ((d : ℝ) - (3 / 10)) +
        fejer 128 ((((128 - d : ℕ) : ℝ)) - (3 / 10)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 64 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 64) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 64).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 64).erase 1) f m2
  have hrest : 0 ≤ ∑ d ∈ ((Finset.Ico 1 64).erase 1).erase 2, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 ≤
      ∑ d ∈ Finset.Ico 1 64, f d := by
    linarith [s1, s2, hrest]
  have h0 : ↑64 * (7368530453 / 10000000000 : ℝ) ≤
      ↑64 * fejer 128 ((0 : ℝ) - (3 / 10)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_128_3_0.1)
      (by positivity)
  have p1 : ↑63 * ((676756131 / 5000000000 : ℝ) + (392533043 / 10000000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑63 * (fejer 128 (↑1 - (3 / 10)) +
          fejer 128 (↑127 - (3 / 10))) := by
      simp [f,
        show (64 - 1 : ℕ) = 63 by norm_num,
        show (128 - 1 : ℕ) = 127 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_3_1.1
    · simpa using fejer_128_3_127.1
  have p2 : ↑62 * ((114799433 / 5000000000 : ℝ) + (125493501 / 10000000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑62 * (fejer 128 (↑2 - (3 / 10)) +
          fejer 128 (↑126 - (3 / 10))) := by
      simp [f,
        show (64 - 2 : ℕ) = 62 by norm_num,
        show (128 - 2 : ℕ) = 126 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_3_2.1
    · simpa using fejer_128_3_126.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 128 <
      ↑64 * (7368530453 / 10000000000 : ℝ)
      + ↑63 * ((676756131 / 5000000000 : ℝ) + (392533043 / 10000000000 : ℝ))
      + ↑62 * ((114799433 / 5000000000 : ℝ) + (125493501 / 10000000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2]

theorem quad_above_7_4 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 7 (13 / 40) / ((2 ^ 7 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 7 (13 / 40) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (7 - 1) = 64 := by norm_num
  have hsize : 2 ^ 7 = 128 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((128 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((64 - d : ℕ) : ℝ) *
      (fejer 128 ((d : ℝ) - (13 / 40)) +
        fejer 128 ((((128 - d : ℕ) : ℝ)) - (13 / 40)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 64 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 64) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 64).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 64).erase 1) f m2
  have m3 : (3 : ℕ) ∈ ((Finset.Ico 1 64).erase 1).erase 2 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s3 := Finset.sum_erase_add (((Finset.Ico 1 64).erase 1).erase 2) f m3
  have hrest : 0 ≤ ∑ d ∈ (((Finset.Ico 1 64).erase 1).erase 2).erase 3, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 + f 3 ≤
      ∑ d ∈ Finset.Ico 1 64, f d := by
    linarith [s1, s2, s3, hrest]
  have h0 : ↑64 * (3486938769 / 5000000000 : ℝ) ≤
      ↑64 * fejer 128 ((0 : ℝ) - (13 / 40)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_128_4_0.1)
      (by positivity)
  have p1 : ↑63 * ((1616828721 / 10000000000 : ℝ) + (41971373 / 1000000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑63 * (fejer 128 (↑1 - (13 / 40)) +
          fejer 128 (↑127 - (13 / 40))) := by
      simp [f,
        show (64 - 1 : ℕ) = 63 by norm_num,
        show (128 - 1 : ℕ) = 127 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_4_1.1
    · simpa using fejer_128_4_127.1
  have p2 : ↑62 * ((131346011 / 5000000000 : ℝ) + (136413503 / 10000000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑62 * (fejer 128 (↑2 - (13 / 40)) +
          fejer 128 (↑126 - (13 / 40))) := by
      simp [f,
        show (64 - 2 : ℕ) = 62 by norm_num,
        show (128 - 2 : ℕ) = 126 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_4_2.1
    · simpa using fejer_128_4_126.1
  have p3 : ↑61 * ((12886007 / 1250000000 : ℝ) + (66774839 / 10000000000 : ℝ)) ≤
      f 3 := by
    have hid : f 3 =
        ↑61 * (fejer 128 (↑3 - (13 / 40)) +
          fejer 128 (↑125 - (13 / 40))) := by
      simp [f,
        show (64 - 3 : ℕ) = 61 by norm_num,
        show (128 - 3 : ℕ) = 125 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_4_3.1
    · simpa using fejer_128_4_125.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 128 <
      ↑64 * (3486938769 / 5000000000 : ℝ)
      + ↑63 * ((1616828721 / 10000000000 : ℝ) + (41971373 / 1000000000 : ℝ))
      + ↑62 * ((131346011 / 5000000000 : ℝ) + (136413503 / 10000000000 : ℝ))
      + ↑61 * ((12886007 / 1250000000 : ℝ) + (66774839 / 10000000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2, p3]

theorem quad_above_7_5 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 7 (7 / 20) / ((2 ^ 7 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 7 (7 / 20) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (7 - 1) = 64 := by norm_num
  have hsize : 2 ^ 7 = 128 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((128 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((64 - d : ℕ) : ℝ) *
      (fejer 128 ((d : ℝ) - (7 / 20)) +
        fejer 128 ((((128 - d : ℕ) : ℝ)) - (7 / 20)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 64 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 64) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 64).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 64).erase 1) f m2
  have m3 : (3 : ℕ) ∈ ((Finset.Ico 1 64).erase 1).erase 2 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s3 := Finset.sum_erase_add (((Finset.Ico 1 64).erase 1).erase 2) f m3
  have hrest : 0 ≤ ∑ d ∈ (((Finset.Ico 1 64).erase 1).erase 2).erase 3, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 + f 3 ≤
      ∑ d ∈ Finset.Ico 1 64, f d := by
    linarith [s1, s2, s3, hrest]
  have h0 : ↑64 * (6566540341 / 10000000000 : ℝ) ≤
      ↑64 * fejer 128 ((0 : ℝ) - (7 / 20)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_128_5_0.1)
      (by positivity)
  have p1 : ↑63 * ((1904022841 / 10000000000 : ℝ) + (110380773 / 2500000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑63 * (fejer 128 (↑1 - (7 / 20)) +
          fejer 128 (↑127 - (7 / 20))) := by
      simp [f,
        show (64 - 1 : ℕ) = 63 by norm_num,
        show (128 - 1 : ℕ) = 127 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_5_1.1
    · simpa using fejer_128_5_127.1
  have p2 : ↑62 * ((295618469 / 10000000000 : ℝ) + (145816927 / 10000000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑62 * (fejer 128 (↑2 - (7 / 20)) +
          fejer 128 (↑126 - (7 / 20))) := by
      simp [f,
        show (64 - 2 : ℕ) = 62 by norm_num,
        show (128 - 2 : ℕ) = 126 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_5_2.1
    · simpa using fejer_128_5_126.1
  have p3 : ↑61 * ((28676277 / 2500000000 : ℝ) + (71837513 / 10000000000 : ℝ)) ≤
      f 3 := by
    have hid : f 3 =
        ↑61 * (fejer 128 (↑3 - (7 / 20)) +
          fejer 128 (↑125 - (7 / 20))) := by
      simp [f,
        show (64 - 3 : ℕ) = 61 by norm_num,
        show (128 - 3 : ℕ) = 125 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_5_3.1
    · simpa using fejer_128_5_125.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 128 <
      ↑64 * (6566540341 / 10000000000 : ℝ)
      + ↑63 * ((1904022841 / 10000000000 : ℝ) + (110380773 / 2500000000 : ℝ))
      + ↑62 * ((295618469 / 10000000000 : ℝ) + (145816927 / 10000000000 : ℝ))
      + ↑61 * ((28676277 / 2500000000 : ℝ) + (71837513 / 10000000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2, p3]

theorem quad_above_7_6 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 7 (3 / 8) / ((2 ^ 7 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 7 (3 / 8) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (7 - 1) = 64 := by norm_num
  have hsize : 2 ^ 7 = 128 := by norm_num
  simp only [hpow, hsize]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((128 : ℕ) : ℝ))]
  let f : ℕ → ℝ := fun d =>
    ((64 - d : ℕ) : ℝ) *
      (fejer 128 ((d : ℝ) - (3 / 8)) +
        fejer 128 ((((128 - d : ℕ) : ℝ)) - (3 / 8)))
  have m1 : (1 : ℕ) ∈ Finset.Ico 1 64 := by
    decide
  have s1 := Finset.sum_erase_add (Finset.Ico 1 64) f m1
  have m2 : (2 : ℕ) ∈ (Finset.Ico 1 64).erase 1 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s2 := Finset.sum_erase_add ((Finset.Ico 1 64).erase 1) f m2
  have m3 : (3 : ℕ) ∈ ((Finset.Ico 1 64).erase 1).erase 2 := by
    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩
  have s3 := Finset.sum_erase_add (((Finset.Ico 1 64).erase 1).erase 2) f m3
  have hrest : 0 ≤ ∑ d ∈ (((Finset.Ico 1 64).erase 1).erase 2).erase 3, f d := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))
  have htail : f 1 + f 2 + f 3 ≤
      ∑ d ∈ Finset.Ico 1 64, f d := by
    linarith [s1, s2, s3, hrest]
  have h0 : ↑64 * (768759839 / 1250000000 : ℝ) ≤
      ↑64 * fejer 128 ((0 : ℝ) - (3 / 8)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using fejer_128_6_0.1)
      (by positivity)
  have p1 : ↑63 * ((2214139483 / 10000000000 : ℝ) + (457604649 / 10000000000 : ℝ)) ≤
      f 1 := by
    have hid : f 1 =
        ↑63 * (fejer 128 (↑1 - (3 / 8)) +
          fejer 128 (↑127 - (3 / 8))) := by
      simp [f,
        show (64 - 1 : ℕ) = 63 by norm_num,
        show (128 - 1 : ℕ) = 127 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_6_1.1
    · simpa using fejer_128_6_127.1
  have p2 : ↑62 * ((327683447 / 10000000000 : ℝ) + (76747753 / 5000000000 : ℝ)) ≤
      f 2 := by
    have hid : f 2 =
        ↑62 * (fejer 128 (↑2 - (3 / 8)) +
          fejer 128 (↑126 - (3 / 8))) := by
      simp [f,
        show (64 - 2 : ℕ) = 62 by norm_num,
        show (128 - 2 : ℕ) = 126 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_6_2.1
    · simpa using fejer_128_6_126.1
  have p3 : ↑61 * ((62841033 / 5000000000 : ℝ) + (9512331 / 1250000000 : ℝ)) ≤
      f 3 := by
    have hid : f 3 =
        ↑61 * (fejer 128 (↑3 - (3 / 8)) +
          fejer 128 (↑125 - (3 / 8))) := by
      simp [f,
        show (64 - 3 : ℕ) = 61 by norm_num,
        show (128 - 3 : ℕ) = 125 by norm_num]
    rw [hid]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using fejer_128_6_3.1
    · simpa using fejer_128_6_125.1
  have hlo : (1172577481 / 2500000000 : ℝ) * 128 <
      ↑64 * (768759839 / 1250000000 : ℝ)
      + ↑63 * ((2214139483 / 10000000000 : ℝ) + (457604649 / 10000000000 : ℝ))
      + ↑62 * ((327683447 / 10000000000 : ℝ) + (76747753 / 5000000000 : ℝ))
      + ↑61 * ((62841033 / 5000000000 : ℝ) + (9512331 / 1250000000 : ℝ))
      := by
    norm_num
  linarith [hlo, h0, htail, p1, p2, p3]

end

end BotgeLean
