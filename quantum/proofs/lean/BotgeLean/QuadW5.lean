/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.KernelW5_0
public import BotgeLean.KernelW5_1
public import BotgeLean.KernelW5_2
public import BotgeLean.KernelW5_3
public import BotgeLean.KernelW5_4
public import BotgeLean.KernelW5_5
public import BotgeLean.KernelW5_6
public import BotgeLean.KernelW5_7
public import BotgeLean.KernelW5_8
public import BotgeLean.KernelW5_9
public import BotgeLean.KernelW5_10
public import BotgeLean.KernelW5_11
public import BotgeLean.Quadrant

/-!
# Width 5 clears the `(10, 2, 6)` window.

Every scheduled quadrant at width 5 is a weighted sum of the proved Fejer weights,
and that sum sits strictly above `0.4690309924`.
-/

namespace BotgeLean

@[expose] public section

theorem quad_above_5_1 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 5 (1 / 4) / ((2 ^ 5 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 5 (1 / 4) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (5 - 1) = 16 := by norm_num
  have hsize : 2 ^ 5 = 32 := by norm_num
  simp only [hpow, hsize, sum_Ico_1_16]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((32 : ℕ) : ℝ))]
  simp only [
    show (16 - 1 : ℕ) = 15 by norm_num, show (32 - 1 : ℕ) = 31 by norm_num,
    show (16 - 2 : ℕ) = 14 by norm_num, show (32 - 2 : ℕ) = 30 by norm_num,
    show (16 - 3 : ℕ) = 13 by norm_num, show (32 - 3 : ℕ) = 29 by norm_num,
    show (16 - 4 : ℕ) = 12 by norm_num, show (32 - 4 : ℕ) = 28 by norm_num,
    show (16 - 5 : ℕ) = 11 by norm_num, show (32 - 5 : ℕ) = 27 by norm_num,
    show (16 - 6 : ℕ) = 10 by norm_num, show (32 - 6 : ℕ) = 26 by norm_num,
    show (16 - 7 : ℕ) = 9 by norm_num, show (32 - 7 : ℕ) = 25 by norm_num,
    show (16 - 8 : ℕ) = 8 by norm_num, show (32 - 8 : ℕ) = 24 by norm_num,
    show (16 - 9 : ℕ) = 7 by norm_num, show (32 - 9 : ℕ) = 23 by norm_num,
    show (16 - 10 : ℕ) = 6 by norm_num, show (32 - 10 : ℕ) = 22 by norm_num,
    show (16 - 11 : ℕ) = 5 by norm_num, show (32 - 11 : ℕ) = 21 by norm_num,
    show (16 - 12 : ℕ) = 4 by norm_num, show (32 - 12 : ℕ) = 20 by norm_num,
    show (16 - 13 : ℕ) = 3 by norm_num, show (32 - 13 : ℕ) = 19 by norm_num,
    show (16 - 14 : ℕ) = 2 by norm_num, show (32 - 14 : ℕ) = 18 by norm_num,
    show (16 - 15 : ℕ) = 1 by norm_num, show (32 - 15 : ℕ) = 17 by norm_num]
  have h0 := fejer_32_1_0
  have h1 := fejer_32_1_1
  have h2 := fejer_32_1_2
  have h3 := fejer_32_1_3
  have h4 := fejer_32_1_4
  have h5 := fejer_32_1_5
  have h6 := fejer_32_1_6
  have h7 := fejer_32_1_7
  have h8 := fejer_32_1_8
  have h9 := fejer_32_1_9
  have h10 := fejer_32_1_10
  have h11 := fejer_32_1_11
  have h12 := fejer_32_1_12
  have h13 := fejer_32_1_13
  have h14 := fejer_32_1_14
  have h15 := fejer_32_1_15
  have h16 := fejer_32_1_16
  have h17 := fejer_32_1_17
  have h18 := fejer_32_1_18
  have h19 := fejer_32_1_19
  have h20 := fejer_32_1_20
  have h21 := fejer_32_1_21
  have h22 := fejer_32_1_22
  have h23 := fejer_32_1_23
  have h24 := fejer_32_1_24
  have h25 := fejer_32_1_25
  have h26 := fejer_32_1_26
  have h27 := fejer_32_1_27
  have h28 := fejer_32_1_28
  have h29 := fejer_32_1_29
  have h30 := fejer_32_1_30
  have h31 := fejer_32_1_31
  have hlo : (1172577481 / 2500000000 : ℝ) * 32 <
      ↑16 * (8107322491 / 10000000000 : ℝ)
      + ↑15 * ((902262113 / 10000000000 : ℝ) + (65172061 / 2000000000 : ℝ))
      + ↑14 * ((83529799 / 5000000000 : ℝ) + (25428479 / 2500000000 : ℝ))
      + ↑13 * ((3432041 / 500000000 : ℝ) + (49623977 / 10000000000 : ℝ))
      + ↑12 * ((18849001 / 5000000000 : ℝ) + (14866633 / 5000000000 : ℝ))
      + ↑11 * ((24154361 / 10000000000 : ℝ) + (20098127 / 10000000000 : ℝ))
      + ↑10 * ((17059501 / 10000000000 : ℝ) + (7363501 / 5000000000 : ℝ))
      + ↑9 * ((12900091 / 10000000000 : ℝ) + (11444947 / 10000000000 : ℝ))
      + ↑8 * ((5134763 / 5000000000 : ℝ) + (465443 / 500000000 : ℝ))
      + ↑7 * ((8516059 / 10000000000 : ℝ) + (7856621 / 10000000000 : ℝ))
      + ↑6 * ((3652367 / 5000000000 : ℝ) + (1710201 / 2500000000 : ℝ))
      + ↑5 * ((403111 / 625000000 : ℝ) + (1223993 / 2000000000 : ℝ))
      + ↑4 * ((233689 / 400000000 : ℝ) + (5609361 / 10000000000 : ℝ))
      + ↑3 * ((338481 / 625000000 : ℝ) + (1051351 / 2000000000 : ℝ))
      + ↑2 * ((5129033 / 10000000000 : ℝ) + (78591 / 156250000 : ℝ))
      + ↑1 * ((4957091 / 10000000000 : ℝ) + (245469 / 500000000 : ℝ))
      := by
    norm_num
  have t0 : ↑16 * (8107322491 / 10000000000 : ℝ) ≤
      ↑16 * fejer 32 ((0 : ℝ) - (1 / 4)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using h0.1) (by positivity)
  have t1 : ↑15 * ((902262113 / 10000000000 : ℝ) + (65172061 / 2000000000 : ℝ)) ≤
      ↑15 * (fejer 32 (↑1 - (1 / 4)) + fejer 32 (↑31 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h1.1
    · simpa using h31.1
  have t2 : ↑14 * ((83529799 / 5000000000 : ℝ) + (25428479 / 2500000000 : ℝ)) ≤
      ↑14 * (fejer 32 (↑2 - (1 / 4)) + fejer 32 (↑30 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h2.1
    · simpa using h30.1
  have t3 : ↑13 * ((3432041 / 500000000 : ℝ) + (49623977 / 10000000000 : ℝ)) ≤
      ↑13 * (fejer 32 (↑3 - (1 / 4)) + fejer 32 (↑29 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h3.1
    · simpa using h29.1
  have t4 : ↑12 * ((18849001 / 5000000000 : ℝ) + (14866633 / 5000000000 : ℝ)) ≤
      ↑12 * (fejer 32 (↑4 - (1 / 4)) + fejer 32 (↑28 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h4.1
    · simpa using h28.1
  have t5 : ↑11 * ((24154361 / 10000000000 : ℝ) + (20098127 / 10000000000 : ℝ)) ≤
      ↑11 * (fejer 32 (↑5 - (1 / 4)) + fejer 32 (↑27 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h5.1
    · simpa using h27.1
  have t6 : ↑10 * ((17059501 / 10000000000 : ℝ) + (7363501 / 5000000000 : ℝ)) ≤
      ↑10 * (fejer 32 (↑6 - (1 / 4)) + fejer 32 (↑26 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h6.1
    · simpa using h26.1
  have t7 : ↑9 * ((12900091 / 10000000000 : ℝ) + (11444947 / 10000000000 : ℝ)) ≤
      ↑9 * (fejer 32 (↑7 - (1 / 4)) + fejer 32 (↑25 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h7.1
    · simpa using h25.1
  have t8 : ↑8 * ((5134763 / 5000000000 : ℝ) + (465443 / 500000000 : ℝ)) ≤
      ↑8 * (fejer 32 (↑8 - (1 / 4)) + fejer 32 (↑24 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h8.1
    · simpa using h24.1
  have t9 : ↑7 * ((8516059 / 10000000000 : ℝ) + (7856621 / 10000000000 : ℝ)) ≤
      ↑7 * (fejer 32 (↑9 - (1 / 4)) + fejer 32 (↑23 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h9.1
    · simpa using h23.1
  have t10 : ↑6 * ((3652367 / 5000000000 : ℝ) + (1710201 / 2500000000 : ℝ)) ≤
      ↑6 * (fejer 32 (↑10 - (1 / 4)) + fejer 32 (↑22 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h10.1
    · simpa using h22.1
  have t11 : ↑5 * ((403111 / 625000000 : ℝ) + (1223993 / 2000000000 : ℝ)) ≤
      ↑5 * (fejer 32 (↑11 - (1 / 4)) + fejer 32 (↑21 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h11.1
    · simpa using h21.1
  have t12 : ↑4 * ((233689 / 400000000 : ℝ) + (5609361 / 10000000000 : ℝ)) ≤
      ↑4 * (fejer 32 (↑12 - (1 / 4)) + fejer 32 (↑20 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h12.1
    · simpa using h20.1
  have t13 : ↑3 * ((338481 / 625000000 : ℝ) + (1051351 / 2000000000 : ℝ)) ≤
      ↑3 * (fejer 32 (↑13 - (1 / 4)) + fejer 32 (↑19 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h13.1
    · simpa using h19.1
  have t14 : ↑2 * ((5129033 / 10000000000 : ℝ) + (78591 / 156250000 : ℝ)) ≤
      ↑2 * (fejer 32 (↑14 - (1 / 4)) + fejer 32 (↑18 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h14.1
    · simpa using h18.1
  have t15 : ↑1 * ((4957091 / 10000000000 : ℝ) + (245469 / 500000000 : ℝ)) ≤
      ↑1 * (fejer 32 (↑15 - (1 / 4)) + fejer 32 (↑17 - (1 / 4))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h15.1
    · simpa using h17.1
  linarith [hlo, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]

theorem quad_above_5_2 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 5 (11 / 40) / ((2 ^ 5 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 5 (11 / 40) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (5 - 1) = 16 := by norm_num
  have hsize : 2 ^ 5 = 32 := by norm_num
  simp only [hpow, hsize, sum_Ico_1_16]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((32 : ℕ) : ℝ))]
  simp only [
    show (16 - 1 : ℕ) = 15 by norm_num, show (32 - 1 : ℕ) = 31 by norm_num,
    show (16 - 2 : ℕ) = 14 by norm_num, show (32 - 2 : ℕ) = 30 by norm_num,
    show (16 - 3 : ℕ) = 13 by norm_num, show (32 - 3 : ℕ) = 29 by norm_num,
    show (16 - 4 : ℕ) = 12 by norm_num, show (32 - 4 : ℕ) = 28 by norm_num,
    show (16 - 5 : ℕ) = 11 by norm_num, show (32 - 5 : ℕ) = 27 by norm_num,
    show (16 - 6 : ℕ) = 10 by norm_num, show (32 - 6 : ℕ) = 26 by norm_num,
    show (16 - 7 : ℕ) = 9 by norm_num, show (32 - 7 : ℕ) = 25 by norm_num,
    show (16 - 8 : ℕ) = 8 by norm_num, show (32 - 8 : ℕ) = 24 by norm_num,
    show (16 - 9 : ℕ) = 7 by norm_num, show (32 - 9 : ℕ) = 23 by norm_num,
    show (16 - 10 : ℕ) = 6 by norm_num, show (32 - 10 : ℕ) = 22 by norm_num,
    show (16 - 11 : ℕ) = 5 by norm_num, show (32 - 11 : ℕ) = 21 by norm_num,
    show (16 - 12 : ℕ) = 4 by norm_num, show (32 - 12 : ℕ) = 20 by norm_num,
    show (16 - 13 : ℕ) = 3 by norm_num, show (32 - 13 : ℕ) = 19 by norm_num,
    show (16 - 14 : ℕ) = 2 by norm_num, show (32 - 14 : ℕ) = 18 by norm_num,
    show (16 - 15 : ℕ) = 1 by norm_num, show (32 - 15 : ℕ) = 17 by norm_num]
  have h0 := fejer_32_2_0
  have h1 := fejer_32_2_1
  have h2 := fejer_32_2_2
  have h3 := fejer_32_2_3
  have h4 := fejer_32_2_4
  have h5 := fejer_32_2_5
  have h6 := fejer_32_2_6
  have h7 := fejer_32_2_7
  have h8 := fejer_32_2_8
  have h9 := fejer_32_2_9
  have h10 := fejer_32_2_10
  have h11 := fejer_32_2_11
  have h12 := fejer_32_2_12
  have h13 := fejer_32_2_13
  have h14 := fejer_32_2_14
  have h15 := fejer_32_2_15
  have h16 := fejer_32_2_16
  have h17 := fejer_32_2_17
  have h18 := fejer_32_2_18
  have h19 := fejer_32_2_19
  have h20 := fejer_32_2_20
  have h21 := fejer_32_2_21
  have h22 := fejer_32_2_22
  have h23 := fejer_32_2_23
  have h24 := fejer_32_2_24
  have h25 := fejer_32_2_25
  have h26 := fejer_32_2_26
  have h27 := fejer_32_2_27
  have h28 := fejer_32_2_28
  have h29 := fejer_32_2_29
  have h30 := fejer_32_2_30
  have h31 := fejer_32_2_31
  have hlo : (1172577481 / 2500000000 : ℝ) * 32 <
      ↑16 * (7748745883 / 10000000000 : ℝ)
      + ↑15 * ((1116474459 / 10000000000 : ℝ) + (362276623 / 10000000000 : ℝ))
      + ↑14 * ((19877827 / 1000000000 : ℝ) + (28774117 / 2500000000 : ℝ))
      + ↑13 * ((40403033 / 5000000000 : ℝ) + (14135979 / 2500000000 : ℝ))
      + ↑12 * ((11038911 / 2500000000 : ℝ) + (4250893 / 1250000000 : ℝ))
      + ↑11 * ((28207513 / 10000000000 : ℝ) + (2304221 / 1000000000 : ℝ))
      + ↑10 * ((19882137 / 10000000000 : ℝ) + (1691283 / 1000000000 : ℝ))
      + ↑9 * ((23457 / 15625000 : ℝ) + (6580207 / 5000000000 : ℝ))
      + ↑8 * ((5968787 / 5000000000 : ℝ) + (10715017 / 10000000000 : ℝ))
      + ↑7 * ((9890157 / 10000000000 : ℝ) + (1131377 / 1250000000 : ℝ))
      + ↑6 * ((8476777 / 10000000000 : ℝ) + (1577291 / 2000000000 : ℝ))
      + ↑5 * ((7479573 / 10000000000 : ℝ) + (7059927 / 10000000000 : ℝ))
      + ↑4 * ((1692729 / 2500000000 : ℝ) + (809329 / 1250000000 : ℝ))
      + ↑3 * ((392069 / 625000000 : ℝ) + (37943 / 62500000 : ℝ))
      + ↑2 * ((593797 / 1000000000 : ℝ) + (1162349 / 2000000000 : ℝ))
      + ↑1 * ((2868029 / 5000000000 : ℝ) + (1418839 / 2500000000 : ℝ))
      := by
    norm_num
  have t0 : ↑16 * (7748745883 / 10000000000 : ℝ) ≤
      ↑16 * fejer 32 ((0 : ℝ) - (11 / 40)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using h0.1) (by positivity)
  have t1 : ↑15 * ((1116474459 / 10000000000 : ℝ) + (362276623 / 10000000000 : ℝ)) ≤
      ↑15 * (fejer 32 (↑1 - (11 / 40)) + fejer 32 (↑31 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h1.1
    · simpa using h31.1
  have t2 : ↑14 * ((19877827 / 1000000000 : ℝ) + (28774117 / 2500000000 : ℝ)) ≤
      ↑14 * (fejer 32 (↑2 - (11 / 40)) + fejer 32 (↑30 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h2.1
    · simpa using h30.1
  have t3 : ↑13 * ((40403033 / 5000000000 : ℝ) + (14135979 / 2500000000 : ℝ)) ≤
      ↑13 * (fejer 32 (↑3 - (11 / 40)) + fejer 32 (↑29 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h3.1
    · simpa using h29.1
  have t4 : ↑12 * ((11038911 / 2500000000 : ℝ) + (4250893 / 1250000000 : ℝ)) ≤
      ↑12 * (fejer 32 (↑4 - (11 / 40)) + fejer 32 (↑28 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h4.1
    · simpa using h28.1
  have t5 : ↑11 * ((28207513 / 10000000000 : ℝ) + (2304221 / 1000000000 : ℝ)) ≤
      ↑11 * (fejer 32 (↑5 - (11 / 40)) + fejer 32 (↑27 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h5.1
    · simpa using h27.1
  have t6 : ↑10 * ((19882137 / 10000000000 : ℝ) + (1691283 / 1000000000 : ℝ)) ≤
      ↑10 * (fejer 32 (↑6 - (11 / 40)) + fejer 32 (↑26 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h6.1
    · simpa using h26.1
  have t7 : ↑9 * ((23457 / 15625000 : ℝ) + (6580207 / 5000000000 : ℝ)) ≤
      ↑9 * (fejer 32 (↑7 - (11 / 40)) + fejer 32 (↑25 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h7.1
    · simpa using h25.1
  have t8 : ↑8 * ((5968787 / 5000000000 : ℝ) + (10715017 / 10000000000 : ℝ)) ≤
      ↑8 * (fejer 32 (↑8 - (11 / 40)) + fejer 32 (↑24 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h8.1
    · simpa using h24.1
  have t9 : ↑7 * ((9890157 / 10000000000 : ℝ) + (1131377 / 1250000000 : ℝ)) ≤
      ↑7 * (fejer 32 (↑9 - (11 / 40)) + fejer 32 (↑23 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h9.1
    · simpa using h23.1
  have t10 : ↑6 * ((8476777 / 10000000000 : ℝ) + (1577291 / 2000000000 : ℝ)) ≤
      ↑6 * (fejer 32 (↑10 - (11 / 40)) + fejer 32 (↑22 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h10.1
    · simpa using h22.1
  have t11 : ↑5 * ((7479573 / 10000000000 : ℝ) + (7059927 / 10000000000 : ℝ)) ≤
      ↑5 * (fejer 32 (↑11 - (11 / 40)) + fejer 32 (↑21 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h11.1
    · simpa using h21.1
  have t12 : ↑4 * ((1692729 / 2500000000 : ℝ) + (809329 / 1250000000 : ℝ)) ≤
      ↑4 * (fejer 32 (↑12 - (11 / 40)) + fejer 32 (↑20 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h12.1
    · simpa using h20.1
  have t13 : ↑3 * ((392069 / 625000000 : ℝ) + (37943 / 62500000 : ℝ)) ≤
      ↑3 * (fejer 32 (↑13 - (11 / 40)) + fejer 32 (↑19 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h13.1
    · simpa using h19.1
  have t14 : ↑2 * ((593797 / 1000000000 : ℝ) + (1162349 / 2000000000 : ℝ)) ≤
      ↑2 * (fejer 32 (↑14 - (11 / 40)) + fejer 32 (↑18 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h14.1
    · simpa using h18.1
  have t15 : ↑1 * ((2868029 / 5000000000 : ℝ) + (1418839 / 2500000000 : ℝ)) ≤
      ↑1 * (fejer 32 (↑15 - (11 / 40)) + fejer 32 (↑17 - (11 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h15.1
    · simpa using h17.1
  linarith [hlo, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]

theorem quad_above_5_3 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 5 (3 / 10) / ((2 ^ 5 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 5 (3 / 10) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (5 - 1) = 16 := by norm_num
  have hsize : 2 ^ 5 = 32 := by norm_num
  simp only [hpow, hsize, sum_Ico_1_16]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((32 : ℕ) : ℝ))]
  simp only [
    show (16 - 1 : ℕ) = 15 by norm_num, show (32 - 1 : ℕ) = 31 by norm_num,
    show (16 - 2 : ℕ) = 14 by norm_num, show (32 - 2 : ℕ) = 30 by norm_num,
    show (16 - 3 : ℕ) = 13 by norm_num, show (32 - 3 : ℕ) = 29 by norm_num,
    show (16 - 4 : ℕ) = 12 by norm_num, show (32 - 4 : ℕ) = 28 by norm_num,
    show (16 - 5 : ℕ) = 11 by norm_num, show (32 - 5 : ℕ) = 27 by norm_num,
    show (16 - 6 : ℕ) = 10 by norm_num, show (32 - 6 : ℕ) = 26 by norm_num,
    show (16 - 7 : ℕ) = 9 by norm_num, show (32 - 7 : ℕ) = 25 by norm_num,
    show (16 - 8 : ℕ) = 8 by norm_num, show (32 - 8 : ℕ) = 24 by norm_num,
    show (16 - 9 : ℕ) = 7 by norm_num, show (32 - 9 : ℕ) = 23 by norm_num,
    show (16 - 10 : ℕ) = 6 by norm_num, show (32 - 10 : ℕ) = 22 by norm_num,
    show (16 - 11 : ℕ) = 5 by norm_num, show (32 - 11 : ℕ) = 21 by norm_num,
    show (16 - 12 : ℕ) = 4 by norm_num, show (32 - 12 : ℕ) = 20 by norm_num,
    show (16 - 13 : ℕ) = 3 by norm_num, show (32 - 13 : ℕ) = 19 by norm_num,
    show (16 - 14 : ℕ) = 2 by norm_num, show (32 - 14 : ℕ) = 18 by norm_num,
    show (16 - 15 : ℕ) = 1 by norm_num, show (32 - 15 : ℕ) = 17 by norm_num]
  have h0 := fejer_32_3_0
  have h1 := fejer_32_3_1
  have h2 := fejer_32_3_2
  have h3 := fejer_32_3_3
  have h4 := fejer_32_3_4
  have h5 := fejer_32_3_5
  have h6 := fejer_32_3_6
  have h7 := fejer_32_3_7
  have h8 := fejer_32_3_8
  have h9 := fejer_32_3_9
  have h10 := fejer_32_3_10
  have h11 := fejer_32_3_11
  have h12 := fejer_32_3_12
  have h13 := fejer_32_3_13
  have h14 := fejer_32_3_14
  have h15 := fejer_32_3_15
  have h16 := fejer_32_3_16
  have h17 := fejer_32_3_17
  have h18 := fejer_32_3_18
  have h19 := fejer_32_3_19
  have h20 := fejer_32_3_20
  have h21 := fejer_32_3_21
  have h22 := fejer_32_3_22
  have h23 := fejer_32_3_23
  have h24 := fejer_32_3_24
  have h25 := fejer_32_3_25
  have h26 := fejer_32_3_26
  have h27 := fejer_32_3_27
  have h28 := fejer_32_3_28
  have h29 := fejer_32_3_29
  have h30 := fejer_32_3_30
  have h31 := fejer_32_3_31
  have hlo : (1172577481 / 2500000000 : ℝ) * 32 <
      ↑16 * (230329007 / 312500000 : ℝ)
      + ↑15 * ((135551167 / 1000000000 : ℝ) + (12329293 / 312500000 : ℝ))
      + ↑14 * ((231608143 / 10000000000 : ℝ) + (127512721 / 10000000000 : ℝ))
      + ↑13 * ((46564353 / 5000000000 : ℝ) + (3941993 / 625000000 : ℝ))
      + ↑12 * ((50628873 / 10000000000 : ℝ) + (19037173 / 5000000000 : ℝ))
      + ↑11 * ((8061269 / 2500000000 : ℝ) + (25859329 / 10000000000 : ℝ))
      + ↑10 * ((11341003 / 5000000000 : ℝ) + (19012407 / 10000000000 : ℝ))
      + ↑9 * ((2137663 / 1250000000 : ℝ) + (7406461 / 5000000000 : ℝ))
      + ↑8 * ((13583011 / 10000000000 : ℝ) + (6036321 / 5000000000 : ℝ))
      + ↑7 * ((5621473 / 5000000000 : ℝ) + (10206351 / 10000000000 : ℝ))
      + ↑6 * ((1203589 / 1250000000 : ℝ) + (8899531 / 10000000000 : ℝ))
      + ↑5 * ((530639 / 625000000 : ℝ) + (498243 / 625000000 : ℝ))
      + ↑4 * ((7681147 / 10000000000 : ℝ) + (7315197 / 10000000000 : ℝ))
      + ↑3 * ((3556229 / 5000000000 : ℝ) + (686269 / 1000000000 : ℝ))
      + ↑2 * ((336449 / 500000000 : ℝ) + (6573081 / 10000000000 : ℝ))
      + ↑1 * ((6496937 / 10000000000 : ℝ) + (3210983 / 5000000000 : ℝ))
      := by
    norm_num
  have t0 : ↑16 * (230329007 / 312500000 : ℝ) ≤
      ↑16 * fejer 32 ((0 : ℝ) - (3 / 10)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using h0.1) (by positivity)
  have t1 : ↑15 * ((135551167 / 1000000000 : ℝ) + (12329293 / 312500000 : ℝ)) ≤
      ↑15 * (fejer 32 (↑1 - (3 / 10)) + fejer 32 (↑31 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h1.1
    · simpa using h31.1
  have t2 : ↑14 * ((231608143 / 10000000000 : ℝ) + (127512721 / 10000000000 : ℝ)) ≤
      ↑14 * (fejer 32 (↑2 - (3 / 10)) + fejer 32 (↑30 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h2.1
    · simpa using h30.1
  have t3 : ↑13 * ((46564353 / 5000000000 : ℝ) + (3941993 / 625000000 : ℝ)) ≤
      ↑13 * (fejer 32 (↑3 - (3 / 10)) + fejer 32 (↑29 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h3.1
    · simpa using h29.1
  have t4 : ↑12 * ((50628873 / 10000000000 : ℝ) + (19037173 / 5000000000 : ℝ)) ≤
      ↑12 * (fejer 32 (↑4 - (3 / 10)) + fejer 32 (↑28 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h4.1
    · simpa using h28.1
  have t5 : ↑11 * ((8061269 / 2500000000 : ℝ) + (25859329 / 10000000000 : ℝ)) ≤
      ↑11 * (fejer 32 (↑5 - (3 / 10)) + fejer 32 (↑27 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h5.1
    · simpa using h27.1
  have t6 : ↑10 * ((11341003 / 5000000000 : ℝ) + (19012407 / 10000000000 : ℝ)) ≤
      ↑10 * (fejer 32 (↑6 - (3 / 10)) + fejer 32 (↑26 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h6.1
    · simpa using h26.1
  have t7 : ↑9 * ((2137663 / 1250000000 : ℝ) + (7406461 / 5000000000 : ℝ)) ≤
      ↑9 * (fejer 32 (↑7 - (3 / 10)) + fejer 32 (↑25 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h7.1
    · simpa using h25.1
  have t8 : ↑8 * ((13583011 / 10000000000 : ℝ) + (6036321 / 5000000000 : ℝ)) ≤
      ↑8 * (fejer 32 (↑8 - (3 / 10)) + fejer 32 (↑24 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h8.1
    · simpa using h24.1
  have t9 : ↑7 * ((5621473 / 5000000000 : ℝ) + (10206351 / 10000000000 : ℝ)) ≤
      ↑7 * (fejer 32 (↑9 - (3 / 10)) + fejer 32 (↑23 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h9.1
    · simpa using h23.1
  have t10 : ↑6 * ((1203589 / 1250000000 : ℝ) + (8899531 / 10000000000 : ℝ)) ≤
      ↑6 * (fejer 32 (↑10 - (3 / 10)) + fejer 32 (↑22 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h10.1
    · simpa using h22.1
  have t11 : ↑5 * ((530639 / 625000000 : ℝ) + (498243 / 625000000 : ℝ)) ≤
      ↑5 * (fejer 32 (↑11 - (3 / 10)) + fejer 32 (↑21 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h11.1
    · simpa using h21.1
  have t12 : ↑4 * ((7681147 / 10000000000 : ℝ) + (7315197 / 10000000000 : ℝ)) ≤
      ↑4 * (fejer 32 (↑12 - (3 / 10)) + fejer 32 (↑20 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h12.1
    · simpa using h20.1
  have t13 : ↑3 * ((3556229 / 5000000000 : ℝ) + (686269 / 1000000000 : ℝ)) ≤
      ↑3 * (fejer 32 (↑13 - (3 / 10)) + fejer 32 (↑19 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h13.1
    · simpa using h19.1
  have t14 : ↑2 * ((336449 / 500000000 : ℝ) + (6573081 / 10000000000 : ℝ)) ≤
      ↑2 * (fejer 32 (↑14 - (3 / 10)) + fejer 32 (↑18 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h14.1
    · simpa using h18.1
  have t15 : ↑1 * ((6496937 / 10000000000 : ℝ) + (3210983 / 5000000000 : ℝ)) ≤
      ↑1 * (fejer 32 (↑15 - (3 / 10)) + fejer 32 (↑17 - (3 / 10))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h15.1
    · simpa using h17.1
  linarith [hlo, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]

theorem quad_above_5_4 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 5 (13 / 40) / ((2 ^ 5 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 5 (13 / 40) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (5 - 1) = 16 := by norm_num
  have hsize : 2 ^ 5 = 32 := by norm_num
  simp only [hpow, hsize, sum_Ico_1_16]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((32 : ℕ) : ℝ))]
  simp only [
    show (16 - 1 : ℕ) = 15 by norm_num, show (32 - 1 : ℕ) = 31 by norm_num,
    show (16 - 2 : ℕ) = 14 by norm_num, show (32 - 2 : ℕ) = 30 by norm_num,
    show (16 - 3 : ℕ) = 13 by norm_num, show (32 - 3 : ℕ) = 29 by norm_num,
    show (16 - 4 : ℕ) = 12 by norm_num, show (32 - 4 : ℕ) = 28 by norm_num,
    show (16 - 5 : ℕ) = 11 by norm_num, show (32 - 5 : ℕ) = 27 by norm_num,
    show (16 - 6 : ℕ) = 10 by norm_num, show (32 - 6 : ℕ) = 26 by norm_num,
    show (16 - 7 : ℕ) = 9 by norm_num, show (32 - 7 : ℕ) = 25 by norm_num,
    show (16 - 8 : ℕ) = 8 by norm_num, show (32 - 8 : ℕ) = 24 by norm_num,
    show (16 - 9 : ℕ) = 7 by norm_num, show (32 - 9 : ℕ) = 23 by norm_num,
    show (16 - 10 : ℕ) = 6 by norm_num, show (32 - 10 : ℕ) = 22 by norm_num,
    show (16 - 11 : ℕ) = 5 by norm_num, show (32 - 11 : ℕ) = 21 by norm_num,
    show (16 - 12 : ℕ) = 4 by norm_num, show (32 - 12 : ℕ) = 20 by norm_num,
    show (16 - 13 : ℕ) = 3 by norm_num, show (32 - 13 : ℕ) = 19 by norm_num,
    show (16 - 14 : ℕ) = 2 by norm_num, show (32 - 14 : ℕ) = 18 by norm_num,
    show (16 - 15 : ℕ) = 1 by norm_num, show (32 - 15 : ℕ) = 17 by norm_num]
  have h0 := fejer_32_4_0
  have h1 := fejer_32_4_1
  have h2 := fejer_32_4_2
  have h3 := fejer_32_4_3
  have h4 := fejer_32_4_4
  have h5 := fejer_32_4_5
  have h6 := fejer_32_4_6
  have h7 := fejer_32_4_7
  have h8 := fejer_32_4_8
  have h9 := fejer_32_4_9
  have h10 := fejer_32_4_10
  have h11 := fejer_32_4_11
  have h12 := fejer_32_4_12
  have h13 := fejer_32_4_13
  have h14 := fejer_32_4_14
  have h15 := fejer_32_4_15
  have h16 := fejer_32_4_16
  have h17 := fejer_32_4_17
  have h18 := fejer_32_4_18
  have h19 := fejer_32_4_19
  have h20 := fejer_32_4_20
  have h21 := fejer_32_4_21
  have h22 := fejer_32_4_22
  have h23 := fejer_32_4_23
  have h24 := fejer_32_4_24
  have h25 := fejer_32_4_25
  have h26 := fejer_32_4_26
  have h27 := fejer_32_4_27
  have h28 := fejer_32_4_28
  have h29 := fejer_32_4_29
  have h30 := fejer_32_4_30
  have h31 := fejer_32_4_31
  have hlo : (1172577481 / 2500000000 : ℝ) * 32 <
      ↑16 * (872012079 / 1250000000 : ℝ)
      + ↑15 * ((809524703 / 5000000000 : ℝ) + (210970171 / 5000000000 : ℝ))
      + ↑14 * ((264923439 / 10000000000 : ℝ) + (27731377 / 2000000000 : ℝ))
      + ↑13 * ((52669773 / 5000000000 : ℝ) + (13808911 / 2000000000 : ℝ))
      + ↑12 * ((712121 / 125000000 : ℝ) + (41832897 / 10000000000 : ℝ))
      + ↑11 * ((1808633 / 500000000 : ℝ) + (7119731 / 2500000000 : ℝ))
      + ↑10 * ((25392791 / 10000000000 : ℝ) + (524331 / 250000000 : ℝ))
      + ↑9 * ((19116661 / 10000000000 : ℝ) + (8180617 / 5000000000 : ℝ))
      + ↑8 * ((3791571 / 2500000000 : ℝ) + (3336981 / 2500000000 : ℝ))
      + ↑7 * ((6270877 / 5000000000 : ℝ) + (5646951 / 5000000000 : ℝ))
      + ↑6 * ((2146523 / 2000000000 : ℝ) + (1231861 / 1250000000 : ℝ))
      + ↑5 * ((4728577 / 5000000000 : ℝ) + (4416627 / 5000000000 : ℝ))
      + ↑4 * ((8550727 / 10000000000 : ℝ) + (1013783 / 1250000000 : ℝ))
      + ↑3 * ((7913249 / 10000000000 : ℝ) + (7612631 / 10000000000 : ℝ))
      + ↑2 * ((3741347 / 5000000000 : ℝ) + (7295059 / 10000000000 : ℝ))
      + ↑1 * ((902633 / 1250000000 : ℝ) + (7130831 / 10000000000 : ℝ))
      := by
    norm_num
  have t0 : ↑16 * (872012079 / 1250000000 : ℝ) ≤
      ↑16 * fejer 32 ((0 : ℝ) - (13 / 40)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using h0.1) (by positivity)
  have t1 : ↑15 * ((809524703 / 5000000000 : ℝ) + (210970171 / 5000000000 : ℝ)) ≤
      ↑15 * (fejer 32 (↑1 - (13 / 40)) + fejer 32 (↑31 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h1.1
    · simpa using h31.1
  have t2 : ↑14 * ((264923439 / 10000000000 : ℝ) + (27731377 / 2000000000 : ℝ)) ≤
      ↑14 * (fejer 32 (↑2 - (13 / 40)) + fejer 32 (↑30 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h2.1
    · simpa using h30.1
  have t3 : ↑13 * ((52669773 / 5000000000 : ℝ) + (13808911 / 2000000000 : ℝ)) ≤
      ↑13 * (fejer 32 (↑3 - (13 / 40)) + fejer 32 (↑29 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h3.1
    · simpa using h29.1
  have t4 : ↑12 * ((712121 / 125000000 : ℝ) + (41832897 / 10000000000 : ℝ)) ≤
      ↑12 * (fejer 32 (↑4 - (13 / 40)) + fejer 32 (↑28 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h4.1
    · simpa using h28.1
  have t5 : ↑11 * ((1808633 / 500000000 : ℝ) + (7119731 / 2500000000 : ℝ)) ≤
      ↑11 * (fejer 32 (↑5 - (13 / 40)) + fejer 32 (↑27 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h5.1
    · simpa using h27.1
  have t6 : ↑10 * ((25392791 / 10000000000 : ℝ) + (524331 / 250000000 : ℝ)) ≤
      ↑10 * (fejer 32 (↑6 - (13 / 40)) + fejer 32 (↑26 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h6.1
    · simpa using h26.1
  have t7 : ↑9 * ((19116661 / 10000000000 : ℝ) + (8180617 / 5000000000 : ℝ)) ≤
      ↑9 * (fejer 32 (↑7 - (13 / 40)) + fejer 32 (↑25 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h7.1
    · simpa using h25.1
  have t8 : ↑8 * ((3791571 / 2500000000 : ℝ) + (3336981 / 2500000000 : ℝ)) ≤
      ↑8 * (fejer 32 (↑8 - (13 / 40)) + fejer 32 (↑24 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h8.1
    · simpa using h24.1
  have t9 : ↑7 * ((6270877 / 5000000000 : ℝ) + (5646951 / 5000000000 : ℝ)) ≤
      ↑7 * (fejer 32 (↑9 - (13 / 40)) + fejer 32 (↑23 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h9.1
    · simpa using h23.1
  have t10 : ↑6 * ((2146523 / 2000000000 : ℝ) + (1231861 / 1250000000 : ℝ)) ≤
      ↑6 * (fejer 32 (↑10 - (13 / 40)) + fejer 32 (↑22 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h10.1
    · simpa using h22.1
  have t11 : ↑5 * ((4728577 / 5000000000 : ℝ) + (4416627 / 5000000000 : ℝ)) ≤
      ↑5 * (fejer 32 (↑11 - (13 / 40)) + fejer 32 (↑21 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h11.1
    · simpa using h21.1
  have t12 : ↑4 * ((8550727 / 10000000000 : ℝ) + (1013783 / 1250000000 : ℝ)) ≤
      ↑4 * (fejer 32 (↑12 - (13 / 40)) + fejer 32 (↑20 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h12.1
    · simpa using h20.1
  have t13 : ↑3 * ((7913249 / 10000000000 : ℝ) + (7612631 / 10000000000 : ℝ)) ≤
      ↑3 * (fejer 32 (↑13 - (13 / 40)) + fejer 32 (↑19 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h13.1
    · simpa using h19.1
  have t14 : ↑2 * ((3741347 / 5000000000 : ℝ) + (7295059 / 10000000000 : ℝ)) ≤
      ↑2 * (fejer 32 (↑14 - (13 / 40)) + fejer 32 (↑18 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h14.1
    · simpa using h18.1
  have t15 : ↑1 * ((902633 / 1250000000 : ℝ) + (7130831 / 10000000000 : ℝ)) ≤
      ↑1 * (fejer 32 (↑15 - (13 / 40)) + fejer 32 (↑17 - (13 / 40))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h15.1
    · simpa using h17.1
  linarith [hlo, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]

theorem quad_above_5_5 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 5 (7 / 20) / ((2 ^ 5 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 5 (7 / 20) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (5 - 1) = 16 := by norm_num
  have hsize : 2 ^ 5 = 32 := by norm_num
  simp only [hpow, hsize, sum_Ico_1_16]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((32 : ℕ) : ℝ))]
  simp only [
    show (16 - 1 : ℕ) = 15 by norm_num, show (32 - 1 : ℕ) = 31 by norm_num,
    show (16 - 2 : ℕ) = 14 by norm_num, show (32 - 2 : ℕ) = 30 by norm_num,
    show (16 - 3 : ℕ) = 13 by norm_num, show (32 - 3 : ℕ) = 29 by norm_num,
    show (16 - 4 : ℕ) = 12 by norm_num, show (32 - 4 : ℕ) = 28 by norm_num,
    show (16 - 5 : ℕ) = 11 by norm_num, show (32 - 5 : ℕ) = 27 by norm_num,
    show (16 - 6 : ℕ) = 10 by norm_num, show (32 - 6 : ℕ) = 26 by norm_num,
    show (16 - 7 : ℕ) = 9 by norm_num, show (32 - 7 : ℕ) = 25 by norm_num,
    show (16 - 8 : ℕ) = 8 by norm_num, show (32 - 8 : ℕ) = 24 by norm_num,
    show (16 - 9 : ℕ) = 7 by norm_num, show (32 - 9 : ℕ) = 23 by norm_num,
    show (16 - 10 : ℕ) = 6 by norm_num, show (32 - 10 : ℕ) = 22 by norm_num,
    show (16 - 11 : ℕ) = 5 by norm_num, show (32 - 11 : ℕ) = 21 by norm_num,
    show (16 - 12 : ℕ) = 4 by norm_num, show (32 - 12 : ℕ) = 20 by norm_num,
    show (16 - 13 : ℕ) = 3 by norm_num, show (32 - 13 : ℕ) = 19 by norm_num,
    show (16 - 14 : ℕ) = 2 by norm_num, show (32 - 14 : ℕ) = 18 by norm_num,
    show (16 - 15 : ℕ) = 1 by norm_num, show (32 - 15 : ℕ) = 17 by norm_num]
  have h0 := fejer_32_5_0
  have h1 := fejer_32_5_1
  have h2 := fejer_32_5_2
  have h3 := fejer_32_5_3
  have h4 := fejer_32_5_4
  have h5 := fejer_32_5_5
  have h6 := fejer_32_5_6
  have h7 := fejer_32_5_7
  have h8 := fejer_32_5_8
  have h9 := fejer_32_5_9
  have h10 := fejer_32_5_10
  have h11 := fejer_32_5_11
  have h12 := fejer_32_5_12
  have h13 := fejer_32_5_13
  have h14 := fejer_32_5_14
  have h15 := fejer_32_5_15
  have h16 := fejer_32_5_16
  have h17 := fejer_32_5_17
  have h18 := fejer_32_5_18
  have h19 := fejer_32_5_19
  have h20 := fejer_32_5_20
  have h21 := fejer_32_5_21
  have h22 := fejer_32_5_22
  have h23 := fejer_32_5_23
  have h24 := fejer_32_5_24
  have h25 := fejer_32_5_25
  have h26 := fejer_32_5_26
  have h27 := fejer_32_5_27
  have h28 := fejer_32_5_28
  have h29 := fejer_32_5_29
  have h30 := fejer_32_5_30
  have h31 := fejer_32_5_31
  have hlo : (1172577481 / 2500000000 : ℝ) * 32 <
      ↑16 * (6568963717 / 10000000000 : ℝ)
      + ↑15 * ((1906447707 / 10000000000 : ℝ) + (443954929 / 10000000000 : ℝ))
      + ↑14 * ((298054803 / 10000000000 : ℝ) + (148267333 / 10000000000 : ℝ))
      + ↑13 * ((58581551 / 5000000000 : ℝ) + (74316943 / 10000000000 : ℝ))
      + ↑12 * ((63029693 / 10000000000 : ℝ) + (45190607 / 10000000000 : ℝ))
      + ↑11 * ((39896799 / 10000000000 : ℝ) + (24091 / 7812500 : ℝ))
      + ↑10 * ((27949371 / 10000000000 : ℝ) + (22746957 / 10000000000 : ℝ))
      + ↑9 * ((10504923 / 5000000000 : ℝ) + (17767133 / 10000000000 : ℝ))
      + ↑8 * ((16648971 / 10000000000 : ℝ) + (14509381 / 10000000000 : ℝ))
      + ↑7 * ((13754969 / 10000000000 : ℝ) + (3071707 / 2500000000 : ℝ))
      + ↑6 * ((5880777 / 5000000000 : ℝ) + (2145791 / 2000000000 : ℝ))
      + ↑5 * ((10356729 / 10000000000 : ℝ) + (9622783 / 10000000000 : ℝ))
      + ↑4 * ((935837 / 1000000000 : ℝ) + (1768047 / 2000000000 : ℝ))
      + ↑3 * ((8655849 / 10000000000 : ℝ) + (2075557 / 2500000000 : ℝ))
      + ↑2 * ((409031 / 500000000 : ℝ) + (3979953 / 5000000000 : ℝ))
      + ↑1 * ((7890653 / 10000000000 : ℝ) + (3892257 / 5000000000 : ℝ))
      := by
    norm_num
  have t0 : ↑16 * (6568963717 / 10000000000 : ℝ) ≤
      ↑16 * fejer 32 ((0 : ℝ) - (7 / 20)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using h0.1) (by positivity)
  have t1 : ↑15 * ((1906447707 / 10000000000 : ℝ) + (443954929 / 10000000000 : ℝ)) ≤
      ↑15 * (fejer 32 (↑1 - (7 / 20)) + fejer 32 (↑31 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h1.1
    · simpa using h31.1
  have t2 : ↑14 * ((298054803 / 10000000000 : ℝ) + (148267333 / 10000000000 : ℝ)) ≤
      ↑14 * (fejer 32 (↑2 - (7 / 20)) + fejer 32 (↑30 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h2.1
    · simpa using h30.1
  have t3 : ↑13 * ((58581551 / 5000000000 : ℝ) + (74316943 / 10000000000 : ℝ)) ≤
      ↑13 * (fejer 32 (↑3 - (7 / 20)) + fejer 32 (↑29 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h3.1
    · simpa using h29.1
  have t4 : ↑12 * ((63029693 / 10000000000 : ℝ) + (45190607 / 10000000000 : ℝ)) ≤
      ↑12 * (fejer 32 (↑4 - (7 / 20)) + fejer 32 (↑28 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h4.1
    · simpa using h28.1
  have t5 : ↑11 * ((39896799 / 10000000000 : ℝ) + (24091 / 7812500 : ℝ)) ≤
      ↑11 * (fejer 32 (↑5 - (7 / 20)) + fejer 32 (↑27 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h5.1
    · simpa using h27.1
  have t6 : ↑10 * ((27949371 / 10000000000 : ℝ) + (22746957 / 10000000000 : ℝ)) ≤
      ↑10 * (fejer 32 (↑6 - (7 / 20)) + fejer 32 (↑26 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h6.1
    · simpa using h26.1
  have t7 : ↑9 * ((10504923 / 5000000000 : ℝ) + (17767133 / 10000000000 : ℝ)) ≤
      ↑9 * (fejer 32 (↑7 - (7 / 20)) + fejer 32 (↑25 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h7.1
    · simpa using h25.1
  have t8 : ↑8 * ((16648971 / 10000000000 : ℝ) + (14509381 / 10000000000 : ℝ)) ≤
      ↑8 * (fejer 32 (↑8 - (7 / 20)) + fejer 32 (↑24 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h8.1
    · simpa using h24.1
  have t9 : ↑7 * ((13754969 / 10000000000 : ℝ) + (3071707 / 2500000000 : ℝ)) ≤
      ↑7 * (fejer 32 (↑9 - (7 / 20)) + fejer 32 (↑23 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h9.1
    · simpa using h23.1
  have t10 : ↑6 * ((5880777 / 5000000000 : ℝ) + (2145791 / 2000000000 : ℝ)) ≤
      ↑6 * (fejer 32 (↑10 - (7 / 20)) + fejer 32 (↑22 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h10.1
    · simpa using h22.1
  have t11 : ↑5 * ((10356729 / 10000000000 : ℝ) + (9622783 / 10000000000 : ℝ)) ≤
      ↑5 * (fejer 32 (↑11 - (7 / 20)) + fejer 32 (↑21 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h11.1
    · simpa using h21.1
  have t12 : ↑4 * ((935837 / 1000000000 : ℝ) + (1768047 / 2000000000 : ℝ)) ≤
      ↑4 * (fejer 32 (↑12 - (7 / 20)) + fejer 32 (↑20 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h12.1
    · simpa using h20.1
  have t13 : ↑3 * ((8655849 / 10000000000 : ℝ) + (2075557 / 2500000000 : ℝ)) ≤
      ↑3 * (fejer 32 (↑13 - (7 / 20)) + fejer 32 (↑19 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h13.1
    · simpa using h19.1
  have t14 : ↑2 * ((409031 / 500000000 : ℝ) + (3979953 / 5000000000 : ℝ)) ≤
      ↑2 * (fejer 32 (↑14 - (7 / 20)) + fejer 32 (↑18 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h14.1
    · simpa using h18.1
  have t15 : ↑1 * ((7890653 / 10000000000 : ℝ) + (3892257 / 5000000000 : ℝ)) ≤
      ↑1 * (fejer 32 (↑15 - (7 / 20)) + fejer 32 (↑17 - (7 / 20))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h15.1
    · simpa using h17.1
  linarith [hlo, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]

theorem quad_above_5_6 :
    (1172577481 / 2500000000 : ℝ) <
      quadrantSum 5 (3 / 8) / ((2 ^ 5 : ℕ) : ℝ) := by
  have hsplit := quadrant_split 5 (3 / 8) (by omega)
  rw [hsplit]
  have hpow : 2 ^ (5 - 1) = 16 := by norm_num
  have hsize : 2 ^ 5 = 32 := by norm_num
  simp only [hpow, hsize, sum_Ico_1_16]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((32 : ℕ) : ℝ))]
  simp only [
    show (16 - 1 : ℕ) = 15 by norm_num, show (32 - 1 : ℕ) = 31 by norm_num,
    show (16 - 2 : ℕ) = 14 by norm_num, show (32 - 2 : ℕ) = 30 by norm_num,
    show (16 - 3 : ℕ) = 13 by norm_num, show (32 - 3 : ℕ) = 29 by norm_num,
    show (16 - 4 : ℕ) = 12 by norm_num, show (32 - 4 : ℕ) = 28 by norm_num,
    show (16 - 5 : ℕ) = 11 by norm_num, show (32 - 5 : ℕ) = 27 by norm_num,
    show (16 - 6 : ℕ) = 10 by norm_num, show (32 - 6 : ℕ) = 26 by norm_num,
    show (16 - 7 : ℕ) = 9 by norm_num, show (32 - 7 : ℕ) = 25 by norm_num,
    show (16 - 8 : ℕ) = 8 by norm_num, show (32 - 8 : ℕ) = 24 by norm_num,
    show (16 - 9 : ℕ) = 7 by norm_num, show (32 - 9 : ℕ) = 23 by norm_num,
    show (16 - 10 : ℕ) = 6 by norm_num, show (32 - 10 : ℕ) = 22 by norm_num,
    show (16 - 11 : ℕ) = 5 by norm_num, show (32 - 11 : ℕ) = 21 by norm_num,
    show (16 - 12 : ℕ) = 4 by norm_num, show (32 - 12 : ℕ) = 20 by norm_num,
    show (16 - 13 : ℕ) = 3 by norm_num, show (32 - 13 : ℕ) = 19 by norm_num,
    show (16 - 14 : ℕ) = 2 by norm_num, show (32 - 14 : ℕ) = 18 by norm_num,
    show (16 - 15 : ℕ) = 1 by norm_num, show (32 - 15 : ℕ) = 17 by norm_num]
  have h0 := fejer_32_6_0
  have h1 := fejer_32_6_1
  have h2 := fejer_32_6_2
  have h3 := fejer_32_6_3
  have h4 := fejer_32_6_4
  have h5 := fejer_32_6_5
  have h6 := fejer_32_6_6
  have h7 := fejer_32_6_7
  have h8 := fejer_32_6_8
  have h9 := fejer_32_6_9
  have h10 := fejer_32_6_10
  have h11 := fejer_32_6_11
  have h12 := fejer_32_6_12
  have h13 := fejer_32_6_13
  have h14 := fejer_32_6_14
  have h15 := fejer_32_6_15
  have h16 := fejer_32_6_16
  have h17 := fejer_32_6_17
  have h18 := fejer_32_6_18
  have h19 := fejer_32_6_19
  have h20 := fejer_32_6_20
  have h21 := fejer_32_6_21
  have h22 := fejer_32_6_22
  have h23 := fejer_32_6_23
  have h24 := fejer_32_6_24
  have h25 := fejer_32_6_25
  have h26 := fejer_32_6_26
  have h27 := fejer_32_6_27
  have h28 := fejer_32_6_28
  have h29 := fejer_32_6_29
  have h30 := fejer_32_6_30
  have h31 := fejer_32_6_31
  have hlo : (1172577481 / 2500000000 : ℝ) * 32 <
      ↑16 * (3076342151 / 5000000000 : ℝ)
      + ↑15 * ((2216746407 / 10000000000 : ℝ) + (115054901 / 2500000000 : ℝ))
      + ↑14 * ((330302431 / 10000000000 : ℝ) + (1561307 / 100000000 : ℝ))
      + ↑13 * ((128324059 / 10000000000 : ℝ) + (15753067 / 2000000000 : ℝ))
      + ↑12 * ((13732761 / 2000000000 : ℝ) + (12016767 / 2500000000 : ℝ))
      + ↑11 * ((43327269 / 10000000000 : ℝ) + (6574997 / 2000000000 : ℝ))
      + ↑10 * ((189309 / 62500000 : ℝ) + (6072607 / 2500000000 : ℝ))
      + ↑9 * ((11367281 / 5000000000 : ℝ) + (4749079 / 2500000000 : ℝ))
      + ↑8 * ((17994739 / 10000000000 : ℝ) + (15528609 / 10000000000 : ℝ))
      + ↑7 * ((742641 / 500000000 : ℝ) + (13160809 / 10000000000 : ℝ))
      + ↑6 * ((12690261 / 10000000000 : ℝ) + (11500299 / 10000000000 : ℝ))
      + ↑5 * ((5583423 / 5000000000 : ℝ) + (5160549 / 5000000000 : ℝ))
      + ↑4 * ((10084223 / 10000000000 : ℝ) + (592949 / 625000000 : ℝ))
      + ↑3 * ((9321999 / 10000000000 : ℝ) + (8914539 / 10000000000 : ℝ))
      + ↑2 * ((4402797 / 5000000000 : ℝ) + (8551281 / 10000000000 : ℝ))
      + ↑1 * ((8489239 / 10000000000 : ℝ) + (8366943 / 10000000000 : ℝ))
      := by
    norm_num
  have t0 : ↑16 * (3076342151 / 5000000000 : ℝ) ≤
      ↑16 * fejer 32 ((0 : ℝ) - (3 / 8)) := by
    exact mul_le_mul_of_nonneg_left (by simpa using h0.1) (by positivity)
  have t1 : ↑15 * ((2216746407 / 10000000000 : ℝ) + (115054901 / 2500000000 : ℝ)) ≤
      ↑15 * (fejer 32 (↑1 - (3 / 8)) + fejer 32 (↑31 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h1.1
    · simpa using h31.1
  have t2 : ↑14 * ((330302431 / 10000000000 : ℝ) + (1561307 / 100000000 : ℝ)) ≤
      ↑14 * (fejer 32 (↑2 - (3 / 8)) + fejer 32 (↑30 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h2.1
    · simpa using h30.1
  have t3 : ↑13 * ((128324059 / 10000000000 : ℝ) + (15753067 / 2000000000 : ℝ)) ≤
      ↑13 * (fejer 32 (↑3 - (3 / 8)) + fejer 32 (↑29 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h3.1
    · simpa using h29.1
  have t4 : ↑12 * ((13732761 / 2000000000 : ℝ) + (12016767 / 2500000000 : ℝ)) ≤
      ↑12 * (fejer 32 (↑4 - (3 / 8)) + fejer 32 (↑28 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h4.1
    · simpa using h28.1
  have t5 : ↑11 * ((43327269 / 10000000000 : ℝ) + (6574997 / 2000000000 : ℝ)) ≤
      ↑11 * (fejer 32 (↑5 - (3 / 8)) + fejer 32 (↑27 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h5.1
    · simpa using h27.1
  have t6 : ↑10 * ((189309 / 62500000 : ℝ) + (6072607 / 2500000000 : ℝ)) ≤
      ↑10 * (fejer 32 (↑6 - (3 / 8)) + fejer 32 (↑26 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h6.1
    · simpa using h26.1
  have t7 : ↑9 * ((11367281 / 5000000000 : ℝ) + (4749079 / 2500000000 : ℝ)) ≤
      ↑9 * (fejer 32 (↑7 - (3 / 8)) + fejer 32 (↑25 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h7.1
    · simpa using h25.1
  have t8 : ↑8 * ((17994739 / 10000000000 : ℝ) + (15528609 / 10000000000 : ℝ)) ≤
      ↑8 * (fejer 32 (↑8 - (3 / 8)) + fejer 32 (↑24 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h8.1
    · simpa using h24.1
  have t9 : ↑7 * ((742641 / 500000000 : ℝ) + (13160809 / 10000000000 : ℝ)) ≤
      ↑7 * (fejer 32 (↑9 - (3 / 8)) + fejer 32 (↑23 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h9.1
    · simpa using h23.1
  have t10 : ↑6 * ((12690261 / 10000000000 : ℝ) + (11500299 / 10000000000 : ℝ)) ≤
      ↑6 * (fejer 32 (↑10 - (3 / 8)) + fejer 32 (↑22 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h10.1
    · simpa using h22.1
  have t11 : ↑5 * ((5583423 / 5000000000 : ℝ) + (5160549 / 5000000000 : ℝ)) ≤
      ↑5 * (fejer 32 (↑11 - (3 / 8)) + fejer 32 (↑21 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h11.1
    · simpa using h21.1
  have t12 : ↑4 * ((10084223 / 10000000000 : ℝ) + (592949 / 625000000 : ℝ)) ≤
      ↑4 * (fejer 32 (↑12 - (3 / 8)) + fejer 32 (↑20 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h12.1
    · simpa using h20.1
  have t13 : ↑3 * ((9321999 / 10000000000 : ℝ) + (8914539 / 10000000000 : ℝ)) ≤
      ↑3 * (fejer 32 (↑13 - (3 / 8)) + fejer 32 (↑19 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h13.1
    · simpa using h19.1
  have t14 : ↑2 * ((4402797 / 5000000000 : ℝ) + (8551281 / 10000000000 : ℝ)) ≤
      ↑2 * (fejer 32 (↑14 - (3 / 8)) + fejer 32 (↑18 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h14.1
    · simpa using h18.1
  have t15 : ↑1 * ((8489239 / 10000000000 : ℝ) + (8366943 / 10000000000 : ℝ)) ≤
      ↑1 * (fejer 32 (↑15 - (3 / 8)) + fejer 32 (↑17 - (3 / 8))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · simpa using h15.1
    · simpa using h17.1
  linarith [hlo, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15]

end

end BotgeLean
