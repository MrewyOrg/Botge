/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Spectral
public import BotgeLean.Angles1
public import BotgeLean.Angles2
public import BotgeLean.Angles3
public import BotgeLean.Angles4
public import BotgeLean.Angles5
public import BotgeLean.Angles6
public import BotgeLean.Angles7
public import BotgeLean.Angles8
public import BotgeLean.Angles9
public import BotgeLean.Angles15

/-!
# Fejér weights for residues `0` through `31` at width 7, level 6

Shift `3/8`, `N = 128`. Residues `0` through `3` are already in
`KernelW7_2`. These are the first 32 residues of `(9, 7, 6)`.
-/

namespace BotgeLean

@[expose] public section

/-- Fejér weight at shift `3/8` and width `128`, before the half-turn fold. -/
theorem fejer128_6_at (d : ℕ) (t qlo qhi tlo thi : ℚ)
    (ht :
      (tlo : ℚ) - angleErr ≤ Real.sin (Real.pi * (t : ℚ)) ∧
        Real.sin (Real.pi * (t : ℚ)) ≤ (thi : ℚ) + angleErr)
    (hcmp_lo : qlo ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16384 * ((thi + angleErr) ^ 2)))
    (hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16384 * ((tlo - angleErr) ^ 2)) ≤ qhi)
    (hfold : ((d : ℝ) - (3 / 8 : ℝ)) / 128 = (t : ℝ))
    (htpos : (0 : ℚ) < tlo - angleErr) :
    (qlo : ℝ) ≤ fejer 128 ((d : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((d : ℝ) - (3 / 8 : ℝ)) ≤ (qhi : ℝ) := by
  have hpos : angleErr ≤ tlo := le_of_lt (by linarith)
  have hs := sin_sq_bounds sinIv_3_8 (by norm_num [angleErr, unitRem])
  have htsq := sin_sq_bounds ht hpos
  have hdlo : (0 : ℝ) <
      (((tlo : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hcast := (Rat.cast_pos (K := ℝ)).mpr htpos
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs htsq (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (t : ℝ) = ((t : ℚ) : ℝ) := by norm_num
  have h128 : ((128 : ℕ) : ℝ) ^ 2 = 16384 := by norm_num
  have hfejer : fejer 128 ((d : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((t : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow, sin_sq_sub_nat d (3 / 8 : ℝ)]
    have hassoc : Real.pi * ((d : ℝ) - (3 / 8 : ℝ)) / ((128 : ℕ) : ℝ) =
        Real.pi * (((d : ℝ) - (3 / 8 : ℝ)) / 128) := by ring
    rw [hassoc, hfold, hsame_s, hsame_t, h128]
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16384 thi
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16384 tlo
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  rw [hfejer]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_6_4 :
    ((65987421/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((4 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((4 : ℝ) - (3 / 8 : ℝ)) ≤
        ((32993711/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 4 (29/1024) (65987421/10000000000) (32993711/5000000000)
      (44426776291/500000000000) (88853552583/1000000000000) sinIv_29_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_5 :
    ((40604451/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((5 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((5 : ℝ) - (3 / 8 : ℝ)) ≤
        ((10151113/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 5 (37/1024) (40604451/10000000000) (10151113/2500000000)
      (113270952177/1000000000000) (56635476089/500000000000) sinIv_37_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_6 :
    ((27507231/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((6 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((6 : ℝ) - (3 / 8 : ℝ)) ≤
        ((859601/312500000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 6 (45/1024) (27507231/10000000000) (859601/312500000)
      (68810060793/500000000000) (137620121587/1000000000000) sinIv_45_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((6 : ℕ) : ℝ) = (6 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_7 :
    ((3975759/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((7 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((7 : ℝ) - (3 / 8 : ℝ)) ≤
        ((4969699/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 7 (53/1024) (3975759/2000000000) (4969699/2500000000)
      (8094319689/50000000000) (161886393781/1000000000000) sinIv_53_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_8 :
    ((15049683/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((8 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((8 : ℝ) - (3 / 8 : ℝ)) ≤
        ((3762421/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 8 (61/1024) (15049683/10000000000) (3762421/2500000000)
      (186055151663/1000000000000) (11628446979/62500000000) sinIv_61_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((8 : ℕ) : ℝ) = (8 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_9 :
    ((737547/625000000 : ℚ) : ℝ) ≤ fejer 128 ((9 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((9 : ℝ) - (3 / 8 : ℝ)) ≤
        ((11800753/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 9 (69/1024) (737547/625000000) (11800753/10000000000)
      (2626397961/12500000000) (210111836881/1000000000000) sinIv_69_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((9 : ℕ) : ℝ) = (9 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_10 :
    ((1188867/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((10 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((10 : ℝ) - (3 / 8 : ℝ)) ≤
        ((9510937/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 10 (77/1024) (1188867/1250000000) (9510937/10000000000)
      (234041958583/1000000000000) (29255244823/125000000000) sinIv_77_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((10 : ℕ) : ℝ) = (10 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_11 :
    ((979603/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((11 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((11 : ℝ) - (3 / 8 : ℝ)) ≤
        ((313473/400000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 11 (85/1024) (979603/1250000000) (313473/400000000)
      (128915551081/500000000000) (257831102163/1000000000000) sinIv_85_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((11 : ℕ) : ℝ) = (11 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_12 :
    ((1315201/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((12 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((12 : ℝ) - (3 / 8 : ℝ)) ≤
        ((3288003/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 12 (93/1024) (1315201/2000000000) (3288003/5000000000)
      (11258597517/40000000000) (140732468963/500000000000) sinIv_93_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((12 : ℕ) : ℝ) = (12 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_13 :
    ((5602897/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((13 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((13 : ℝ) - (3 / 8 : ℝ)) ≤
        ((2801449/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 13 (101/1024) (5602897/10000000000) (2801449/5000000000)
      (60985845947/200000000000) (38116153717/125000000000) sinIv_101_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((13 : ℕ) : ℝ) = (13 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_14 :
    ((1209059/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((14 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((14 : ℝ) - (3 / 8 : ℝ)) ≤
        ((4836237/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 14 (109/1024) (1209059/2500000000) (4836237/10000000000)
      (328209843579/1000000000000) (16410492179/50000000000) sinIv_109_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((14 : ℕ) : ℝ) = (14 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_15 :
    ((2110777/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((15 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((15 : ℝ) - (3 / 8 : ℝ)) ≤
        ((844311/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 15 (117/1024) (2110777/5000000000) (844311/2000000000)
      (70258551217/200000000000) (175646378043/500000000000) sinIv_117_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((15 : ℕ) : ℝ) = (15 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_16 :
    ((372123/1000000000 : ℚ) : ℝ) ≤ fejer 128 ((16 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((16 : ℝ) - (3 / 8 : ℝ)) ≤
        ((3721231/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 16 (125/1024) (372123/1000000000) (3721231/10000000000)
      (374164062971/1000000000000) (93541015743/250000000000) sinIv_125_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_17 :
    ((3308609/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((17 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((17 : ℝ) - (3 / 8 : ℝ)) ≤
        ((330861/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 17 (133/1024) (3308609/10000000000) (330861/1000000000)
      (49601248427/125000000000) (396809987417/1000000000000) sinIv_133_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((17 : ℕ) : ℝ) = (17 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_18 :
    ((4743/16000000 : ℚ) : ℝ) ≤ fejer 128 ((18 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((18 : ℝ) - (3 / 8 : ℝ)) ≤
        ((370547/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 18 (141/1024) (4743/16000000) (370547/1250000000)
      (419216888363/1000000000000) (104804222091/250000000000) sinIv_141_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((18 : ℕ) : ℝ) = (18 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_19 :
    ((2674253/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((19 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((19 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1337127/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 19 (149/1024) (2674253/10000000000) (1337127/5000000000)
      (441371268731/1000000000000) (110342817183/250000000000) sinIv_149_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((19 : ℕ) : ℝ) = (19 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_20 :
    ((303439/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((20 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((20 : ℝ) - (3 / 8 : ℝ)) ≤
        ((2427513/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 20 (157/1024) (303439/1250000000) (2427513/10000000000)
      (463259783551/1000000000000) (3619217059/7812500000) sinIv_157_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((20 : ℕ) : ℝ) = (20 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_21 :
    ((2215957/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((21 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((21 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1107979/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 21 (165/1024) (2215957/10000000000) (1107979/5000000000)
      (3788041/7812500) (484869248001/1000000000000) sinIv_165_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((21 : ℕ) : ℝ) = (21 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_22 :
    ((2033243/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((22 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((22 : ℝ) - (3 / 8 : ℝ)) ≤
        ((508311/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 22 (173/1024) (2033243/10000000000) (508311/2500000000)
      (101237329069/200000000000) (253093322673/500000000000) sinIv_173_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((22 : ℕ) : ℝ) = (22 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_23 :
    ((468599/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((23 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((23 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1874397/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 23 (181/1024) (468599/2500000000) (1874397/10000000000)
      (527199134781/1000000000000) (263599567391/500000000000) sinIv_181_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((23 : ℕ) : ℝ) = (23 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_24 :
    ((1735471/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((24 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((24 : ℝ) - (3 / 8 : ℝ)) ≤
        ((108467/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 24 (189/1024) (1735471/10000000000) (108467/625000000)
      (547894059173/1000000000000) (273947029587/500000000000) sinIv_189_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((24 : ℕ) : ℝ) = (24 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_25 :
    ((1613311/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((25 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((25 : ℝ) - (3 / 8 : ℝ)) ≤
        ((3151/19531250 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 25 (197/1024) (1613311/10000000000) (3151/19531250)
      (56825895267/100000000000) (568258952671/1000000000000) sinIv_197_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((25 : ℕ) : ℝ) = (25 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_26 :
    ((1505359/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((26 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((26 : ℝ) - (3 / 8 : ℝ)) ≤
        ((18817/125000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 26 (205/1024) (1505359/10000000000) (18817/125000000)
      (294140774111/500000000000) (588281548223/1000000000000) sinIv_205_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((26 : ℕ) : ℝ) = (26 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_27 :
    ((1409533/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((27 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((27 : ℝ) - (3 / 8 : ℝ)) ≤
        ((704767/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 27 (213/1024) (1409533/10000000000) (704767/5000000000)
      (607949784967/1000000000000) (75993723121/125000000000) sinIv_213_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((27 : ℕ) : ℝ) = (27 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_28 :
    ((662059/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((28 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((28 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1324119/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 28 (221/1024) (662059/5000000000) (1324119/10000000000)
      (125450363099/200000000000) (78406476937/125000000000) sinIv_221_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((28 : ℕ) : ℝ) = (28 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_29 :
    ((77981/625000000 : ℚ) : ℝ) ≤ fejer 128 ((29 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((29 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1247697/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 29 (229/1024) (77981/625000000) (1247697/10000000000)
      (646176012983/1000000000000) (80772001623/125000000000) sinIv_229_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((29 : ℕ) : ℝ) = (29 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_30 :
    ((294771/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((30 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((30 : ℝ) - (3 / 8 : ℝ)) ≤
        ((235817/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 30 (237/1024) (294771/2500000000) (235817/2000000000)
      (664710978203/1000000000000) (166177744551/250000000000) sinIv_237_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((30 : ℕ) : ℝ) = (30 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_31 :
    ((1117289/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((31 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((31 : ℝ) - (3 / 8 : ℝ)) ≤
        ((111729/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 31 (245/1024) (1117289/10000000000) (111729/1000000000)
      (136569109277/200000000000) (341422773193/500000000000) sinIv_245_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((31 : ℕ) : ℝ) = (31 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
