/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Spectral
public import BotgeLean.Angles0
public import BotgeLean.Angles1
public import BotgeLean.Angles2
public import BotgeLean.Angles3
public import BotgeLean.Angles4
public import BotgeLean.Angles5
public import BotgeLean.Angles6
public import BotgeLean.Angles7
public import BotgeLean.Angles8
public import BotgeLean.Angles9
public import BotgeLean.Angles12

/-!
# Fejér weights for residues `0` through `31` at width 7

Shift `3/10`, `N = 128`. Residues `0` through `2` are already in
`KernelW7_0` and `KernelW7_1`. These are the first 32 residues of
`(9, 7, 3)`.
-/

namespace BotgeLean

@[expose] public section

/-- Fejér weight at shift `3/10` and width `128`, before the half-turn fold. -/
theorem fejer128_at (d : ℕ) (t qlo qhi tlo thi : ℚ)
    (ht :
      (tlo : ℚ) - angleErr ≤ Real.sin (Real.pi * (t : ℚ)) ∧
        Real.sin (Real.pi * (t : ℚ)) ≤ (thi : ℚ) + angleErr)
    (hcmp_lo : qlo ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (16384 * ((thi + angleErr) ^ 2)))
    (hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (16384 * ((tlo - angleErr) ^ 2)) ≤ qhi)
    (hfold : ((d : ℝ) - (3 / 10 : ℝ)) / 128 = (t : ℝ))
    (htpos : (0 : ℚ) < tlo - angleErr) :
    (qlo : ℝ) ≤ fejer 128 ((d : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((d : ℝ) - (3 / 10 : ℝ)) ≤ (qhi : ℝ) := by
  have hpos : angleErr ≤ tlo := le_of_lt (by linarith)
  have hs := sin_sq_bounds sinIv_3_10 (by norm_num [angleErr, unitRem])
  have htsq := sin_sq_bounds ht hpos
  have hdlo : (0 : ℝ) <
      (((tlo : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hcast := (Rat.cast_pos (K := ℝ)).mpr htpos
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs htsq (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (t : ℝ) = ((t : ℚ) : ℝ) := by norm_num
  have h128 : ((128 : ℕ) : ℝ) ^ 2 = 16384 := by norm_num
  have hfejer : fejer 128 ((d : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((t : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow, sin_sq_sub_nat d (3 / 10 : ℝ)]
    have hassoc : Real.pi * ((d : ℝ) - (3 / 10 : ℝ)) / ((128 : ℕ) : ℝ) =
        Real.pi * (((d : ℝ) - (3 / 10 : ℝ)) / 128) := by ring
    rw [hassoc, hfold, hsame_s, hsame_t, h128]
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 16384 thi
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 16384 tlo
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  rw [hfejer]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_3_3 :
    ((11387643/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((3 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((3 : ℝ) - (3 / 10 : ℝ)) ≤
        ((18220229/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 3 (27/1280) (11387643/1250000000) (18220229/2000000000)
      (66219478673/1000000000000) (33109739337/500000000000) sinIv_27_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_4 :
    ((48574267/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((4 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((4 : ℝ) - (3 / 10 : ℝ)) ≤
        ((12143567/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 4 (37/1280) (48574267/10000000000) (12143567/2500000000)
      (9068689713/100000000000) (90686897131/1000000000000) sinIv_37_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_5 :
    ((30154147/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((5 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((5 : ℝ) - (3 / 10 : ℝ)) ≤
        ((7538537/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 5 (47/1280) (30154147/10000000000) (7538537/2500000000)
      (14387461149/125000000000) (115099689193/1000000000000) sinIv_47_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_6 :
    ((4108951/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((6 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((6 : ℝ) - (3 / 10 : ℝ)) ≤
        ((5136189/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 6 (57/1280) (4108951/2000000000) (5136189/2500000000)
      (2178799211/15625000000) (27888629901/200000000000) sinIv_57_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((6 : ℕ) : ℝ) = (6 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_7 :
    ((14906789/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((7 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((7 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1490679/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 7 (67/1280) (14906789/10000000000) (1490679/1000000000)
      (163702614477/1000000000000) (81851307239/500000000000) sinIv_67_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_8 :
    ((11319067/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((8 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((8 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2829767/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 8 (77/1280) (11319067/10000000000) (2829767/2500000000)
      (187863471117/1000000000000) (93931735559/500000000000) sinIv_77_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((8 : ℕ) : ℝ) = (8 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_9 :
    ((4447927/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((9 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((9 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1779171/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 9 (87/1280) (4447927/5000000000) (1779171/2000000000)
      (105955582913/500000000000) (211911165827/1000000000000) sinIv_87_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((9 : ℕ) : ℝ) = (9 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_10 :
    ((7182783/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((10 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((10 : ℝ) - (3 / 10 : ℝ)) ≤
        ((112231/156250000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 10 (97/1280) (7182783/10000000000) (112231/156250000)
      (235831213173/1000000000000) (117915606587/500000000000) sinIv_97_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((10 : ℕ) : ℝ) = (10 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_11 :
    ((1481819/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((11 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((11 : ℝ) - (3 / 10 : ℝ)) ≤
        ((5927277/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 11 (107/1280) (1481819/2500000000) (5927277/10000000000)
      (51921840923/200000000000) (32451150577/125000000000) sinIv_107_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((11 : ℕ) : ℝ) = (11 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_12 :
    ((4979827/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((12 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((12 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1244957/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 12 (117/1280) (4979827/10000000000) (1244957/2500000000)
      (14161540859/50000000000) (283230817181/1000000000000) sinIv_117_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((12 : ℕ) : ℝ) = (12 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_13 :
    ((2123681/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((13 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((13 : ℝ) - (3 / 10 : ℝ)) ≤
        ((4247363/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 13 (127/1280) (2123681/5000000000) (4247363/10000000000)
      (76670455523/250000000000) (306681822093/1000000000000) sinIv_127_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((13 : ℕ) : ℝ) = (13 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_14 :
    ((917369/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((14 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((14 : ℝ) - (3 / 10 : ℝ)) ≤
        ((3669477/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 14 (137/1280) (917369/2500000000) (3669477/10000000000)
      (329948093341/1000000000000) (164974046671/500000000000) sinIv_137_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((14 : ℕ) : ℝ) = (14 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_15 :
    ((1602793/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((15 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((15 : ℝ) - (3 / 10 : ℝ)) ≤
        ((3205587/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 15 (147/1280) (1602793/5000000000) (3205587/10000000000)
      (88253904049/250000000000) (353015616197/1000000000000) sinIv_147_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((15 : ℕ) : ℝ) = (15 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_16 :
    ((565521/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((16 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((16 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1413803/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 16 (157/1280) (565521/2000000000) (1413803/5000000000)
      (93967623911/250000000000) (75174099129/200000000000) sinIv_157_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_17 :
    ((628899/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((17 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((17 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2515597/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 17 (167/1280) (628899/2500000000) (2515597/10000000000)
      (398498964761/1000000000000) (199249482381/500000000000) sinIv_167_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((17 : ℕ) : ℝ) = (17 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_18 :
    ((140943/625000000 : ℚ) : ℝ) ≤ fejer 128 ((18 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((18 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2255089/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 18 (177/1280) (140943/625000000) (2255089/10000000000)
      (210443696501/500000000000) (420887393003/1000000000000) sinIv_177_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((18 : ℕ) : ℝ) = (18 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_19 :
    ((2035373/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((19 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((19 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1017687/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 19 (187/1280) (2035373/10000000000) (1017687/5000000000)
      (88604458883/200000000000) (27688893401/62500000000) sinIv_187_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((19 : ℕ) : ℝ) = (19 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_20 :
    ((231049/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((20 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((20 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1848393/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 20 (197/1280) (231049/1250000000) (1848393/10000000000)
      (116222583941/250000000000) (92978067153/200000000000) sinIv_197_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((20 : ℕ) : ℝ) = (20 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_21 :
    ((1687983/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((21 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((21 : ℝ) - (3 / 10 : ℝ)) ≤
        ((105499/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 21 (207/1280) (1687983/10000000000) (105499/625000000)
      (243239172279/500000000000) (486478344559/1000000000000) sinIv_207_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((21 : ℕ) : ℝ) = (21 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_22 :
    ((1549371/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((22 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((22 : ℝ) - (3 / 10 : ℝ)) ≤
        ((387343/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 22 (217/1280) (1549371/10000000000) (387343/2500000000)
      (507773316987/1000000000000) (126943329247/250000000000) sinIv_217_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((22 : ℕ) : ℝ) = (22 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_23 :
    ((1428809/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((23 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((23 : ℝ) - (3 / 10 : ℝ)) ≤
        ((142881/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 23 (227/1280) (1428809/10000000000) (142881/1000000000)
      (264381212879/500000000000) (528762425759/1000000000000) sinIv_227_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((23 : ℕ) : ℝ) = (23 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_24 :
    ((661661/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((24 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((24 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1323323/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 24 (237/1280) (661661/5000000000) (1323323/10000000000)
      (109886605563/200000000000) (68679128477/125000000000) sinIv_237_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((24 : ℕ) : ℝ) = (24 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_25 :
    ((1230529/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((25 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((25 : ℝ) - (3 / 10 : ℝ)) ≤
        ((123053/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 25 (247/1280) (1230529/10000000000) (123053/1000000000)
      (14244316799/25000000000) (569772671961/1000000000000) sinIv_247_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((25 : ℕ) : ℝ) = (25 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_26 :
    ((2297/20000000 : ℚ) : ℝ) ≤ fejer 128 ((26 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((26 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1148501/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 26 (257/1280) (2297/20000000) (1148501/10000000000)
      (589769106353/1000000000000) (294884553177/500000000000) sinIv_257_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((26 : ℕ) : ℝ) = (26 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_27 :
    ((1075661/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((27 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((27 : ℝ) - (3 / 10 : ℝ)) ≤
        ((537831/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 27 (267/1280) (1075661/10000000000) (537831/5000000000)
      (60941028589/100000000000) (609410285891/1000000000000) sinIv_267_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((27 : ℕ) : ℝ) = (27 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_28 :
    ((505359/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((28 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((28 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1010719/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 28 (277/1280) (505359/5000000000) (1010719/10000000000)
      (628684379457/1000000000000) (314342189729/500000000000) sinIv_277_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((28 : ℕ) : ℝ) = (28 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_29 :
    ((238149/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((29 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((29 : ℝ) - (3 / 10 : ℝ)) ≤
        ((952597/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 29 (287/1280) (238149/2500000000) (952597/10000000000)
      (647579777063/1000000000000) (80947472133/125000000000) sinIv_287_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((29 : ℕ) : ℝ) = (29 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_30 :
    ((2251/25000000 : ℚ) : ℝ) ≤ fejer 128 ((30 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((30 : ℝ) - (3 / 10 : ℝ)) ≤
        ((900401/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 30 (297/1280) (2251/25000000) (900401/10000000000)
      (26643403873/40000000000) (333042548413/500000000000) sinIv_297_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((30 : ℕ) : ℝ) = (30 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_31 :
    ((42669/500000000 : ℚ) : ℝ) ≤ fejer 128 ((31 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((31 : ℝ) - (3 / 10 : ℝ)) ≤
        ((853381/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 31 (307/1280) (42669/500000000) (853381/10000000000)
      (684189191831/1000000000000) (85523648979/125000000000) sinIv_307_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((31 : ℕ) : ℝ) = (31 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
