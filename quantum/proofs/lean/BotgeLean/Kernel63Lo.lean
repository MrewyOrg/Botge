/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles2
public import BotgeLean.Angles3
public import BotgeLean.Angles4
public import BotgeLean.Angles5
public import BotgeLean.Angles6
public import BotgeLean.Angles7
public import BotgeLean.Angles8
public import BotgeLean.Angles9
public import BotgeLean.Angles10
public import BotgeLean.Angles11
public import BotgeLean.Angles12
public import BotgeLean.Angles13
public import BotgeLean.Angles14
public import BotgeLean.Angles15
public import BotgeLean.Angles16
public import BotgeLean.Angles17
public import BotgeLean.Angles18
public import BotgeLean.Angles19
public import BotgeLean.Spectral

/-!
# Fejér weights for the low half of width 6 at shift `3/10`

Residues `4` through `31`. Residues `0` through `3` are already in
`KernelW6_0` and `KernelW6_1`.
-/

namespace BotgeLean

@[expose] public section

theorem fejer64_at (d : ℕ) (t qlo qhi tlo thi : ℚ)
    (ht :
      (tlo : ℚ) - angleErr ≤ Real.sin (Real.pi * (t : ℚ)) ∧
        Real.sin (Real.pi * (t : ℚ)) ≤ (thi : ℚ) + angleErr)
    (hcmp_lo : qlo ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((thi + angleErr) ^ 2)))
    (hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (4096 * ((tlo - angleErr) ^ 2)) ≤ qhi)
    (hfold : ((d : ℝ) - (3 / 10 : ℝ)) / 64 = (t : ℝ))
    (htpos : (0 : ℚ) < tlo - angleErr) :
    (qlo : ℝ) ≤ fejer 64 ((d : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((d : ℝ) - (3 / 10 : ℝ)) ≤ (qhi : ℝ) := by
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
    sq_quot_bounds hs htsq (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (t : ℝ) = ((t : ℚ) : ℝ) := by norm_num
  have h64 : ((64 : ℕ) : ℝ) ^ 2 = 4096 := by norm_num
  have hfejer : fejer 64 ((d : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((t : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow, sin_sq_sub_nat d (3 / 10 : ℝ)]
    have hassoc : Real.pi * ((d : ℝ) - (3 / 10 : ℝ)) / ((64 : ℕ) : ℝ) =
        Real.pi * (((d : ℝ) - (3 / 10 : ℝ)) / 64) := by ring
    rw [hassoc, hfold, hsame_s, hsame_t, h64]
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 4096 thi
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 4096 tlo
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  rw [hfejer]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_3_4 :
    ((2448853/500000000 : ℚ) : ℝ) ≤ fejer 64 ((4 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((4 : ℝ) - (3 / 10 : ℝ)) ≤
        ((48977061/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 4 (37/640) (2448853/500000000) (48977061/10000000000)
      (9031321759/50000000000) (180626435181/1000000000000) sinIv_37_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_5 :
    ((3055899/1000000000 : ℚ) : ℝ) ≤ fejer 64 ((5 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((5 : ℝ) - (3 / 10 : ℝ)) ≤
        ((30558991/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 5 (47/640) (3055899/1000000000) (30558991/10000000000)
      (57167365207/250000000000) (228669460829/1000000000000) sinIv_47_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_6 :
    ((20952157/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((6 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((6 : ℝ) - (3 / 10 : ℝ)) ≤
        ((10476079/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 6 (57/640) (20952157/10000000000) (10476079/5000000000)
      (69040400429/250000000000) (276161601717/1000000000000) sinIv_57_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((6 : ℕ) : ℝ) = (6 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_7 :
    ((1531727/1000000000 : ℚ) : ℝ) ≤ fejer 64 ((7 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((7 : ℝ) - (3 / 10 : ℝ)) ≤
        ((15317271/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 7 (67/640) (1531727/1000000000) (15317271/10000000000)
      (322988445117/1000000000000) (161494222559/500000000000) sinIv_67_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_8 :
    ((5866581/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((8 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((8 : ℝ) - (3 / 10 : ℝ)) ≤
        ((11733163/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 8 (77/640) (5866581/5000000000) (11733163/10000000000)
      (46129647633/125000000000) (73807436213/200000000000) sinIv_77_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((8 : ℕ) : ℝ) = (8 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_9 :
    ((9314117/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((9 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((9 : ℝ) - (3 / 10 : ℝ)) ≤
        ((4657059/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 9 (87/640) (9314117/10000000000) (4657059/5000000000)
      (414196874117/1000000000000) (207098437059/500000000000) sinIv_87_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((9 : ℕ) : ℝ) = (9 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_10 :
    ((7605789/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((10 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((10 : ℝ) - (3 / 10 : ℝ)) ≤
        ((760579/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 10 (97/640) (7605789/10000000000) (760579/1000000000)
      (458358730621/1000000000000) (229179365311/500000000000) sinIv_97_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((10 : ℕ) : ℝ) = (10 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_11 :
    ((3177813/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((11 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((11 : ℝ) - (3 / 10 : ℝ)) ≤
        ((6355627/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 11 (107/640) (3177813/5000000000) (6355627/10000000000)
      (100283272159/200000000000) (125354090199/250000000000) sinIv_107_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((11 : ℕ) : ℝ) = (11 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_12 :
    ((5414149/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((12 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((12 : ℝ) - (3 / 10 : ℝ)) ≤
        ((108283/200000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 12 (117/640) (5414149/10000000000) (108283/200000000)
      (271633017519/500000000000) (543266035039/1000000000000) sinIv_117_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((12 : ℕ) : ℝ) = (12 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_13 :
    ((937663/2000000000 : ℚ) : ℝ) ≤ fejer 64 ((13 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((13 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1172079/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 13 (127/640) (937663/2000000000) (1172079/2500000000)
      (583806933817/1000000000000) (291903466909/500000000000) sinIv_127_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((13 : ℕ) : ℝ) = (13 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_14 :
    ((4117759/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((14 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((14 : ℝ) - (3 / 10 : ℝ)) ≤
        ((3217/7812500 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 14 (137/640) (4117759/10000000000) (3217/7812500)
      (311470695279/500000000000) (622941390559/1000000000000) sinIv_137_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((14 : ℕ) : ℝ) = (14 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_15 :
    ((3661937/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((15 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((15 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1830969/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 15 (147/640) (3661937/10000000000) (1830969/5000000000)
      (26423005077/40000000000) (330287563463/500000000000) sinIv_147_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((15 : ℕ) : ℝ) = (15 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_16 :
    ((3292809/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((16 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((16 : ℝ) - (3 / 10 : ℝ)) ≤
        ((329281/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 16 (157/640) (3292809/10000000000) (329281/1000000000)
      (43538592497/62500000000) (696617479953/1000000000000) sinIv_157_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_17 :
    ((299049/1000000000 : ℚ) : ℝ) ≤ fejer 64 ((17 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((17 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2990491/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 17 (167/640) (299049/1000000000) (2990491/10000000000)
      (365490810227/500000000000) (146196324091/200000000000) sinIv_167_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((17 : ℕ) : ℝ) = (17 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_18 :
    ((2740569/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((18 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((18 : ℝ) - (3 / 10 : ℝ)) ≤
        ((274057/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 18 (177/640) (2740569/10000000000) (274057/1000000000)
      (152716952441/200000000000) (381792381103/500000000000) sinIv_177_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((18 : ℕ) : ℝ) = (18 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_19 :
    ((506481/2000000000 : ℚ) : ℝ) ≤ fejer 64 ((19 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((19 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1266203/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 19 (187/640) (506481/2000000000) (1266203/5000000000)
      (397174180691/500000000000) (794348361383/1000000000000) sinIv_187_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((19 : ℕ) : ℝ) = (19 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_20 :
    ((1179007/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((20 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((20 : ℝ) - (3 / 10 : ℝ)) ≤
        ((471603/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 20 (197/640) (1179007/5000000000) (471603/2000000000)
      (41159915289/50000000000) (823198305781/1000000000000) sinIv_197_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((20 : ℕ) : ℝ) = (20 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_21 :
    ((552829/2500000000 : ℚ) : ℝ) ≤ fejer 64 ((21 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((21 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2211317/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 21 (207/640) (552829/2500000000) (2211317/10000000000)
      (212516273339/250000000000) (850065093357/1000000000000) sinIv_207_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((21 : ℕ) : ℝ) = (21 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_22 :
    ((1043817/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((22 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((22 : ℝ) - (3 / 10 : ℝ)) ≤
        ((417527/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 22 (217/640) (1043817/5000000000) (417527/2000000000)
      (54680249979/62500000000) (174976799933/200000000000) sinIv_217_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((22 : ℕ) : ℝ) = (22 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_23 :
    ((991663/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((23 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((23 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1983327/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 23 (227/640) (991663/5000000000) (1983327/10000000000)
      (897595233787/1000000000000) (224398808447/250000000000) sinIv_227_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((23 : ℕ) : ℝ) = (23 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_24 :
    ((1895543/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((24 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((24 : ℝ) - (3 / 10 : ℝ)) ≤
        ((236943/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 24 (237/640) (1895543/10000000000) (236943/1250000000)
      (229536020593/250000000000) (918144082373/1000000000000) sinIv_237_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((24 : ℕ) : ℝ) = (24 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_25 :
    ((1822037/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((25 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((25 : ℝ) - (3 / 10 : ℝ)) ≤
        ((911019/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 25 (247/640) (1822037/10000000000) (911019/5000000000)
      (468240520721/500000000000) (936481041443/1000000000000) sinIv_247_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((25 : ℕ) : ℝ) = (25 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_26 :
    ((880519/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((26 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((26 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1761039/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 26 (257/640) (880519/5000000000) (1761039/10000000000)
      (952561935657/1000000000000) (476280967829/500000000000) sinIv_257_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((26 : ℕ) : ℝ) = (26 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_27 :
    ((34223/200000000 : ℚ) : ℝ) ≤ fejer 64 ((27 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((27 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1711151/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 27 (267/640) (34223/200000000) (1711151/10000000000)
      (193269604947/200000000000) (30198375773/31250000000) sinIv_267_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((27 : ℕ) : ℝ) = (27 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_28 :
    ((835641/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((28 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((28 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1671283/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 28 (277/640) (835641/5000000000) (1671283/10000000000)
      (977806096779/1000000000000) (48890304839/50000000000) sinIv_277_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((28 : ℕ) : ℝ) = (28 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_29 :
    ((328119/2000000000 : ℚ) : ℝ) ≤ fejer 64 ((29 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((29 : ℝ) - (3 / 10 : ℝ)) ≤
        ((410149/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 29 (287/640) (328119/2000000000) (410149/2500000000)
      (98690854829/100000000000) (986908548291/1000000000000) sinIv_287_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((29 : ℕ) : ℝ) = (29 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_30 :
    ((1618463/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((30 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((30 : ℝ) - (3 / 10 : ℝ)) ≤
        ((50577/312500000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 30 (297/640) (1618463/10000000000) (50577/312500000)
      (198726690133/200000000000) (496816725333/500000000000) sinIv_297_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((30 : ℕ) : ℝ) = (30 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_31 :
    ((320889/2000000000 : ℚ) : ℝ) ≤ fejer 64 ((31 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((31 : ℝ) - (3 / 10 : ℝ)) ≤
        ((802223/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 31 (307/640) (320889/2000000000) (802223/5000000000)
      (498982301513/500000000000) (997964603027/1000000000000) sinIv_307_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((31 : ℕ) : ℝ) = (31 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
