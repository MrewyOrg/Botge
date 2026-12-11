/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Kernel63Lo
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

/-!
# Fejér weights for the high half of width 6 at shift `3/10`

Residues `32` through `60`. Residues `61` through `63` are already in
`KernelW6_1`.
-/

namespace BotgeLean

@[expose] public section

/-- Fejér weight at shift `3/10` when the half-angle folds through `1`. -/
theorem fejer64_reflect (d : ℕ) (t qlo qhi tlo thi : ℚ)
    (ht :
      (tlo : ℚ) - angleErr ≤ Real.sin (Real.pi * (t : ℚ)) ∧
        Real.sin (Real.pi * (t : ℚ)) ≤ (thi : ℚ) + angleErr)
    (hcmp_lo : qlo ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((thi + angleErr) ^ 2)))
    (hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (4096 * ((tlo - angleErr) ^ 2)) ≤ qhi)
    (hfold : ((d : ℝ) - (3 / 10 : ℝ)) / 64 = 1 - (t : ℝ))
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
    rw [hassoc, hfold, sin_sq_one_sub, hsame_s, hsame_t, h64]
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 4096 thi
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 4096 tlo
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  rw [hfejer]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_3_32 :
    ((1598267/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((32 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((32 : ℝ) - (3 / 10 : ℝ)) ≤
        ((399567/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_at 32 (317/640) (1598267/10000000000) (399567/2500000000)
      (999891571247/1000000000000) (62493223203/62500000000) sinIv_317_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((32 : ℕ) : ℝ) = (32 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_33 :
    ((1599809/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((33 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((33 : ℝ) - (3 / 10 : ℝ)) ≤
        ((159981/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 33 (313/640) (1599809/10000000000) (159981/1000000000)
      (249852428273/250000000000) (999409713093/1000000000000) sinIv_313_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((33 : ℕ) : ℝ) = (33 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_34 :
    ((16091/100000000 : ℚ) : ℝ) ≤ fejer 64 ((34 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((34 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1609101/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 34 (303/640) (16091/100000000) (1609101/10000000000)
      (4982600947/5000000000) (996520189401/1000000000000) sinIv_303_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((34 : ℕ) : ℝ) = (34 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_35 :
    ((1626321/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((35 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((35 : ℝ) - (3 / 10 : ℝ)) ≤
        ((813161/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 35 (293/640) (1626321/10000000000) (813161/5000000000)
      (123903745161/125000000000) (991229961289/1000000000000) sinIv_293_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((35 : ℕ) : ℝ) = (35 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_36 :
    ((1651813/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((36 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((36 : ℝ) - (3 / 10 : ℝ)) ≤
        ((825907/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 36 (283/640) (1651813/10000000000) (825907/5000000000)
      (983551773377/1000000000000) (491775886689/500000000000) sinIv_283_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((36 : ℕ) : ℝ) = (36 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_37 :
    ((843043/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((37 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((37 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1686087/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 37 (273/640) (843043/5000000000) (1686087/10000000000)
      (194700824619/200000000000) (121688015387/125000000000) sinIv_273_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((37 : ℕ) : ℝ) = (37 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_38 :
    ((216231/1250000000 : ℚ) : ℝ) ≤ fejer 64 ((38 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((38 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1729849/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 38 (263/640) (216231/1250000000) (1729849/10000000000)
      (60069451007/62500000000) (961111216113/1000000000000) sinIv_263_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((38 : ℕ) : ℝ) = (38 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_39 :
    ((892017/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((39 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((39 : ℝ) - (3 / 10 : ℝ)) ≤
        ((356807/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 39 (253/640) (892017/5000000000) (356807/2000000000)
      (473201454013/500000000000) (946402908027/1000000000000) sinIv_253_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((39 : ℕ) : ℝ) = (39 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_40 :
    ((1849849/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((40 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((40 : ℝ) - (3 / 10 : ℝ)) ≤
        ((36997/200000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 40 (243/640) (1849849/10000000000) (36997/200000000)
      (929414632439/1000000000000) (23235365811/25000000000) sinIv_243_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((40 : ℕ) : ℝ) = (40 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_41 :
    ((1928829/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((41 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((41 : ℝ) - (3 / 10 : ℝ)) ≤
        ((192883/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 41 (233/640) (1928829/10000000000) (192883/1000000000)
      (182037463119/200000000000) (227546828899/250000000000) sinIv_233_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((41 : ℕ) : ℝ) = (41 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_42 :
    ((1011461/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((42 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((42 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2022923/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 42 (223/640) (1011461/5000000000) (2022923/10000000000)
      (444383638893/500000000000) (888767277787/1000000000000) sinIv_223_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((42 : ℕ) : ℝ) = (42 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_43 :
    ((1067299/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((43 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((43 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2134599/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 43 (213/640) (1067299/5000000000) (2134599/10000000000)
      (865206121757/1000000000000) (432603060879/500000000000) sinIv_213_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((43 : ℕ) : ℝ) = (43 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_44 :
    ((1133499/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((44 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((44 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2266999/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 44 (203/640) (1133499/5000000000) (2266999/10000000000)
      (419780304199/500000000000) (839560608399/1000000000000) sinIv_203_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((44 : ℕ) : ℝ) = (44 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_45 :
    ((2424143/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((45 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((45 : ℝ) - (3 / 10 : ℝ)) ≤
        ((151509/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 45 (193/640) (2424143/10000000000) (151509/625000000)
      (202973129999/250000000000) (811892519997/1000000000000) sinIv_193_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((45 : ℕ) : ℝ) = (45 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_46 :
    ((2611221/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((46 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((46 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1305611/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 46 (183/640) (2611221/10000000000) (1305611/5000000000)
      (3911342557/5000000000) (782268511401/1000000000000) sinIv_183_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((46 : ℕ) : ℝ) = (46 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_47 :
    ((567/2000000 : ℚ) : ℝ) ≤ fejer 64 ((47 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((47 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2835001/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 47 (173/640) (567/2000000) (2835001/10000000000)
      (375379974721/500000000000) (750759949443/1000000000000) sinIv_173_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((47 : ℕ) : ℝ) = (47 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_48 :
    ((1552211/5000000000 : ℚ) : ℝ) ≤ fejer 64 ((48 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((48 : ℝ) - (3 / 10 : ℝ)) ≤
        ((3104423/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 48 (163/640) (1552211/5000000000) (3104423/10000000000)
      (717442741007/1000000000000) (44840171313/62500000000) sinIv_163_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((48 : ℕ) : ℝ) = (48 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_49 :
    ((137259/400000000 : ℚ) : ℝ) ≤ fejer 64 ((49 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((49 : ℝ) - (3 / 10 : ℝ)) ≤
        ((857869/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 49 (153/640) (137259/400000000) (857869/2500000000)
      (85299643771/125000000000) (682397150169/1000000000000) sinIv_153_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((49 : ℕ) : ℝ) = (49 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_50 :
    ((59883/156250000 : ℚ) : ℝ) ≤ fejer 64 ((50 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((50 : ℝ) - (3 / 10 : ℝ)) ≤
        ((3832513/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 50 (143/640) (59883/156250000) (3832513/10000000000)
      (645707604823/1000000000000) (80713450603/125000000000) sinIv_143_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((50 : ℕ) : ℝ) = (50 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_51 :
    ((1082571/2500000000 : ℚ) : ℝ) ≤ fejer 64 ((51 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((51 : ℝ) - (3 / 10 : ℝ)) ≤
        ((866057/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 51 (133/640) (1082571/2500000000) (866057/2000000000)
      (607462493301/1000000000000) (303731246651/500000000000) sinIv_133_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((51 : ℕ) : ℝ) = (51 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_52 :
    ((4957183/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((52 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((52 : ℝ) - (3 / 10 : ℝ)) ≤
        ((4841/9765625 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 52 (123/640) (4957183/10000000000) (4841/9765625)
      (22710158057/40000000000) (283876975713/500000000000) sinIv_123_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((52 : ℕ) : ℝ) = (52 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_53 :
    ((5760571/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((53 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((53 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1440143/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 53 (113/640) (5760571/10000000000) (1440143/2500000000)
      (526677640551/1000000000000) (65834705069/125000000000) sinIv_113_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((53 : ℕ) : ℝ) = (53 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_54 :
    ((6811897/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((54 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((54 : ℝ) - (3 / 10 : ℝ)) ≤
        ((3405949/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 54 (103/640) (6811897/10000000000) (3405949/5000000000)
      (48433251711/100000000000) (484332517111/1000000000000) sinIv_103_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((54 : ℕ) : ℝ) = (54 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_55 :
    ((513939/625000000 : ℚ) : ℝ) ≤ fejer 64 ((55 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((55 : ℝ) - (3 / 10 : ℝ)) ≤
        ((328921/400000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 55 (93/640) (513939/625000000) (328921/400000000)
      (110205148553/250000000000) (440820594213/1000000000000) sinIv_93_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((55 : ℕ) : ℝ) = (55 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_56 :
    ((10177099/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((56 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((56 : ℝ) - (3 / 10 : ℝ)) ≤
        ((101771/100000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 56 (83/640) (10177099/10000000000) (101771/100000000)
      (396246695891/1000000000000) (99061673973/250000000000) sinIv_83_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((56 : ℕ) : ℝ) = (56 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_57 :
    ((3247721/2500000000 : ℚ) : ℝ) ≤ fejer 64 ((57 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((57 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2598177/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 57 (73/640) (3247721/2500000000) (2598177/2000000000)
      (350718204573/1000000000000) (175359102287/500000000000) sinIv_73_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((57 : ℕ) : ℝ) = (57 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_58 :
    ((2156421/1250000000 : ℚ) : ℝ) ≤ fejer 64 ((58 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((58 : ℝ) - (3 / 10 : ℝ)) ≤
        ((17251369/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 58 (63/640) (2156421/1250000000) (17251369/10000000000)
      (15217240119/50000000000) (304344802381/1000000000000) sinIv_63_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((58 : ℕ) : ℝ) = (58 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_59 :
    ((24148179/10000000000 : ℚ) : ℝ) ≤ fejer 64 ((59 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((59 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1207409/500000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 59 (53/640) (24148179/10000000000) (1207409/500000000)
      (128619103451/500000000000) (257238206903/1000000000000) sinIv_53_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((59 : ℕ) : ℝ) = (59 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_64_3_60 :
    ((4550383/1250000000 : ℚ) : ℝ) ≤ fejer 64 ((60 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((60 : ℝ) - (3 / 10 : ℝ)) ≤
        ((7280613/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer64_reflect 60 (43/640) (4550383/1250000000) (7280613/2000000000)
      (209511902051/1000000000000) (52377975513/250000000000) sinIv_43_640
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((60 : ℕ) : ℝ) = (60 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
