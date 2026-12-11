/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Kernel73Lo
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
# Fejér weights for residues `64` through `95` at width 7

Shift `3/10`, `N = 128`. Residue `64` is still below half a turn.
Residues `65` through `95` fold through `1`.
-/

namespace BotgeLean

@[expose] public section

/-- Fejér weight at shift `3/10` and width `128` when the half-angle folds. -/
theorem fejer128_reflect (d : ℕ) (t qlo qhi tlo thi : ℚ)
    (ht :
      (tlo : ℚ) - angleErr ≤ Real.sin (Real.pi * (t : ℚ)) ∧
        Real.sin (Real.pi * (t : ℚ)) ≤ (thi : ℚ) + angleErr)
    (hcmp_lo : qlo ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (16384 * ((thi + angleErr) ^ 2)))
    (hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (16384 * ((tlo - angleErr) ^ 2)) ≤ qhi)
    (hfold : ((d : ℝ) - (3 / 10 : ℝ)) / 128 = 1 - (t : ℝ))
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
    rw [hassoc, hfold, sin_sq_one_sub, hsame_s, hsame_t, h128]
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 16384 thi
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 16384 tlo
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  rw [hfejer]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_3_64 :
    ((399501/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((64 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((64 : ℝ) - (3 / 10 : ℝ)) ≤
        ((199751/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 64 (637/1280) (399501/10000000000) (199751/5000000000)
      (249993223111/250000000000) (199994578489/200000000000) sinIv_637_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((64 : ℕ) : ℝ) = (64 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_65 :
    ((199799/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((65 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((65 : ℝ) - (3 / 10 : ℝ)) ≤
        ((399599/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 65 (633/1280) (199799/5000000000) (399599/10000000000)
      (499926208691/500000000000) (999852417383/1000000000000) sinIv_633_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((65 : ℕ) : ℝ) = (65 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_66 :
    ((25011/625000000 : ℚ) : ℝ) ≤ fejer 128 ((66 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((66 : ℝ) - (3 / 10 : ℝ)) ≤
        ((400177/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 66 (623/1280) (25011/625000000) (400177/10000000000)
      (999129668611/1000000000000) (249782417153/250000000000) sinIv_623_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((66 : ℕ) : ℝ) = (66 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_67 :
    ((401239/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((67 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((67 : ℝ) - (3 / 10 : ℝ)) ≤
        ((10031/250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 67 (613/1280) (401239/10000000000) (10031/250000000)
      (62362817593/62500000000) (997805081489/1000000000000) sinIv_613_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((67 : ℕ) : ℝ) = (67 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_68 :
    ((50349/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((68 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((68 : ℝ) - (3 / 10 : ℝ)) ≤
        ((402793/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 68 (603/1280) (50349/1250000000) (402793/10000000000)
      (497939726947/500000000000) (199175890779/200000000000) sinIv_603_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((68 : ℕ) : ℝ) = (68 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_69 :
    ((404843/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((69 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((69 : ℝ) - (3 / 10 : ℝ)) ≤
        ((101211/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 69 (593/1280) (404843/10000000000) (101211/2500000000)
      (198670789151/200000000000) (248338486439/250000000000) sinIv_593_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((69 : ℕ) : ℝ) = (69 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_70 :
    ((407401/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((70 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((70 : ℝ) - (3 / 10 : ℝ)) ≤
        ((203701/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 70 (583/1280) (407401/10000000000) (203701/5000000000)
      (990230078343/1000000000000) (123778759793/125000000000) sinIv_583_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((70 : ℕ) : ℝ) = (70 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_71 :
    ((5131/125000000 : ℚ) : ℝ) ≤ fejer 128 ((71 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((71 : ℝ) - (3 / 10 : ℝ)) ≤
        ((410481/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 71 (573/1280) (5131/125000000) (410481/10000000000)
      (986509733359/1000000000000) (12331371667/12500000000) sinIv_573_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((71 : ℕ) : ℝ) = (71 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_72 :
    ((207047/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((72 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((72 : ℝ) - (3 / 10 : ℝ)) ≤
        ((82819/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 72 (563/1280) (207047/5000000000) (82819/2000000000)
      (4910975759/5000000000) (982195151801/1000000000000) sinIv_563_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((72 : ℕ) : ℝ) = (72 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_73 :
    ((209131/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((73 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((73 : ℝ) - (3 / 10 : ℝ)) ≤
        ((418263/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 73 (553/1280) (209131/5000000000) (418263/10000000000)
      (977288932607/1000000000000) (3817534893/3906250000) sinIv_553_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((73 : ℕ) : ℝ) = (73 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_74 :
    ((211503/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((74 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((74 : ℝ) - (3 / 10 : ℝ)) ≤
        ((423007/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 74 (543/1280) (211503/5000000000) (423007/10000000000)
      (194358806221/200000000000) (485897015553/500000000000) sinIv_543_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((74 : ℕ) : ℝ) = (74 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_75 :
    ((428349/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((75 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((75 : ℝ) - (3 / 10 : ℝ)) ≤
        ((8567/200000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 75 (533/1280) (428349/10000000000) (8567/200000000)
      (965713757217/1000000000000) (482856878609/500000000000) sinIv_533_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((75 : ℕ) : ℝ) = (75 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_76 :
    ((434321/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((76 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((76 : ℝ) - (3 / 10 : ℝ)) ≤
        ((217161/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 76 (523/1280) (434321/10000000000) (217161/5000000000)
      (959051773471/1000000000000) (29970367921/31250000000) sinIv_523_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((76 : ℕ) : ℝ) = (76 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_77 :
    ((440953/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((77 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((77 : ℝ) - (3 / 10 : ℝ)) ≤
        ((220477/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 77 (513/1280) (440953/10000000000) (220477/5000000000)
      (475906046399/500000000000) (951812092799/1000000000000) sinIv_513_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((77 : ℕ) : ℝ) = (77 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_78 :
    ((224141/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((78 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((78 : ℝ) - (3 / 10 : ℝ)) ≤
        ((448283/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 78 (503/1280) (224141/5000000000) (448283/10000000000)
      (58999942257/62500000000) (943999076113/1000000000000) sinIv_503_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((78 : ℕ) : ℝ) = (78 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_79 :
    ((9127/200000000 : ℚ) : ℝ) ≤ fejer 128 ((79 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((79 : ℝ) - (3 / 10 : ℝ)) ≤
        ((456351/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 79 (493/1280) (9127/200000000) (456351/10000000000)
      (11695217871/12500000000) (935617429681/1000000000000) sinIv_493_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((79 : ℕ) : ℝ) = (79 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_80 :
    ((465203/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((80 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((80 : ℝ) - (3 / 10 : ℝ)) ≤
        ((116301/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 80 (483/1280) (465203/10000000000) (116301/2500000000)
      (926672202293/1000000000000) (463336101147/500000000000) sinIv_483_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((80 : ℕ) : ℝ) = (80 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_81 :
    ((237447/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((81 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((81 : ℝ) - (3 / 10 : ℝ)) ≤
        ((94979/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 81 (473/1280) (237447/5000000000) (94979/2000000000)
      (458584391111/500000000000) (917168782223/1000000000000) sinIv_473_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((81 : ℕ) : ℝ) = (81 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_82 :
    ((485481/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((82 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((82 : ℝ) - (3 / 10 : ℝ)) ≤
        ((242741/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 82 (463/1280) (485481/10000000000) (242741/5000000000)
      (226778223493/250000000000) (907112893973/1000000000000) sinIv_463_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((82 : ℕ) : ℝ) = (82 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_83 :
    ((62129/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((83 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((83 : ℝ) - (3 / 10 : ℝ)) ≤
        ((497033/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 83 (453/1280) (62129/1250000000) (497033/10000000000)
      (448255297417/500000000000) (179302118967/200000000000) sinIv_453_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((83 : ℕ) : ℝ) = (83 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_84 :
    ((509621/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((84 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((84 : ℝ) - (3 / 10 : ℝ)) ≤
        ((254811/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 84 (443/1280) (509621/10000000000) (254811/5000000000)
      (221342067809/250000000000) (885368271237/1000000000000) sinIv_443_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((84 : ℕ) : ℝ) = (84 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_85 :
    ((130833/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((85 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((85 : ℝ) - (3 / 10 : ℝ)) ≤
        ((523333/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 85 (433/1280) (130833/2500000000) (523333/10000000000)
      (436846317449/500000000000) (873692634899/1000000000000) sinIv_433_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((85 : ℕ) : ℝ) = (85 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_86 :
    ((269131/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((86 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((86 : ℝ) - (3 / 10 : ℝ)) ≤
        ((538263/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 86 (423/1280) (269131/5000000000) (538263/10000000000)
      (430745359393/500000000000) (861490718787/1000000000000) sinIv_423_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((86 : ℕ) : ℝ) = (86 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_87 :
    ((554517/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((87 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((87 : ℝ) - (3 / 10 : ℝ)) ≤
        ((277259/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 87 (413/1280) (554517/10000000000) (277259/5000000000)
      (424384936439/500000000000) (848769872879/1000000000000) sinIv_413_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((87 : ℕ) : ℝ) = (87 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_88 :
    ((28611/500000000 : ℚ) : ℝ) ≤ fejer 128 ((88 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((88 : ℝ) - (3 / 10 : ℝ)) ≤
        ((572221/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 88 (403/1280) (28611/500000000) (572221/10000000000)
      (104442219967/125000000000) (835537759737/1000000000000) sinIv_403_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((88 : ℕ) : ℝ) = (88 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_89 :
    ((591507/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((89 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((89 : ℝ) - (3 / 10 : ℝ)) ≤
        ((147877/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 89 (393/1280) (591507/10000000000) (147877/2500000000)
      (821802349891/1000000000000) (205450587473/250000000000) sinIv_393_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((89 : ℕ) : ℝ) = (89 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_90 :
    ((612537/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((90 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((90 : ℝ) - (3 / 10 : ℝ)) ≤
        ((306269/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 90 (383/1280) (612537/10000000000) (306269/5000000000)
      (807571917039/1000000000000) (10094648963/12500000000) sinIv_383_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((90 : ℕ) : ℝ) = (90 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_91 :
    ((19859/312500000 : ℚ) : ℝ) ≤ fejer 128 ((91 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((91 : ℝ) - (3 / 10 : ℝ)) ≤
        ((635489/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 91 (373/1280) (19859/312500000) (635489/10000000000)
      (792855033061/1000000000000) (396427516531/500000000000) sinIv_373_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((91 : ℕ) : ℝ) = (91 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_92 :
    ((165141/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((92 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((92 : ℝ) - (3 / 10 : ℝ)) ≤
        ((132113/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 92 (363/1280) (165141/2500000000) (132113/2000000000)
      (388830281429/500000000000) (777660562859/1000000000000) sinIv_363_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((92 : ℕ) : ℝ) = (92 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_93 :
    ((687999/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((93 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((93 : ℝ) - (3 / 10 : ℝ)) ≤
        ((43/625000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 93 (353/1280) (687999/10000000000) (43/625000)
      (761997659011/1000000000000) (190499414753/250000000000) sinIv_353_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((93 : ℕ) : ℝ) = (93 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_94 :
    ((359031/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((94 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((94 : ℝ) - (3 / 10 : ℝ)) ≤
        ((718063/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 94 (343/1280) (359031/5000000000) (718063/10000000000)
      (745875756267/1000000000000) (186468939067/250000000000) sinIv_343_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((94 : ℕ) : ℝ) = (94 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_95 :
    ((93883/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((95 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((95 : ℝ) - (3 / 10 : ℝ)) ≤
        ((150213/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 95 (333/1280) (93883/1250000000) (150213/2000000000)
      (729304565857/1000000000000) (364652282929/500000000000) sinIv_333_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((95 : ℕ) : ℝ) = (95 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
