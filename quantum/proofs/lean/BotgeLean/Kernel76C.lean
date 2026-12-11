/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Kernel76Lo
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
# Fejér weights for residues `64` through `95` at width 7, level 6

Shift `3/8`, `N = 128`. Residue `64` is still below half a turn.
Residues `65` through `95` fold through `1`.
-/

namespace BotgeLean

@[expose] public section

/-- Fejér weight at shift `3/8` and width `128` when the half-angle folds. -/
theorem fejer128_6_reflect (d : ℕ) (t qlo qhi tlo thi : ℚ)
    (ht :
      (tlo : ℚ) - angleErr ≤ Real.sin (Real.pi * (t : ℚ)) ∧
        Real.sin (Real.pi * (t : ℚ)) ≤ (thi : ℚ) + angleErr)
    (hcmp_lo : qlo ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16384 * ((thi + angleErr) ^ 2)))
    (hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16384 * ((tlo - angleErr) ^ 2)) ≤ qhi)
    (hfold : ((d : ℝ) - (3 / 8 : ℝ)) / 128 = 1 - (t : ℝ))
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
    rw [hassoc, hfold, sin_sq_one_sub, hsame_s, hsame_t, h128]
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16384 thi
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16384 tlo
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  rw [hfejer]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_6_64 :
    ((521011/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((64 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((64 : ℝ) - (3 / 8 : ℝ)) ≤
        ((130253/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 64 (509/1024) (521011/10000000000) (130253/2500000000)
      (999957644551/1000000000000) (124994705569/125000000000) sinIv_509_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((64 : ℕ) : ℝ) = (64 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_65 :
    ((52109/1000000000 : ℚ) : ℝ) ≤ fejer 128 ((65 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((65 : ℝ) - (3 / 8 : ℝ)) ≤
        ((521091/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 65 (507/1024) (52109/1000000000) (521091/10000000000)
      (499941173727/500000000000) (199976469491/200000000000) sinIv_507_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((65 : ℕ) : ℝ) = (65 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_66 :
    ((521797/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((66 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((66 : ℝ) - (3 / 8 : ℝ)) ≤
        ((260899/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 66 (499/1024) (521797/10000000000) (260899/5000000000)
      (499602379309/500000000000) (999204758619/1000000000000) sinIv_499_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((66 : ℕ) : ℝ) = (66 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_67 :
    ((4087/78125000 : ℚ) : ℝ) ≤ fejer 128 ((67 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((67 : ℝ) - (3 / 8 : ℝ)) ≤
        ((523137/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 67 (491/1024) (4087/78125000) (523137/10000000000)
      (498962643099/500000000000) (997925286199/1000000000000) sinIv_491_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((67 : ℕ) : ℝ) = (67 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_68 :
    ((525113/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((68 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((68 : ℝ) - (3 / 8 : ℝ)) ≤
        ((262557/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 68 (483/1024) (525113/10000000000) (262557/5000000000)
      (996044700901/1000000000000) (498022350451/500000000000) sinIv_483_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((68 : ℕ) : ℝ) = (68 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_69 :
    ((263869/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((69 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((69 : ℝ) - (3 / 8 : ℝ)) ≤
        ((527739/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 69 (475/1024) (263869/5000000000) (527739/10000000000)
      (6209775847/6250000000) (993564135521/1000000000000) sinIv_475_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((69 : ℕ) : ℝ) = (69 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_70 :
    ((33189/625000000 : ℚ) : ℝ) ≤ fejer 128 ((70 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((70 : ℝ) - (3 / 8 : ℝ)) ≤
        ((21241/400000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 70 (467/1024) (33189/625000000) (21241/400000000)
      (30952658883/31250000000) (990485084257/1000000000000) sinIv_467_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((70 : ℕ) : ℝ) = (70 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_71 :
    ((133747/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((71 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((71 : ℝ) - (3 / 8 : ℝ)) ≤
        ((534989/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 71 (459/1024) (133747/2500000000) (534989/10000000000)
      (493404700907/500000000000) (197361880363/200000000000) sinIv_459_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((71 : ℕ) : ℝ) = (71 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_72 :
    ((527/9765625 : ℚ) : ℝ) ≤ fejer 128 ((72 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((72 : ℝ) - (3 / 8 : ℝ)) ≤
        ((539649/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 72 (451/1024) (527/9765625) (539649/10000000000)
      (982539302287/1000000000000) (61408706393/62500000000) sinIv_451_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((72 : ℕ) : ℝ) = (72 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_73 :
    ((545029/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((73 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((73 : ℝ) - (3 / 8 : ℝ)) ≤
        ((54503/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 73 (443/1024) (545029/10000000000) (54503/1000000000)
      (3819052179/3906250000) (39107094313/40000000000) sinIv_443_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((73 : ℕ) : ℝ) = (73 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_74 :
    ((551157/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((74 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((74 : ℝ) - (3 / 8 : ℝ)) ≤
        ((275579/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 74 (435/1024) (551157/10000000000) (275579/5000000000)
      (486113248539/500000000000) (972226497079/1000000000000) sinIv_435_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((74 : ℕ) : ℝ) = (74 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_75 :
    ((279033/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((75 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((75 : ℝ) - (3 / 8 : ℝ)) ≤
        ((558067/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 75 (427/1024) (279033/5000000000) (558067/10000000000)
      (193238000689/200000000000) (483095001723/500000000000) sinIv_427_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((75 : ℕ) : ℝ) = (75 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_76 :
    ((565791/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((76 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((76 : ℝ) - (3 / 8 : ℝ)) ≤
        ((17681/312500000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 76 (419/1024) (565791/10000000000) (17681/312500000)
      (959571513081/1000000000000) (479785756541/500000000000) sinIv_419_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((76 : ℕ) : ℝ) = (76 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_77 :
    ((574373/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((77 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((77 : ℝ) - (3 / 8 : ℝ)) ≤
        ((287187/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 77 (411/1024) (574373/10000000000) (287187/5000000000)
      (952375012719/1000000000000) (11904687659/12500000000) sinIv_411_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((77 : ℕ) : ℝ) = (77 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_78 :
    ((291931/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((78 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((78 : ℝ) - (3 / 8 : ℝ)) ≤
        ((583863/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 78 (403/1024) (291931/5000000000) (583863/10000000000)
      (944604837261/1000000000000) (472302418631/500000000000) sinIv_403_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((78 : ℕ) : ℝ) = (78 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_79 :
    ((594309/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((79 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((79 : ℝ) - (3 / 8 : ℝ)) ≤
        ((59431/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 79 (395/1024) (594309/10000000000) (59431/1000000000)
      (93626566717/100000000000) (936265667171/1000000000000) sinIv_395_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((79 : ℕ) : ℝ) = (79 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_80 :
    ((24231/400000000 : ℚ) : ℝ) ≤ fejer 128 ((80 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((80 : ℝ) - (3 / 8 : ℝ)) ≤
        ((37861/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 80 (387/1024) (24231/400000000) (37861/625000000)
      (18547250513/20000000000) (927362525651/1000000000000) sinIv_387_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((80 : ℕ) : ℝ) = (80 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_81 :
    ((77291/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((81 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((81 : ℝ) - (3 / 8 : ℝ)) ≤
        ((618329/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 81 (379/1024) (77291/1250000000) (618329/10000000000)
      (917900775621/1000000000000) (458950387811/500000000000) sinIv_379_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((81 : ℕ) : ℝ) = (81 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_82 :
    ((126409/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((82 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((82 : ℝ) - (3 / 8 : ℝ)) ≤
        ((316023/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 82 (371/1024) (126409/2000000000) (316023/5000000000)
      (907886116487/1000000000000) (113485764561/125000000000) sinIv_371_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((82 : ℕ) : ℝ) = (82 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_83 :
    ((64701/1000000000 : ℚ) : ℝ) ≤ fejer 128 ((83 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((83 : ℝ) - (3 / 8 : ℝ)) ≤
        ((647011/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 83 (363/1024) (64701/1000000000) (647011/10000000000)
      (179464916141/200000000000) (448662290353/500000000000) sinIv_363_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((83 : ℕ) : ℝ) = (83 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_84 :
    ((663323/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((84 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((84 : ℝ) - (3 / 8 : ℝ)) ≤
        ((165831/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 84 (355/1024) (663323/10000000000) (165831/2500000000)
      (221555632537/250000000000) (886222530149/1000000000000) sinIv_355_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((84 : ℕ) : ℝ) = (84 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_85 :
    ((68109/1000000000 : ℚ) : ℝ) ≤ fejer 128 ((85 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((85 : ℝ) - (3 / 8 : ℝ)) ≤
        ((681091/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 85 (347/1024) (68109/1000000000) (681091/10000000000)
      (437293326139/500000000000) (874586652279/1000000000000) sinIv_347_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((85 : ℕ) : ℝ) = (85 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_86 :
    ((700437/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((86 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((86 : ℝ) - (3 / 8 : ℝ)) ≤
        ((350219/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 86 (339/1024) (700437/10000000000) (350219/5000000000)
      (862423956111/1000000000000) (53901497257/62500000000) sinIv_339_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((86 : ℕ) : ℝ) = (86 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_87 :
    ((1443/20000000 : ℚ) : ℝ) ≤ fejer 128 ((87 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((87 : ℝ) - (3 / 8 : ℝ)) ≤
        ((721501/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 87 (331/1024) (1443/20000000) (721501/10000000000)
      (106217721/125000000) (849741768001/1000000000000) sinIv_331_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((87 : ℕ) : ℝ) = (87 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_88 :
    ((744439/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((88 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((88 : ℝ) - (3 / 8 : ℝ)) ≤
        ((18611/250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 88 (323/1024) (744439/10000000000) (18611/250000000)
      (836547727223/1000000000000) (104568465903/125000000000) sinIv_323_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((88 : ℕ) : ℝ) = (88 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_89 :
    ((76943/1000000000 : ℚ) : ℝ) ≤ fejer 128 ((89 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((89 : ℝ) - (3 / 8 : ℝ)) ≤
        ((769431/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 89 (315/1024) (76943/1000000000) (769431/10000000000)
      (6582798251/8000000000) (6428513917/7812500000) sinIv_315_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((89 : ℕ) : ℝ) = (89 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_90 :
    ((398339/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((90 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((90 : ℝ) - (3 / 8 : ℝ)) ≤
        ((796679/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 90 (307/1024) (398339/5000000000) (796679/10000000000)
      (202164045397/250000000000) (808656181589/1000000000000) sinIv_307_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((90 : ℕ) : ℝ) = (90 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_91 :
    ((826411/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((91 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((91 : ℝ) - (3 / 8 : ℝ)) ≤
        ((206603/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 91 (299/1024) (826411/10000000000) (206603/2500000000)
      (396987738777/500000000000) (158795095511/200000000000) sinIv_299_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((91 : ℕ) : ℝ) = (91 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_92 :
    ((171779/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((92 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((92 : ℝ) - (3 / 8 : ℝ)) ≤
        ((53681/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 92 (291/1024) (171779/2000000000) (53681/625000000)
      (778816512381/1000000000000) (389408256191/500000000000) sinIv_291_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((92 : ℕ) : ℝ) = (92 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_93 :
    ((894431/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((93 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((93 : ℝ) - (3 / 8 : ℝ)) ≤
        ((27951/312500000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 93 (283/1024) (894431/10000000000) (27951/312500000)
      (763188417263/1000000000000) (47699276079/62500000000) sinIv_283_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((93 : ℕ) : ℝ) = (93 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_94 :
    ((933367/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((94 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((94 : ℝ) - (3 / 8 : ℝ)) ≤
        ((116671/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 94 (275/1024) (933367/10000000000) (116671/1250000000)
      (37355030299/50000000000) (747100605981/1000000000000) sinIv_275_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((94 : ℕ) : ℝ) = (94 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_95 :
    ((976103/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((95 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((95 : ℝ) - (3 / 8 : ℝ)) ≤
        ((122013/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 95 (267/1024) (976103/10000000000) (122013/1250000000)
      (730562769227/1000000000000) (182640692307/250000000000) sinIv_267_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((95 : ℕ) : ℝ) = (95 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
