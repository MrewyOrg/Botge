/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Kernel73C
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
public import BotgeLean.Angles10
public import BotgeLean.Angles12

/-!
# Fejér weights for residues `96` through `125` at width 7

Shift `3/10`, `N = 128`. Every residue folds through `1`. Residues
`126` and `127` are already in `KernelW7_1`.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_128_3_96 :
    ((393683/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((96 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((96 : ℝ) - (3 / 10 : ℝ)) ≤
        ((787367/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 96 (323/1280) (393683/5000000000) (787367/10000000000)
      (44518379353/62500000000) (712294069649/1000000000000) sinIv_323_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((96 : ℕ) : ℝ) = (96 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_97 :
    ((103423/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((97 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((97 : ℝ) - (3 / 10 : ℝ)) ≤
        ((165477/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 97 (313/1280) (103423/1250000000) (165477/2000000000)
      (5558836113/8000000000) (347427257063/500000000000) sinIv_313_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((97 : ℕ) : ℝ) = (97 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_98 :
    ((87161/1000000000 : ℚ) : ℝ) ≤ fejer 128 ((98 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((98 : ℝ) - (3 / 10 : ℝ)) ≤
        ((871611/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 98 (303/1280) (87161/1000000000) (871611/10000000000)
      (27079856169/40000000000) (338498202113/500000000000) sinIv_303_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((98 : ℕ) : ℝ) = (98 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_99 :
    ((460309/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((99 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((99 : ℝ) - (3 / 10 : ℝ)) ≤
        ((920619/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 99 (293/1280) (460309/5000000000) (920619/10000000000)
      (329365248503/500000000000) (658730497007/1000000000000) sinIv_293_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((99 : ℕ) : ℝ) = (99 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_100 :
    ((975087/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((100 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((100 : ℝ) - (3 / 10 : ℝ)) ≤
        ((60943/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 100 (283/1280) (975087/10000000000) (60943/625000000)
      (640067795167/1000000000000) (20002118599/31250000000) sinIv_283_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((100 : ℕ) : ℝ) = (100 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_101 :
    ((1035821/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((101 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((101 : ℝ) - (3 / 10 : ℝ)) ≤
        ((517911/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 101 (273/1280) (1035821/10000000000) (517911/5000000000)
      (621019540421/1000000000000) (310509770211/500000000000) sinIv_273_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((101 : ℕ) : ℝ) = (101 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_102 :
    ((1103783/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((102 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((102 : ℝ) - (3 / 10 : ℝ)) ≤
        ((137973/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 102 (263/1280) (1103783/10000000000) (137973/1250000000)
      (300798603363/500000000000) (601597206727/1000000000000) sinIv_263_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((102 : ℕ) : ℝ) = (102 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_103 :
    ((36879/312500000 : ℚ) : ℝ) ≤ fejer 128 ((103 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((103 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1180129/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 103 (253/1280) (36879/312500000) (1180129/10000000000)
      (581812493369/1000000000000) (58181249337/100000000000) sinIv_253_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((103 : ℕ) : ℝ) = (103 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_104 :
    ((79141/625000000 : ℚ) : ℝ) ≤ fejer 128 ((104 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((104 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1266257/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 104 (243/1280) (79141/625000000) (1266257/10000000000)
      (561677317921/1000000000000) (280838658961/500000000000) sinIv_243_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((104 : ℕ) : ℝ) = (104 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_105 :
    ((42621/312500000 : ℚ) : ℝ) ≤ fejer 128 ((105 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((105 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1363873/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 105 (233/1280) (42621/312500000) (1363873/10000000000)
      (27060190453/50000000000) (541203809061/1000000000000) sinIv_233_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((105 : ℕ) : ℝ) = (105 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_106 :
    ((1475073/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((106 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((106 : ℝ) - (3 / 10 : ℝ)) ≤
        ((737537/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 106 (223/1280) (1475073/10000000000) (737537/5000000000)
      (520404299261/1000000000000) (260202149631/500000000000) sinIv_223_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((106 : ℕ) : ℝ) = (106 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_107 :
    ((80123/500000000 : ℚ) : ℝ) ≤ fejer 128 ((107 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((107 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1602461/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 107 (213/1280) (80123/500000000) (1602461/10000000000)
      (499291317371/1000000000000) (124822829343/250000000000) sinIv_213_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((107 : ℕ) : ℝ) = (107 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_108 :
    ((174929/1000000000 : ℚ) : ℝ) ≤ fejer 128 ((108 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((108 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1749291/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 108 (203/1280) (174929/1000000000) (1749291/10000000000)
      (477877581061/1000000000000) (238938790531/500000000000) sinIv_203_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((108 : ℕ) : ℝ) = (108 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_109 :
    ((1919687/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((109 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((109 : ℝ) - (3 / 10 : ℝ)) ≤
        ((239961/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 109 (193/1280) (1919687/10000000000) (239961/1250000000)
      (91235197833/200000000000) (228087994583/500000000000) sinIv_193_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((109 : ℕ) : ℝ) = (109 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_110 :
    ((2118929/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((110 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((110 : ℝ) - (3 / 10 : ℝ)) ≤
        ((211893/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 110 (183/1280) (2118929/10000000000) (211893/1000000000)
      (434199613911/1000000000000) (54274951739/125000000000) sinIv_183_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((110 : ℕ) : ℝ) = (110 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_111 :
    ((470773/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((111 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((111 : ℝ) - (3 / 10 : ℝ)) ≤
        ((1176933/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 111 (173/1280) (470773/2000000000) (1176933/5000000000)
      (82392338609/200000000000) (205980846523/500000000000) sinIv_173_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((111 : ℕ) : ℝ) = (111 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_112 :
    ((658377/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((112 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((112 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2633509/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 112 (163/1280) (658377/2500000000) (2633509/10000000000)
      (19473781093/50000000000) (389475621861/1000000000000) sinIv_163_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((112 : ℕ) : ℝ) = (112 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_113 :
    ((296991/1000000000 : ℚ) : ℝ) ≤ fejer 128 ((113 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((113 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2969911/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 113 (153/1280) (296991/1000000000) (2969911/10000000000)
      (366754945123/1000000000000) (91688736281/250000000000) sinIv_153_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((113 : ℕ) : ℝ) = (113 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_114 :
    ((84487/250000000 : ℚ) : ℝ) ≤ fejer 128 ((114 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((114 : ℝ) - (3 / 10 : ℝ)) ≤
        ((3379481/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 114 (143/1280) (84487/250000000) (3379481/10000000000)
      (171906674461/500000000000) (343813348923/1000000000000) sinIv_143_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((114 : ℕ) : ℝ) = (114 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_115 :
    ((3885019/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((115 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((115 : ℝ) - (3 / 10 : ℝ)) ≤
        ((194251/500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 115 (133/1280) (3885019/10000000000) (194251/500000000)
      (64132930483/200000000000) (2505192597/7812500000) sinIv_133_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((115 : ℕ) : ℝ) = (115 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_116 :
    ((1129741/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((116 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((116 : ℝ) - (3 / 10 : ℝ)) ≤
        ((903793/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 116 (123/1280) (1129741/2500000000) (903793/2000000000)
      (37165349939/125000000000) (297322799513/1000000000000) sinIv_123_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((116 : ℕ) : ℝ) = (116 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_117 :
    ((1332179/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((117 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((117 : ℝ) - (3 / 10 : ℝ)) ≤
        ((5328717/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 117 (113/1280) (1332179/2500000000) (5328717/10000000000)
      (273801850471/1000000000000) (34225231309/125000000000) sinIv_113_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((117 : ℕ) : ℝ) = (117 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_118 :
    ((3192879/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((118 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((118 : ℝ) - (3 / 10 : ℝ)) ≤
        ((6385759/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 118 (103/1280) (3192879/5000000000) (6385759/10000000000)
      (50023194687/200000000000) (62528993359/250000000000) sinIv_103_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((118 : ℕ) : ℝ) = (118 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_119 :
    ((3900993/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((119 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((119 : ℝ) - (3 / 10 : ℝ)) ≤
        ((7801987/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 119 (93/1280) (3900993/5000000000) (7801987/10000000000)
      (14142464743/62500000000) (226279435889/1000000000000) sinIv_93_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((119 : ℕ) : ℝ) = (119 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_120 :
    ((9760571/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((120 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((120 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2440143/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 120 (83/1280) (9760571/10000000000) (2440143/2500000000)
      (202306596071/1000000000000) (25288324509/125000000000) sinIv_83_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((120 : ℕ) : ℝ) = (120 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_121 :
    ((125783/100000000 : ℚ) : ℝ) ≤ fejer 128 ((121 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((121 : ℝ) - (3 / 10 : ℝ)) ≤
        ((12578301/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 121 (73/1280) (125783/100000000) (12578301/10000000000)
      (44552973581/250000000000) (7128475773/40000000000) sinIv_73_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((121 : ℕ) : ℝ) = (121 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_122 :
    ((16842183/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((122 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((122 : ℝ) - (3 / 10 : ℝ)) ≤
        ((2105273/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 122 (63/1280) (16842183/10000000000) (2105273/1250000000)
      (154009844397/1000000000000) (77004922199/500000000000) sinIv_63_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((122 : ℕ) : ℝ) = (122 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_123 :
    ((11870931/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((123 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((123 : ℝ) - (3 / 10 : ℝ)) ≤
        ((23741863/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 123 (53/1280) (11870931/5000000000) (23741863/10000000000)
      (129715024697/1000000000000) (64857512349/500000000000) sinIv_53_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((123 : ℕ) : ℝ) = (123 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_124 :
    ((35999101/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((124 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((124 : ℝ) - (3 / 10 : ℝ)) ≤
        ((17999551/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 124 (43/1280) (35999101/10000000000) (17999551/5000000000)
      (52671034759/500000000000) (105342069519/1000000000000) sinIv_43_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((124 : ℕ) : ℝ) = (124 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_125 :
    ((3051459/500000000 : ℚ) : ℝ) ≤ fejer 128 ((125 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((125 : ℝ) - (3 / 10 : ℝ)) ≤
        ((61029181/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_reflect 125 (33/1280) (3051459/500000000) (61029181/10000000000)
      (40452830107/500000000000) (16181132043/200000000000) sinIv_33_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((125 : ℕ) : ℝ) = (125 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
