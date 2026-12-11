/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Kernel76C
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
public import BotgeLean.Angles15

/-!
# Fejér weights for residues `96` through `124` at width 7, level 6

Shift `3/8`, `N = 128`. Every residue folds through `1`. Residues
`125` through `127` are already in `KernelW7_2`.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_128_6_96 :
    ((1023103/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((96 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((96 : ℝ) - (3 / 8 : ℝ)) ≤
        ((7993/78125000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 96 (259/1024) (1023103/10000000000) (7993/78125000)
      (35679243439/50000000000) (713584868781/1000000000000) sinIv_259_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((96 : ℕ) : ℝ) = (96 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_97 :
    ((1074907/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((97 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((97 : ℝ) - (3 / 8 : ℝ)) ≤
        ((268727/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 97 (251/1024) (1074907/10000000000) (268727/2500000000)
      (696177131491/1000000000000) (174044282873/250000000000) sinIv_251_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((97 : ℕ) : ℝ) = (97 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_98 :
    ((1132147/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((98 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((98 : ℝ) - (3 / 8 : ℝ)) ≤
        ((283037/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 98 (243/1024) (1132147/10000000000) (283037/2500000000)
      (678350043129/1000000000000) (67835004313/100000000000) sinIv_243_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((98 : ℕ) : ℝ) = (98 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_99 :
    ((597781/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((99 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((99 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1195563/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 99 (235/1024) (597781/5000000000) (1195563/10000000000)
      (660114342067/1000000000000) (165028585517/250000000000) sinIv_235_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((99 : ℕ) : ℝ) = (99 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_100 :
    ((1266027/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((100 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((100 : ℝ) - (3 / 8 : ℝ)) ≤
        ((316507/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 100 (227/1024) (1266027/10000000000) (316507/2500000000)
      (80185126601/125000000000) (641481012809/1000000000000) sinIv_227_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((100 : ℕ) : ℝ) = (100 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_101 :
    ((672289/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((101 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((101 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1344579/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 101 (219/1024) (672289/5000000000) (1344579/10000000000)
      (311230639687/500000000000) (995938047/1600000000) sinIv_219_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((101 : ℕ) : ℝ) = (101 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_102 :
    ((358113/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((102 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((102 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1432453/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 102 (211/1024) (358113/2500000000) (1432453/10000000000)
      (30153329927/50000000000) (603066598541/1000000000000) sinIv_211_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((102 : ℕ) : ℝ) = (102 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_103 :
    ((5981/39062500 : ℚ) : ℝ) ≤ fejer 128 ((103 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((103 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1531137/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 103 (203/1024) (5981/39062500) (1531137/10000000000)
      (583308652937/1000000000000) (291654326469/500000000000) sinIv_203_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((103 : ℕ) : ℝ) = (103 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_104 :
    ((410607/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((104 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((104 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1642429/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 104 (195/1024) (410607/2500000000) (1642429/10000000000)
      (563199344013/1000000000000) (281599672007/500000000000) sinIv_195_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((104 : ℕ) : ℝ) = (104 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_105 :
    ((1768519/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((105 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((105 : ℝ) - (3 / 8 : ℝ)) ≤
        ((44213/250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 105 (187/1024) (1768519/10000000000) (44213/250000000)
      (16960962027/31250000000) (108550156973/200000000000) sinIv_187_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((105 : ℕ) : ℝ) = (105 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_106 :
    ((1912101/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((106 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((106 : ℝ) - (3 / 8 : ℝ)) ≤
        ((956051/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 106 (179/1024) (1912101/10000000000) (956051/5000000000)
      (521975292937/1000000000000) (260987646469/500000000000) sinIv_179_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((106 : ℕ) : ℝ) = (106 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_107 :
    ((207651/1000000000 : ℚ) : ℝ) ≤ fejer 128 ((107 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((107 : ℝ) - (3 / 8 : ℝ)) ≤
        ((2076511/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 107 (171/1024) (207651/1000000000) (2076511/10000000000)
      (500885382611/1000000000000) (125221345653/250000000000) sinIv_171_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((107 : ℕ) : ℝ) = (107 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_108 :
    ((2265921/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((108 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((108 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1132961/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 108 (163/1024) (2265921/10000000000) (1132961/5000000000)
      (23974687883/50000000000) (479493757661/1000000000000) sinIv_163_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((108 : ℕ) : ℝ) = (108 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_109 :
    ((497123/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((109 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((109 : ℝ) - (3 / 8 : ℝ)) ≤
        ((155351/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 109 (155/1024) (497123/2000000000) (155351/625000000)
      (228906651799/500000000000) (457813303599/1000000000000) sinIv_155_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((109 : ℕ) : ℝ) = (109 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_110 :
    ((2742347/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((110 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((110 : ℝ) - (3 / 8 : ℝ)) ≤
        ((685587/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 110 (147/1024) (2742347/10000000000) (685587/2500000000)
      (217928539961/500000000000) (435857079923/1000000000000) sinIv_147_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((110 : ℕ) : ℝ) = (110 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_111 :
    ((3044873/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((111 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((111 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1522437/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 111 (139/1024) (3044873/10000000000) (1522437/5000000000)
      (206819156119/500000000000) (413638312239/1000000000000) sinIv_139_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((111 : ℕ) : ℝ) = (111 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_112 :
    ((3404699/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((112 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((112 : ℝ) - (3 / 8 : ℝ)) ≤
        ((34047/100000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 112 (131/1024) (3404699/10000000000) (34047/100000000)
      (195585192151/500000000000) (391170384303/1000000000000) sinIv_131_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((112 : ℕ) : ℝ) = (112 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_113 :
    ((767439/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((113 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((113 : ℝ) - (3 / 8 : ℝ)) ≤
        ((959299/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 113 (123/1024) (767439/2000000000) (959299/2500000000)
      (368466829953/1000000000000) (184233414977/500000000000) sinIv_123_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((113 : ℕ) : ℝ) = (113 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_114 :
    ((545407/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((114 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((114 : ℝ) - (3 / 8 : ℝ)) ≤
        ((4363257/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 114 (115/1024) (545407/1250000000) (4363257/10000000000)
      (345541324963/1000000000000) (86385331241/250000000000) sinIv_115_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((114 : ℕ) : ℝ) = (114 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_115 :
    ((156621/312500000 : ℚ) : ℝ) ≤ fejer 128 ((115 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((115 : ℝ) - (3 / 8 : ℝ)) ≤
        ((5011873/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 115 (107/1024) (156621/312500000) (5011873/10000000000)
      (322407678801/1000000000000) (161203839401/500000000000) sinIv_107_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((115 : ℕ) : ℝ) = (115 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_116 :
    ((5824203/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((116 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((116 : ℝ) - (3 / 8 : ℝ)) ≤
        ((1456051/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 116 (99/1024) (5824203/10000000000) (1456051/2500000000)
      (74769956577/250000000000) (299079826309/1000000000000) sinIv_99_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((116 : ℕ) : ℝ) = (116 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_117 :
    ((6860269/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((117 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((117 : ℝ) - (3 / 8 : ℝ)) ≤
        ((686027/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 117 (91/1024) (6860269/10000000000) (686027/1000000000)
      (27557181931/100000000000) (275571819311/1000000000000) sinIv_91_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((117 : ℕ) : ℝ) = (117 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_118 :
    ((1642071/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((118 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((118 : ℝ) - (3 / 8 : ℝ)) ≤
        ((2052589/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 118 (83/1024) (1642071/2000000000) (2052589/2500000000)
      (125948909077/500000000000) (50379563631/200000000000) sinIv_83_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((118 : ℕ) : ℝ) = (118 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_119 :
    ((5007679/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((119 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((119 : ℝ) - (3 / 8 : ℝ)) ≤
        ((10015359/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 119 (75/1024) (5007679/5000000000) (10015359/10000000000)
      (22807208317/100000000000) (228072083171/1000000000000) sinIv_75_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((119 : ℕ) : ℝ) = (119 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_120 :
    ((12505083/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((120 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((120 : ℝ) - (3 / 8 : ℝ)) ≤
        ((3126271/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 120 (67/1024) (12505083/10000000000) (3126271/2500000000)
      (51027241523/250000000000) (204108966093/1000000000000) sinIv_67_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((120 : ℕ) : ℝ) = (120 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_121 :
    ((16075157/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((121 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((121 : ℝ) - (3 / 8 : ℝ)) ≤
        ((8037579/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 121 (59/1024) (16075157/10000000000) (8037579/5000000000)
      (36004580281/200000000000) (90011450703/500000000000) sinIv_59_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((121 : ℕ) : ℝ) = (121 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_122 :
    ((21454457/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((122 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((122 : ℝ) - (3 / 8 : ℝ)) ≤
        ((10727229/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 122 (51/1024) (21454457/10000000000) (10727229/5000000000)
      (77914198827/500000000000) (31165679531/200000000000) sinIv_51_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((122 : ℕ) : ℝ) = (122 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_123 :
    ((30108899/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((123 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((123 : ℝ) - (3 / 8 : ℝ)) ≤
        ((301089/100000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 123 (43/1024) (30108899/10000000000) (301089/100000000)
      (65770014351/500000000000) (131540028703/1000000000000) sinIv_43_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((123 : ℕ) : ℝ) = (123 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_124 :
    ((5669629/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((124 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((124 : ℝ) - (3 / 8 : ℝ)) ≤
        ((45357033/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_reflect 124 (35/1024) (5669629/1250000000) (45357033/10000000000)
      (26793106239/250000000000) (107172424957/1000000000000) sinIv_35_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((124 : ℕ) : ℝ) = (124 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
