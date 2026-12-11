/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Kernel76Lo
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
# Fejér weights for residues `32` through `63` at width 7, level 6

Shift `3/8`, `N = 128`. Every residue is still below half a turn, so
each bound goes through `fejer128_6_at`.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_128_6_32 :
    ((1061473/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((32 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((32 : ℝ) - (3 / 8 : ℝ)) ≤
        ((530737/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 32 (253/1024) (1061473/10000000000) (530737/5000000000)
      (700568793943/1000000000000) (87571099243/125000000000) sinIv_253_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((32 : ℕ) : ℝ) = (32 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_33 :
    ((40437/400000000 : ℚ) : ℝ) ≤ fejer 128 ((33 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((33 : ℝ) - (3 / 8 : ℝ)) ≤
        ((505463/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 33 (261/1024) (40437/400000000) (505463/5000000000)
      (143574009011/200000000000) (5608359727/7812500000) sinIv_261_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((33 : ℕ) : ℝ) = (33 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_34 :
    ((482519/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((34 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((34 : ℝ) - (3 / 8 : ℝ)) ≤
        ((965039/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 34 (269/1024) (482519/5000000000) (965039/10000000000)
      (146947775619/200000000000) (45921179881/62500000000) sinIv_269_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((34 : ℕ) : ℝ) = (34 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_35 :
    ((923293/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((35 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((35 : ℝ) - (3 / 8 : ℝ)) ≤
        ((461647/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 35 (277/1024) (923293/10000000000) (461647/5000000000)
      (751165131909/1000000000000) (75116513191/100000000000) sinIv_277_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((35 : ℕ) : ℝ) = (35 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_36 :
    ((885243/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((36 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((36 : ℝ) - (3 / 8 : ℝ)) ≤
        ((221311/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 36 (285/1024) (885243/10000000000) (221311/2500000000)
      (153427782387/200000000000) (11986545499/15625000000) sinIv_285_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((36 : ℕ) : ℝ) = (36 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_37 :
    ((850501/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((37 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((37 : ℝ) - (3 / 8 : ℝ)) ≤
        ((425251/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 37 (293/1024) (850501/10000000000) (425251/5000000000)
      (391325298083/500000000000) (782650596167/1000000000000) sinIv_293_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((37 : ℕ) : ℝ) = (37 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_38 :
    ((818731/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((38 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((38 : ℝ) - (3 / 8 : ℝ)) ≤
        ((204683/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 38 (301/1024) (818731/10000000000) (204683/2500000000)
      (797690840943/1000000000000) (49855677559/62500000000) sinIv_301_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((38 : ℕ) : ℝ) = (38 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_39 :
    ((394821/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((39 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((39 : ℝ) - (3 / 8 : ℝ)) ≤
        ((789643/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 39 (309/1024) (394821/5000000000) (789643/10000000000)
      (162450117317/200000000000) (406125293293/500000000000) sinIv_309_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((39 : ℕ) : ℝ) = (39 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_40 :
    ((762979/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((40 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((40 : ℝ) - (3 / 8 : ℝ)) ≤
        ((38149/500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 40 (317/1024) (762979/10000000000) (38149/500000000)
      (165264212569/200000000000) (413160531423/500000000000) sinIv_317_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((40 : ℕ) : ℝ) = (40 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_41 :
    ((738519/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((41 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((41 : ℝ) - (3 / 8 : ℝ)) ≤
        ((18463/250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 41 (325/1024) (738519/10000000000) (18463/250000000)
      (167978758839/200000000000) (209973448549/250000000000) sinIv_325_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((41 : ℕ) : ℝ) = (41 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_42 :
    ((143213/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((42 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((42 : ℝ) - (3 / 8 : ℝ)) ≤
        ((358033/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 42 (333/1024) (143213/2000000000) (358033/5000000000)
      (85296060493/100000000000) (852960604931/1000000000000) sinIv_333_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((42 : ℕ) : ℝ) = (42 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_43 :
    ((139089/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((43 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((43 : ℝ) - (3 / 8 : ℝ)) ≤
        ((347723/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 43 (341/1024) (139089/2000000000) (347723/5000000000)
      (86551362409/100000000000) (865513624091/1000000000000) sinIv_341_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((43 : ℕ) : ℝ) = (43 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_44 :
    ((338253/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((44 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((44 : ℝ) - (3 / 8 : ℝ)) ≤
        ((676507/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 44 (349/1024) (338253/5000000000) (676507/10000000000)
      (877545290207/1000000000000) (27423290319/31250000000) sinIv_349_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((44 : ℕ) : ℝ) = (44 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_45 :
    ((659113/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((45 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((45 : ℝ) - (3 / 8 : ℝ)) ≤
        ((329557/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 45 (357/1024) (659113/10000000000) (329557/5000000000)
      (444524177927/500000000000) (177809671171/200000000000) sinIv_357_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((45 : ℕ) : ℝ) = (45 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_46 :
    ((643147/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((46 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((46 : ℝ) - (3 / 8 : ℝ)) ≤
        ((160787/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 46 (365/1024) (643147/10000000000) (160787/2500000000)
      (56250993251/62500000000) (900015892017/1000000000000) sinIv_365_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((46 : ℕ) : ℝ) = (46 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_47 :
    ((314251/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((47 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((47 : ℝ) - (3 / 8 : ℝ)) ≤
        ((628503/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 47 (373/1024) (314251/5000000000) (628503/10000000000)
      (455220646129/500000000000) (910441292259/1000000000000) sinIv_373_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((47 : ℕ) : ℝ) = (47 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_48 :
    ((153771/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((48 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((48 : ℝ) - (3 / 8 : ℝ)) ≤
        ((123017/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 48 (381/1024) (153771/2500000000) (123017/2000000000)
      (920318276709/1000000000000) (92031827671/100000000000) sinIv_381_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((48 : ℕ) : ℝ) = (48 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_49 :
    ((602809/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((49 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((49 : ℝ) - (3 / 8 : ℝ)) ≤
        ((60281/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 49 (389/1024) (602809/10000000000) (60281/1000000000)
      (929640895843/1000000000000) (232410223961/250000000000) sinIv_389_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((49 : ℕ) : ℝ) = (49 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_50 :
    ((147901/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((50 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((50 : ℝ) - (3 / 8 : ℝ)) ≤
        ((118321/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 50 (397/1024) (147901/2500000000) (118321/2000000000)
      (938403534063/1000000000000) (58650220879/62500000000) sinIv_397_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((50 : ℕ) : ℝ) = (50 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_51 :
    ((290701/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((51 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((51 : ℝ) - (3 / 8 : ℝ)) ≤
        ((581403/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 51 (405/1024) (290701/5000000000) (581403/10000000000)
      (946600913083/1000000000000) (236650228271/250000000000) sinIv_405_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((51 : ℕ) : ℝ) = (51 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_52 :
    ((114429/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((52 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((52 : ℝ) - (3 / 8 : ℝ)) ≤
        ((286073/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 52 (413/1024) (114429/2000000000) (286073/5000000000)
      (954228095109/1000000000000) (95422809511/100000000000) sinIv_413_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((52 : ℕ) : ℝ) = (52 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_53 :
    ((563781/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((53 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((53 : ℝ) - (3 / 8 : ℝ)) ≤
        ((281891/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 53 (421/1024) (563781/10000000000) (281891/5000000000)
      (961280485811/1000000000000) (240320121453/250000000000) sinIv_421_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((53 : ℕ) : ℝ) = (53 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_54 :
    ((556263/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((54 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((54 : ℝ) - (3 / 8 : ℝ)) ≤
        ((69533/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 54 (429/1024) (556263/10000000000) (69533/1250000000)
      (967753837093/1000000000000) (483876918547/500000000000) sinIv_429_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((54 : ℕ) : ℝ) = (54 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_55 :
    ((549553/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((55 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((55 : ℝ) - (3 / 8 : ℝ)) ≤
        ((274777/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 55 (437/1024) (549553/10000000000) (274777/5000000000)
      (19472884993/20000000000) (973644249651/1000000000000) sinIv_437_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((55 : ℕ) : ℝ) = (55 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_56 :
    ((271807/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((56 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((56 : ℝ) - (3 / 8 : ℝ)) ≤
        ((108723/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 56 (445/1024) (271807/5000000000) (108723/2000000000)
      (978948175319/1000000000000) (24473704383/25000000000) sinIv_445_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((56 : ℕ) : ℝ) = (56 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_57 :
    ((33651/625000000 : ℚ) : ℝ) ≤ fejer 128 ((57 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((57 : ℝ) - (3 / 8 : ℝ)) ≤
        ((538417/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 57 (453/1024) (33651/625000000) (538417/10000000000)
      (983662419211/1000000000000) (245915604803/250000000000) sinIv_453_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((57 : ℕ) : ℝ) = (57 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_58 :
    ((133483/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((58 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((58 : ℝ) - (3 / 8 : ℝ)) ≤
        ((533933/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 58 (461/1024) (133483/2500000000) (533933/10000000000)
      (246946035411/250000000000) (197556828329/200000000000) sinIv_461_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((58 : ℕ) : ℝ) = (58 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_59 :
    ((26507/500000000 : ℚ) : ℝ) ≤ fejer 128 ((59 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((59 : ℝ) - (3 / 8 : ℝ)) ≤
        ((530141/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 59 (469/1024) (26507/500000000) (530141/10000000000)
      (495655429923/500000000000) (991310859847/1000000000000) sinIv_469_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((59 : ℕ) : ℝ) = (59 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_60 :
    ((26351/500000000 : ℚ) : ℝ) ≤ fejer 128 ((60 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((60 : ℝ) - (3 / 8 : ℝ)) ≤
        ((527021/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 60 (477/1024) (26351/500000000) (527021/10000000000)
      (994240449453/1000000000000) (497120224727/500000000000) sinIv_477_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((60 : ℕ) : ℝ) = (60 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_61 :
    ((262279/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((61 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((61 : ℝ) - (3 / 8 : ℝ)) ≤
        ((524559/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 61 (485/1024) (262279/5000000000) (524559/10000000000)
      (99657114579/100000000000) (996571145791/1000000000000) sinIv_485_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((61 : ℕ) : ℝ) = (61 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_62 :
    ((522741/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((62 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((62 : ℝ) - (3 / 8 : ℝ)) ≤
        ((261371/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 62 (493/1024) (522741/10000000000) (261371/5000000000)
      (998301544933/1000000000000) (499150772467/500000000000) sinIv_493_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((62 : ℕ) : ℝ) = (62 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_6_63 :
    ((521561/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((63 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((63 : ℝ) - (3 / 8 : ℝ)) ≤
        ((260781/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_6_at 63 (501/1024) (521561/10000000000) (260781/5000000000)
      (199886120911/200000000000) (249857651139/250000000000) sinIv_501_1024
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((63 : ℕ) : ℝ) = (63 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
