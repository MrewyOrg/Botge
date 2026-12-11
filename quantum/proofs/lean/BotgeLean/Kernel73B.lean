/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Kernel73Lo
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
# Fejér weights for residues `32` through `63` at width 7

Shift `3/10`, `N = 128`. Every residue is still below half a turn, so
each bound goes through `fejer128_at`.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_128_3_32 :
    ((810901/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((32 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((32 : ℝ) - (3 / 10 : ℝ)) ≤
        ((405451/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 32 (317/1280) (810901/10000000000) (405451/5000000000)
      (175470289213/250000000000) (701881156853/1000000000000) sinIv_317_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((32 : ℕ) : ℝ) = (32 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_33 :
    ((96553/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((33 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((33 : ℝ) - (3 / 10 : ℝ)) ≤
        ((30897/400000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 33 (327/1280) (96553/1250000000) (30897/400000000)
      (719150334909/1000000000000) (71915033491/100000000000) sinIv_327_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((33 : ℕ) : ℝ) = (33 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_34 :
    ((737489/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((34 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((34 : ℝ) - (3 / 10 : ℝ)) ≤
        ((73749/1000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 34 (337/1280) (737489/10000000000) (73749/1000000000)
      (367993161847/500000000000) (147197264739/200000000000) sinIv_337_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((34 : ℕ) : ℝ) = (34 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_35 :
    ((705703/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((35 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((35 : ℝ) - (3 / 10 : ℝ)) ≤
        ((88213/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 35 (347/1280) (705703/10000000000) (88213/1250000000)
      (752378981839/1000000000000) (9404737273/12500000000) sinIv_347_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((35 : ℕ) : ℝ) = (35 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_36 :
    ((27069/400000000 : ℚ) : ℝ) ≤ fejer 128 ((36 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((36 : ℝ) - (3 / 10 : ℝ)) ≤
        ((338363/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 36 (357/1280) (27069/400000000) (338363/5000000000)
      (384159217509/500000000000) (768318435019/1000000000000) sinIv_357_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((36 : ℕ) : ℝ) = (36 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_37 :
    ((81283/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((37 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((37 : ℝ) - (3 / 10 : ℝ)) ≤
        ((130053/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 37 (367/1280) (81283/1250000000) (130053/2000000000)
      (391897540951/500000000000) (783795081903/1000000000000) sinIv_367_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((37 : ℕ) : ℝ) = (37 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_38 :
    ((125213/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((38 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((38 : ℝ) - (3 / 10 : ℝ)) ≤
        ((313033/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 38 (377/1280) (125213/2000000000) (313033/5000000000)
      (12481243749/15625000000) (798799599937/1000000000000) sinIv_377_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((38 : ℕ) : ℝ) = (38 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_39 :
    ((120781/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((39 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((39 : ℝ) - (3 / 10 : ℝ)) ≤
        ((301953/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 39 (387/1280) (120781/2000000000) (301953/5000000000)
      (10166536887/12500000000) (813322950961/1000000000000) sinIv_387_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((39 : ℕ) : ℝ) = (39 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_40 :
    ((583593/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((40 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((40 : ℝ) - (3 / 10 : ℝ)) ≤
        ((291797/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 40 (397/1280) (583593/10000000000) (291797/5000000000)
      (16547127733/20000000000) (827356386651/1000000000000) sinIv_397_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((40 : ℕ) : ℝ) = (40 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_41 :
    ((564957/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((41 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((41 : ℝ) - (3 / 10 : ℝ)) ≤
        ((282479/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 41 (407/1280) (564957/10000000000) (282479/5000000000)
      (84089145379/100000000000) (840891453791/1000000000000) sinIv_407_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((41 : ℕ) : ℝ) = (41 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_42 :
    ((547849/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((42 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((42 : ℝ) - (3 / 10 : ℝ)) ≤
        ((10957/200000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 42 (417/1280) (547849/10000000000) (10957/200000000)
      (426959999681/500000000000) (853919999363/1000000000000) sinIv_417_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((42 : ℕ) : ℝ) = (42 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_43 :
    ((532137/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((43 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((43 : ℝ) - (3 / 10 : ℝ)) ≤
        ((266069/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 43 (427/1280) (532137/10000000000) (266069/5000000000)
      (173286835091/200000000000) (27076067983/31250000000) sinIv_427_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((43 : ℕ) : ℝ) = (43 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_44 :
    ((517707/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((44 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((44 : ℝ) - (3 / 10 : ℝ)) ≤
        ((129427/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 44 (437/1280) (517707/10000000000) (129427/2500000000)
      (219606611/250000000) (878426444001/1000000000000) sinIv_437_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((44 : ℕ) : ℝ) = (44 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_45 :
    ((100891/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((45 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((45 : ℝ) - (3 / 10 : ℝ)) ≤
        ((63057/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 45 (447/1280) (100891/2000000000) (63057/1250000000)
      (889889581301/1000000000000) (444944790651/500000000000) sinIv_447_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((45 : ℕ) : ℝ) = (45 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_46 :
    ((492291/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((46 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((46 : ℝ) - (3 / 10 : ℝ)) ≤
        ((123073/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 46 (457/1280) (492291/10000000000) (123073/2500000000)
      (900816682393/1000000000000) (450408341197/500000000000) sinIv_457_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((46 : ℕ) : ℝ) = (46 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_47 :
    ((240567/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((47 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((47 : ℝ) - (3 / 10 : ℝ)) ≤
        ((96227/2000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 47 (467/1280) (240567/5000000000) (96227/2000000000)
      (2278002913/2500000000) (911201165201/1000000000000) sinIv_467_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((47 : ℕ) : ℝ) = (47 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_48 :
    ((470913/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((48 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((48 : ℝ) - (3 / 10 : ℝ)) ≤
        ((235457/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 48 (477/1280) (470913/10000000000) (235457/5000000000)
      (921036774497/1000000000000) (460518387249/500000000000) sinIv_477_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((48 : ℕ) : ℝ) = (48 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_49 :
    ((92313/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((49 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((49 : ℝ) - (3 / 10 : ℝ)) ≤
        ((230783/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 49 (487/1280) (92313/2000000000) (230783/5000000000)
      (11628969821/12500000000) (930317585681/1000000000000) sinIv_487_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((49 : ℕ) : ℝ) = (49 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_50 :
    ((56629/1250000000 : ℚ) : ℝ) ≤ fejer 128 ((50 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((50 : ℝ) - (3 / 10 : ℝ)) ≤
        ((453033/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 50 (497/1280) (56629/1250000000) (453033/10000000000)
      (939038008337/1000000000000) (469519004169/500000000000) sinIv_497_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((50 : ℕ) : ℝ) = (50 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_51 :
    ((89053/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((51 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((51 : ℝ) - (3 / 10 : ℝ)) ≤
        ((222633/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 51 (507/1280) (89053/2000000000) (222633/5000000000)
      (947192789611/1000000000000) (236798197403/250000000000) sinIv_507_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((51 : ℕ) : ℝ) = (51 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_52 :
    ((438219/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((52 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((52 : ℝ) - (3 / 10 : ℝ)) ≤
        ((21911/500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 52 (517/1280) (438219/10000000000) (21911/500000000)
      (477388508683/500000000000) (954777017367/1000000000000) sinIv_517_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((52 : ℕ) : ℝ) = (52 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_53 :
    ((86371/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((53 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((53 : ℝ) - (3 / 10 : ℝ)) ≤
        ((26991/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 53 (527/1280) (86371/2000000000) (26991/625000000)
      (480893061573/500000000000) (961786123147/1000000000000) sinIv_527_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((53 : ℕ) : ℝ) = (53 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_54 :
    ((213069/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((54 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((54 : ℝ) - (3 / 10 : ℝ)) ≤
        ((426139/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 54 (537/1280) (213069/5000000000) (426139/10000000000)
      (96821588493/100000000000) (968215884931/1000000000000) sinIv_537_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((54 : ℕ) : ℝ) = (54 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_55 :
    ((210519/5000000000 : ℚ) : ℝ) ≤ fejer 128 ((55 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((55 : ℝ) - (3 / 10 : ℝ)) ≤
        ((421039/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 55 (547/1280) (210519/5000000000) (421039/10000000000)
      (974062429669/1000000000000) (97406242967/100000000000) sinIv_547_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((55 : ℕ) : ℝ) = (55 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_56 :
    ((416527/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((56 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((56 : ℝ) - (3 / 10 : ℝ)) ≤
        ((26033/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 56 (557/1280) (416527/10000000000) (26033/625000000)
      (979322235623/1000000000000) (122415279453/125000000000) sinIv_557_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((56 : ℕ) : ℝ) = (56 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_57 :
    ((412583/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((57 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((57 : ℝ) - (3 / 10 : ℝ)) ≤
        ((51573/1250000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 57 (567/1280) (412583/10000000000) (51573/1250000000)
      (983992134481/1000000000000) (491996067241/500000000000) sinIv_567_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((57 : ℕ) : ℝ) = (57 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_58 :
    ((81837/2000000000 : ℚ) : ℝ) ≤ fejer 128 ((58 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((58 : ℝ) - (3 / 10 : ℝ)) ≤
        ((204593/5000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 58 (577/1280) (81837/2000000000) (204593/5000000000)
      (988069313271/1000000000000) (123508664159/125000000000) sinIv_577_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((58 : ℕ) : ℝ) = (58 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_59 :
    ((101579/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((59 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((59 : ℝ) - (3 / 10 : ℝ)) ≤
        ((406317/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 59 (587/1280) (101579/2500000000) (406317/10000000000)
      (991551316053/1000000000000) (495775658027/500000000000) sinIv_587_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((59 : ℕ) : ℝ) = (59 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_60 :
    ((403963/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((60 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((60 : ℝ) - (3 / 10 : ℝ)) ≤
        ((100991/2500000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 60 (597/1280) (403963/10000000000) (100991/2500000000)
      (994436045399/1000000000000) (4972180227/5000000000) sinIv_597_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((60 : ℕ) : ℝ) = (60 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_61 :
    ((6283/156250000 : ℚ) : ℝ) ≤ fejer 128 ((61 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((61 : ℝ) - (3 / 10 : ℝ)) ≤
        ((402113/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 61 (607/1280) (6283/156250000) (402113/10000000000)
      (199344352731/200000000000) (124590220457/125000000000) sinIv_607_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((61 : ℕ) : ℝ) = (61 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_62 :
    ((100189/2500000000 : ℚ) : ℝ) ≤ fejer 128 ((62 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((62 : ℝ) - (3 / 10 : ℝ)) ≤
        ((400757/10000000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 62 (617/1280) (100189/2500000000) (400757/10000000000)
      (998407093991/1000000000000) (124800886749/125000000000) sinIv_617_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((62 : ℕ) : ℝ) = (62 : ℝ) := by norm_num
  rw [hd] at h
  exact h

theorem fejer_128_3_63 :
    ((399887/10000000000 : ℚ) : ℝ) ≤ fejer 128 ((63 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((63 : ℝ) - (3 / 10 : ℝ)) ≤
        ((24993/625000000 : ℚ) : ℝ) := by
  have h :=
    fejer128_at 63 (627/1280) (399887/10000000000) (24993/625000000)
      (499745510613/500000000000) (999491021227/1000000000000) sinIv_627_1280
      (by norm_num [angleErr, unitRem])
      (by norm_num [angleErr, unitRem])
      (by norm_num)
      (by norm_num [angleErr, unitRem])
  have hd : ((63 : ℕ) : ℝ) = (63 : ℝ) := by norm_num
  rw [hd] at h
  exact h

end

end BotgeLean
