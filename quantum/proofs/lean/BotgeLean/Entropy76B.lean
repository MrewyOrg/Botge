/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.Kernel76B

/-!
# Second slice of the `(9, 7, 6)` kernel

Entropy of residues `32` through `63` at shift `3/8` and `N = 128`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_76B_32_lo :
    (279538917/2000000000 : ℚ) < logSum 40 (1273841/9765625) ∧
      logSum 40 (1273841/9765625) < (698847293/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_32_hi :
    (349421291/2500000000 : ℚ) < logSum 40 (1273833/9765625) ∧
      logSum 40 (1273833/9765625) < (279537033/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_33_lo :
    (1885612713/10000000000 : ℚ) < logSum 40 (67129/390625) ∧
      logSum 40 (67129/390625) < (942806357/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_33_hi :
    (1885602821/10000000000 : ℚ) < logSum 40 (1678217/9765625) ∧
      logSum 40 (1678217/9765625) < (942801411/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_34_lo :
    (293768531/1250000000 : ℚ) < logSum 40 (2045321/9765625) ∧
      logSum 40 (2045321/9765625) < (2350148249/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_34_hi :
    (1175068943/5000000000 : ℚ) < logSum 40 (2045313/9765625) ∧
      logSum 40 (2045313/9765625) < (2350137887/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_35_lo :
    (698089191/2500000000 : ℚ) < logSum 40 (2379281/9765625) ∧
      logSum 40 (2379281/9765625) < (558471353/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_35_hi :
    (2792345933/10000000000 : ℚ) < logSum 40 (2379273/9765625) ∧
      logSum 40 (2379273/9765625) < (1396172967/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_36_lo :
    (8033003/25000000 : ℚ) < logSum 40 (2683681/9765625) ∧
      logSum 40 (2683681/9765625) < (3213201201/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_36_hi :
    (200824369/625000000 : ℚ) < logSum 40 (2683673/9765625) ∧
      logSum 40 (2683673/9765625) < (642637981/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_37_lo :
    (90339179/250000000 : ℚ) < logSum 40 (2961617/9765625) ∧
      logSum 40 (2961617/9765625) < (3613567161/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_37_hi :
    (1806777701/5000000000 : ℚ) < logSum 40 (2961609/9765625) ∧
      logSum 40 (2961609/9765625) < (3613555403/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_38_lo :
    (3994267231/10000000000 : ℚ) < logSum 40 (3215777/9765625) ∧
      logSum 40 (3215777/9765625) < (124820851/312500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_38_hi :
    (3994255017/10000000000 : ℚ) < logSum 40 (3215769/9765625) ∧
      logSum 40 (3215769/9765625) < (1997127509/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_39_lo :
    (2178013127/5000000000 : ℚ) < logSum 40 (3448489/9765625) ∧
      logSum 40 (3448489/9765625) < (871205251/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_39_hi :
    (435601359/1000000000 : ℚ) < logSum 40 (3448481/9765625) ∧
      logSum 40 (3448481/9765625) < (4356013591/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_40_lo :
    (4699517957/10000000000 : ℚ) < logSum 40 (3661793/9765625) ∧
      logSum 40 (3661793/9765625) < (2349758979/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_40_hi :
    (93990097/200000000 : ℚ) < logSum 40 (732357/1953125) ∧
      logSum 40 (732357/1953125) < (4699504851/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_41_lo :
    (2512677371/5000000000 : ℚ) < logSum 40 (3857473/9765625) ∧
      logSum 40 (3857473/9765625) < (5025354743/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_41_hi :
    (5025341201/10000000000 : ℚ) < logSum 40 (771493/1953125) ∧
      logSum 40 (771493/1953125) < (2512670601/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_42_lo :
    (5334113587/10000000000 : ℚ) < logSum 40 (807421/1953125) ∧
      logSum 40 (807421/1953125) < (1333528397/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_42_hi :
    (5334099621/10000000000 : ℚ) < logSum 40 (4037097/9765625) ∧
      logSum 40 (4037097/9765625) < (2667049811/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_43_lo :
    (703287969/1250000000 : ℚ) < logSum 40 (840413/1953125) ∧
      logSum 40 (840413/1953125) < (5626303753/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_43_hi :
    (5626289373/10000000000 : ℚ) < logSum 40 (4202057/9765625) ∧
      logSum 40 (4202057/9765625) < (2813144687/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_44_lo :
    (5902409869/10000000000 : ℚ) < logSum 40 (4353577/9765625) ∧
      logSum 40 (4353577/9765625) < (590240987/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_44_hi :
    (5902395087/10000000000 : ℚ) < logSum 40 (4353569/9765625) ∧
      logSum 40 (4353569/9765625) < (368899693/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_45_lo :
    (6162873119/10000000000 : ℚ) < logSum 40 (4492721/9765625) ∧
      logSum 40 (4492721/9765625) < (38517957/62500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_45_hi :
    (6162857947/10000000000 : ℚ) < logSum 40 (4492713/9765625) ∧
      logSum 40 (4492713/9765625) < (1540714487/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_46_lo :
    (6408089897/10000000000 : ℚ) < logSum 40 (4620449/9765625) ∧
      logSum 40 (4620449/9765625) < (3204044949/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_46_hi :
    (1602018587/2500000000 : ℚ) < logSum 40 (4620441/9765625) ∧
      logSum 40 (4620441/9765625) < (6408074349/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_47_lo :
    (3319215467/5000000000 : ℚ) < logSum 40 (4737609/9765625) ∧
      logSum 40 (4737609/9765625) < (1327686187/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_47_hi :
    (6638415023/10000000000 : ℚ) < logSum 40 (4737601/9765625) ∧
      logSum 40 (4737601/9765625) < (414900939/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_48_lo :
    (3427117299/5000000000 : ℚ) < logSum 40 (4844953/9765625) ∧
      logSum 40 (4844953/9765625) < (6854234599/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_48_hi :
    (342710917/500000000 : ℚ) < logSum 40 (968989/1953125) ∧
      logSum 40 (968989/1953125) < (6854218341/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_49_lo :
    (124347261/10000000000 : ℚ) < logSum 40 (120681/9765625) ∧
      logSum 40 (120681/9765625) < (62173631/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_49_hi :
    (7770667/625000000 : ℚ) < logSum 40 (24133/1953125) ∧
      logSum 40 (24133/1953125) < (124330673/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_50_lo :
    (311976309/10000000000 : ℚ) < logSum 40 (299961/9765625) ∧
      logSum 40 (299961/9765625) < (31197631/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_50_hi :
    (155979703/5000000000 : ℚ) < logSum 40 (59989/1953125) ∧
      logSum 40 (59989/1953125) < (311959407/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_51_lo :
    (9718539/200000000 : ℚ) < logSum 40 (463193/9765625) ∧
      logSum 40 (463193/9765625) < (485926951/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_51_hi :
    (1943639/40000000 : ℚ) < logSum 40 (463177/9765625) ∧
      logSum 40 (463177/9765625) < (485909751/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_52_lo :
    (646426673/10000000000 : ℚ) < logSum 40 (122261/1953125) ∧
      logSum 40 (122261/1953125) < (323213337/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_52_hi :
    (129281839/2000000000 : ℚ) < logSum 40 (611289/9765625) ∧
      logSum 40 (611289/9765625) < (161602299/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_53_lo :
    (793692449/10000000000 : ℚ) < logSum 40 (745129/9765625) ∧
      logSum 40 (745129/9765625) < (15873849/200000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_53_hi :
    (793674711/10000000000 : ℚ) < logSum 40 (745113/9765625) ∧
      logSum 40 (745113/9765625) < (99209339/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_54_lo :
    (927939191/10000000000 : ℚ) < logSum 40 (865417/9765625) ∧
      logSum 40 (865417/9765625) < (115992399/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_54_hi :
    (463960607/5000000000 : ℚ) < logSum 40 (865401/9765625) ∧
      logSum 40 (865401/9765625) < (185584243/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_55_lo :
    (524649513/5000000000 : ℚ) < logSum 40 (972777/9765625) ∧
      logSum 40 (972777/9765625) < (1049299027/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_55_hi :
    (1049280829/10000000000 : ℚ) < logSum 40 (972761/9765625) ∧
      logSum 40 (972761/9765625) < (104928083/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_56_lo :
    (1157956869/10000000000 : ℚ) < logSum 40 (1067801/9765625) ∧
      logSum 40 (1067801/9765625) < (115795687/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_56_hi :
    (578969237/5000000000 : ℚ) < logSum 40 (213557/1953125) ∧
      logSum 40 (213557/1953125) < (46317539/400000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_57_lo :
    (50161451/400000000 : ℚ) < logSum 40 (1150969/9765625) ∧
      logSum 40 (1150969/9765625) < (313509069/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_57_hi :
    (627008851/5000000000 : ℚ) < logSum 40 (1150953/9765625) ∧
      logSum 40 (1150953/9765625) < (1254017703/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_58_lo :
    (133766633/1000000000 : ℚ) < logSum 40 (1222713/9765625) ∧
      logSum 40 (1222713/9765625) < (1337666331/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_58_hi :
    (1337647601/10000000000 : ℚ) < logSum 40 (1222697/9765625) ∧
      logSum 40 (1222697/9765625) < (668823801/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_59_lo :
    (281788001/2000000000 : ℚ) < logSum 40 (256677/1953125) ∧
      logSum 40 (256677/1953125) < (704470003/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_59_hi :
    (704460571/5000000000 : ℚ) < logSum 40 (1283369/9765625) ∧
      logSum 40 (1283369/9765625) < (1408921143/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_60_lo :
    (733983123/5000000000 : ℚ) < logSum 40 (266661/1953125) ∧
      logSum 40 (266661/1953125) < (1467966247/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_60_hi :
    (1467947271/10000000000 : ℚ) < logSum 40 (1333289/9765625) ∧
      logSum 40 (1333289/9765625) < (183493409/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_61_lo :
    (757395599/5000000000 : ℚ) < logSum 40 (1372697/9765625) ∧
      logSum 40 (1372697/9765625) < (1514791199/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_61_hi :
    (302954427/2000000000 : ℚ) < logSum 40 (1372681/9765625) ∧
      logSum 40 (1372681/9765625) < (189346517/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_62_lo :
    (48421563/312500000 : ℚ) < logSum 40 (1401769/9765625) ∧
      logSum 40 (1401769/9765625) < (1549490017/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_62_hi :
    (774735443/5000000000 : ℚ) < logSum 40 (1401753/9765625) ∧
      logSum 40 (1401753/9765625) < (1549470887/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_63_lo :
    (393022213/2500000000 : ℚ) < logSum 40 (1420649/9765625) ∧
      logSum 40 (1420649/9765625) < (1572088853/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76B_63_hi :
    (1572069679/10000000000 : ℚ) < logSum 40 (1420633/9765625) ∧
      logSum 40 (1420633/9765625) < (19650871/125000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `32` through `63` at shift `3/8`, width `128`. -/
noncomputable def kernelEntropy76B : ℝ :=
  -(fejer 128 ((32 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((32 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((33 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((33 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((34 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((34 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((35 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((35 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((36 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((36 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((37 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((37 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((38 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((38 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((39 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((39 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((40 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((40 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((41 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((41 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((42 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((42 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((43 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((43 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((44 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((44 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((45 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((45 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((46 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((46 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((47 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((47 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((48 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((48 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((49 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((49 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((50 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((50 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((51 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((51 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((52 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((52 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((53 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((53 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((54 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((54 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((55 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((55 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((56 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((56 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((57 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((57 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((58 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((58 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((59 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((59 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((60 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((60 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((61 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((61 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((62 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((62 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((63 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((63 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- Residues `32` through `63` of `(9, 7, 6)`. -/
theorem entropy_nine_seven_six_b :
    (599431/20000000 : ℝ) < kernelEntropy76B ∧
      kernelEntropy76B < (74929/2500000 : ℝ) := by
  have h32 := mass_below (fejer 128 ((32 : ℝ) - (3 / 8 : ℝ)))
    (1061473/10000000000 : ℚ) (530737/5000000000 : ℚ)
    (1273841/9765625 : ℚ) (1273833/9765625 : ℚ)
    (279538917/2000000000 : ℚ) (698847293/5000000000 : ℚ)
    (349421291/2500000000 : ℚ) (279537033/2000000000 : ℚ) 13
    fejer_128_6_32.1
    fejer_128_6_32.2
    (lt_trans (by norm_num : ((530737/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_32_lo.1 logSum_76B_32_lo.2
    logSum_76B_32_hi.1 logSum_76B_32_hi.2
    (by norm_num) (by norm_num)
  have h33 := mass_below (fejer 128 ((33 : ℝ) - (3 / 8 : ℝ)))
    (40437/400000000 : ℚ) (505463/5000000000 : ℚ)
    (67129/390625 : ℚ) (1678217/9765625 : ℚ)
    (1885612713/10000000000 : ℚ) (942806357/5000000000 : ℚ)
    (1885602821/10000000000 : ℚ) (942801411/5000000000 : ℚ) 13
    fejer_128_6_33.1
    fejer_128_6_33.2
    (lt_trans (by norm_num : ((505463/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_33_lo.1 logSum_76B_33_lo.2
    logSum_76B_33_hi.1 logSum_76B_33_hi.2
    (by norm_num) (by norm_num)
  have h34 := mass_below (fejer 128 ((34 : ℝ) - (3 / 8 : ℝ)))
    (482519/5000000000 : ℚ) (965039/10000000000 : ℚ)
    (2045321/9765625 : ℚ) (2045313/9765625 : ℚ)
    (293768531/1250000000 : ℚ) (2350148249/10000000000 : ℚ)
    (1175068943/5000000000 : ℚ) (2350137887/10000000000 : ℚ) 13
    fejer_128_6_34.1
    fejer_128_6_34.2
    (lt_trans (by norm_num : ((965039/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_34_lo.1 logSum_76B_34_lo.2
    logSum_76B_34_hi.1 logSum_76B_34_hi.2
    (by norm_num) (by norm_num)
  have h35 := mass_below (fejer 128 ((35 : ℝ) - (3 / 8 : ℝ)))
    (923293/10000000000 : ℚ) (461647/5000000000 : ℚ)
    (2379281/9765625 : ℚ) (2379273/9765625 : ℚ)
    (698089191/2500000000 : ℚ) (558471353/2000000000 : ℚ)
    (2792345933/10000000000 : ℚ) (1396172967/5000000000 : ℚ) 13
    fejer_128_6_35.1
    fejer_128_6_35.2
    (lt_trans (by norm_num : ((461647/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_35_lo.1 logSum_76B_35_lo.2
    logSum_76B_35_hi.1 logSum_76B_35_hi.2
    (by norm_num) (by norm_num)
  have h36 := mass_below (fejer 128 ((36 : ℝ) - (3 / 8 : ℝ)))
    (885243/10000000000 : ℚ) (221311/2500000000 : ℚ)
    (2683681/9765625 : ℚ) (2683673/9765625 : ℚ)
    (8033003/25000000 : ℚ) (3213201201/10000000000 : ℚ)
    (200824369/625000000 : ℚ) (642637981/2000000000 : ℚ) 13
    fejer_128_6_36.1
    fejer_128_6_36.2
    (lt_trans (by norm_num : ((221311/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_36_lo.1 logSum_76B_36_lo.2
    logSum_76B_36_hi.1 logSum_76B_36_hi.2
    (by norm_num) (by norm_num)
  have h37 := mass_below (fejer 128 ((37 : ℝ) - (3 / 8 : ℝ)))
    (850501/10000000000 : ℚ) (425251/5000000000 : ℚ)
    (2961617/9765625 : ℚ) (2961609/9765625 : ℚ)
    (90339179/250000000 : ℚ) (3613567161/10000000000 : ℚ)
    (1806777701/5000000000 : ℚ) (3613555403/10000000000 : ℚ) 13
    fejer_128_6_37.1
    fejer_128_6_37.2
    (lt_trans (by norm_num : ((425251/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_37_lo.1 logSum_76B_37_lo.2
    logSum_76B_37_hi.1 logSum_76B_37_hi.2
    (by norm_num) (by norm_num)
  have h38 := mass_below (fejer 128 ((38 : ℝ) - (3 / 8 : ℝ)))
    (818731/10000000000 : ℚ) (204683/2500000000 : ℚ)
    (3215777/9765625 : ℚ) (3215769/9765625 : ℚ)
    (3994267231/10000000000 : ℚ) (124820851/312500000 : ℚ)
    (3994255017/10000000000 : ℚ) (1997127509/5000000000 : ℚ) 13
    fejer_128_6_38.1
    fejer_128_6_38.2
    (lt_trans (by norm_num : ((204683/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_38_lo.1 logSum_76B_38_lo.2
    logSum_76B_38_hi.1 logSum_76B_38_hi.2
    (by norm_num) (by norm_num)
  have h39 := mass_below (fejer 128 ((39 : ℝ) - (3 / 8 : ℝ)))
    (394821/5000000000 : ℚ) (789643/10000000000 : ℚ)
    (3448489/9765625 : ℚ) (3448481/9765625 : ℚ)
    (2178013127/5000000000 : ℚ) (871205251/2000000000 : ℚ)
    (435601359/1000000000 : ℚ) (4356013591/10000000000 : ℚ) 13
    fejer_128_6_39.1
    fejer_128_6_39.2
    (lt_trans (by norm_num : ((789643/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_39_lo.1 logSum_76B_39_lo.2
    logSum_76B_39_hi.1 logSum_76B_39_hi.2
    (by norm_num) (by norm_num)
  have h40 := mass_below (fejer 128 ((40 : ℝ) - (3 / 8 : ℝ)))
    (762979/10000000000 : ℚ) (38149/500000000 : ℚ)
    (3661793/9765625 : ℚ) (732357/1953125 : ℚ)
    (4699517957/10000000000 : ℚ) (2349758979/5000000000 : ℚ)
    (93990097/200000000 : ℚ) (4699504851/10000000000 : ℚ) 13
    fejer_128_6_40.1
    fejer_128_6_40.2
    (lt_trans (by norm_num : ((38149/500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_40_lo.1 logSum_76B_40_lo.2
    logSum_76B_40_hi.1 logSum_76B_40_hi.2
    (by norm_num) (by norm_num)
  have h41 := mass_below (fejer 128 ((41 : ℝ) - (3 / 8 : ℝ)))
    (738519/10000000000 : ℚ) (18463/250000000 : ℚ)
    (3857473/9765625 : ℚ) (771493/1953125 : ℚ)
    (2512677371/5000000000 : ℚ) (5025354743/10000000000 : ℚ)
    (5025341201/10000000000 : ℚ) (2512670601/5000000000 : ℚ) 13
    fejer_128_6_41.1
    fejer_128_6_41.2
    (lt_trans (by norm_num : ((18463/250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_41_lo.1 logSum_76B_41_lo.2
    logSum_76B_41_hi.1 logSum_76B_41_hi.2
    (by norm_num) (by norm_num)
  have h42 := mass_below (fejer 128 ((42 : ℝ) - (3 / 8 : ℝ)))
    (143213/2000000000 : ℚ) (358033/5000000000 : ℚ)
    (807421/1953125 : ℚ) (4037097/9765625 : ℚ)
    (5334113587/10000000000 : ℚ) (1333528397/2500000000 : ℚ)
    (5334099621/10000000000 : ℚ) (2667049811/5000000000 : ℚ) 13
    fejer_128_6_42.1
    fejer_128_6_42.2
    (lt_trans (by norm_num : ((358033/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_42_lo.1 logSum_76B_42_lo.2
    logSum_76B_42_hi.1 logSum_76B_42_hi.2
    (by norm_num) (by norm_num)
  have h43 := mass_below (fejer 128 ((43 : ℝ) - (3 / 8 : ℝ)))
    (139089/2000000000 : ℚ) (347723/5000000000 : ℚ)
    (840413/1953125 : ℚ) (4202057/9765625 : ℚ)
    (703287969/1250000000 : ℚ) (5626303753/10000000000 : ℚ)
    (5626289373/10000000000 : ℚ) (2813144687/5000000000 : ℚ) 13
    fejer_128_6_43.1
    fejer_128_6_43.2
    (lt_trans (by norm_num : ((347723/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_43_lo.1 logSum_76B_43_lo.2
    logSum_76B_43_hi.1 logSum_76B_43_hi.2
    (by norm_num) (by norm_num)
  have h44 := mass_below (fejer 128 ((44 : ℝ) - (3 / 8 : ℝ)))
    (338253/5000000000 : ℚ) (676507/10000000000 : ℚ)
    (4353577/9765625 : ℚ) (4353569/9765625 : ℚ)
    (5902409869/10000000000 : ℚ) (590240987/1000000000 : ℚ)
    (5902395087/10000000000 : ℚ) (368899693/625000000 : ℚ) 13
    fejer_128_6_44.1
    fejer_128_6_44.2
    (lt_trans (by norm_num : ((676507/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_44_lo.1 logSum_76B_44_lo.2
    logSum_76B_44_hi.1 logSum_76B_44_hi.2
    (by norm_num) (by norm_num)
  have h45 := mass_below (fejer 128 ((45 : ℝ) - (3 / 8 : ℝ)))
    (659113/10000000000 : ℚ) (329557/5000000000 : ℚ)
    (4492721/9765625 : ℚ) (4492713/9765625 : ℚ)
    (6162873119/10000000000 : ℚ) (38517957/62500000 : ℚ)
    (6162857947/10000000000 : ℚ) (1540714487/2500000000 : ℚ) 13
    fejer_128_6_45.1
    fejer_128_6_45.2
    (lt_trans (by norm_num : ((329557/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_45_lo.1 logSum_76B_45_lo.2
    logSum_76B_45_hi.1 logSum_76B_45_hi.2
    (by norm_num) (by norm_num)
  have h46 := mass_below (fejer 128 ((46 : ℝ) - (3 / 8 : ℝ)))
    (643147/10000000000 : ℚ) (160787/2500000000 : ℚ)
    (4620449/9765625 : ℚ) (4620441/9765625 : ℚ)
    (6408089897/10000000000 : ℚ) (3204044949/5000000000 : ℚ)
    (1602018587/2500000000 : ℚ) (6408074349/10000000000 : ℚ) 13
    fejer_128_6_46.1
    fejer_128_6_46.2
    (lt_trans (by norm_num : ((160787/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_46_lo.1 logSum_76B_46_lo.2
    logSum_76B_46_hi.1 logSum_76B_46_hi.2
    (by norm_num) (by norm_num)
  have h47 := mass_below (fejer 128 ((47 : ℝ) - (3 / 8 : ℝ)))
    (314251/5000000000 : ℚ) (628503/10000000000 : ℚ)
    (4737609/9765625 : ℚ) (4737601/9765625 : ℚ)
    (3319215467/5000000000 : ℚ) (1327686187/2000000000 : ℚ)
    (6638415023/10000000000 : ℚ) (414900939/625000000 : ℚ) 13
    fejer_128_6_47.1
    fejer_128_6_47.2
    (lt_trans (by norm_num : ((628503/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_47_lo.1 logSum_76B_47_lo.2
    logSum_76B_47_hi.1 logSum_76B_47_hi.2
    (by norm_num) (by norm_num)
  have h48 := mass_below (fejer 128 ((48 : ℝ) - (3 / 8 : ℝ)))
    (153771/2500000000 : ℚ) (123017/2000000000 : ℚ)
    (4844953/9765625 : ℚ) (968989/1953125 : ℚ)
    (3427117299/5000000000 : ℚ) (6854234599/10000000000 : ℚ)
    (342710917/500000000 : ℚ) (6854218341/10000000000 : ℚ) 13
    fejer_128_6_48.1
    fejer_128_6_48.2
    (lt_trans (by norm_num : ((123017/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_48_lo.1 logSum_76B_48_lo.2
    logSum_76B_48_hi.1 logSum_76B_48_hi.2
    (by norm_num) (by norm_num)
  have h49 := mass_below (fejer 128 ((49 : ℝ) - (3 / 8 : ℝ)))
    (602809/10000000000 : ℚ) (60281/1000000000 : ℚ)
    (120681/9765625 : ℚ) (24133/1953125 : ℚ)
    (124347261/10000000000 : ℚ) (62173631/5000000000 : ℚ)
    (7770667/625000000 : ℚ) (124330673/10000000000 : ℚ) 14
    fejer_128_6_49.1
    fejer_128_6_49.2
    (lt_trans (by norm_num : ((60281/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_49_lo.1 logSum_76B_49_lo.2
    logSum_76B_49_hi.1 logSum_76B_49_hi.2
    (by norm_num) (by norm_num)
  have h50 := mass_below (fejer 128 ((50 : ℝ) - (3 / 8 : ℝ)))
    (147901/2500000000 : ℚ) (118321/2000000000 : ℚ)
    (299961/9765625 : ℚ) (59989/1953125 : ℚ)
    (311976309/10000000000 : ℚ) (31197631/1000000000 : ℚ)
    (155979703/5000000000 : ℚ) (311959407/10000000000 : ℚ) 14
    fejer_128_6_50.1
    fejer_128_6_50.2
    (lt_trans (by norm_num : ((118321/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_50_lo.1 logSum_76B_50_lo.2
    logSum_76B_50_hi.1 logSum_76B_50_hi.2
    (by norm_num) (by norm_num)
  have h51 := mass_below (fejer 128 ((51 : ℝ) - (3 / 8 : ℝ)))
    (290701/5000000000 : ℚ) (581403/10000000000 : ℚ)
    (463193/9765625 : ℚ) (463177/9765625 : ℚ)
    (9718539/200000000 : ℚ) (485926951/10000000000 : ℚ)
    (1943639/40000000 : ℚ) (485909751/10000000000 : ℚ) 14
    fejer_128_6_51.1
    fejer_128_6_51.2
    (lt_trans (by norm_num : ((581403/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_51_lo.1 logSum_76B_51_lo.2
    logSum_76B_51_hi.1 logSum_76B_51_hi.2
    (by norm_num) (by norm_num)
  have h52 := mass_below (fejer 128 ((52 : ℝ) - (3 / 8 : ℝ)))
    (114429/2000000000 : ℚ) (286073/5000000000 : ℚ)
    (122261/1953125 : ℚ) (611289/9765625 : ℚ)
    (646426673/10000000000 : ℚ) (323213337/5000000000 : ℚ)
    (129281839/2000000000 : ℚ) (161602299/2500000000 : ℚ) 14
    fejer_128_6_52.1
    fejer_128_6_52.2
    (lt_trans (by norm_num : ((286073/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_52_lo.1 logSum_76B_52_lo.2
    logSum_76B_52_hi.1 logSum_76B_52_hi.2
    (by norm_num) (by norm_num)
  have h53 := mass_below (fejer 128 ((53 : ℝ) - (3 / 8 : ℝ)))
    (563781/10000000000 : ℚ) (281891/5000000000 : ℚ)
    (745129/9765625 : ℚ) (745113/9765625 : ℚ)
    (793692449/10000000000 : ℚ) (15873849/200000000 : ℚ)
    (793674711/10000000000 : ℚ) (99209339/1250000000 : ℚ) 14
    fejer_128_6_53.1
    fejer_128_6_53.2
    (lt_trans (by norm_num : ((281891/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_53_lo.1 logSum_76B_53_lo.2
    logSum_76B_53_hi.1 logSum_76B_53_hi.2
    (by norm_num) (by norm_num)
  have h54 := mass_below (fejer 128 ((54 : ℝ) - (3 / 8 : ℝ)))
    (556263/10000000000 : ℚ) (69533/1250000000 : ℚ)
    (865417/9765625 : ℚ) (865401/9765625 : ℚ)
    (927939191/10000000000 : ℚ) (115992399/1250000000 : ℚ)
    (463960607/5000000000 : ℚ) (185584243/2000000000 : ℚ) 14
    fejer_128_6_54.1
    fejer_128_6_54.2
    (lt_trans (by norm_num : ((69533/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_54_lo.1 logSum_76B_54_lo.2
    logSum_76B_54_hi.1 logSum_76B_54_hi.2
    (by norm_num) (by norm_num)
  have h55 := mass_below (fejer 128 ((55 : ℝ) - (3 / 8 : ℝ)))
    (549553/10000000000 : ℚ) (274777/5000000000 : ℚ)
    (972777/9765625 : ℚ) (972761/9765625 : ℚ)
    (524649513/5000000000 : ℚ) (1049299027/10000000000 : ℚ)
    (1049280829/10000000000 : ℚ) (104928083/1000000000 : ℚ) 14
    fejer_128_6_55.1
    fejer_128_6_55.2
    (lt_trans (by norm_num : ((274777/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_55_lo.1 logSum_76B_55_lo.2
    logSum_76B_55_hi.1 logSum_76B_55_hi.2
    (by norm_num) (by norm_num)
  have h56 := mass_below (fejer 128 ((56 : ℝ) - (3 / 8 : ℝ)))
    (271807/5000000000 : ℚ) (108723/2000000000 : ℚ)
    (1067801/9765625 : ℚ) (213557/1953125 : ℚ)
    (1157956869/10000000000 : ℚ) (115795687/1000000000 : ℚ)
    (578969237/5000000000 : ℚ) (46317539/400000000 : ℚ) 14
    fejer_128_6_56.1
    fejer_128_6_56.2
    (lt_trans (by norm_num : ((108723/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_56_lo.1 logSum_76B_56_lo.2
    logSum_76B_56_hi.1 logSum_76B_56_hi.2
    (by norm_num) (by norm_num)
  have h57 := mass_below (fejer 128 ((57 : ℝ) - (3 / 8 : ℝ)))
    (33651/625000000 : ℚ) (538417/10000000000 : ℚ)
    (1150969/9765625 : ℚ) (1150953/9765625 : ℚ)
    (50161451/400000000 : ℚ) (313509069/2500000000 : ℚ)
    (627008851/5000000000 : ℚ) (1254017703/10000000000 : ℚ) 14
    fejer_128_6_57.1
    fejer_128_6_57.2
    (lt_trans (by norm_num : ((538417/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_57_lo.1 logSum_76B_57_lo.2
    logSum_76B_57_hi.1 logSum_76B_57_hi.2
    (by norm_num) (by norm_num)
  have h58 := mass_below (fejer 128 ((58 : ℝ) - (3 / 8 : ℝ)))
    (133483/2500000000 : ℚ) (533933/10000000000 : ℚ)
    (1222713/9765625 : ℚ) (1222697/9765625 : ℚ)
    (133766633/1000000000 : ℚ) (1337666331/10000000000 : ℚ)
    (1337647601/10000000000 : ℚ) (668823801/5000000000 : ℚ) 14
    fejer_128_6_58.1
    fejer_128_6_58.2
    (lt_trans (by norm_num : ((533933/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_58_lo.1 logSum_76B_58_lo.2
    logSum_76B_58_hi.1 logSum_76B_58_hi.2
    (by norm_num) (by norm_num)
  have h59 := mass_below (fejer 128 ((59 : ℝ) - (3 / 8 : ℝ)))
    (26507/500000000 : ℚ) (530141/10000000000 : ℚ)
    (256677/1953125 : ℚ) (1283369/9765625 : ℚ)
    (281788001/2000000000 : ℚ) (704470003/5000000000 : ℚ)
    (704460571/5000000000 : ℚ) (1408921143/10000000000 : ℚ) 14
    fejer_128_6_59.1
    fejer_128_6_59.2
    (lt_trans (by norm_num : ((530141/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_59_lo.1 logSum_76B_59_lo.2
    logSum_76B_59_hi.1 logSum_76B_59_hi.2
    (by norm_num) (by norm_num)
  have h60 := mass_below (fejer 128 ((60 : ℝ) - (3 / 8 : ℝ)))
    (26351/500000000 : ℚ) (527021/10000000000 : ℚ)
    (266661/1953125 : ℚ) (1333289/9765625 : ℚ)
    (733983123/5000000000 : ℚ) (1467966247/10000000000 : ℚ)
    (1467947271/10000000000 : ℚ) (183493409/1250000000 : ℚ) 14
    fejer_128_6_60.1
    fejer_128_6_60.2
    (lt_trans (by norm_num : ((527021/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_60_lo.1 logSum_76B_60_lo.2
    logSum_76B_60_hi.1 logSum_76B_60_hi.2
    (by norm_num) (by norm_num)
  have h61 := mass_below (fejer 128 ((61 : ℝ) - (3 / 8 : ℝ)))
    (262279/5000000000 : ℚ) (524559/10000000000 : ℚ)
    (1372697/9765625 : ℚ) (1372681/9765625 : ℚ)
    (757395599/5000000000 : ℚ) (1514791199/10000000000 : ℚ)
    (302954427/2000000000 : ℚ) (189346517/1250000000 : ℚ) 14
    fejer_128_6_61.1
    fejer_128_6_61.2
    (lt_trans (by norm_num : ((524559/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_61_lo.1 logSum_76B_61_lo.2
    logSum_76B_61_hi.1 logSum_76B_61_hi.2
    (by norm_num) (by norm_num)
  have h62 := mass_below (fejer 128 ((62 : ℝ) - (3 / 8 : ℝ)))
    (522741/10000000000 : ℚ) (261371/5000000000 : ℚ)
    (1401769/9765625 : ℚ) (1401753/9765625 : ℚ)
    (48421563/312500000 : ℚ) (1549490017/10000000000 : ℚ)
    (774735443/5000000000 : ℚ) (1549470887/10000000000 : ℚ) 14
    fejer_128_6_62.1
    fejer_128_6_62.2
    (lt_trans (by norm_num : ((261371/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_62_lo.1 logSum_76B_62_lo.2
    logSum_76B_62_hi.1 logSum_76B_62_hi.2
    (by norm_num) (by norm_num)
  have h63 := mass_below (fejer 128 ((63 : ℝ) - (3 / 8 : ℝ)))
    (521561/10000000000 : ℚ) (260781/5000000000 : ℚ)
    (1420649/9765625 : ℚ) (1420633/9765625 : ℚ)
    (393022213/2500000000 : ℚ) (1572088853/10000000000 : ℚ)
    (1572069679/10000000000 : ℚ) (19650871/125000000 : ℚ) 14
    fejer_128_6_63.1
    fejer_128_6_63.2
    (lt_trans (by norm_num : ((260781/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76B_63_lo.1 logSum_76B_63_lo.2
    logSum_76B_63_hi.1 logSum_76B_63_hi.2
    (by norm_num) (by norm_num)
  have Hlo :=
    add_lt_add h32.1
      (add_lt_add h33.1
      (add_lt_add h34.1
      (add_lt_add h35.1
      (add_lt_add h36.1
      (add_lt_add h37.1
      (add_lt_add h38.1
      (add_lt_add h39.1
      (add_lt_add h40.1
      (add_lt_add h41.1
      (add_lt_add h42.1
      (add_lt_add h43.1
      (add_lt_add h44.1
      (add_lt_add h45.1
      (add_lt_add h46.1
      (add_lt_add h47.1
      (add_lt_add h48.1
      (add_lt_add h49.1
      (add_lt_add h50.1
      (add_lt_add h51.1
      (add_lt_add h52.1
      (add_lt_add h53.1
      (add_lt_add h54.1
      (add_lt_add h55.1
      (add_lt_add h56.1
      (add_lt_add h57.1
      (add_lt_add h58.1
      (add_lt_add h59.1
      (add_lt_add h60.1
      (add_lt_add h61.1
      (add_lt_add h62.1
        h63.1))))))))))))))))))))))))))))))
  have Hhi :=
    add_lt_add h32.2
      (add_lt_add h33.2
      (add_lt_add h34.2
      (add_lt_add h35.2
      (add_lt_add h36.2
      (add_lt_add h37.2
      (add_lt_add h38.2
      (add_lt_add h39.2
      (add_lt_add h40.2
      (add_lt_add h41.2
      (add_lt_add h42.2
      (add_lt_add h43.2
      (add_lt_add h44.2
      (add_lt_add h45.2
      (add_lt_add h46.2
      (add_lt_add h47.2
      (add_lt_add h48.2
      (add_lt_add h49.2
      (add_lt_add h50.2
      (add_lt_add h51.2
      (add_lt_add h52.2
      (add_lt_add h53.2
      (add_lt_add h54.2
      (add_lt_add h55.2
      (add_lt_add h56.2
      (add_lt_add h57.2
      (add_lt_add h58.2
      (add_lt_add h59.2
      (add_lt_add h60.2
      (add_lt_add h61.2
      (add_lt_add h62.2
        h63.2))))))))))))))))))))))))))))))
  have hprinted_lo : (599431/20000000 : ℝ) <
      -((1061473/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((279538917/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((40437/400000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1885612713/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((482519/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((293768531/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((923293/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((698089191/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((885243/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((8033003/25000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((850501/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((90339179/250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((818731/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3994267231/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((394821/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2178013127/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((762979/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((4699517957/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((738519/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2512677371/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((143213/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((5334113587/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((139089/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((703287969/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((338253/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((5902409869/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((659113/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6162873119/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((643147/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6408089897/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((314251/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3319215467/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((153771/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3427117299/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((602809/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((124347261/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((147901/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((311976309/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((290701/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((9718539/200000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((114429/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((646426673/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((563781/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((793692449/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((556263/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((927939191/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((549553/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((524649513/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((271807/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1157956869/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((33651/625000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((50161451/400000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((133483/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((133766633/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((26507/500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((281788001/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((26351/500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((733983123/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((262279/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((757395599/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((522741/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((48421563/312500000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((521561/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((393022213/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((530737/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((279537033/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((505463/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((942801411/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((965039/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2350137887/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((461647/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1396172967/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((221311/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((642637981/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((425251/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3613555403/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((204683/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1997127509/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((789643/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((4356013591/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((38149/500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((4699504851/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((18463/250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2512670601/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((358033/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2667049811/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((347723/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2813144687/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((676507/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((368899693/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((329557/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1540714487/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((160787/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6408074349/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((628503/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((414900939/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((123017/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6854218341/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((60281/1000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((124330673/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((118321/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((311959407/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((581403/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((485909751/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((286073/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((161602299/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((281891/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((99209339/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((69533/1250000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((185584243/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((274777/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((104928083/1000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((108723/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((46317539/400000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((538417/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1254017703/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((533933/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((668823801/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((530141/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1408921143/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((527021/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((183493409/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((524559/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((189346517/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((261371/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1549470887/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((260781/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((19650871/125000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (74929/2500000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (599431/20000000 : ℝ) < kernelEntropy76B := by
    unfold kernelEntropy76B
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy76B < (74929/2500000 : ℝ) := by
    unfold kernelEntropy76B
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

end

end BotgeLean
