/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.Kernel73Lo
public import BotgeLean.KernelW7_0
public import BotgeLean.KernelW7_1

/-!
# First slice of the `(9, 7, 3)` kernel

Entropy of residues `0` through `31` at shift `3/10` and `N = 128`.
The four-digit rounding bin sits about `1.3e-5` above the true kernel
entropy, which is too tight for a grouped bound on the far residues.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_73L_0_lo :
    (381708503/1250000000 : ℚ) < logSum 40 (2631469547/10000000000) ∧
      logSum 40 (2631469547/10000000000) < (122146721/400000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_0_hi :
    (3053668019/10000000000 : ℚ) < logSum 40 (2631469543/10000000000) ∧
      logSum 40 (2631469543/10000000000) < (152683401/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_1_lo :
    (6135878423/10000000000 : ℚ) < logSum 40 (573243869/1250000000) ∧
      logSum 40 (573243869/1250000000) < (766984803/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_1_hi :
    (383492401/625000000 : ℚ) < logSum 40 (1146487737/2500000000) ∧
      logSum 40 (1146487737/2500000000) < (6135878417/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_2_lo :
    (3082707437/10000000000 : ℚ) < logSum 40 (41450567/156250000) ∧
      logSum 40 (41450567/156250000) < (1541353719/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_2_hi :
    (1541353697/5000000000 : ℚ) < logSum 40 (82901133/312500000) ∧
      logSum 40 (82901133/312500000) < (616541479/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_3_lo :
    (1348717317/2500000000 : ℚ) < logSum 40 (8143607/19531250) ∧
      logSum 40 (8143607/19531250) < (5394869269/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_3_hi :
    (2697434579/5000000000 : ℚ) < logSum 40 (13029771/31250000) ∧
      logSum 40 (13029771/31250000) < (5394869159/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_4_lo :
    (4752162029/10000000000 : ℚ) < logSum 40 (29550733/78125000) ∧
      logSum 40 (29550733/78125000) < (475216203/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_4_hi :
    (4752161823/10000000000 : ℚ) < logSum 40 (7387683/19531250) ∧
      logSum 40 (7387683/19531250) < (148505057/312500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_5_lo :
    (2588404681/10000000000 : ℚ) < logSum 40 (8908353/39062500) ∧
      logSum 40 (8908353/39062500) < (1294202341/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_5_hi :
    (51768087/200000000 : ℚ) < logSum 40 (2227088/9765625) ∧
      logSum 40 (2227088/9765625) < (2588404351/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_6_lo :
    (3212786251/5000000000 : ℚ) < logSum 40 (3703549/7812500) ∧
      logSum 40 (3703549/7812500) < (6425572503/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_6_hi :
    (401598251/625000000 : ℚ) < logSum 40 (4629436/9765625) ∧
      logSum 40 (4629436/9765625) < (6425572017/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_7_lo :
    (2701990001/10000000000 : ℚ) < logSum 40 (4624461/19531250) ∧
      logSum 40 (4624461/19531250) < (1350995001/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_7_hi :
    (270198933/1000000000 : ℚ) < logSum 40 (462446/1953125) ∧
      logSum 40 (462446/1953125) < (2701989331/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_8_lo :
    (272763549/500000000 : ℚ) < logSum 40 (8212183/19531250) ∧
      logSum 40 (8212183/19531250) < (5455270981/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_8_hi :
    (5455270097/10000000000 : ℚ) < logSum 40 (4106091/9765625) ∧
      logSum 40 (4106091/9765625) < (2727635049/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_9_lo :
    (116604051/1250000000 : ℚ) < logSum 40 (869771/9765625) ∧
      logSum 40 (869771/9765625) < (932832409/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_9_hi :
    (233207821/2500000000 : ℚ) < logSum 40 (173954/1953125) ∧
      logSum 40 (173954/1953125) < (186566257/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_10_lo :
    (3071816539/10000000000 : ℚ) < logSum 40 (2582842/9765625) ∧
      logSum 40 (2582842/9765625) < (153590827/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_10_hi :
    (3071815147/10000000000 : ℚ) < logSum 40 (2582841/9765625) ∧
      logSum 40 (2582841/9765625) < (767953787/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_11_lo :
    (249651909/500000000 : ℚ) < logSum 40 (3838349/9765625) ∧
      logSum 40 (3838349/9765625) < (4993038181/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_11_hi :
    (4993036493/10000000000 : ℚ) < logSum 40 (3838348/9765625) ∧
      logSum 40 (3838348/9765625) < (2496518247/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_12_lo :
    (1683683537/2500000000 : ℚ) < logSum 40 (4785798/9765625) ∧
      logSum 40 (4785798/9765625) < (6734734149/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_12_hi :
    (336736607/500000000 : ℚ) < logSum 40 (4785797/9765625) ∧
      logSum 40 (4785797/9765625) < (6734732141/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_13_lo :
    (697116507/5000000000 : ℚ) < logSum 40 (1270901/9765625) ∧
      logSum 40 (1270901/9765625) < (278846603/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_13_hi :
    (69711533/500000000 : ℚ) < logSum 40 (1270899/9765625) ∧
      logSum 40 (1270899/9765625) < (1394230661/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_14_lo :
    (714181283/2500000000 : ℚ) < logSum 40 (2426673/9765625) ∧
      logSum 40 (2426673/9765625) < (2856725133/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_14_hi :
    (2856722407/10000000000 : ℚ) < logSum 40 (2426671/9765625) ∧
      logSum 40 (2426671/9765625) < (357090301/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_15_lo :
    (526033091/1250000000 : ℚ) < logSum 40 (3354453/9765625) ∧
      logSum 40 (3354453/9765625) < (4208264729/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_15_hi :
    (526032701/1250000000 : ℚ) < logSum 40 (3354451/9765625) ∧
      logSum 40 (3354451/9765625) < (4208261609/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_16_lo :
    (2731456611/5000000000 : ℚ) < logSum 40 (822083/1953125) ∧
      logSum 40 (822083/1953125) < (5462913223/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_16_hi :
    (1092581937/2000000000 : ℚ) < logSum 40 (4110413/9765625) ∧
      logSum 40 (4110413/9765625) < (2731454843/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_17_lo :
    (3316058161/5000000000 : ℚ) < logSum 40 (4734433/9765625) ∧
      logSum 40 (4734433/9765625) < (6632116323/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_17_hi :
    (3316056173/5000000000 : ℚ) < logSum 40 (4734431/9765625) ∧
      logSum 40 (4734431/9765625) < (6632112347/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_18_lo :
    (396926043/5000000000 : ℚ) < logSum 40 (745273/9765625) ∧
      logSum 40 (745273/9765625) < (793852087/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_18_hi :
    (198461913/2500000000 : ℚ) < logSum 40 (745269/9765625) ∧
      logSum 40 (745269/9765625) < (793847653/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_19_lo :
    (1818951107/10000000000 : ℚ) < logSum 40 (1624133/9765625) ∧
      logSum 40 (1624133/9765625) < (454737777/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_19_hi :
    (909473097/5000000000 : ℚ) < logSum 40 (1624129/9765625) ∧
      logSum 40 (1624129/9765625) < (363789239/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_20_lo :
    (2782581333/10000000000 : ℚ) < logSum 40 (2372057/9765625) ∧
      logSum 40 (2372057/9765625) < (1391290667/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_20_hi :
    (2782575923/10000000000 : ℚ) < logSum 40 (2372053/9765625) ∧
      logSum 40 (2372053/9765625) < (695643981/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_21_lo :
    (1845199401/5000000000 : ℚ) < logSum 40 (3013693/9765625) ∧
      logSum 40 (3013693/9765625) < (3690398803/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_21_hi :
    (1845196439/5000000000 : ℚ) < logSum 40 (3013689/9765625) ∧
      logSum 40 (3013689/9765625) < (3690392879/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_22_lo :
    (4547251631/10000000000 : ℚ) < logSum 40 (3568141/9765625) ∧
      logSum 40 (3568141/9765625) < (284203227/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_22_hi :
    (4547245177/10000000000 : ℚ) < logSum 40 (3568137/9765625) ∧
      logSum 40 (3568137/9765625) < (2273622589/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_23_lo :
    (5357329751/10000000000 : ℚ) < logSum 40 (4050389/9765625) ∧
      logSum 40 (4050389/9765625) < (669666219/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_23_hi :
    (10463521/19531250 : ℚ) < logSum 40 (810077/1953125) ∧
      logSum 40 (810077/1953125) < (5357322753/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_24_lo :
    (3062144817/5000000000 : ℚ) < logSum 40 (4472337/9765625) ∧
      logSum 40 (4472337/9765625) < (1224857927/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_24_hi :
    (3062141039/5000000000 : ℚ) < logSum 40 (4472333/9765625) ∧
      logSum 40 (4472333/9765625) < (6124282079/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_25_lo :
    (685130047/1000000000 : ℚ) < logSum 40 (4843509/9765625) ∧
      logSum 40 (4843509/9765625) < (6851300471/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_25_hi :
    (6851292343/10000000000 : ℚ) < logSum 40 (968701/1953125) ∧
      logSum 40 (968701/1953125) < (856411543/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_26_lo :
    (121940563/2000000000 : ℚ) < logSum 40 (4621/78125) ∧
      logSum 40 (4621/78125) < (19053213/312500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_26_hi :
    (152423527/2500000000 : ℚ) < logSum 40 (577617/9765625) ∧
      logSum 40 (577617/9765625) < (609694109/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_27_lo :
    (1264916683/10000000000 : ℚ) < logSum 40 (1160337/9765625) ∧
      logSum 40 (1160337/9765625) < (316229171/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_27_hi :
    (632453693/5000000000 : ℚ) < logSum 40 (1160329/9765625) ∧
      logSum 40 (1160329/9765625) < (1264907387/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_28_lo :
    (1887660553/10000000000 : ℚ) < logSum 40 (1679881/9765625) ∧
      logSum 40 (1679881/9765625) < (943830277/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_28_hi :
    (1887650659/10000000000 : ℚ) < logSum 40 (1679873/9765625) ∧
      logSum 40 (1679873/9765625) < (94382533/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_29_lo :
    (2479914143/10000000000 : ℚ) < logSum 40 (2144857/9765625) ∧
      logSum 40 (2144857/9765625) < (77497317/312500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_29_hi :
    (495980729/2000000000 : ℚ) < logSum 40 (2144849/9765625) ∧
      logSum 40 (2144849/9765625) < (1239951823/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_30_lo :
    (1521715973/5000000000 : ℚ) < logSum 40 (102497/390625) ∧
      logSum 40 (102497/390625) < (3043431947/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_30_hi :
    (76085521/250000000 : ℚ) < logSum 40 (2562417/9765625) ∧
      logSum 40 (2562417/9765625) < (3043420841/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_31_lo :
    (447471711/1250000000 : ℚ) < logSum 40 (587717/1953125) ∧
      logSum 40 (587717/1953125) < (3579773689/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73L_31_hi :
    (357976197/1000000000 : ℚ) < logSum 40 (2938577/9765625) ∧
      logSum 40 (2938577/9765625) < (3579761971/10000000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `0` through `31` at shift `3/10`, width `128`. -/
noncomputable def kernelEntropy73Low : ℝ :=
  -(fejer 128 ((0 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((0 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((1 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((1 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((2 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((2 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((3 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((3 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((4 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((4 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((5 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((5 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((6 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((6 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((7 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((7 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((8 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((8 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((9 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((9 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((10 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((10 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((11 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((11 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((12 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((12 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((13 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((13 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((14 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((14 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((15 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((15 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((16 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((16 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((17 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((17 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((18 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((18 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((19 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((19 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((20 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((20 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((21 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((21 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((22 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((22 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((23 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((23 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((24 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((24 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((25 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((25 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((26 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((26 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((27 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((27 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((28 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((28 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((29 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((29 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((30 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((30 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((31 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((31 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- Residues `0` through `31` of `(9, 7, 3)`. -/
theorem entropy_nine_seven_three_low :
    (107986327/100000000 : ℝ) < kernelEntropy73Low ∧
      kernelEntropy73Low < (107986331/100000000 : ℝ) := by
  have h0 := mass_above (fejer 128 ((0 : ℝ) - (3 / 10 : ℝ)))
    (7368530453/10000000000 : ℚ) (7368530457/10000000000 : ℚ)
    (2631469547/10000000000 : ℚ) (2631469543/10000000000 : ℚ)
    (381708503/1250000000 : ℚ) (122146721/400000000 : ℚ)
    (3053668019/10000000000 : ℚ) (152683401/500000000 : ℚ) 0
    (of_real_le fejer_128_3_0.1 (by norm_num))
    (of_real_ge fejer_128_3_0.2 (by norm_num))
    (by
      have hhalf : Real.exp (-1) < (1 / 2 : ℝ) := by
        rw [Real.exp_neg]
        have hmul : (Real.exp 1)⁻¹ * 2 < 1 := by
          rw [inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
          exact Real.exp_one_gt_two
        have hinv : (Real.exp 1)⁻¹ < 1 * (2 : ℝ)⁻¹ :=
          (lt_mul_inv_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
        simpa using hinv
      have hlo : (1 / 2 : ℝ) < (7368530453/10000000000 : ℚ) := by norm_num
      exact lt_trans hhalf hlo)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_0_lo.1 logSum_73L_0_lo.2
    logSum_73L_0_hi.1 logSum_73L_0_hi.2
    (by norm_num) (by norm_num)
    (by norm_num)
  have h1 := mass_below (fejer 128 ((1 : ℝ) - (3 / 10 : ℝ)))
    (676756131/5000000000 : ℚ) (1353512263/10000000000 : ℚ)
    (573243869/1250000000 : ℚ) (1146487737/2500000000 : ℚ)
    (6135878423/10000000000 : ℚ) (766984803/1250000000 : ℚ)
    (383492401/625000000 : ℚ) (6135878417/10000000000 : ℚ) 2
    (of_real_le fejer_128_3_1.1 (by norm_num))
    (of_real_ge fejer_128_3_1.2 (by norm_num))
    (lt_trans (by norm_num : ((1353512263/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_1_lo.1 logSum_73L_1_lo.2
    logSum_73L_1_hi.1 logSum_73L_1_hi.2
    (by norm_num) (by norm_num)
  have h2 := mass_below (fejer 128 ((2 : ℝ) - (3 / 10 : ℝ)))
    (114799433/5000000000 : ℚ) (229598867/10000000000 : ℚ)
    (41450567/156250000 : ℚ) (82901133/312500000 : ℚ)
    (3082707437/10000000000 : ℚ) (1541353719/5000000000 : ℚ)
    (1541353697/5000000000 : ℚ) (616541479/2000000000 : ℚ) 5
    (of_real_le fejer_128_3_2.1 (by norm_num))
    (of_real_ge fejer_128_3_2.2 (by norm_num))
    (lt_trans (by norm_num : ((229598867/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_2_lo.1 logSum_73L_2_lo.2
    logSum_73L_2_hi.1 logSum_73L_2_hi.2
    (by norm_num) (by norm_num)
  have h3 := mass_below (fejer 128 ((3 : ℝ) - (3 / 10 : ℝ)))
    (11387643/1250000000 : ℚ) (18220229/2000000000 : ℚ)
    (8143607/19531250 : ℚ) (13029771/31250000 : ℚ)
    (1348717317/2500000000 : ℚ) (5394869269/10000000000 : ℚ)
    (2697434579/5000000000 : ℚ) (5394869159/10000000000 : ℚ) 6
    fejer_128_3_3.1
    fejer_128_3_3.2
    (lt_trans (by norm_num : ((18220229/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_3_lo.1 logSum_73L_3_lo.2
    logSum_73L_3_hi.1 logSum_73L_3_hi.2
    (by norm_num) (by norm_num)
  have h4 := mass_below (fejer 128 ((4 : ℝ) - (3 / 10 : ℝ)))
    (48574267/10000000000 : ℚ) (12143567/2500000000 : ℚ)
    (29550733/78125000 : ℚ) (7387683/19531250 : ℚ)
    (4752162029/10000000000 : ℚ) (475216203/1000000000 : ℚ)
    (4752161823/10000000000 : ℚ) (148505057/312500000 : ℚ) 7
    fejer_128_3_4.1
    fejer_128_3_4.2
    (lt_trans (by norm_num : ((12143567/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_4_lo.1 logSum_73L_4_lo.2
    logSum_73L_4_hi.1 logSum_73L_4_hi.2
    (by norm_num) (by norm_num)
  have h5 := mass_below (fejer 128 ((5 : ℝ) - (3 / 10 : ℝ)))
    (30154147/10000000000 : ℚ) (7538537/2500000000 : ℚ)
    (8908353/39062500 : ℚ) (2227088/9765625 : ℚ)
    (2588404681/10000000000 : ℚ) (1294202341/5000000000 : ℚ)
    (51768087/200000000 : ℚ) (2588404351/10000000000 : ℚ) 8
    fejer_128_3_5.1
    fejer_128_3_5.2
    (lt_trans (by norm_num : ((7538537/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_5_lo.1 logSum_73L_5_lo.2
    logSum_73L_5_hi.1 logSum_73L_5_hi.2
    (by norm_num) (by norm_num)
  have h6 := mass_below (fejer 128 ((6 : ℝ) - (3 / 10 : ℝ)))
    (4108951/2000000000 : ℚ) (5136189/2500000000 : ℚ)
    (3703549/7812500 : ℚ) (4629436/9765625 : ℚ)
    (3212786251/5000000000 : ℚ) (6425572503/10000000000 : ℚ)
    (401598251/625000000 : ℚ) (6425572017/10000000000 : ℚ) 8
    fejer_128_3_6.1
    fejer_128_3_6.2
    (lt_trans (by norm_num : ((5136189/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_6_lo.1 logSum_73L_6_lo.2
    logSum_73L_6_hi.1 logSum_73L_6_hi.2
    (by norm_num) (by norm_num)
  have h7 := mass_below (fejer 128 ((7 : ℝ) - (3 / 10 : ℝ)))
    (14906789/10000000000 : ℚ) (1490679/1000000000 : ℚ)
    (4624461/19531250 : ℚ) (462446/1953125 : ℚ)
    (2701990001/10000000000 : ℚ) (1350995001/5000000000 : ℚ)
    (270198933/1000000000 : ℚ) (2701989331/10000000000 : ℚ) 9
    fejer_128_3_7.1
    fejer_128_3_7.2
    (lt_trans (by norm_num : ((1490679/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_7_lo.1 logSum_73L_7_lo.2
    logSum_73L_7_hi.1 logSum_73L_7_hi.2
    (by norm_num) (by norm_num)
  have h8 := mass_below (fejer 128 ((8 : ℝ) - (3 / 10 : ℝ)))
    (11319067/10000000000 : ℚ) (2829767/2500000000 : ℚ)
    (8212183/19531250 : ℚ) (4106091/9765625 : ℚ)
    (272763549/500000000 : ℚ) (5455270981/10000000000 : ℚ)
    (5455270097/10000000000 : ℚ) (2727635049/5000000000 : ℚ) 9
    fejer_128_3_8.1
    fejer_128_3_8.2
    (lt_trans (by norm_num : ((2829767/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_8_lo.1 logSum_73L_8_lo.2
    logSum_73L_8_hi.1 logSum_73L_8_hi.2
    (by norm_num) (by norm_num)
  have h9 := mass_below (fejer 128 ((9 : ℝ) - (3 / 10 : ℝ)))
    (4447927/5000000000 : ℚ) (1779171/2000000000 : ℚ)
    (869771/9765625 : ℚ) (173954/1953125 : ℚ)
    (116604051/1250000000 : ℚ) (932832409/10000000000 : ℚ)
    (233207821/2500000000 : ℚ) (186566257/2000000000 : ℚ) 10
    fejer_128_3_9.1
    fejer_128_3_9.2
    (lt_trans (by norm_num : ((1779171/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_9_lo.1 logSum_73L_9_lo.2
    logSum_73L_9_hi.1 logSum_73L_9_hi.2
    (by norm_num) (by norm_num)
  have h10 := mass_below (fejer 128 ((10 : ℝ) - (3 / 10 : ℝ)))
    (7182783/10000000000 : ℚ) (112231/156250000 : ℚ)
    (2582842/9765625 : ℚ) (2582841/9765625 : ℚ)
    (3071816539/10000000000 : ℚ) (153590827/500000000 : ℚ)
    (3071815147/10000000000 : ℚ) (767953787/2500000000 : ℚ) 10
    fejer_128_3_10.1
    fejer_128_3_10.2
    (lt_trans (by norm_num : ((112231/156250000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_10_lo.1 logSum_73L_10_lo.2
    logSum_73L_10_hi.1 logSum_73L_10_hi.2
    (by norm_num) (by norm_num)
  have h11 := mass_below (fejer 128 ((11 : ℝ) - (3 / 10 : ℝ)))
    (1481819/2500000000 : ℚ) (5927277/10000000000 : ℚ)
    (3838349/9765625 : ℚ) (3838348/9765625 : ℚ)
    (249651909/500000000 : ℚ) (4993038181/10000000000 : ℚ)
    (4993036493/10000000000 : ℚ) (2496518247/5000000000 : ℚ) 10
    fejer_128_3_11.1
    fejer_128_3_11.2
    (lt_trans (by norm_num : ((5927277/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_11_lo.1 logSum_73L_11_lo.2
    logSum_73L_11_hi.1 logSum_73L_11_hi.2
    (by norm_num) (by norm_num)
  have h12 := mass_below (fejer 128 ((12 : ℝ) - (3 / 10 : ℝ)))
    (4979827/10000000000 : ℚ) (1244957/2500000000 : ℚ)
    (4785798/9765625 : ℚ) (4785797/9765625 : ℚ)
    (1683683537/2500000000 : ℚ) (6734734149/10000000000 : ℚ)
    (336736607/500000000 : ℚ) (6734732141/10000000000 : ℚ) 10
    fejer_128_3_12.1
    fejer_128_3_12.2
    (lt_trans (by norm_num : ((1244957/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_12_lo.1 logSum_73L_12_lo.2
    logSum_73L_12_hi.1 logSum_73L_12_hi.2
    (by norm_num) (by norm_num)
  have h13 := mass_below (fejer 128 ((13 : ℝ) - (3 / 10 : ℝ)))
    (2123681/5000000000 : ℚ) (4247363/10000000000 : ℚ)
    (1270901/9765625 : ℚ) (1270899/9765625 : ℚ)
    (697116507/5000000000 : ℚ) (278846603/2000000000 : ℚ)
    (69711533/500000000 : ℚ) (1394230661/10000000000 : ℚ) 11
    fejer_128_3_13.1
    fejer_128_3_13.2
    (lt_trans (by norm_num : ((4247363/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_13_lo.1 logSum_73L_13_lo.2
    logSum_73L_13_hi.1 logSum_73L_13_hi.2
    (by norm_num) (by norm_num)
  have h14 := mass_below (fejer 128 ((14 : ℝ) - (3 / 10 : ℝ)))
    (917369/2500000000 : ℚ) (3669477/10000000000 : ℚ)
    (2426673/9765625 : ℚ) (2426671/9765625 : ℚ)
    (714181283/2500000000 : ℚ) (2856725133/10000000000 : ℚ)
    (2856722407/10000000000 : ℚ) (357090301/1250000000 : ℚ) 11
    fejer_128_3_14.1
    fejer_128_3_14.2
    (lt_trans (by norm_num : ((3669477/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_14_lo.1 logSum_73L_14_lo.2
    logSum_73L_14_hi.1 logSum_73L_14_hi.2
    (by norm_num) (by norm_num)
  have h15 := mass_below (fejer 128 ((15 : ℝ) - (3 / 10 : ℝ)))
    (1602793/5000000000 : ℚ) (3205587/10000000000 : ℚ)
    (3354453/9765625 : ℚ) (3354451/9765625 : ℚ)
    (526033091/1250000000 : ℚ) (4208264729/10000000000 : ℚ)
    (526032701/1250000000 : ℚ) (4208261609/10000000000 : ℚ) 11
    fejer_128_3_15.1
    fejer_128_3_15.2
    (lt_trans (by norm_num : ((3205587/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_15_lo.1 logSum_73L_15_lo.2
    logSum_73L_15_hi.1 logSum_73L_15_hi.2
    (by norm_num) (by norm_num)
  have h16 := mass_below (fejer 128 ((16 : ℝ) - (3 / 10 : ℝ)))
    (565521/2000000000 : ℚ) (1413803/5000000000 : ℚ)
    (822083/1953125 : ℚ) (4110413/9765625 : ℚ)
    (2731456611/5000000000 : ℚ) (5462913223/10000000000 : ℚ)
    (1092581937/2000000000 : ℚ) (2731454843/5000000000 : ℚ) 11
    fejer_128_3_16.1
    fejer_128_3_16.2
    (lt_trans (by norm_num : ((1413803/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_16_lo.1 logSum_73L_16_lo.2
    logSum_73L_16_hi.1 logSum_73L_16_hi.2
    (by norm_num) (by norm_num)
  have h17 := mass_below (fejer 128 ((17 : ℝ) - (3 / 10 : ℝ)))
    (628899/2500000000 : ℚ) (2515597/10000000000 : ℚ)
    (4734433/9765625 : ℚ) (4734431/9765625 : ℚ)
    (3316058161/5000000000 : ℚ) (6632116323/10000000000 : ℚ)
    (3316056173/5000000000 : ℚ) (6632112347/10000000000 : ℚ) 11
    fejer_128_3_17.1
    fejer_128_3_17.2
    (lt_trans (by norm_num : ((2515597/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_17_lo.1 logSum_73L_17_lo.2
    logSum_73L_17_hi.1 logSum_73L_17_hi.2
    (by norm_num) (by norm_num)
  have h18 := mass_below (fejer 128 ((18 : ℝ) - (3 / 10 : ℝ)))
    (140943/625000000 : ℚ) (2255089/10000000000 : ℚ)
    (745273/9765625 : ℚ) (745269/9765625 : ℚ)
    (396926043/5000000000 : ℚ) (793852087/10000000000 : ℚ)
    (198461913/2500000000 : ℚ) (793847653/10000000000 : ℚ) 12
    fejer_128_3_18.1
    fejer_128_3_18.2
    (lt_trans (by norm_num : ((2255089/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_18_lo.1 logSum_73L_18_lo.2
    logSum_73L_18_hi.1 logSum_73L_18_hi.2
    (by norm_num) (by norm_num)
  have h19 := mass_below (fejer 128 ((19 : ℝ) - (3 / 10 : ℝ)))
    (2035373/10000000000 : ℚ) (1017687/5000000000 : ℚ)
    (1624133/9765625 : ℚ) (1624129/9765625 : ℚ)
    (1818951107/10000000000 : ℚ) (454737777/2500000000 : ℚ)
    (909473097/5000000000 : ℚ) (363789239/2000000000 : ℚ) 12
    fejer_128_3_19.1
    fejer_128_3_19.2
    (lt_trans (by norm_num : ((1017687/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_19_lo.1 logSum_73L_19_lo.2
    logSum_73L_19_hi.1 logSum_73L_19_hi.2
    (by norm_num) (by norm_num)
  have h20 := mass_below (fejer 128 ((20 : ℝ) - (3 / 10 : ℝ)))
    (231049/1250000000 : ℚ) (1848393/10000000000 : ℚ)
    (2372057/9765625 : ℚ) (2372053/9765625 : ℚ)
    (2782581333/10000000000 : ℚ) (1391290667/5000000000 : ℚ)
    (2782575923/10000000000 : ℚ) (695643981/2500000000 : ℚ) 12
    fejer_128_3_20.1
    fejer_128_3_20.2
    (lt_trans (by norm_num : ((1848393/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_20_lo.1 logSum_73L_20_lo.2
    logSum_73L_20_hi.1 logSum_73L_20_hi.2
    (by norm_num) (by norm_num)
  have h21 := mass_below (fejer 128 ((21 : ℝ) - (3 / 10 : ℝ)))
    (1687983/10000000000 : ℚ) (105499/625000000 : ℚ)
    (3013693/9765625 : ℚ) (3013689/9765625 : ℚ)
    (1845199401/5000000000 : ℚ) (3690398803/10000000000 : ℚ)
    (1845196439/5000000000 : ℚ) (3690392879/10000000000 : ℚ) 12
    fejer_128_3_21.1
    fejer_128_3_21.2
    (lt_trans (by norm_num : ((105499/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_21_lo.1 logSum_73L_21_lo.2
    logSum_73L_21_hi.1 logSum_73L_21_hi.2
    (by norm_num) (by norm_num)
  have h22 := mass_below (fejer 128 ((22 : ℝ) - (3 / 10 : ℝ)))
    (1549371/10000000000 : ℚ) (387343/2500000000 : ℚ)
    (3568141/9765625 : ℚ) (3568137/9765625 : ℚ)
    (4547251631/10000000000 : ℚ) (284203227/625000000 : ℚ)
    (4547245177/10000000000 : ℚ) (2273622589/5000000000 : ℚ) 12
    fejer_128_3_22.1
    fejer_128_3_22.2
    (lt_trans (by norm_num : ((387343/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_22_lo.1 logSum_73L_22_lo.2
    logSum_73L_22_hi.1 logSum_73L_22_hi.2
    (by norm_num) (by norm_num)
  have h23 := mass_below (fejer 128 ((23 : ℝ) - (3 / 10 : ℝ)))
    (1428809/10000000000 : ℚ) (142881/1000000000 : ℚ)
    (4050389/9765625 : ℚ) (810077/1953125 : ℚ)
    (5357329751/10000000000 : ℚ) (669666219/1250000000 : ℚ)
    (10463521/19531250 : ℚ) (5357322753/10000000000 : ℚ) 12
    fejer_128_3_23.1
    fejer_128_3_23.2
    (lt_trans (by norm_num : ((142881/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_23_lo.1 logSum_73L_23_lo.2
    logSum_73L_23_hi.1 logSum_73L_23_hi.2
    (by norm_num) (by norm_num)
  have h24 := mass_below (fejer 128 ((24 : ℝ) - (3 / 10 : ℝ)))
    (661661/5000000000 : ℚ) (1323323/10000000000 : ℚ)
    (4472337/9765625 : ℚ) (4472333/9765625 : ℚ)
    (3062144817/5000000000 : ℚ) (1224857927/2000000000 : ℚ)
    (3062141039/5000000000 : ℚ) (6124282079/10000000000 : ℚ) 12
    fejer_128_3_24.1
    fejer_128_3_24.2
    (lt_trans (by norm_num : ((1323323/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_24_lo.1 logSum_73L_24_lo.2
    logSum_73L_24_hi.1 logSum_73L_24_hi.2
    (by norm_num) (by norm_num)
  have h25 := mass_below (fejer 128 ((25 : ℝ) - (3 / 10 : ℝ)))
    (1230529/10000000000 : ℚ) (123053/1000000000 : ℚ)
    (4843509/9765625 : ℚ) (968701/1953125 : ℚ)
    (685130047/1000000000 : ℚ) (6851300471/10000000000 : ℚ)
    (6851292343/10000000000 : ℚ) (856411543/1250000000 : ℚ) 12
    fejer_128_3_25.1
    fejer_128_3_25.2
    (lt_trans (by norm_num : ((123053/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_25_lo.1 logSum_73L_25_lo.2
    logSum_73L_25_hi.1 logSum_73L_25_hi.2
    (by norm_num) (by norm_num)
  have h26 := mass_below (fejer 128 ((26 : ℝ) - (3 / 10 : ℝ)))
    (2297/20000000 : ℚ) (1148501/10000000000 : ℚ)
    (4621/78125 : ℚ) (577617/9765625 : ℚ)
    (121940563/2000000000 : ℚ) (19053213/312500000 : ℚ)
    (152423527/2500000000 : ℚ) (609694109/10000000000 : ℚ) 13
    fejer_128_3_26.1
    fejer_128_3_26.2
    (lt_trans (by norm_num : ((1148501/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_26_lo.1 logSum_73L_26_lo.2
    logSum_73L_26_hi.1 logSum_73L_26_hi.2
    (by norm_num) (by norm_num)
  have h27 := mass_below (fejer 128 ((27 : ℝ) - (3 / 10 : ℝ)))
    (1075661/10000000000 : ℚ) (537831/5000000000 : ℚ)
    (1160337/9765625 : ℚ) (1160329/9765625 : ℚ)
    (1264916683/10000000000 : ℚ) (316229171/2500000000 : ℚ)
    (632453693/5000000000 : ℚ) (1264907387/10000000000 : ℚ) 13
    fejer_128_3_27.1
    fejer_128_3_27.2
    (lt_trans (by norm_num : ((537831/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_27_lo.1 logSum_73L_27_lo.2
    logSum_73L_27_hi.1 logSum_73L_27_hi.2
    (by norm_num) (by norm_num)
  have h28 := mass_below (fejer 128 ((28 : ℝ) - (3 / 10 : ℝ)))
    (505359/5000000000 : ℚ) (1010719/10000000000 : ℚ)
    (1679881/9765625 : ℚ) (1679873/9765625 : ℚ)
    (1887660553/10000000000 : ℚ) (943830277/5000000000 : ℚ)
    (1887650659/10000000000 : ℚ) (94382533/500000000 : ℚ) 13
    fejer_128_3_28.1
    fejer_128_3_28.2
    (lt_trans (by norm_num : ((1010719/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_28_lo.1 logSum_73L_28_lo.2
    logSum_73L_28_hi.1 logSum_73L_28_hi.2
    (by norm_num) (by norm_num)
  have h29 := mass_below (fejer 128 ((29 : ℝ) - (3 / 10 : ℝ)))
    (238149/2500000000 : ℚ) (952597/10000000000 : ℚ)
    (2144857/9765625 : ℚ) (2144849/9765625 : ℚ)
    (2479914143/10000000000 : ℚ) (77497317/312500000 : ℚ)
    (495980729/2000000000 : ℚ) (1239951823/5000000000 : ℚ) 13
    fejer_128_3_29.1
    fejer_128_3_29.2
    (lt_trans (by norm_num : ((952597/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_29_lo.1 logSum_73L_29_lo.2
    logSum_73L_29_hi.1 logSum_73L_29_hi.2
    (by norm_num) (by norm_num)
  have h30 := mass_below (fejer 128 ((30 : ℝ) - (3 / 10 : ℝ)))
    (2251/25000000 : ℚ) (900401/10000000000 : ℚ)
    (102497/390625 : ℚ) (2562417/9765625 : ℚ)
    (1521715973/5000000000 : ℚ) (3043431947/10000000000 : ℚ)
    (76085521/250000000 : ℚ) (3043420841/10000000000 : ℚ) 13
    fejer_128_3_30.1
    fejer_128_3_30.2
    (lt_trans (by norm_num : ((900401/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_30_lo.1 logSum_73L_30_lo.2
    logSum_73L_30_hi.1 logSum_73L_30_hi.2
    (by norm_num) (by norm_num)
  have h31 := mass_below (fejer 128 ((31 : ℝ) - (3 / 10 : ℝ)))
    (42669/500000000 : ℚ) (853381/10000000000 : ℚ)
    (587717/1953125 : ℚ) (2938577/9765625 : ℚ)
    (447471711/1250000000 : ℚ) (3579773689/10000000000 : ℚ)
    (357976197/1000000000 : ℚ) (3579761971/10000000000 : ℚ) 13
    fejer_128_3_31.1
    fejer_128_3_31.2
    (lt_trans (by norm_num : ((853381/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73L_31_lo.1 logSum_73L_31_lo.2
    logSum_73L_31_hi.1 logSum_73L_31_hi.2
    (by norm_num) (by norm_num)
  have Hlo :=
    add_lt_add h0.1
      (add_lt_add h1.1
      (add_lt_add h2.1
      (add_lt_add h3.1
      (add_lt_add h4.1
      (add_lt_add h5.1
      (add_lt_add h6.1
      (add_lt_add h7.1
      (add_lt_add h8.1
      (add_lt_add h9.1
      (add_lt_add h10.1
      (add_lt_add h11.1
      (add_lt_add h12.1
      (add_lt_add h13.1
      (add_lt_add h14.1
      (add_lt_add h15.1
      (add_lt_add h16.1
      (add_lt_add h17.1
      (add_lt_add h18.1
      (add_lt_add h19.1
      (add_lt_add h20.1
      (add_lt_add h21.1
      (add_lt_add h22.1
      (add_lt_add h23.1
      (add_lt_add h24.1
      (add_lt_add h25.1
      (add_lt_add h26.1
      (add_lt_add h27.1
      (add_lt_add h28.1
      (add_lt_add h29.1
      (add_lt_add h30.1
        h31.1))))))))))))))))))))))))))))))
  have Hhi :=
    add_lt_add h0.2
      (add_lt_add h1.2
      (add_lt_add h2.2
      (add_lt_add h3.2
      (add_lt_add h4.2
      (add_lt_add h5.2
      (add_lt_add h6.2
      (add_lt_add h7.2
      (add_lt_add h8.2
      (add_lt_add h9.2
      (add_lt_add h10.2
      (add_lt_add h11.2
      (add_lt_add h12.2
      (add_lt_add h13.2
      (add_lt_add h14.2
      (add_lt_add h15.2
      (add_lt_add h16.2
      (add_lt_add h17.2
      (add_lt_add h18.2
      (add_lt_add h19.2
      (add_lt_add h20.2
      (add_lt_add h21.2
      (add_lt_add h22.2
      (add_lt_add h23.2
      (add_lt_add h24.2
      (add_lt_add h25.2
      (add_lt_add h26.2
      (add_lt_add h27.2
      (add_lt_add h28.2
      (add_lt_add h29.2
      (add_lt_add h30.2
        h31.2))))))))))))))))))))))))))))))
  have hprinted_lo : (107986327/100000000 : ℝ) <
      -((7368530457/10000000000 : ℚ) : ℝ) *
            (-((0 : ℕ) : ℝ) - ((3053668019/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((676756131/5000000000 : ℚ) : ℝ) *
            (-((2 : ℕ) : ℝ) - ((6135878423/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((114799433/5000000000 : ℚ) : ℝ) *
            (-((5 : ℕ) : ℝ) - ((3082707437/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((11387643/1250000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((1348717317/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((48574267/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((4752162029/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((30154147/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((2588404681/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4108951/2000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((3212786251/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((14906789/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2701990001/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((11319067/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((272763549/500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4447927/5000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((116604051/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((7182783/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((3071816539/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1481819/2500000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((249651909/500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4979827/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((1683683537/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2123681/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((697116507/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((917369/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((714181283/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1602793/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((526033091/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((565521/2000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2731456611/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((628899/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((3316058161/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((140943/625000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((396926043/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2035373/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1818951107/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((231049/1250000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2782581333/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1687983/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1845199401/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1549371/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((4547251631/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1428809/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((5357329751/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((661661/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3062144817/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1230529/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((685130047/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2297/20000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((121940563/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1075661/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1264916683/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((505359/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1887660553/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((238149/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2479914143/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2251/25000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1521715973/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((42669/500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((447471711/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((7368530453/10000000000 : ℚ) : ℝ) *
            (-((0 : ℕ) : ℝ) - ((122146721/400000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1353512263/10000000000 : ℚ) : ℝ) *
            (-((2 : ℕ) : ℝ) - ((6135878417/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((229598867/10000000000 : ℚ) : ℝ) *
            (-((5 : ℕ) : ℝ) - ((616541479/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((18220229/2000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((5394869159/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((12143567/2500000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((148505057/312500000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((7538537/2500000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((2588404351/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5136189/2500000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((6425572017/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1490679/1000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2701989331/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2829767/2500000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2727635049/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1779171/2000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((186566257/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((112231/156250000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((767953787/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5927277/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((2496518247/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1244957/2500000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((6734732141/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4247363/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1394230661/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3669477/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((357090301/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3205587/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((4208261609/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1413803/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2731454843/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2515597/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((6632112347/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2255089/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((793847653/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1017687/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((363789239/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1848393/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((695643981/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((105499/625000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3690392879/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((387343/2500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2273622589/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((142881/1000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((5357322753/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1323323/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((6124282079/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((123053/1000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((856411543/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1148501/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((609694109/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((537831/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1264907387/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1010719/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((94382533/500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((952597/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1239951823/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((900401/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3043420841/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((853381/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3579761971/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (107986331/100000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (107986327/100000000 : ℝ) < kernelEntropy73Low := by
    unfold kernelEntropy73Low
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy73Low < (107986331/100000000 : ℝ) := by
    unfold kernelEntropy73Low
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

end

end BotgeLean
