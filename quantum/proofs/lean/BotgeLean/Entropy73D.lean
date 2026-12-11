/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Entropy73Lo
public import BotgeLean.Entropy73B
public import BotgeLean.Entropy73C
public import BotgeLean.Kernel73D
public import BotgeLean.KernelW7_1

/-!
# Last slice of the `(9, 7, 3)` kernel

Residues `96` through `127` at shift `3/10` and `N = 128`, added to
the three earlier slices. The kernel entropy rounds to `1.5891`, so
the information rounds to `5.4109` and the ratio to `0.7730`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_73D_96_lo :
    (4384891061/10000000000 : ℚ) < logSum 40 (3466697/9765625) ∧
      logSum 40 (3466697/9765625) < (2192445531/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_96_hi :
    (4384878361/10000000000 : ℚ) < logSum 40 (3466689/9765625) ∧
      logSum 40 (3466689/9765625) < (2192439181/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_97_lo :
    (31113071/80000000 : ℚ) < logSum 40 (3146553/9765625) ∧
      logSum 40 (3146553/9765625) < (972283469/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_97_hi :
    (972280447/2500000000 : ℚ) < logSum 40 (629309/1953125) ∧
      logSum 40 (629309/1953125) < (3889121789/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_98_lo :
    (134736091/400000000 : ℚ) < logSum 40 (558549/1953125) ∧
      logSum 40 (558549/1953125) < (842100569/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_98_hi :
    (1684195401/5000000000 : ℚ) < logSum 40 (2792737/9765625) ∧
      logSum 40 (2792737/9765625) < (3368390803/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_99_lo :
    (1763357/6250000 : ℚ) < logSum 40 (2400681/9765625) ∧
      logSum 40 (2400681/9765625) < (2821371201/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_99_hi :
    (2821360337/10000000000 : ℚ) < logSum 40 (2400673/9765625) ∧
      logSum 40 (2400673/9765625) < (1410680169/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_100_lo :
    (1123278029/5000000000 : ℚ) < logSum 40 (1964929/9765625) ∧
      logSum 40 (1964929/9765625) < (2246556059/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_100_hi :
    (2246545803/10000000000 : ℚ) < logSum 40 (1964921/9765625) ∧
      logSum 40 (1964921/9765625) < (561636451/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_101_lo :
    (1642326757/10000000000 : ℚ) < logSum 40 (1479057/9765625) ∧
      logSum 40 (1479057/9765625) < (821163379/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_101_hi :
    (821158551/5000000000 : ℚ) < logSum 40 (1479049/9765625) ∧
      logSum 40 (1479049/9765625) < (1642317103/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_102_lo :
    (1006836541/10000000000 : ℚ) < logSum 40 (935361/9765625) ∧
      logSum 40 (935361/9765625) < (503418271/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_102_hi :
    (1006827481/10000000000 : ℚ) < logSum 40 (935353/9765625) ∧
      logSum 40 (935353/9765625) < (503413741/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_103_lo :
    (13521647/400000000 : ℚ) < logSum 40 (324601/9765625) ∧
      logSum 40 (324601/9765625) < (42255147/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_103_hi :
    (338032701/10000000000 : ℚ) < logSum 40 (324593/9765625) ∧
      logSum 40 (324593/9765625) < (169016351/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_104_lo :
    (3282548451/5000000000 : ℚ) < logSum 40 (4700601/9765625) ∧
      logSum 40 (4700601/9765625) < (6565096903/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_104_hi :
    (1313017801/2000000000 : ℚ) < logSum 40 (4700597/9765625) ∧
      logSum 40 (4700597/9765625) < (3282544503/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_105_lo :
    (2911232459/5000000000 : ℚ) < logSum 40 (4310137/9765625) ∧
      logSum 40 (4310137/9765625) < (5822464919/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_105_hi :
    (2911228793/5000000000 : ℚ) < logSum 40 (4310133/9765625) ∧
      logSum 40 (4310133/9765625) < (5822457587/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_106_lo :
    (5038667251/10000000000 : ℚ) < logSum 40 (3865333/9765625) ∧
      logSum 40 (3865333/9765625) < (1259666813/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_106_hi :
    (629832559/1250000000 : ℚ) < logSum 40 (3865329/9765625) ∧
      logSum 40 (3865329/9765625) < (5038660473/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_107_lo :
    (4210342567/10000000000 : ℚ) < logSum 40 (671157/1953125) ∧
      logSum 40 (671157/1953125) < (526292821/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_107_hi :
    (4210336327/10000000000 : ℚ) < logSum 40 (3355781/9765625) ∧
      logSum 40 (3355781/9765625) < (526292041/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_108_lo :
    (3333642139/10000000000 : ℚ) < logSum 40 (553693/1953125) ∧
      logSum 40 (553693/1953125) < (166682107/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_108_hi :
    (1666818211/5000000000 : ℚ) < logSum 40 (2768461/9765625) ∧
      logSum 40 (2768461/9765625) < (3333636423/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_109_lo :
    (2404120533/10000000000 : ℚ) < logSum 40 (2086877/9765625) ∧
      logSum 40 (2086877/9765625) < (1202060267/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_109_hi :
    (601028831/2500000000 : ℚ) < logSum 40 (2086873/9765625) ∧
      logSum 40 (2086873/9765625) < (96164613/400000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_110_lo :
    (1416634329/10000000000 : ℚ) < logSum 40 (1289909/9765625) ∧
      logSum 40 (1289909/9765625) < (141663433/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_110_hi :
    (1416629609/10000000000 : ℚ) < logSum 40 (257981/1953125) ∧
      logSum 40 (257981/1953125) < (141662961/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_111_lo :
    (22822217/625000000 : ℚ) < logSum 40 (70033/1953125) ∧
      logSum 40 (70033/1953125) < (365155473/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_111_hi :
    (45643903/1250000000 : ℚ) < logSum 40 (350161/9765625) ∧
      logSum 40 (350161/9765625) < (14606049/400000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_112_lo :
    (154351147/250000000 : ℚ) < logSum 40 (4498609/9765625) ∧
      logSum 40 (4498609/9765625) < (6174045881/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_112_hi :
    (6174042083/10000000000 : ℚ) < logSum 40 (4498607/9765625) ∧
      logSum 40 (4498607/9765625) < (1543510521/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_113_lo :
    (1242974341/2500000000 : ℚ) < logSum 40 (765161/1953125) ∧
      logSum 40 (765161/1953125) < (994379473/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_113_hi :
    (4971893997/10000000000 : ℚ) < logSum 40 (3825803/9765625) ∧
      logSum 40 (3825803/9765625) < (2485946999/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_114_lo :
    (3679995343/10000000000 : ℚ) < logSum 40 (601333/1953125) ∧
      logSum 40 (601333/1953125) < (229999709/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_114_hi :
    (57499881/156250000 : ℚ) < logSum 40 (3006663/9765625) ∧
      logSum 40 (3006663/9765625) < (735998477/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_115_lo :
    (1142967557/5000000000 : ℚ) < logSum 40 (1995587/9765625) ∧
      logSum 40 (1995587/9765625) < (457187023/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_115_hi :
    (114296627/500000000 : ℚ) < logSum 40 (399117/1953125) ∧
      logSum 40 (399117/1953125) < (2285932541/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_116_lo :
    (774386217/10000000000 : ℚ) < logSum 40 (727697/9765625) ∧
      logSum 40 (727697/9765625) < (387193109/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_116_hi :
    (193596001/2500000000 : ℚ) < logSum 40 (145539/1953125) ∧
      logSum 40 (145539/1953125) < (154876801/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_117_lo :
    (6057582577/10000000000 : ℚ) < logSum 40 (4436909/9765625) ∧
      logSum 40 (4436909/9765625) < (3028791289/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_117_hi :
    (6057580701/10000000000 : ℚ) < logSum 40 (4436908/9765625) ∧
      logSum 40 (4436908/9765625) < (3028790351/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_118_lo :
    (4247983681/10000000000 : ℚ) < logSum 40 (3379867/9765625) ∧
      logSum 40 (3379867/9765625) < (2123991841/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_118_hi :
    (849596423/2000000000 : ℚ) < logSum 40 (3379866/9765625) ∧
      logSum 40 (3379866/9765625) < (1061995529/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_119_lo :
    (2244902497/10000000000 : ℚ) < logSum 40 (1963639/9765625) ∧
      logSum 40 (1963639/9765625) < (1122451249/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_119_hi :
    (448980243/2000000000 : ℚ) < logSum 40 (1963638/9765625) ∧
      logSum 40 (1963638/9765625) < (70153163/312500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_120_lo :
    (1035327/2000000000 : ℚ) < logSum 40 (5054/9765625) ∧
      logSum 40 (5054/9765625) < (1294159/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_120_hi :
    (5175611/10000000000 : ℚ) < logSum 40 (5053/9765625) ∧
      logSum 40 (5053/9765625) < (1293903/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_121_lo :
    (4400426399/10000000000 : ℚ) < logSum 40 (139059/390625) ∧
      logSum 40 (139059/390625) < (5500533/12500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_121_hi :
    (1100106401/2500000000 : ℚ) < logSum 40 (6952949/19531250) ∧
      logSum 40 (6952949/19531250) < (880085121/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_122_lo :
    (740645573/5000000000 : ℚ) < logSum 40 (2689067/19531250) ∧
      logSum 40 (2689067/19531250) < (1481291147/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_122_hi :
    (1481290553/10000000000 : ℚ) < logSum 40 (1344533/9765625) ∧
      logSum 40 (1344533/9765625) < (740645277/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_123_lo :
    (4979231083/10000000000 : ℚ) < logSum 40 (7660319/19531250) ∧
      logSum 40 (7660319/19531250) < (1244807771/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_123_hi :
    (2489615331/5000000000 : ℚ) < logSum 40 (15320637/39062500) ∧
      logSum 40 (15320637/39062500) < (4979230663/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_124_lo :
    (163337923/2000000000 : ℚ) < logSum 40 (3063399/39062500) ∧
      logSum 40 (3063399/39062500) < (51043101/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_124_hi :
    (816689337/10000000000 : ℚ) < logSum 40 (1531699/19531250) ∧
      logSum 40 (1531699/19531250) < (408344669/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_125_lo :
    (308697497/1250000000 : ℚ) < logSum 40 (854791/3906250) ∧
      logSum 40 (854791/3906250) < (2469579977/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_125_hi :
    (617394953/2500000000 : ℚ) < logSum 40 (17095819/78125000) ∧
      logSum 40 (17095819/78125000) < (2469579813/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_126_lo :
    (1096016581/5000000000 : ℚ) < logSum 40 (30756499/156250000) ∧
      logSum 40 (30756499/156250000) < (2192033163/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_126_hi :
    (1096016541/5000000000 : ℚ) < logSum 40 (15378249/78125000) ∧
      logSum 40 (15378249/78125000) < (2192033083/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_127_lo :
    (46513093/100000000 : ℚ) < logSum 40 (232466957/625000000) ∧
      logSum 40 (232466957/625000000) < (4651309301/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73D_127_hi :
    (186052371/400000000 : ℚ) < logSum 40 (58116739/156250000) ∧
      logSum 40 (58116739/156250000) < (1162827319/2500000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `96` through `127` at shift `3/10`, width `128`. -/
noncomputable def kernelEntropy73D : ℝ :=
  -(fejer 128 ((96 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((96 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((97 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((97 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((98 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((98 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((99 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((99 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((100 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((100 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((101 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((101 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((102 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((102 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((103 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((103 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((104 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((104 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((105 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((105 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((106 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((106 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((107 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((107 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((108 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((108 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((109 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((109 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((110 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((110 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((111 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((111 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((112 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((112 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((113 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((113 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((114 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((114 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((115 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((115 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((116 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((116 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((117 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((117 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((118 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((118 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((119 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((119 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((120 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((120 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((121 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((121 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((122 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((122 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((123 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((123 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((124 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((124 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((125 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((125 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((126 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((126 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((127 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((127 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- Residues `96` through `127` of `(9, 7, 3)`. -/
theorem entropy_nine_seven_three_d :
    (46292253/100000000 : ℝ) < kernelEntropy73D ∧
      kernelEntropy73D < (46292257/100000000 : ℝ) := by
  have h96 := mass_below (fejer 128 ((96 : ℝ) - (3 / 10 : ℝ)))
    (393683/5000000000 : ℚ) (787367/10000000000 : ℚ)
    (3466697/9765625 : ℚ) (3466689/9765625 : ℚ)
    (4384891061/10000000000 : ℚ) (2192445531/5000000000 : ℚ)
    (4384878361/10000000000 : ℚ) (2192439181/5000000000 : ℚ) 13
    fejer_128_3_96.1
    fejer_128_3_96.2
    (lt_trans (by norm_num : ((787367/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_96_lo.1 logSum_73D_96_lo.2
    logSum_73D_96_hi.1 logSum_73D_96_hi.2
    (by norm_num) (by norm_num)
  have h97 := mass_below (fejer 128 ((97 : ℝ) - (3 / 10 : ℝ)))
    (103423/1250000000 : ℚ) (165477/2000000000 : ℚ)
    (3146553/9765625 : ℚ) (629309/1953125 : ℚ)
    (31113071/80000000 : ℚ) (972283469/2500000000 : ℚ)
    (972280447/2500000000 : ℚ) (3889121789/10000000000 : ℚ) 13
    fejer_128_3_97.1
    fejer_128_3_97.2
    (lt_trans (by norm_num : ((165477/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_97_lo.1 logSum_73D_97_lo.2
    logSum_73D_97_hi.1 logSum_73D_97_hi.2
    (by norm_num) (by norm_num)
  have h98 := mass_below (fejer 128 ((98 : ℝ) - (3 / 10 : ℝ)))
    (87161/1000000000 : ℚ) (871611/10000000000 : ℚ)
    (558549/1953125 : ℚ) (2792737/9765625 : ℚ)
    (134736091/400000000 : ℚ) (842100569/2500000000 : ℚ)
    (1684195401/5000000000 : ℚ) (3368390803/10000000000 : ℚ) 13
    fejer_128_3_98.1
    fejer_128_3_98.2
    (lt_trans (by norm_num : ((871611/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_98_lo.1 logSum_73D_98_lo.2
    logSum_73D_98_hi.1 logSum_73D_98_hi.2
    (by norm_num) (by norm_num)
  have h99 := mass_below (fejer 128 ((99 : ℝ) - (3 / 10 : ℝ)))
    (460309/5000000000 : ℚ) (920619/10000000000 : ℚ)
    (2400681/9765625 : ℚ) (2400673/9765625 : ℚ)
    (1763357/6250000 : ℚ) (2821371201/10000000000 : ℚ)
    (2821360337/10000000000 : ℚ) (1410680169/5000000000 : ℚ) 13
    fejer_128_3_99.1
    fejer_128_3_99.2
    (lt_trans (by norm_num : ((920619/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_99_lo.1 logSum_73D_99_lo.2
    logSum_73D_99_hi.1 logSum_73D_99_hi.2
    (by norm_num) (by norm_num)
  have h100 := mass_below (fejer 128 ((100 : ℝ) - (3 / 10 : ℝ)))
    (975087/10000000000 : ℚ) (60943/625000000 : ℚ)
    (1964929/9765625 : ℚ) (1964921/9765625 : ℚ)
    (1123278029/5000000000 : ℚ) (2246556059/10000000000 : ℚ)
    (2246545803/10000000000 : ℚ) (561636451/2500000000 : ℚ) 13
    fejer_128_3_100.1
    fejer_128_3_100.2
    (lt_trans (by norm_num : ((60943/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_100_lo.1 logSum_73D_100_lo.2
    logSum_73D_100_hi.1 logSum_73D_100_hi.2
    (by norm_num) (by norm_num)
  have h101 := mass_below (fejer 128 ((101 : ℝ) - (3 / 10 : ℝ)))
    (1035821/10000000000 : ℚ) (517911/5000000000 : ℚ)
    (1479057/9765625 : ℚ) (1479049/9765625 : ℚ)
    (1642326757/10000000000 : ℚ) (821163379/5000000000 : ℚ)
    (821158551/5000000000 : ℚ) (1642317103/10000000000 : ℚ) 13
    fejer_128_3_101.1
    fejer_128_3_101.2
    (lt_trans (by norm_num : ((517911/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_101_lo.1 logSum_73D_101_lo.2
    logSum_73D_101_hi.1 logSum_73D_101_hi.2
    (by norm_num) (by norm_num)
  have h102 := mass_below (fejer 128 ((102 : ℝ) - (3 / 10 : ℝ)))
    (1103783/10000000000 : ℚ) (137973/1250000000 : ℚ)
    (935361/9765625 : ℚ) (935353/9765625 : ℚ)
    (1006836541/10000000000 : ℚ) (503418271/5000000000 : ℚ)
    (1006827481/10000000000 : ℚ) (503413741/5000000000 : ℚ) 13
    fejer_128_3_102.1
    fejer_128_3_102.2
    (lt_trans (by norm_num : ((137973/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_102_lo.1 logSum_73D_102_lo.2
    logSum_73D_102_hi.1 logSum_73D_102_hi.2
    (by norm_num) (by norm_num)
  have h103 := mass_below (fejer 128 ((103 : ℝ) - (3 / 10 : ℝ)))
    (36879/312500000 : ℚ) (1180129/10000000000 : ℚ)
    (324601/9765625 : ℚ) (324593/9765625 : ℚ)
    (13521647/400000000 : ℚ) (42255147/1250000000 : ℚ)
    (338032701/10000000000 : ℚ) (169016351/5000000000 : ℚ) 13
    fejer_128_3_103.1
    fejer_128_3_103.2
    (lt_trans (by norm_num : ((1180129/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_103_lo.1 logSum_73D_103_lo.2
    logSum_73D_103_hi.1 logSum_73D_103_hi.2
    (by norm_num) (by norm_num)
  have h104 := mass_below (fejer 128 ((104 : ℝ) - (3 / 10 : ℝ)))
    (79141/625000000 : ℚ) (1266257/10000000000 : ℚ)
    (4700601/9765625 : ℚ) (4700597/9765625 : ℚ)
    (3282548451/5000000000 : ℚ) (6565096903/10000000000 : ℚ)
    (1313017801/2000000000 : ℚ) (3282544503/5000000000 : ℚ) 12
    fejer_128_3_104.1
    fejer_128_3_104.2
    (lt_trans (by norm_num : ((1266257/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_104_lo.1 logSum_73D_104_lo.2
    logSum_73D_104_hi.1 logSum_73D_104_hi.2
    (by norm_num) (by norm_num)
  have h105 := mass_below (fejer 128 ((105 : ℝ) - (3 / 10 : ℝ)))
    (42621/312500000 : ℚ) (1363873/10000000000 : ℚ)
    (4310137/9765625 : ℚ) (4310133/9765625 : ℚ)
    (2911232459/5000000000 : ℚ) (5822464919/10000000000 : ℚ)
    (2911228793/5000000000 : ℚ) (5822457587/10000000000 : ℚ) 12
    fejer_128_3_105.1
    fejer_128_3_105.2
    (lt_trans (by norm_num : ((1363873/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_105_lo.1 logSum_73D_105_lo.2
    logSum_73D_105_hi.1 logSum_73D_105_hi.2
    (by norm_num) (by norm_num)
  have h106 := mass_below (fejer 128 ((106 : ℝ) - (3 / 10 : ℝ)))
    (1475073/10000000000 : ℚ) (737537/5000000000 : ℚ)
    (3865333/9765625 : ℚ) (3865329/9765625 : ℚ)
    (5038667251/10000000000 : ℚ) (1259666813/2500000000 : ℚ)
    (629832559/1250000000 : ℚ) (5038660473/10000000000 : ℚ) 12
    fejer_128_3_106.1
    fejer_128_3_106.2
    (lt_trans (by norm_num : ((737537/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_106_lo.1 logSum_73D_106_lo.2
    logSum_73D_106_hi.1 logSum_73D_106_hi.2
    (by norm_num) (by norm_num)
  have h107 := mass_below (fejer 128 ((107 : ℝ) - (3 / 10 : ℝ)))
    (80123/500000000 : ℚ) (1602461/10000000000 : ℚ)
    (671157/1953125 : ℚ) (3355781/9765625 : ℚ)
    (4210342567/10000000000 : ℚ) (526292821/1250000000 : ℚ)
    (4210336327/10000000000 : ℚ) (526292041/1250000000 : ℚ) 12
    fejer_128_3_107.1
    fejer_128_3_107.2
    (lt_trans (by norm_num : ((1602461/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_107_lo.1 logSum_73D_107_lo.2
    logSum_73D_107_hi.1 logSum_73D_107_hi.2
    (by norm_num) (by norm_num)
  have h108 := mass_below (fejer 128 ((108 : ℝ) - (3 / 10 : ℝ)))
    (174929/1000000000 : ℚ) (1749291/10000000000 : ℚ)
    (553693/1953125 : ℚ) (2768461/9765625 : ℚ)
    (3333642139/10000000000 : ℚ) (166682107/500000000 : ℚ)
    (1666818211/5000000000 : ℚ) (3333636423/10000000000 : ℚ) 12
    fejer_128_3_108.1
    fejer_128_3_108.2
    (lt_trans (by norm_num : ((1749291/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_108_lo.1 logSum_73D_108_lo.2
    logSum_73D_108_hi.1 logSum_73D_108_hi.2
    (by norm_num) (by norm_num)
  have h109 := mass_below (fejer 128 ((109 : ℝ) - (3 / 10 : ℝ)))
    (1919687/10000000000 : ℚ) (239961/1250000000 : ℚ)
    (2086877/9765625 : ℚ) (2086873/9765625 : ℚ)
    (2404120533/10000000000 : ℚ) (1202060267/5000000000 : ℚ)
    (601028831/2500000000 : ℚ) (96164613/400000000 : ℚ) 12
    fejer_128_3_109.1
    fejer_128_3_109.2
    (lt_trans (by norm_num : ((239961/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_109_lo.1 logSum_73D_109_lo.2
    logSum_73D_109_hi.1 logSum_73D_109_hi.2
    (by norm_num) (by norm_num)
  have h110 := mass_below (fejer 128 ((110 : ℝ) - (3 / 10 : ℝ)))
    (2118929/10000000000 : ℚ) (211893/1000000000 : ℚ)
    (1289909/9765625 : ℚ) (257981/1953125 : ℚ)
    (1416634329/10000000000 : ℚ) (141663433/1000000000 : ℚ)
    (1416629609/10000000000 : ℚ) (141662961/1000000000 : ℚ) 12
    fejer_128_3_110.1
    fejer_128_3_110.2
    (lt_trans (by norm_num : ((211893/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_110_lo.1 logSum_73D_110_lo.2
    logSum_73D_110_hi.1 logSum_73D_110_hi.2
    (by norm_num) (by norm_num)
  have h111 := mass_below (fejer 128 ((111 : ℝ) - (3 / 10 : ℝ)))
    (470773/2000000000 : ℚ) (1176933/5000000000 : ℚ)
    (70033/1953125 : ℚ) (350161/9765625 : ℚ)
    (22822217/625000000 : ℚ) (365155473/10000000000 : ℚ)
    (45643903/1250000000 : ℚ) (14606049/400000000 : ℚ) 12
    fejer_128_3_111.1
    fejer_128_3_111.2
    (lt_trans (by norm_num : ((1176933/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_111_lo.1 logSum_73D_111_lo.2
    logSum_73D_111_hi.1 logSum_73D_111_hi.2
    (by norm_num) (by norm_num)
  have h112 := mass_below (fejer 128 ((112 : ℝ) - (3 / 10 : ℝ)))
    (658377/2500000000 : ℚ) (2633509/10000000000 : ℚ)
    (4498609/9765625 : ℚ) (4498607/9765625 : ℚ)
    (154351147/250000000 : ℚ) (6174045881/10000000000 : ℚ)
    (6174042083/10000000000 : ℚ) (1543510521/2500000000 : ℚ) 11
    fejer_128_3_112.1
    fejer_128_3_112.2
    (lt_trans (by norm_num : ((2633509/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_112_lo.1 logSum_73D_112_lo.2
    logSum_73D_112_hi.1 logSum_73D_112_hi.2
    (by norm_num) (by norm_num)
  have h113 := mass_below (fejer 128 ((113 : ℝ) - (3 / 10 : ℝ)))
    (296991/1000000000 : ℚ) (2969911/10000000000 : ℚ)
    (765161/1953125 : ℚ) (3825803/9765625 : ℚ)
    (1242974341/2500000000 : ℚ) (994379473/2000000000 : ℚ)
    (4971893997/10000000000 : ℚ) (2485946999/5000000000 : ℚ) 11
    fejer_128_3_113.1
    fejer_128_3_113.2
    (lt_trans (by norm_num : ((2969911/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_113_lo.1 logSum_73D_113_lo.2
    logSum_73D_113_hi.1 logSum_73D_113_hi.2
    (by norm_num) (by norm_num)
  have h114 := mass_below (fejer 128 ((114 : ℝ) - (3 / 10 : ℝ)))
    (84487/250000000 : ℚ) (3379481/10000000000 : ℚ)
    (601333/1953125 : ℚ) (3006663/9765625 : ℚ)
    (3679995343/10000000000 : ℚ) (229999709/625000000 : ℚ)
    (57499881/156250000 : ℚ) (735998477/2000000000 : ℚ) 11
    fejer_128_3_114.1
    fejer_128_3_114.2
    (lt_trans (by norm_num : ((3379481/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_114_lo.1 logSum_73D_114_lo.2
    logSum_73D_114_hi.1 logSum_73D_114_hi.2
    (by norm_num) (by norm_num)
  have h115 := mass_below (fejer 128 ((115 : ℝ) - (3 / 10 : ℝ)))
    (3885019/10000000000 : ℚ) (194251/500000000 : ℚ)
    (1995587/9765625 : ℚ) (399117/1953125 : ℚ)
    (1142967557/5000000000 : ℚ) (457187023/2000000000 : ℚ)
    (114296627/500000000 : ℚ) (2285932541/10000000000 : ℚ) 11
    fejer_128_3_115.1
    fejer_128_3_115.2
    (lt_trans (by norm_num : ((194251/500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_115_lo.1 logSum_73D_115_lo.2
    logSum_73D_115_hi.1 logSum_73D_115_hi.2
    (by norm_num) (by norm_num)
  have h116 := mass_below (fejer 128 ((116 : ℝ) - (3 / 10 : ℝ)))
    (1129741/2500000000 : ℚ) (903793/2000000000 : ℚ)
    (727697/9765625 : ℚ) (145539/1953125 : ℚ)
    (774386217/10000000000 : ℚ) (387193109/5000000000 : ℚ)
    (193596001/2500000000 : ℚ) (154876801/2000000000 : ℚ) 11
    fejer_128_3_116.1
    fejer_128_3_116.2
    (lt_trans (by norm_num : ((903793/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_116_lo.1 logSum_73D_116_lo.2
    logSum_73D_116_hi.1 logSum_73D_116_hi.2
    (by norm_num) (by norm_num)
  have h117 := mass_below (fejer 128 ((117 : ℝ) - (3 / 10 : ℝ)))
    (1332179/2500000000 : ℚ) (5328717/10000000000 : ℚ)
    (4436909/9765625 : ℚ) (4436908/9765625 : ℚ)
    (6057582577/10000000000 : ℚ) (3028791289/5000000000 : ℚ)
    (6057580701/10000000000 : ℚ) (3028790351/5000000000 : ℚ) 10
    fejer_128_3_117.1
    fejer_128_3_117.2
    (lt_trans (by norm_num : ((5328717/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_117_lo.1 logSum_73D_117_lo.2
    logSum_73D_117_hi.1 logSum_73D_117_hi.2
    (by norm_num) (by norm_num)
  have h118 := mass_below (fejer 128 ((118 : ℝ) - (3 / 10 : ℝ)))
    (3192879/5000000000 : ℚ) (6385759/10000000000 : ℚ)
    (3379867/9765625 : ℚ) (3379866/9765625 : ℚ)
    (4247983681/10000000000 : ℚ) (2123991841/5000000000 : ℚ)
    (849596423/2000000000 : ℚ) (1061995529/2500000000 : ℚ) 10
    fejer_128_3_118.1
    fejer_128_3_118.2
    (lt_trans (by norm_num : ((6385759/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_118_lo.1 logSum_73D_118_lo.2
    logSum_73D_118_hi.1 logSum_73D_118_hi.2
    (by norm_num) (by norm_num)
  have h119 := mass_below (fejer 128 ((119 : ℝ) - (3 / 10 : ℝ)))
    (3900993/5000000000 : ℚ) (7801987/10000000000 : ℚ)
    (1963639/9765625 : ℚ) (1963638/9765625 : ℚ)
    (2244902497/10000000000 : ℚ) (1122451249/5000000000 : ℚ)
    (448980243/2000000000 : ℚ) (70153163/312500000 : ℚ) 10
    fejer_128_3_119.1
    fejer_128_3_119.2
    (lt_trans (by norm_num : ((7801987/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_119_lo.1 logSum_73D_119_lo.2
    logSum_73D_119_hi.1 logSum_73D_119_hi.2
    (by norm_num) (by norm_num)
  have h120 := mass_below (fejer 128 ((120 : ℝ) - (3 / 10 : ℝ)))
    (9760571/10000000000 : ℚ) (2440143/2500000000 : ℚ)
    (5054/9765625 : ℚ) (5053/9765625 : ℚ)
    (1035327/2000000000 : ℚ) (1294159/2500000000 : ℚ)
    (5175611/10000000000 : ℚ) (1293903/2500000000 : ℚ) 10
    fejer_128_3_120.1
    fejer_128_3_120.2
    (lt_trans (by norm_num : ((2440143/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_120_lo.1 logSum_73D_120_lo.2
    logSum_73D_120_hi.1 logSum_73D_120_hi.2
    (by norm_num) (by norm_num)
  have h121 := mass_below (fejer 128 ((121 : ℝ) - (3 / 10 : ℝ)))
    (125783/100000000 : ℚ) (12578301/10000000000 : ℚ)
    (139059/390625 : ℚ) (6952949/19531250 : ℚ)
    (4400426399/10000000000 : ℚ) (5500533/12500000 : ℚ)
    (1100106401/2500000000 : ℚ) (880085121/2000000000 : ℚ) 9
    fejer_128_3_121.1
    fejer_128_3_121.2
    (lt_trans (by norm_num : ((12578301/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_121_lo.1 logSum_73D_121_lo.2
    logSum_73D_121_hi.1 logSum_73D_121_hi.2
    (by norm_num) (by norm_num)
  have h122 := mass_below (fejer 128 ((122 : ℝ) - (3 / 10 : ℝ)))
    (16842183/10000000000 : ℚ) (2105273/1250000000 : ℚ)
    (2689067/19531250 : ℚ) (1344533/9765625 : ℚ)
    (740645573/5000000000 : ℚ) (1481291147/10000000000 : ℚ)
    (1481290553/10000000000 : ℚ) (740645277/5000000000 : ℚ) 9
    fejer_128_3_122.1
    fejer_128_3_122.2
    (lt_trans (by norm_num : ((2105273/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_122_lo.1 logSum_73D_122_lo.2
    logSum_73D_122_hi.1 logSum_73D_122_hi.2
    (by norm_num) (by norm_num)
  have h123 := mass_below (fejer 128 ((123 : ℝ) - (3 / 10 : ℝ)))
    (11870931/5000000000 : ℚ) (23741863/10000000000 : ℚ)
    (7660319/19531250 : ℚ) (15320637/39062500 : ℚ)
    (4979231083/10000000000 : ℚ) (1244807771/2500000000 : ℚ)
    (2489615331/5000000000 : ℚ) (4979230663/10000000000 : ℚ) 8
    fejer_128_3_123.1
    fejer_128_3_123.2
    (lt_trans (by norm_num : ((23741863/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_123_lo.1 logSum_73D_123_lo.2
    logSum_73D_123_hi.1 logSum_73D_123_hi.2
    (by norm_num) (by norm_num)
  have h124 := mass_below (fejer 128 ((124 : ℝ) - (3 / 10 : ℝ)))
    (35999101/10000000000 : ℚ) (17999551/5000000000 : ℚ)
    (3063399/39062500 : ℚ) (1531699/19531250 : ℚ)
    (163337923/2000000000 : ℚ) (51043101/625000000 : ℚ)
    (816689337/10000000000 : ℚ) (408344669/5000000000 : ℚ) 8
    fejer_128_3_124.1
    fejer_128_3_124.2
    (lt_trans (by norm_num : ((17999551/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_124_lo.1 logSum_73D_124_lo.2
    logSum_73D_124_hi.1 logSum_73D_124_hi.2
    (by norm_num) (by norm_num)
  have h125 := mass_below (fejer 128 ((125 : ℝ) - (3 / 10 : ℝ)))
    (3051459/500000000 : ℚ) (61029181/10000000000 : ℚ)
    (854791/3906250 : ℚ) (17095819/78125000 : ℚ)
    (308697497/1250000000 : ℚ) (2469579977/10000000000 : ℚ)
    (617394953/2500000000 : ℚ) (2469579813/10000000000 : ℚ) 7
    fejer_128_3_125.1
    fejer_128_3_125.2
    (lt_trans (by norm_num : ((61029181/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_125_lo.1 logSum_73D_125_lo.2
    logSum_73D_125_hi.1 logSum_73D_125_hi.2
    (by norm_num) (by norm_num)
  have h126 := mass_below (fejer 128 ((126 : ℝ) - (3 / 10 : ℝ)))
    (125493501/10000000000 : ℚ) (62746751/5000000000 : ℚ)
    (30756499/156250000 : ℚ) (15378249/78125000 : ℚ)
    (1096016581/5000000000 : ℚ) (2192033163/10000000000 : ℚ)
    (1096016541/5000000000 : ℚ) (2192033083/10000000000 : ℚ) 6
    (of_real_le fejer_128_3_126.1 (by norm_num))
    (of_real_ge fejer_128_3_126.2 (by norm_num))
    (lt_trans (by norm_num : ((62746751/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_126_lo.1 logSum_73D_126_lo.2
    logSum_73D_126_hi.1 logSum_73D_126_hi.2
    (by norm_num) (by norm_num)
  have h127 := mass_below (fejer 128 ((127 : ℝ) - (3 / 10 : ℝ)))
    (392533043/10000000000 : ℚ) (98133261/2500000000 : ℚ)
    (232466957/625000000 : ℚ) (58116739/156250000 : ℚ)
    (46513093/100000000 : ℚ) (4651309301/10000000000 : ℚ)
    (186052371/400000000 : ℚ) (1162827319/2500000000 : ℚ) 4
    (of_real_le fejer_128_3_127.1 (by norm_num))
    (of_real_ge fejer_128_3_127.2 (by norm_num))
    (lt_trans (by norm_num : ((98133261/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73D_127_lo.1 logSum_73D_127_lo.2
    logSum_73D_127_hi.1 logSum_73D_127_hi.2
    (by norm_num) (by norm_num)
  have Hlo :=
    add_lt_add h96.1
      (add_lt_add h97.1
      (add_lt_add h98.1
      (add_lt_add h99.1
      (add_lt_add h100.1
      (add_lt_add h101.1
      (add_lt_add h102.1
      (add_lt_add h103.1
      (add_lt_add h104.1
      (add_lt_add h105.1
      (add_lt_add h106.1
      (add_lt_add h107.1
      (add_lt_add h108.1
      (add_lt_add h109.1
      (add_lt_add h110.1
      (add_lt_add h111.1
      (add_lt_add h112.1
      (add_lt_add h113.1
      (add_lt_add h114.1
      (add_lt_add h115.1
      (add_lt_add h116.1
      (add_lt_add h117.1
      (add_lt_add h118.1
      (add_lt_add h119.1
      (add_lt_add h120.1
      (add_lt_add h121.1
      (add_lt_add h122.1
      (add_lt_add h123.1
      (add_lt_add h124.1
      (add_lt_add h125.1
      (add_lt_add h126.1
        h127.1))))))))))))))))))))))))))))))
  have Hhi :=
    add_lt_add h96.2
      (add_lt_add h97.2
      (add_lt_add h98.2
      (add_lt_add h99.2
      (add_lt_add h100.2
      (add_lt_add h101.2
      (add_lt_add h102.2
      (add_lt_add h103.2
      (add_lt_add h104.2
      (add_lt_add h105.2
      (add_lt_add h106.2
      (add_lt_add h107.2
      (add_lt_add h108.2
      (add_lt_add h109.2
      (add_lt_add h110.2
      (add_lt_add h111.2
      (add_lt_add h112.2
      (add_lt_add h113.2
      (add_lt_add h114.2
      (add_lt_add h115.2
      (add_lt_add h116.2
      (add_lt_add h117.2
      (add_lt_add h118.2
      (add_lt_add h119.2
      (add_lt_add h120.2
      (add_lt_add h121.2
      (add_lt_add h122.2
      (add_lt_add h123.2
      (add_lt_add h124.2
      (add_lt_add h125.2
      (add_lt_add h126.2
        h127.2))))))))))))))))))))))))))))))
  have hprinted_lo : (46292253/100000000 : ℝ) <
      -((393683/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((4384891061/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((103423/1250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((31113071/80000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((87161/1000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((134736091/400000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((460309/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1763357/6250000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((975087/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1123278029/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1035821/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1642326757/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1103783/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1006836541/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((36879/312500000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((13521647/400000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((79141/625000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3282548451/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((42621/312500000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2911232459/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1475073/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((5038667251/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((80123/500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((4210342567/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((174929/1000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3333642139/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1919687/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2404120533/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2118929/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1416634329/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((470773/2000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((22822217/625000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((658377/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((154351147/250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((296991/1000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1242974341/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((84487/250000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((3679995343/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3885019/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1142967557/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1129741/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((774386217/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1332179/2500000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((6057582577/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3192879/5000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((4247983681/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3900993/5000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((2244902497/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((9760571/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((1035327/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((125783/100000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((4400426399/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((16842183/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((740645573/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((11870931/5000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((4979231083/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((35999101/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((163337923/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3051459/500000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((308697497/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((125493501/10000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((1096016581/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((392533043/10000000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((46513093/100000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((787367/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2192439181/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((165477/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3889121789/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((871611/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3368390803/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((920619/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1410680169/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((60943/625000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((561636451/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((517911/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1642317103/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((137973/1250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((503413741/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1180129/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((169016351/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1266257/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3282544503/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1363873/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((5822457587/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((737537/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((5038660473/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1602461/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((526292041/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1749291/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3333636423/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((239961/1250000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((96164613/400000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((211893/1000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((141662961/1000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1176933/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((14606049/400000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2633509/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1543510521/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2969911/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2485946999/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3379481/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((735998477/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((194251/500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2285932541/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((903793/2000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((154876801/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5328717/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((3028790351/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((6385759/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((1061995529/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((7801987/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((70153163/312500000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2440143/2500000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((1293903/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((12578301/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((880085121/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2105273/1250000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((740645277/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((23741863/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((4979230663/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((17999551/5000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((408344669/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((61029181/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((2469579813/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((62746751/5000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((2192033083/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((98133261/2500000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((1162827319/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (46292257/100000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (46292253/100000000 : ℝ) < kernelEntropy73D := by
    unfold kernelEntropy73D
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy73D < (46292257/100000000 : ℝ) := by
    unfold kernelEntropy73D
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

/-- Entropy of all 128 residues at shift `3/10`. -/
noncomputable def kernelEntropy73 : ℝ :=
  kernelEntropy73Low + kernelEntropy73B + kernelEntropy73C + kernelEntropy73D

/-- Information `5.4109`, ratio `0.7730`, and entropy `1.5891` at `(9, 7, 3)`. -/
theorem profile_nine_seven_three :
    (158905 / 100000 : ℝ) < kernelEntropy73 ∧
      kernelEntropy73 < (158915 / 100000 : ℝ) ∧
      (541085 / 100000 : ℝ) < 7 - kernelEntropy73 ∧
      7 - kernelEntropy73 < (541095 / 100000 : ℝ) ∧
      (77295 / 100000 : ℝ) < (7 - kernelEntropy73) / 7 ∧
      (7 - kernelEntropy73) / 7 < (77305 / 100000 : ℝ) := by
  have hL := entropy_nine_seven_three_low
  have hB := entropy_nine_seven_three_b
  have hC := entropy_nine_seven_three_c
  have hD := entropy_nine_seven_three_d
  have hsum_lo := add_lt_add (add_lt_add (add_lt_add hL.1 hB.1) hC.1) hD.1
  have hsum_hi := add_lt_add (add_lt_add (add_lt_add hL.2 hB.2) hC.2) hD.2
  have hbin_lo : (158905 / 100000 : ℝ) <
      ((107986327/100000000 + 471577/20000000) + 569309/25000000) + 46292253/100000000 := by
    norm_num
  have hbin_hi :
      ((107986331/100000000 + 235789/10000000) + 2277241/100000000) + 46292257/100000000 <
        (158915 / 100000 : ℝ) := by
    norm_num
  have hHlo : (158905 / 100000 : ℝ) < kernelEntropy73 := by
    unfold kernelEntropy73
    exact lt_trans hbin_lo hsum_lo
  have hHhi : kernelEntropy73 < (158915 / 100000 : ℝ) := by
    unfold kernelEntropy73
    exact lt_trans hsum_hi hbin_hi
  have hIlo : (541085 / 100000 : ℝ) < 7 - kernelEntropy73 := by
    have hsub : (7 : ℝ) - 158915 / 100000 = 541085 / 100000 := by
      norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHhi 7
  have hIhi : 7 - kernelEntropy73 < (541095 / 100000 : ℝ) := by
    have hsub : (7 : ℝ) - 158905 / 100000 = 541095 / 100000 := by
      norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHlo 7
  have hRlo : (77295 / 100000 : ℝ) < (7 - kernelEntropy73) / 7 := by
    have hpos : (0 : ℝ) < 7 := by norm_num
    have hdiv := div_lt_div_of_pos_right hIlo hpos
    have hscale : (541085 / 100000 : ℝ) / 7 = 541085 / 700000 := by
      norm_num
    rw [hscale] at hdiv
    have hcut : (77295 / 100000 : ℝ) < 541085 / 700000 := by norm_num
    exact lt_trans hcut hdiv
  have hRhi : (7 - kernelEntropy73) / 7 < (77305 / 100000 : ℝ) := by
    have hpos : (0 : ℝ) < 7 := by norm_num
    have hdiv := div_lt_div_of_pos_right hIhi hpos
    have hscale : (541095 / 100000 : ℝ) / 7 = 541095 / 700000 := by
      norm_num
    rw [hscale] at hdiv
    have hcut : 541095 / 700000 < (77305 / 100000 : ℝ) := by norm_num
    exact lt_trans hdiv hcut
  exact ⟨hHlo, hHhi, hIlo, hIhi, hRlo, hRhi⟩

end

end BotgeLean
