/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.Kernel76Lo
public import BotgeLean.KernelW7_2

/-!
# First slice of the `(9, 7, 6)` kernel

Entropy of residues `0` through `31` at shift `3/8` and `N = 128`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_76L_0_lo :
    (38889617/80000000 : ℚ) < logSum 40 (481240161/1250000000) ∧
      logSum 40 (481240161/1250000000) < (2430601063/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_0_hi :
    (121530053/250000000 : ℚ) < logSum 40 (769984257/2000000000) ∧
      logSum 40 (769984257/2000000000) < (4861202121/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_1_lo :
    (1214268991/10000000000 : ℚ) < logSum 40 (285860517/2500000000) ∧
      logSum 40 (285860517/2500000000) < (18972953/156250000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_1_hi :
    (607134491/5000000000 : ℚ) < logSum 40 (57172103/500000000) ∧
      logSum 40 (57172103/500000000) < (1214268983/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_2_lo :
    (6457036079/10000000000 : ℚ) < logSum 40 (297316553/625000000) ∧
      logSum 40 (297316553/625000000) < (80712951/125000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_2_hi :
    (6457036049/10000000000 : ℚ) < logSum 40 (37164569/78125000) ∧
      logSum 40 (37164569/78125000) < (129140721/200000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_3_lo :
    (1088509281/5000000000 : ℚ) < logSum 40 (15283967/78125000) ∧
      logSum 40 (15283967/78125000) < (2177018563/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_3_hi :
    (1088509241/5000000000 : ℚ) < logSum 40 (30567933/156250000) ∧
      logSum 40 (30567933/156250000) < (2177018483/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_4_lo :
    (1688459751/10000000000 : ℚ) < logSum 40 (12137579/78125000) ∧
      logSum 40 (12137579/78125000) < (211057469/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_4_hi :
    (1688459599/10000000000 : ℚ) < logSum 40 (6068789/39062500) ∧
      logSum 40 (6068789/39062500) < (4221149/25000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_5_lo :
    (6544324169/10000000000 : ℚ) < logSum 40 (37520549/78125000) ∧
      logSum 40 (37520549/78125000) < (654432417/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_5_hi :
    (3272161961/5000000000 : ℚ) < logSum 40 (9380137/19531250) ∧
      logSum 40 (9380137/19531250) < (6544323923/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_6_lo :
    (3507140119/10000000000 : ℚ) < logSum 40 (11555269/39062500) ∧
      logSum 40 (11555269/39062500) < (87678503/250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_6_hi :
    (701427951/2000000000 : ℚ) < logSum 40 (2888817/9765625) ∧
      logSum 40 (2888817/9765625) < (876784939/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_7_lo :
    (6755093417/10000000000 : ℚ) < logSum 40 (3836741/7812500) ∧
      logSum 40 (3836741/7812500) < (3377546709/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_7_hi :
    (3377546457/5000000000 : ℚ) < logSum 40 (4795926/9765625) ∧
      logSum 40 (4795926/9765625) < (1351018583/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_8_lo :
    (260658819/1000000000 : ℚ) < logSum 40 (4481567/19531250) ∧
      logSum 40 (4481567/19531250) < (2606588191/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_8_hi :
    (1303293763/5000000000 : ℚ) < logSum 40 (2240783/9765625) ∧
      logSum 40 (2240783/9765625) < (2606587527/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_9_lo :
    (2519262443/5000000000 : ℚ) < logSum 40 (3865249/9765625) ∧
      logSum 40 (3865249/9765625) < (5038524887/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_9_hi :
    (5038524039/10000000000 : ℚ) < logSum 40 (7730497/19531250) ∧
      logSum 40 (7730497/19531250) < (125963101/250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_10_lo :
    (264262719/10000000000 : ℚ) < logSum 40 (254689/9765625) ∧
      logSum 40 (254689/9765625) < (825821/31250000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_10_hi :
    (66065417/2500000000 : ℚ) < logSum 40 (254688/9765625) ∧
      logSum 40 (254688/9765625) < (264261669/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_11_lo :
    (2200349161/10000000000 : ℚ) < logSum 40 (1928801/9765625) ∧
      logSum 40 (1928801/9765625) < (1100174581/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_11_hi :
    (440069577/2000000000 : ℚ) < logSum 40 (77152/390625) ∧
      logSum 40 (77152/390625) < (1100173943/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_12_lo :
    (1977205741/5000000000 : ℚ) < logSum 40 (637924/1953125) ∧
      logSum 40 (637924/1953125) < (3954411483/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_12_hi :
    (1977204981/5000000000 : ℚ) < logSum 40 (3189619/9765625) ∧
      logSum 40 (3189619/9765625) < (3954409963/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_13_lo :
    (5555847809/10000000000 : ℚ) < logSum 40 (4162728/9765625) ∧
      logSum 40 (4162728/9765625) < (555584781/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_13_hi :
    (694480753/1250000000 : ℚ) < logSum 40 (4162727/9765625) ∧
      logSum 40 (4162727/9765625) < (222233841/400000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_14_lo :
    (19169307/2000000000 : ℚ) < logSum 40 (93153/9765625) ∧
      logSum 40 (93153/9765625) < (11980817/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_14_hi :
    (23961117/2500000000 : ℚ) < logSum 40 (93151/9765625) ∧
      logSum 40 (93151/9765625) < (95844469/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_15_lo :
    (1455180791/10000000000 : ℚ) < logSum 40 (1322517/9765625) ∧
      logSum 40 (1322517/9765625) < (181897599/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_15_hi :
    (727589211/5000000000 : ℚ) < logSum 40 (264503/1953125) ∧
      logSum 40 (264503/1953125) < (1455178423/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_16_lo :
    (271667127/1000000000 : ℚ) < logSum 40 (464633/1953125) ∧
      logSum 40 (464633/1953125) < (2716671271/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_16_hi :
    (1358334291/5000000000 : ℚ) < logSum 40 (2323163/9765625) ∧
      logSum 40 (2323163/9765625) < (2716668583/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_17_lo :
    (121622977/312500000 : ℚ) < logSum 40 (3148407/9765625) ∧
      logSum 40 (3148407/9765625) < (778387053/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_17_hi :
    (1945966121/5000000000 : ℚ) < logSum 40 (629681/1953125) ∧
      logSum 40 (629681/1953125) < (3891932243/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_18_lo :
    (4990551681/10000000000 : ℚ) < logSum 40 (6139/15625) ∧
      logSum 40 (6139/15625) < (2495275841/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_18_hi :
    (1247637077/2500000000 : ℚ) < logSum 40 (3836873/9765625) ∧
      logSum 40 (3836873/9765625) < (4990548309/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_19_lo :
    (752564121/1250000000 : ℚ) < logSum 40 (4417119/9765625) ∧
      logSum 40 (4417119/9765625) < (6020512969/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_19_hi :
    (1505127307/2500000000 : ℚ) < logSum 40 (4417117/9765625) ∧
      logSum 40 (4417117/9765625) < (6020509229/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_20_lo :
    (57073407/10000000000 : ℚ) < logSum 40 (55577/9765625) ∧
      logSum 40 (55577/9765625) < (222943/39062500 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_20_hi :
    (57069287/10000000000 : ℚ) < logSum 40 (55573/9765625) ∧
      logSum 40 (55573/9765625) < (7133661/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_21_lo :
    (121112301/1250000000 : ℚ) < logSum 40 (901797/9765625) ∧
      logSum 40 (901797/9765625) < (968898409/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_21_hi :
    (121111737/1250000000 : ℚ) < logSum 40 (901793/9765625) ∧
      logSum 40 (901793/9765625) < (968893897/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_22_lo :
    (1829421499/10000000000 : ℚ) < logSum 40 (1632653/9765625) ∧
      logSum 40 (1632653/9765625) < (3658843/20000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_22_hi :
    (1829416581/10000000000 : ℚ) < logSum 40 (1632649/9765625) ∧
      logSum 40 (1632649/9765625) < (914708291/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_23_lo :
    (264287731/1000000000 : ℚ) < logSum 40 (2268041/9765625) ∧
      logSum 40 (2268041/9765625) < (2642877311/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_23_hi :
    (105714879/400000000 : ℚ) < logSum 40 (2268037/9765625) ∧
      logSum 40 (2268037/9765625) < (330358997/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_24_lo :
    (3412953589/10000000000 : ℚ) < logSum 40 (2823741/9765625) ∧
      logSum 40 (2823741/9765625) < (341295359/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_24_hi :
    (3412947827/10000000000 : ℚ) < logSum 40 (2823737/9765625) ∧
      logSum 40 (2823737/9765625) < (853236957/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_25_lo :
    (2071428081/5000000000 : ℚ) < logSum 40 (3312381/9765625) ∧
      logSum 40 (3312381/9765625) < (4142856163/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_25_hi :
    (1035712491/2500000000 : ℚ) < logSum 40 (3312377/9765625) ∧
      logSum 40 (3312377/9765625) < (828569993/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_26_lo :
    (1208856993/2500000000 : ℚ) < logSum 40 (3744189/9765625) ∧
      logSum 40 (3744189/9765625) < (4835427973/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_26_hi :
    (483542133/1000000000 : ℚ) < logSum 40 (748837/1953125) ∧
      logSum 40 (748837/1953125) < (4835421331/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_27_lo :
    (2746578807/5000000000 : ℚ) < logSum 40 (4127493/9765625) ∧
      logSum 40 (4127493/9765625) < (1098631523/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_27_hi :
    (5493150519/10000000000 : ℚ) < logSum 40 (4127489/9765625) ∧
      logSum 40 (4127489/9765625) < (137328763/250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_28_lo :
    (3059138139/5000000000 : ℚ) < logSum 40 (4469153/9765625) ∧
      logSum 40 (4469153/9765625) < (6118276279/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_28_hi :
    (3059134363/5000000000 : ℚ) < logSum 40 (4469149/9765625) ∧
      logSum 40 (4469149/9765625) < (6118268727/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_29_lo :
    (6712755547/10000000000 : ℚ) < logSum 40 (4774841/9765625) ∧
      logSum 40 (4774841/9765625) < (1678188887/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_29_hi :
    (1678186883/2500000000 : ℚ) < logSum 40 (4774837/9765625) ∧
      logSum 40 (4774837/9765625) < (6712747533/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_30_lo :
    (86722897/2500000000 : ℚ) < logSum 40 (332953/9765625) ∧
      logSum 40 (332953/9765625) < (346891589/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_30_hi :
    (346883107/10000000000 : ℚ) < logSum 40 (66589/1953125) ∧
      logSum 40 (66589/1953125) < (86720777/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_31_lo :
    (885218093/10000000000 : ℚ) < logSum 40 (827313/9765625) ∧
      logSum 40 (827313/9765625) < (442609047/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76L_31_hi :
    (885209143/10000000000 : ℚ) < logSum 40 (165461/1953125) ∧
      logSum 40 (165461/1953125) < (110651143/1250000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `0` through `31` at shift `3/8`, width `128`. -/
noncomputable def kernelEntropy76Low : ℝ :=
  -(fejer 128 ((0 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((0 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((1 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((1 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((2 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((2 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((3 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((3 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((4 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((4 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((5 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((5 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((6 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((6 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((7 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((7 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((8 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((8 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((9 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((9 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((10 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((10 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((11 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((11 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((12 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((12 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((13 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((13 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((14 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((14 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((15 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((15 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((16 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((16 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((17 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((17 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((18 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((18 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((19 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((19 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((20 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((20 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((21 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((21 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((22 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((22 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((23 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((23 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((24 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((24 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((25 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((25 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((26 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((26 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((27 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((27 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((28 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((28 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((29 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((29 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((30 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((30 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((31 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((31 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- Residues `0` through `31` of `(9, 7, 6)`. -/
theorem entropy_nine_seven_six_low :
    (17260551/12500000 : ℝ) < kernelEntropy76Low ∧
      kernelEntropy76Low < (34521103/25000000 : ℝ) := by
  have h0 := mass_above (fejer 128 ((0 : ℝ) - (3 / 8 : ℝ)))
    (768759839/1250000000 : ℚ) (1230015743/2000000000 : ℚ)
    (481240161/1250000000 : ℚ) (769984257/2000000000 : ℚ)
    (38889617/80000000 : ℚ) (2430601063/5000000000 : ℚ)
    (121530053/250000000 : ℚ) (4861202121/10000000000 : ℚ) 0
    (of_real_le fejer_128_6_0.1 (by norm_num))
    (of_real_ge fejer_128_6_0.2 (by norm_num))
    (by
      have hhalf : Real.exp (-1) < (1 / 2 : ℝ) := by
        rw [Real.exp_neg]
        have hmul : (Real.exp 1)⁻¹ * 2 < 1 := by
          rw [inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
          exact Real.exp_one_gt_two
        have hinv : (Real.exp 1)⁻¹ < 1 * (2 : ℝ)⁻¹ :=
          (lt_mul_inv_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
        simpa using hinv
      have hlo : (1 / 2 : ℝ) < (768759839/1250000000 : ℚ) := by norm_num
      exact lt_trans hhalf hlo)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_0_lo.1 logSum_76L_0_lo.2
    logSum_76L_0_hi.1 logSum_76L_0_hi.2
    (by norm_num) (by norm_num)
    (by norm_num)
  have h1 := mass_below (fejer 128 ((1 : ℝ) - (3 / 8 : ℝ)))
    (2214139483/10000000000 : ℚ) (442827897/2000000000 : ℚ)
    (285860517/2500000000 : ℚ) (57172103/500000000 : ℚ)
    (1214268991/10000000000 : ℚ) (18972953/156250000 : ℚ)
    (607134491/5000000000 : ℚ) (1214268983/10000000000 : ℚ) 2
    (of_real_le fejer_128_6_1.1 (by norm_num))
    (of_real_ge fejer_128_6_1.2 (by norm_num))
    (lt_trans (by norm_num : ((442827897/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_1_lo.1 logSum_76L_1_lo.2
    logSum_76L_1_hi.1 logSum_76L_1_hi.2
    (by norm_num) (by norm_num)
  have h2 := mass_below (fejer 128 ((2 : ℝ) - (3 / 8 : ℝ)))
    (327683447/10000000000 : ℚ) (40960431/1250000000 : ℚ)
    (297316553/625000000 : ℚ) (37164569/78125000 : ℚ)
    (6457036079/10000000000 : ℚ) (80712951/125000000 : ℚ)
    (6457036049/10000000000 : ℚ) (129140721/200000000 : ℚ) 4
    (of_real_le fejer_128_6_2.1 (by norm_num))
    (of_real_ge fejer_128_6_2.2 (by norm_num))
    (lt_trans (by norm_num : ((40960431/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_2_lo.1 logSum_76L_2_lo.2
    logSum_76L_2_hi.1 logSum_76L_2_hi.2
    (by norm_num) (by norm_num)
  have h3 := mass_below (fejer 128 ((3 : ℝ) - (3 / 8 : ℝ)))
    (62841033/5000000000 : ℚ) (125682067/10000000000 : ℚ)
    (15283967/78125000 : ℚ) (30567933/156250000 : ℚ)
    (1088509281/5000000000 : ℚ) (2177018563/10000000000 : ℚ)
    (1088509241/5000000000 : ℚ) (2177018483/10000000000 : ℚ) 6
    (of_real_le fejer_128_6_3.1 (by norm_num))
    (of_real_ge fejer_128_6_3.2 (by norm_num))
    (lt_trans (by norm_num : ((125682067/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_3_lo.1 logSum_76L_3_lo.2
    logSum_76L_3_hi.1 logSum_76L_3_hi.2
    (by norm_num) (by norm_num)
  have h4 := mass_below (fejer 128 ((4 : ℝ) - (3 / 8 : ℝ)))
    (65987421/10000000000 : ℚ) (32993711/5000000000 : ℚ)
    (12137579/78125000 : ℚ) (6068789/39062500 : ℚ)
    (1688459751/10000000000 : ℚ) (211057469/1250000000 : ℚ)
    (1688459599/10000000000 : ℚ) (4221149/25000000 : ℚ) 7
    fejer_128_6_4.1
    fejer_128_6_4.2
    (lt_trans (by norm_num : ((32993711/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_4_lo.1 logSum_76L_4_lo.2
    logSum_76L_4_hi.1 logSum_76L_4_hi.2
    (by norm_num) (by norm_num)
  have h5 := mass_below (fejer 128 ((5 : ℝ) - (3 / 8 : ℝ)))
    (40604451/10000000000 : ℚ) (10151113/2500000000 : ℚ)
    (37520549/78125000 : ℚ) (9380137/19531250 : ℚ)
    (6544324169/10000000000 : ℚ) (654432417/1000000000 : ℚ)
    (3272161961/5000000000 : ℚ) (6544323923/10000000000 : ℚ) 7
    fejer_128_6_5.1
    fejer_128_6_5.2
    (lt_trans (by norm_num : ((10151113/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_5_lo.1 logSum_76L_5_lo.2
    logSum_76L_5_hi.1 logSum_76L_5_hi.2
    (by norm_num) (by norm_num)
  have h6 := mass_below (fejer 128 ((6 : ℝ) - (3 / 8 : ℝ)))
    (27507231/10000000000 : ℚ) (859601/312500000 : ℚ)
    (11555269/39062500 : ℚ) (2888817/9765625 : ℚ)
    (3507140119/10000000000 : ℚ) (87678503/250000000 : ℚ)
    (701427951/2000000000 : ℚ) (876784939/2500000000 : ℚ) 8
    fejer_128_6_6.1
    fejer_128_6_6.2
    (lt_trans (by norm_num : ((859601/312500000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_6_lo.1 logSum_76L_6_lo.2
    logSum_76L_6_hi.1 logSum_76L_6_hi.2
    (by norm_num) (by norm_num)
  have h7 := mass_below (fejer 128 ((7 : ℝ) - (3 / 8 : ℝ)))
    (3975759/2000000000 : ℚ) (4969699/2500000000 : ℚ)
    (3836741/7812500 : ℚ) (4795926/9765625 : ℚ)
    (6755093417/10000000000 : ℚ) (3377546709/5000000000 : ℚ)
    (3377546457/5000000000 : ℚ) (1351018583/2000000000 : ℚ) 8
    fejer_128_6_7.1
    fejer_128_6_7.2
    (lt_trans (by norm_num : ((4969699/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_7_lo.1 logSum_76L_7_lo.2
    logSum_76L_7_hi.1 logSum_76L_7_hi.2
    (by norm_num) (by norm_num)
  have h8 := mass_below (fejer 128 ((8 : ℝ) - (3 / 8 : ℝ)))
    (15049683/10000000000 : ℚ) (3762421/2500000000 : ℚ)
    (4481567/19531250 : ℚ) (2240783/9765625 : ℚ)
    (260658819/1000000000 : ℚ) (2606588191/10000000000 : ℚ)
    (1303293763/5000000000 : ℚ) (2606587527/10000000000 : ℚ) 9
    fejer_128_6_8.1
    fejer_128_6_8.2
    (lt_trans (by norm_num : ((3762421/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_8_lo.1 logSum_76L_8_lo.2
    logSum_76L_8_hi.1 logSum_76L_8_hi.2
    (by norm_num) (by norm_num)
  have h9 := mass_below (fejer 128 ((9 : ℝ) - (3 / 8 : ℝ)))
    (737547/625000000 : ℚ) (11800753/10000000000 : ℚ)
    (3865249/9765625 : ℚ) (7730497/19531250 : ℚ)
    (2519262443/5000000000 : ℚ) (5038524887/10000000000 : ℚ)
    (5038524039/10000000000 : ℚ) (125963101/250000000 : ℚ) 9
    fejer_128_6_9.1
    fejer_128_6_9.2
    (lt_trans (by norm_num : ((11800753/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_9_lo.1 logSum_76L_9_lo.2
    logSum_76L_9_hi.1 logSum_76L_9_hi.2
    (by norm_num) (by norm_num)
  have h10 := mass_below (fejer 128 ((10 : ℝ) - (3 / 8 : ℝ)))
    (1188867/1250000000 : ℚ) (9510937/10000000000 : ℚ)
    (254689/9765625 : ℚ) (254688/9765625 : ℚ)
    (264262719/10000000000 : ℚ) (825821/31250000 : ℚ)
    (66065417/2500000000 : ℚ) (264261669/10000000000 : ℚ) 10
    fejer_128_6_10.1
    fejer_128_6_10.2
    (lt_trans (by norm_num : ((9510937/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_10_lo.1 logSum_76L_10_lo.2
    logSum_76L_10_hi.1 logSum_76L_10_hi.2
    (by norm_num) (by norm_num)
  have h11 := mass_below (fejer 128 ((11 : ℝ) - (3 / 8 : ℝ)))
    (979603/1250000000 : ℚ) (313473/400000000 : ℚ)
    (1928801/9765625 : ℚ) (77152/390625 : ℚ)
    (2200349161/10000000000 : ℚ) (1100174581/5000000000 : ℚ)
    (440069577/2000000000 : ℚ) (1100173943/5000000000 : ℚ) 10
    fejer_128_6_11.1
    fejer_128_6_11.2
    (lt_trans (by norm_num : ((313473/400000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_11_lo.1 logSum_76L_11_lo.2
    logSum_76L_11_hi.1 logSum_76L_11_hi.2
    (by norm_num) (by norm_num)
  have h12 := mass_below (fejer 128 ((12 : ℝ) - (3 / 8 : ℝ)))
    (1315201/2000000000 : ℚ) (3288003/5000000000 : ℚ)
    (637924/1953125 : ℚ) (3189619/9765625 : ℚ)
    (1977205741/5000000000 : ℚ) (3954411483/10000000000 : ℚ)
    (1977204981/5000000000 : ℚ) (3954409963/10000000000 : ℚ) 10
    fejer_128_6_12.1
    fejer_128_6_12.2
    (lt_trans (by norm_num : ((3288003/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_12_lo.1 logSum_76L_12_lo.2
    logSum_76L_12_hi.1 logSum_76L_12_hi.2
    (by norm_num) (by norm_num)
  have h13 := mass_below (fejer 128 ((13 : ℝ) - (3 / 8 : ℝ)))
    (5602897/10000000000 : ℚ) (2801449/5000000000 : ℚ)
    (4162728/9765625 : ℚ) (4162727/9765625 : ℚ)
    (5555847809/10000000000 : ℚ) (555584781/1000000000 : ℚ)
    (694480753/1250000000 : ℚ) (222233841/400000000 : ℚ) 10
    fejer_128_6_13.1
    fejer_128_6_13.2
    (lt_trans (by norm_num : ((2801449/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_13_lo.1 logSum_76L_13_lo.2
    logSum_76L_13_hi.1 logSum_76L_13_hi.2
    (by norm_num) (by norm_num)
  have h14 := mass_below (fejer 128 ((14 : ℝ) - (3 / 8 : ℝ)))
    (1209059/2500000000 : ℚ) (4836237/10000000000 : ℚ)
    (93153/9765625 : ℚ) (93151/9765625 : ℚ)
    (19169307/2000000000 : ℚ) (11980817/1250000000 : ℚ)
    (23961117/2500000000 : ℚ) (95844469/10000000000 : ℚ) 11
    fejer_128_6_14.1
    fejer_128_6_14.2
    (lt_trans (by norm_num : ((4836237/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_14_lo.1 logSum_76L_14_lo.2
    logSum_76L_14_hi.1 logSum_76L_14_hi.2
    (by norm_num) (by norm_num)
  have h15 := mass_below (fejer 128 ((15 : ℝ) - (3 / 8 : ℝ)))
    (2110777/5000000000 : ℚ) (844311/2000000000 : ℚ)
    (1322517/9765625 : ℚ) (264503/1953125 : ℚ)
    (1455180791/10000000000 : ℚ) (181897599/1250000000 : ℚ)
    (727589211/5000000000 : ℚ) (1455178423/10000000000 : ℚ) 11
    fejer_128_6_15.1
    fejer_128_6_15.2
    (lt_trans (by norm_num : ((844311/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_15_lo.1 logSum_76L_15_lo.2
    logSum_76L_15_hi.1 logSum_76L_15_hi.2
    (by norm_num) (by norm_num)
  have h16 := mass_below (fejer 128 ((16 : ℝ) - (3 / 8 : ℝ)))
    (372123/1000000000 : ℚ) (3721231/10000000000 : ℚ)
    (464633/1953125 : ℚ) (2323163/9765625 : ℚ)
    (271667127/1000000000 : ℚ) (2716671271/10000000000 : ℚ)
    (1358334291/5000000000 : ℚ) (2716668583/10000000000 : ℚ) 11
    fejer_128_6_16.1
    fejer_128_6_16.2
    (lt_trans (by norm_num : ((3721231/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_16_lo.1 logSum_76L_16_lo.2
    logSum_76L_16_hi.1 logSum_76L_16_hi.2
    (by norm_num) (by norm_num)
  have h17 := mass_below (fejer 128 ((17 : ℝ) - (3 / 8 : ℝ)))
    (3308609/10000000000 : ℚ) (330861/1000000000 : ℚ)
    (3148407/9765625 : ℚ) (629681/1953125 : ℚ)
    (121622977/312500000 : ℚ) (778387053/2000000000 : ℚ)
    (1945966121/5000000000 : ℚ) (3891932243/10000000000 : ℚ) 11
    fejer_128_6_17.1
    fejer_128_6_17.2
    (lt_trans (by norm_num : ((330861/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_17_lo.1 logSum_76L_17_lo.2
    logSum_76L_17_hi.1 logSum_76L_17_hi.2
    (by norm_num) (by norm_num)
  have h18 := mass_below (fejer 128 ((18 : ℝ) - (3 / 8 : ℝ)))
    (4743/16000000 : ℚ) (370547/1250000000 : ℚ)
    (6139/15625 : ℚ) (3836873/9765625 : ℚ)
    (4990551681/10000000000 : ℚ) (2495275841/5000000000 : ℚ)
    (1247637077/2500000000 : ℚ) (4990548309/10000000000 : ℚ) 11
    fejer_128_6_18.1
    fejer_128_6_18.2
    (lt_trans (by norm_num : ((370547/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_18_lo.1 logSum_76L_18_lo.2
    logSum_76L_18_hi.1 logSum_76L_18_hi.2
    (by norm_num) (by norm_num)
  have h19 := mass_below (fejer 128 ((19 : ℝ) - (3 / 8 : ℝ)))
    (2674253/10000000000 : ℚ) (1337127/5000000000 : ℚ)
    (4417119/9765625 : ℚ) (4417117/9765625 : ℚ)
    (752564121/1250000000 : ℚ) (6020512969/10000000000 : ℚ)
    (1505127307/2500000000 : ℚ) (6020509229/10000000000 : ℚ) 11
    fejer_128_6_19.1
    fejer_128_6_19.2
    (lt_trans (by norm_num : ((1337127/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_19_lo.1 logSum_76L_19_lo.2
    logSum_76L_19_hi.1 logSum_76L_19_hi.2
    (by norm_num) (by norm_num)
  have h20 := mass_below (fejer 128 ((20 : ℝ) - (3 / 8 : ℝ)))
    (303439/1250000000 : ℚ) (2427513/10000000000 : ℚ)
    (55577/9765625 : ℚ) (55573/9765625 : ℚ)
    (57073407/10000000000 : ℚ) (222943/39062500 : ℚ)
    (57069287/10000000000 : ℚ) (7133661/1250000000 : ℚ) 12
    fejer_128_6_20.1
    fejer_128_6_20.2
    (lt_trans (by norm_num : ((2427513/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_20_lo.1 logSum_76L_20_lo.2
    logSum_76L_20_hi.1 logSum_76L_20_hi.2
    (by norm_num) (by norm_num)
  have h21 := mass_below (fejer 128 ((21 : ℝ) - (3 / 8 : ℝ)))
    (2215957/10000000000 : ℚ) (1107979/5000000000 : ℚ)
    (901797/9765625 : ℚ) (901793/9765625 : ℚ)
    (121112301/1250000000 : ℚ) (968898409/10000000000 : ℚ)
    (121111737/1250000000 : ℚ) (968893897/10000000000 : ℚ) 12
    fejer_128_6_21.1
    fejer_128_6_21.2
    (lt_trans (by norm_num : ((1107979/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_21_lo.1 logSum_76L_21_lo.2
    logSum_76L_21_hi.1 logSum_76L_21_hi.2
    (by norm_num) (by norm_num)
  have h22 := mass_below (fejer 128 ((22 : ℝ) - (3 / 8 : ℝ)))
    (2033243/10000000000 : ℚ) (508311/2500000000 : ℚ)
    (1632653/9765625 : ℚ) (1632649/9765625 : ℚ)
    (1829421499/10000000000 : ℚ) (3658843/20000000 : ℚ)
    (1829416581/10000000000 : ℚ) (914708291/5000000000 : ℚ) 12
    fejer_128_6_22.1
    fejer_128_6_22.2
    (lt_trans (by norm_num : ((508311/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_22_lo.1 logSum_76L_22_lo.2
    logSum_76L_22_hi.1 logSum_76L_22_hi.2
    (by norm_num) (by norm_num)
  have h23 := mass_below (fejer 128 ((23 : ℝ) - (3 / 8 : ℝ)))
    (468599/2500000000 : ℚ) (1874397/10000000000 : ℚ)
    (2268041/9765625 : ℚ) (2268037/9765625 : ℚ)
    (264287731/1000000000 : ℚ) (2642877311/10000000000 : ℚ)
    (105714879/400000000 : ℚ) (330358997/1250000000 : ℚ) 12
    fejer_128_6_23.1
    fejer_128_6_23.2
    (lt_trans (by norm_num : ((1874397/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_23_lo.1 logSum_76L_23_lo.2
    logSum_76L_23_hi.1 logSum_76L_23_hi.2
    (by norm_num) (by norm_num)
  have h24 := mass_below (fejer 128 ((24 : ℝ) - (3 / 8 : ℝ)))
    (1735471/10000000000 : ℚ) (108467/625000000 : ℚ)
    (2823741/9765625 : ℚ) (2823737/9765625 : ℚ)
    (3412953589/10000000000 : ℚ) (341295359/1000000000 : ℚ)
    (3412947827/10000000000 : ℚ) (853236957/2500000000 : ℚ) 12
    fejer_128_6_24.1
    fejer_128_6_24.2
    (lt_trans (by norm_num : ((108467/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_24_lo.1 logSum_76L_24_lo.2
    logSum_76L_24_hi.1 logSum_76L_24_hi.2
    (by norm_num) (by norm_num)
  have h25 := mass_below (fejer 128 ((25 : ℝ) - (3 / 8 : ℝ)))
    (1613311/10000000000 : ℚ) (3151/19531250 : ℚ)
    (3312381/9765625 : ℚ) (3312377/9765625 : ℚ)
    (2071428081/5000000000 : ℚ) (4142856163/10000000000 : ℚ)
    (1035712491/2500000000 : ℚ) (828569993/2000000000 : ℚ) 12
    fejer_128_6_25.1
    fejer_128_6_25.2
    (lt_trans (by norm_num : ((3151/19531250 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_25_lo.1 logSum_76L_25_lo.2
    logSum_76L_25_hi.1 logSum_76L_25_hi.2
    (by norm_num) (by norm_num)
  have h26 := mass_below (fejer 128 ((26 : ℝ) - (3 / 8 : ℝ)))
    (1505359/10000000000 : ℚ) (18817/125000000 : ℚ)
    (3744189/9765625 : ℚ) (748837/1953125 : ℚ)
    (1208856993/2500000000 : ℚ) (4835427973/10000000000 : ℚ)
    (483542133/1000000000 : ℚ) (4835421331/10000000000 : ℚ) 12
    fejer_128_6_26.1
    fejer_128_6_26.2
    (lt_trans (by norm_num : ((18817/125000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_26_lo.1 logSum_76L_26_lo.2
    logSum_76L_26_hi.1 logSum_76L_26_hi.2
    (by norm_num) (by norm_num)
  have h27 := mass_below (fejer 128 ((27 : ℝ) - (3 / 8 : ℝ)))
    (1409533/10000000000 : ℚ) (704767/5000000000 : ℚ)
    (4127493/9765625 : ℚ) (4127489/9765625 : ℚ)
    (2746578807/5000000000 : ℚ) (1098631523/2000000000 : ℚ)
    (5493150519/10000000000 : ℚ) (137328763/250000000 : ℚ) 12
    fejer_128_6_27.1
    fejer_128_6_27.2
    (lt_trans (by norm_num : ((704767/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_27_lo.1 logSum_76L_27_lo.2
    logSum_76L_27_hi.1 logSum_76L_27_hi.2
    (by norm_num) (by norm_num)
  have h28 := mass_below (fejer 128 ((28 : ℝ) - (3 / 8 : ℝ)))
    (662059/5000000000 : ℚ) (1324119/10000000000 : ℚ)
    (4469153/9765625 : ℚ) (4469149/9765625 : ℚ)
    (3059138139/5000000000 : ℚ) (6118276279/10000000000 : ℚ)
    (3059134363/5000000000 : ℚ) (6118268727/10000000000 : ℚ) 12
    fejer_128_6_28.1
    fejer_128_6_28.2
    (lt_trans (by norm_num : ((1324119/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_28_lo.1 logSum_76L_28_lo.2
    logSum_76L_28_hi.1 logSum_76L_28_hi.2
    (by norm_num) (by norm_num)
  have h29 := mass_below (fejer 128 ((29 : ℝ) - (3 / 8 : ℝ)))
    (77981/625000000 : ℚ) (1247697/10000000000 : ℚ)
    (4774841/9765625 : ℚ) (4774837/9765625 : ℚ)
    (6712755547/10000000000 : ℚ) (1678188887/2500000000 : ℚ)
    (1678186883/2500000000 : ℚ) (6712747533/10000000000 : ℚ) 12
    fejer_128_6_29.1
    fejer_128_6_29.2
    (lt_trans (by norm_num : ((1247697/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_29_lo.1 logSum_76L_29_lo.2
    logSum_76L_29_hi.1 logSum_76L_29_hi.2
    (by norm_num) (by norm_num)
  have h30 := mass_below (fejer 128 ((30 : ℝ) - (3 / 8 : ℝ)))
    (294771/2500000000 : ℚ) (235817/2000000000 : ℚ)
    (332953/9765625 : ℚ) (66589/1953125 : ℚ)
    (86722897/2500000000 : ℚ) (346891589/10000000000 : ℚ)
    (346883107/10000000000 : ℚ) (86720777/2500000000 : ℚ) 13
    fejer_128_6_30.1
    fejer_128_6_30.2
    (lt_trans (by norm_num : ((235817/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_30_lo.1 logSum_76L_30_lo.2
    logSum_76L_30_hi.1 logSum_76L_30_hi.2
    (by norm_num) (by norm_num)
  have h31 := mass_below (fejer 128 ((31 : ℝ) - (3 / 8 : ℝ)))
    (1117289/10000000000 : ℚ) (111729/1000000000 : ℚ)
    (827313/9765625 : ℚ) (165461/1953125 : ℚ)
    (885218093/10000000000 : ℚ) (442609047/5000000000 : ℚ)
    (885209143/10000000000 : ℚ) (110651143/1250000000 : ℚ) 13
    fejer_128_6_31.1
    fejer_128_6_31.2
    (lt_trans (by norm_num : ((111729/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76L_31_lo.1 logSum_76L_31_lo.2
    logSum_76L_31_hi.1 logSum_76L_31_hi.2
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
  have hprinted_lo : (17260551/12500000 : ℝ) <
      -((1230015743/2000000000 : ℚ) : ℝ) *
            (-((0 : ℕ) : ℝ) - ((121530053/250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2214139483/10000000000 : ℚ) : ℝ) *
            (-((2 : ℕ) : ℝ) - ((1214268991/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((327683447/10000000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((6457036079/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((62841033/5000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((1088509281/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((65987421/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((1688459751/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((40604451/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((6544324169/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((27507231/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((3507140119/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3975759/2000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((6755093417/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((15049683/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((260658819/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((737547/625000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2519262443/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1188867/1250000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((264262719/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((979603/1250000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((2200349161/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1315201/2000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((1977205741/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5602897/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((5555847809/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1209059/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((19169307/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2110777/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1455180791/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((372123/1000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((271667127/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3308609/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((121622977/312500000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4743/16000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((4990551681/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2674253/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((752564121/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((303439/1250000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((57073407/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2215957/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((121112301/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2033243/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1829421499/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((468599/2500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((264287731/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1735471/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3412953589/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1613311/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2071428081/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1505359/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1208856993/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1409533/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2746578807/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((662059/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3059138139/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((77981/625000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((6712755547/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((294771/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((86722897/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1117289/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((885218093/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((768759839/1250000000 : ℚ) : ℝ) *
            (-((0 : ℕ) : ℝ) - ((2430601063/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((442827897/2000000000 : ℚ) : ℝ) *
            (-((2 : ℕ) : ℝ) - ((1214268983/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((40960431/1250000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((129140721/200000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((125682067/10000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((2177018483/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((32993711/5000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((4221149/25000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((10151113/2500000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((6544323923/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((859601/312500000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((876784939/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4969699/2500000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((1351018583/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3762421/2500000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2606587527/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((11800753/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((125963101/250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((9510937/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((264261669/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((313473/400000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((1100173943/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3288003/5000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((3954409963/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2801449/5000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((222233841/400000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4836237/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((95844469/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((844311/2000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1455178423/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3721231/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2716668583/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((330861/1000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((3891932243/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((370547/1250000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((4990548309/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1337127/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((6020509229/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2427513/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((7133661/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1107979/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((968893897/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((508311/2500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((914708291/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1874397/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((330358997/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((108467/625000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((853236957/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3151/19531250 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((828569993/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((18817/125000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((4835421331/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((704767/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((137328763/250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1324119/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((6118268727/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1247697/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((6712747533/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((235817/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((86720777/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((111729/1000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((110651143/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (34521103/25000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (17260551/12500000 : ℝ) < kernelEntropy76Low := by
    unfold kernelEntropy76Low
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy76Low < (34521103/25000000 : ℝ) := by
    unfold kernelEntropy76Low
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

end

end BotgeLean
