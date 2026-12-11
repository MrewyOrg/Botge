/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.Kernel63Lo
public import BotgeLean.KernelW6_0
public import BotgeLean.KernelW6_1

/-!
# Low half of the `(10, 6, 3)` kernel

Residues `0` through `31` of the width-6 kernel at shift `3/10`.
Their entropy lies in `(1.09493558, 1.09493562)`.
Residues `32` through `63` are the other half.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_63L_0_lo :
    (1526562933/5000000000 : ℚ) < logSum 40 (526214009/2000000000) ∧
      logSum 40 (526214009/2000000000) < (3053125867/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_0_hi :
    (1526562931/5000000000 : ℚ) < logSum 40 (1315535021/5000000000) ∧
      logSum 40 (1315535021/5000000000) < (3053125863/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_1_lo :
    (1226585311/2000000000 : ℚ) < logSum 40 (57304407/125000000) ∧
      logSum 40 (57304407/125000000) < (1533231639/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_1_hi :
    (6132926547/10000000000 : ℚ) < logSum 40 (1146088139/2500000000) ∧
      logSum 40 (1146088139/2500000000) < (1533231637/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_2_lo :
    (1532646627/5000000000 : ℚ) < logSum 40 (41250479/156250000) ∧
      logSum 40 (41250479/156250000) < (613058651/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_2_hi :
    (3065293211/10000000000 : ℚ) < logSum 40 (82500957/312500000) ∧
      logSum 40 (82500957/312500000) < (766323303/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_3_lo :
    (267546131/500000000 : ℚ) < logSum 40 (4046726/9765625) ∧
      logSum 40 (4046726/9765625) < (5350922621/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_3_hi :
    (5350922511/10000000000 : ℚ) < logSum 40 (12949523/31250000) ∧
      logSum 40 (12949523/31250000) < (334432657/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_4_lo :
    (1167395207/2500000000 : ℚ) < logSum 40 (1457397/3906250) ∧
      logSum 40 (1457397/3906250) < (4669580829/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_4_hi :
    (291848789/625000000 : ℚ) < logSum 40 (29147939/78125000) ∧
      logSum 40 (29147939/78125000) < (7471329/16000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_5_lo :
    (1227520067/5000000000 : ℚ) < logSum 40 (850351/3906250) ∧
      logSum 40 (850351/3906250) < (491008027/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_5_hi :
    (2455039807/10000000000 : ℚ) < logSum 40 (8503509/39062500) ∧
      logSum 40 (8503509/39062500) < (38359997/156250000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_6_lo :
    (622921327/1000000000 : ℚ) < logSum 40 (18110343/39062500) ∧
      logSum 40 (18110343/39062500) < (6229213271/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_6_hi :
    (778651599/1250000000 : ℚ) < logSum 40 (9055171/19531250) ∧
      logSum 40 (9055171/19531250) < (6229212793/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_7_lo :
    (2430347969/10000000000 : ℚ) < logSum 40 (421398/1953125) ∧
      logSum 40 (421398/1953125) < (243034797/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_7_hi :
    (607586829/2500000000 : ℚ) < logSum 40 (4213979/19531250) ∧
      logSum 40 (4213979/19531250) < (2430347317/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_8_lo :
    (5095965553/10000000000 : ℚ) < logSum 40 (3899044/9765625) ∧
      logSum 40 (3899044/9765625) < (2547982777/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_8_hi :
    (5095964701/10000000000 : ℚ) < logSum 40 (7798087/19531250) ∧
      logSum 40 (7798087/19531250) < (2547982351/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_9_lo :
    (473373601/10000000000 : ℚ) < logSum 40 (451508/9765625) ∧
      logSum 40 (451508/9765625) < (236686801/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_9_hi :
    (473372527/10000000000 : ℚ) < logSum 40 (451507/9765625) ∧
      logSum 40 (451507/9765625) < (29585783/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_10_lo :
    (499917797/2000000000 : ℚ) < logSum 40 (2159836/9765625) ∧
      logSum 40 (2159836/9765625) < (1249794493/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_10_hi :
    (249958767/1000000000 : ℚ) < logSum 40 (431967/1953125) ∧
      logSum 40 (431967/1953125) < (2499587671/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_11_lo :
    (2147640807/5000000000 : ℚ) < logSum 40 (3409999/9765625) ∧
      logSum 40 (3409999/9765625) < (859056323/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_11_hi :
    (4295280041/10000000000 : ℚ) < logSum 40 (3409998/9765625) ∧
      logSum 40 (3409998/9765625) < (2147640021/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_12_lo :
    (5898528543/10000000000 : ℚ) < logSum 40 (4351476/9765625) ∧
      logSum 40 (4351476/9765625) < (184329017/312500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_12_hi :
    (737315837/1250000000 : ℚ) < logSum 40 (174059/390625) ∧
      logSum 40 (174059/390625) < (5898526697/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_13_lo :
    (406481429/10000000000 : ℚ) < logSum 40 (77799/1953125) ∧
      logSum 40 (77799/1953125) < (40648143/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_13_hi :
    (6351239/156250000 : ℚ) < logSum 40 (388993/9765625) ∧
      logSum 40 (388993/9765625) < (406479297/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_14_lo :
    (106507689/625000000 : ℚ) < logSum 40 (1530107/9765625) ∧
      logSum 40 (1530107/9765625) < (68164921/400000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_14_hi :
    (426030149/2500000000 : ℚ) < logSum 40 (306021/1953125) ∧
      logSum 40 (306021/1953125) < (1704120597/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_15_lo :
    (1438645717/5000000000 : ℚ) < logSum 40 (2441751/9765625) ∧
      logSum 40 (2441751/9765625) < (575458287/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_15_hi :
    (2877288703/10000000000 : ℚ) < logSum 40 (2441749/9765625) ∧
      logSum 40 (2441749/9765625) < (11239409/39062500 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_16_lo :
    (3939803859/10000000000 : ℚ) < logSum 40 (3180007/9765625) ∧
      logSum 40 (3180007/9765625) < (196990193/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_16_hi :
    (1969900411/5000000000 : ℚ) < logSum 40 (636001/1953125) ∧
      logSum 40 (636001/1953125) < (3939800823/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_17_lo :
    (2451420661/5000000000 : ℚ) < logSum 40 (756929/1953125) ∧
      logSum 40 (756929/1953125) < (4902841323/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_17_hi :
    (2451418989/5000000000 : ℚ) < logSum 40 (3784643/9765625) ∧
      logSum 40 (3784643/9765625) < (4902837979/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_18_lo :
    (5775558227/10000000000 : ℚ) < logSum 40 (4284487/9765625) ∧
      logSum 40 (4284487/9765625) < (1443889557/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_18_hi :
    (2887777289/5000000000 : ℚ) < logSum 40 (856897/1953125) ∧
      logSum 40 (856897/1953125) < (5775554579/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_19_lo :
    (6565519417/10000000000 : ℚ) < logSum 40 (940163/1953125) ∧
      logSum 40 (940163/1953125) < (3282759709/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_19_hi :
    (1641378867/2500000000 : ℚ) < logSum 40 (4700813/9765625) ∧
      logSum 40 (4700813/9765625) < (6565515469/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_20_lo :
    (347544659/10000000000 : ℚ) < logSum 40 (333569/9765625) ∧
      logSum 40 (333569/9765625) < (17377233/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_20_hi :
    (173770209/5000000000 : ℚ) < logSum 40 (66713/1953125) ∧
      logSum 40 (66713/1953125) < (347540419/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_21_lo :
    (494931959/5000000000 : ℚ) < logSum 40 (920361/9765625) ∧
      logSum 40 (920361/9765625) < (989863919/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_21_hi :
    (247464849/2500000000 : ℚ) < logSum 40 (920357/9765625) ∧
      logSum 40 (920357/9765625) < (989859397/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_22_lo :
    (1565428379/10000000000 : ℚ) < logSum 40 (1415089/9765625) ∧
      logSum 40 (1415089/9765625) < (78271419/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_22_hi :
    (1565423589/10000000000 : ℚ) < logSum 40 (283017/1953125) ∧
      logSum 40 (283017/1953125) < (156542359/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_23_lo :
    (1038994859/5000000000 : ℚ) < logSum 40 (1832321/9765625) ∧
      logSum 40 (1832321/9765625) < (2077989719/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_23_hi :
    (519496169/2500000000 : ℚ) < logSum 40 (1832317/9765625) ∧
      logSum 40 (1832317/9765625) < (2077984677/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_24_lo :
    (1265344321/5000000000 : ℚ) < logSum 40 (2183453/9765625) ∧
      logSum 40 (2183453/9765625) < (2530688643/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_24_hi :
    (1265341683/5000000000 : ℚ) < logSum 40 (2183449/9765625) ∧
      logSum 40 (2183449/9765625) < (2530683367/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_25_lo :
    (182886937/625000000 : ℚ) < logSum 40 (2477477/9765625) ∧
      logSum 40 (2477477/9765625) < (2926190993/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_25_hi :
    (91443297/312500000 : ℚ) < logSum 40 (2477473/9765625) ∧
      logSum 40 (2477473/9765625) < (585237101/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_26_lo :
    (3266707973/10000000000 : ℚ) < logSum 40 (2721473/9765625) ∧
      logSum 40 (2721473/9765625) < (1633353987/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_26_hi :
    (1633351147/5000000000 : ℚ) < logSum 40 (2721469/9765625) ∧
      logSum 40 (2721469/9765625) < (653340459/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_27_lo :
    (3554085461/10000000000 : ℚ) < logSum 40 (116841/390625) ∧
      logSum 40 (116841/390625) < (1777042731/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_27_hi :
    (3554079617/10000000000 : ℚ) < logSum 40 (2921021/9765625) ∧
      logSum 40 (2921021/9765625) < (1777039809/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_28_lo :
    (1894916043/5000000000 : ℚ) < logSum 40 (3080497/9765625) ∧
      logSum 40 (3080497/9765625) < (3789832087/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_28_hi :
    (3789826103/10000000000 : ℚ) < logSum 40 (3080493/9765625) ∧
      logSum 40 (3080493/9765625) < (473728263/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_29_lo :
    (3975152243/10000000000 : ℚ) < logSum 40 (640649/1953125) ∧
      logSum 40 (640649/1953125) < (993788061/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_29_hi :
    (993786537/2500000000 : ℚ) < logSum 40 (3203241/9765625) ∧
      logSum 40 (3203241/9765625) < (3975146149/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_30_lo :
    (2055486359/5000000000 : ℚ) < logSum 40 (3291773/9765625) ∧
      logSum 40 (3291773/9765625) < (4110972719/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_30_hi :
    (4110966539/10000000000 : ℚ) < logSum 40 (3291769/9765625) ∧
      logSum 40 (3291769/9765625) < (205548327/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_31_lo :
    (1049490757/2500000000 : ℚ) < logSum 40 (669569/1953125) ∧
      logSum 40 (669569/1953125) < (4197963029/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63L_31_hi :
    (839591359/2000000000 : ℚ) < logSum 40 (3347841/9765625) ∧
      logSum 40 (3347841/9765625) < (1049489199/2500000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `0` through `31` at shift `3/10`. -/
noncomputable def kernelEntropy63Low : ℝ :=
  -(fejer 64 ((0 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((0 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((1 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((1 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((2 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((2 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((3 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((3 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((4 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((4 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((5 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((5 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((6 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((6 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((7 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((7 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((8 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((8 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((9 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((9 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((10 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((10 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((11 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((11 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((12 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((12 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((13 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((13 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((14 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((14 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((15 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((15 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((16 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((16 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((17 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((17 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((18 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((18 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((19 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((19 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((20 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((20 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((21 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((21 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((22 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((22 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((23 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((23 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((24 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((24 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((25 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((25 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((26 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((26 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((27 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((27 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((28 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((28 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((29 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((29 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((30 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((30 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((31 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((31 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- Low-half entropy at `(10, 6, 3)`, residues `0` through `31`. -/
theorem entropy_ten_six_three_low :
    (54746779/50000000 : ℝ) < kernelEntropy63Low ∧
      kernelEntropy63Low < (54746781/50000000 : ℝ) := by
  have h0 := mass_above (fejer 64 ((0 : ℝ) - (3 / 10 : ℝ)))
    (1473785991/2000000000 : ℚ) (3684464979/5000000000 : ℚ)
    (526214009/2000000000 : ℚ) (1315535021/5000000000 : ℚ)
    (1526562933/5000000000 : ℚ) (3053125867/10000000000 : ℚ)
    (1526562931/5000000000 : ℚ) (3053125863/10000000000 : ℚ) 0
    (of_real_le fejer_64_3_0.1 (by norm_num))
    (of_real_ge fejer_64_3_0.2 (by norm_num))
    (by
      have hhalf : Real.exp (-1) < (1 / 2 : ℝ) := by
        rw [Real.exp_neg]
        have hmul : (Real.exp 1)⁻¹ * 2 < 1 := by
          rw [inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
          exact Real.exp_one_gt_two
        have hinv : (Real.exp 1)⁻¹ < 1 * (2 : ℝ)⁻¹ :=
          (lt_mul_inv_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
        simpa using hinv
      have hlo : (1 / 2 : ℝ) < (1473785991/2000000000 : ℚ) := by norm_num
      exact lt_trans hhalf hlo)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_0_lo.1 logSum_63L_0_lo.2
    logSum_63L_0_hi.1 logSum_63L_0_hi.2
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := mass_below (fejer 64 ((1 : ℝ) - (3 / 10 : ℝ)))
    (67695593/500000000 : ℚ) (1353911861/10000000000 : ℚ)
    (57304407/125000000 : ℚ) (1146088139/2500000000 : ℚ)
    (1226585311/2000000000 : ℚ) (1533231639/2500000000 : ℚ)
    (6132926547/10000000000 : ℚ) (1533231637/2500000000 : ℚ) 2
    (of_real_le fejer_64_3_1.1 (by norm_num))
    (of_real_ge fejer_64_3_1.2 (by norm_num))
    (lt_trans (by norm_num : ((1353911861/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_1_lo.1 logSum_63L_1_lo.2
    logSum_63L_1_hi.1 logSum_63L_1_hi.2
    (by norm_num) (by norm_num)
  have h2 := mass_below (fejer 64 ((2 : ℝ) - (3 / 10 : ℝ)))
    (114999521/5000000000 : ℚ) (229999043/10000000000 : ℚ)
    (41250479/156250000 : ℚ) (82500957/312500000 : ℚ)
    (1532646627/5000000000 : ℚ) (613058651/2000000000 : ℚ)
    (3065293211/10000000000 : ℚ) (766323303/2500000000 : ℚ) 5
    (of_real_le fejer_64_3_2.1 (by norm_num))
    (of_real_ge fejer_64_3_2.2 (by norm_num))
    (lt_trans (by norm_num : ((229999043/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_2_lo.1 logSum_63L_2_lo.2
    logSum_63L_2_hi.1 logSum_63L_2_hi.2
    (by norm_num) (by norm_num)
  have h3 := mass_below (fejer 64 ((3 : ℝ) - (3 / 10 : ℝ)))
    (5718899/625000000 : ℚ) (18300477/2000000000 : ℚ)
    (4046726/9765625 : ℚ) (12949523/31250000 : ℚ)
    (267546131/500000000 : ℚ) (5350922621/10000000000 : ℚ)
    (5350922511/10000000000 : ℚ) (334432657/625000000 : ℚ) 6
    (of_real_le fejer_64_3_3.1 (by norm_num))
    (of_real_ge fejer_64_3_3.2 (by norm_num))
    (lt_trans (by norm_num : ((18300477/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_3_lo.1 logSum_63L_3_lo.2
    logSum_63L_3_hi.1 logSum_63L_3_hi.2
    (by norm_num) (by norm_num)
  have h4 := mass_below (fejer 64 ((4 : ℝ) - (3 / 10 : ℝ)))
    (2448853/500000000 : ℚ) (48977061/10000000000 : ℚ)
    (1457397/3906250 : ℚ) (29147939/78125000 : ℚ)
    (1167395207/2500000000 : ℚ) (4669580829/10000000000 : ℚ)
    (291848789/625000000 : ℚ) (7471329/16000000 : ℚ) 7
    fejer_64_3_4.1
    fejer_64_3_4.2
    (lt_trans (by norm_num : ((48977061/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_4_lo.1 logSum_63L_4_lo.2
    logSum_63L_4_hi.1 logSum_63L_4_hi.2
    (by norm_num) (by norm_num)
  have h5 := mass_below (fejer 64 ((5 : ℝ) - (3 / 10 : ℝ)))
    (3055899/1000000000 : ℚ) (30558991/10000000000 : ℚ)
    (850351/3906250 : ℚ) (8503509/39062500 : ℚ)
    (1227520067/5000000000 : ℚ) (491008027/2000000000 : ℚ)
    (2455039807/10000000000 : ℚ) (38359997/156250000 : ℚ) 8
    fejer_64_3_5.1
    fejer_64_3_5.2
    (lt_trans (by norm_num : ((30558991/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_5_lo.1 logSum_63L_5_lo.2
    logSum_63L_5_hi.1 logSum_63L_5_hi.2
    (by norm_num) (by norm_num)
  have h6 := mass_below (fejer 64 ((6 : ℝ) - (3 / 10 : ℝ)))
    (20952157/10000000000 : ℚ) (10476079/5000000000 : ℚ)
    (18110343/39062500 : ℚ) (9055171/19531250 : ℚ)
    (622921327/1000000000 : ℚ) (6229213271/10000000000 : ℚ)
    (778651599/1250000000 : ℚ) (6229212793/10000000000 : ℚ) 8
    fejer_64_3_6.1
    fejer_64_3_6.2
    (lt_trans (by norm_num : ((10476079/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_6_lo.1 logSum_63L_6_lo.2
    logSum_63L_6_hi.1 logSum_63L_6_hi.2
    (by norm_num) (by norm_num)
  have h7 := mass_below (fejer 64 ((7 : ℝ) - (3 / 10 : ℝ)))
    (1531727/1000000000 : ℚ) (15317271/10000000000 : ℚ)
    (421398/1953125 : ℚ) (4213979/19531250 : ℚ)
    (2430347969/10000000000 : ℚ) (243034797/1000000000 : ℚ)
    (607586829/2500000000 : ℚ) (2430347317/10000000000 : ℚ) 9
    fejer_64_3_7.1
    fejer_64_3_7.2
    (lt_trans (by norm_num : ((15317271/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_7_lo.1 logSum_63L_7_lo.2
    logSum_63L_7_hi.1 logSum_63L_7_hi.2
    (by norm_num) (by norm_num)
  have h8 := mass_below (fejer 64 ((8 : ℝ) - (3 / 10 : ℝ)))
    (5866581/5000000000 : ℚ) (11733163/10000000000 : ℚ)
    (3899044/9765625 : ℚ) (7798087/19531250 : ℚ)
    (5095965553/10000000000 : ℚ) (2547982777/5000000000 : ℚ)
    (5095964701/10000000000 : ℚ) (2547982351/5000000000 : ℚ) 9
    fejer_64_3_8.1
    fejer_64_3_8.2
    (lt_trans (by norm_num : ((11733163/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_8_lo.1 logSum_63L_8_lo.2
    logSum_63L_8_hi.1 logSum_63L_8_hi.2
    (by norm_num) (by norm_num)
  have h9 := mass_below (fejer 64 ((9 : ℝ) - (3 / 10 : ℝ)))
    (9314117/10000000000 : ℚ) (4657059/5000000000 : ℚ)
    (451508/9765625 : ℚ) (451507/9765625 : ℚ)
    (473373601/10000000000 : ℚ) (236686801/5000000000 : ℚ)
    (473372527/10000000000 : ℚ) (29585783/625000000 : ℚ) 10
    fejer_64_3_9.1
    fejer_64_3_9.2
    (lt_trans (by norm_num : ((4657059/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_9_lo.1 logSum_63L_9_lo.2
    logSum_63L_9_hi.1 logSum_63L_9_hi.2
    (by norm_num) (by norm_num)
  have h10 := mass_below (fejer 64 ((10 : ℝ) - (3 / 10 : ℝ)))
    (7605789/10000000000 : ℚ) (760579/1000000000 : ℚ)
    (2159836/9765625 : ℚ) (431967/1953125 : ℚ)
    (499917797/2000000000 : ℚ) (1249794493/5000000000 : ℚ)
    (249958767/1000000000 : ℚ) (2499587671/10000000000 : ℚ) 10
    fejer_64_3_10.1
    fejer_64_3_10.2
    (lt_trans (by norm_num : ((760579/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_10_lo.1 logSum_63L_10_lo.2
    logSum_63L_10_hi.1 logSum_63L_10_hi.2
    (by norm_num) (by norm_num)
  have h11 := mass_below (fejer 64 ((11 : ℝ) - (3 / 10 : ℝ)))
    (3177813/5000000000 : ℚ) (6355627/10000000000 : ℚ)
    (3409999/9765625 : ℚ) (3409998/9765625 : ℚ)
    (2147640807/5000000000 : ℚ) (859056323/2000000000 : ℚ)
    (4295280041/10000000000 : ℚ) (2147640021/5000000000 : ℚ) 10
    fejer_64_3_11.1
    fejer_64_3_11.2
    (lt_trans (by norm_num : ((6355627/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_11_lo.1 logSum_63L_11_lo.2
    logSum_63L_11_hi.1 logSum_63L_11_hi.2
    (by norm_num) (by norm_num)
  have h12 := mass_below (fejer 64 ((12 : ℝ) - (3 / 10 : ℝ)))
    (5414149/10000000000 : ℚ) (108283/200000000 : ℚ)
    (4351476/9765625 : ℚ) (174059/390625 : ℚ)
    (5898528543/10000000000 : ℚ) (184329017/312500000 : ℚ)
    (737315837/1250000000 : ℚ) (5898526697/10000000000 : ℚ) 10
    fejer_64_3_12.1
    fejer_64_3_12.2
    (lt_trans (by norm_num : ((108283/200000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_12_lo.1 logSum_63L_12_lo.2
    logSum_63L_12_hi.1 logSum_63L_12_hi.2
    (by norm_num) (by norm_num)
  have h13 := mass_below (fejer 64 ((13 : ℝ) - (3 / 10 : ℝ)))
    (937663/2000000000 : ℚ) (1172079/2500000000 : ℚ)
    (77799/1953125 : ℚ) (388993/9765625 : ℚ)
    (406481429/10000000000 : ℚ) (40648143/1000000000 : ℚ)
    (6351239/156250000 : ℚ) (406479297/10000000000 : ℚ) 11
    fejer_64_3_13.1
    fejer_64_3_13.2
    (lt_trans (by norm_num : ((1172079/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_13_lo.1 logSum_63L_13_lo.2
    logSum_63L_13_hi.1 logSum_63L_13_hi.2
    (by norm_num) (by norm_num)
  have h14 := mass_below (fejer 64 ((14 : ℝ) - (3 / 10 : ℝ)))
    (4117759/10000000000 : ℚ) (3217/7812500 : ℚ)
    (1530107/9765625 : ℚ) (306021/1953125 : ℚ)
    (106507689/625000000 : ℚ) (68164921/400000000 : ℚ)
    (426030149/2500000000 : ℚ) (1704120597/10000000000 : ℚ) 11
    fejer_64_3_14.1
    fejer_64_3_14.2
    (lt_trans (by norm_num : ((3217/7812500 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_14_lo.1 logSum_63L_14_lo.2
    logSum_63L_14_hi.1 logSum_63L_14_hi.2
    (by norm_num) (by norm_num)
  have h15 := mass_below (fejer 64 ((15 : ℝ) - (3 / 10 : ℝ)))
    (3661937/10000000000 : ℚ) (1830969/5000000000 : ℚ)
    (2441751/9765625 : ℚ) (2441749/9765625 : ℚ)
    (1438645717/5000000000 : ℚ) (575458287/2000000000 : ℚ)
    (2877288703/10000000000 : ℚ) (11239409/39062500 : ℚ) 11
    fejer_64_3_15.1
    fejer_64_3_15.2
    (lt_trans (by norm_num : ((1830969/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_15_lo.1 logSum_63L_15_lo.2
    logSum_63L_15_hi.1 logSum_63L_15_hi.2
    (by norm_num) (by norm_num)
  have h16 := mass_below (fejer 64 ((16 : ℝ) - (3 / 10 : ℝ)))
    (3292809/10000000000 : ℚ) (329281/1000000000 : ℚ)
    (3180007/9765625 : ℚ) (636001/1953125 : ℚ)
    (3939803859/10000000000 : ℚ) (196990193/500000000 : ℚ)
    (1969900411/5000000000 : ℚ) (3939800823/10000000000 : ℚ) 11
    fejer_64_3_16.1
    fejer_64_3_16.2
    (lt_trans (by norm_num : ((329281/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_16_lo.1 logSum_63L_16_lo.2
    logSum_63L_16_hi.1 logSum_63L_16_hi.2
    (by norm_num) (by norm_num)
  have h17 := mass_below (fejer 64 ((17 : ℝ) - (3 / 10 : ℝ)))
    (299049/1000000000 : ℚ) (2990491/10000000000 : ℚ)
    (756929/1953125 : ℚ) (3784643/9765625 : ℚ)
    (2451420661/5000000000 : ℚ) (4902841323/10000000000 : ℚ)
    (2451418989/5000000000 : ℚ) (4902837979/10000000000 : ℚ) 11
    fejer_64_3_17.1
    fejer_64_3_17.2
    (lt_trans (by norm_num : ((2990491/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_17_lo.1 logSum_63L_17_lo.2
    logSum_63L_17_hi.1 logSum_63L_17_hi.2
    (by norm_num) (by norm_num)
  have h18 := mass_below (fejer 64 ((18 : ℝ) - (3 / 10 : ℝ)))
    (2740569/10000000000 : ℚ) (274057/1000000000 : ℚ)
    (4284487/9765625 : ℚ) (856897/1953125 : ℚ)
    (5775558227/10000000000 : ℚ) (1443889557/2500000000 : ℚ)
    (2887777289/5000000000 : ℚ) (5775554579/10000000000 : ℚ) 11
    fejer_64_3_18.1
    fejer_64_3_18.2
    (lt_trans (by norm_num : ((274057/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_18_lo.1 logSum_63L_18_lo.2
    logSum_63L_18_hi.1 logSum_63L_18_hi.2
    (by norm_num) (by norm_num)
  have h19 := mass_below (fejer 64 ((19 : ℝ) - (3 / 10 : ℝ)))
    (506481/2000000000 : ℚ) (1266203/5000000000 : ℚ)
    (940163/1953125 : ℚ) (4700813/9765625 : ℚ)
    (6565519417/10000000000 : ℚ) (3282759709/5000000000 : ℚ)
    (1641378867/2500000000 : ℚ) (6565515469/10000000000 : ℚ) 11
    fejer_64_3_19.1
    fejer_64_3_19.2
    (lt_trans (by norm_num : ((1266203/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_19_lo.1 logSum_63L_19_lo.2
    logSum_63L_19_hi.1 logSum_63L_19_hi.2
    (by norm_num) (by norm_num)
  have h20 := mass_below (fejer 64 ((20 : ℝ) - (3 / 10 : ℝ)))
    (1179007/5000000000 : ℚ) (471603/2000000000 : ℚ)
    (333569/9765625 : ℚ) (66713/1953125 : ℚ)
    (347544659/10000000000 : ℚ) (17377233/500000000 : ℚ)
    (173770209/5000000000 : ℚ) (347540419/10000000000 : ℚ) 12
    fejer_64_3_20.1
    fejer_64_3_20.2
    (lt_trans (by norm_num : ((471603/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_20_lo.1 logSum_63L_20_lo.2
    logSum_63L_20_hi.1 logSum_63L_20_hi.2
    (by norm_num) (by norm_num)
  have h21 := mass_below (fejer 64 ((21 : ℝ) - (3 / 10 : ℝ)))
    (552829/2500000000 : ℚ) (2211317/10000000000 : ℚ)
    (920361/9765625 : ℚ) (920357/9765625 : ℚ)
    (494931959/5000000000 : ℚ) (989863919/10000000000 : ℚ)
    (247464849/2500000000 : ℚ) (989859397/10000000000 : ℚ) 12
    fejer_64_3_21.1
    fejer_64_3_21.2
    (lt_trans (by norm_num : ((2211317/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_21_lo.1 logSum_63L_21_lo.2
    logSum_63L_21_hi.1 logSum_63L_21_hi.2
    (by norm_num) (by norm_num)
  have h22 := mass_below (fejer 64 ((22 : ℝ) - (3 / 10 : ℝ)))
    (1043817/5000000000 : ℚ) (417527/2000000000 : ℚ)
    (1415089/9765625 : ℚ) (283017/1953125 : ℚ)
    (1565428379/10000000000 : ℚ) (78271419/500000000 : ℚ)
    (1565423589/10000000000 : ℚ) (156542359/1000000000 : ℚ) 12
    fejer_64_3_22.1
    fejer_64_3_22.2
    (lt_trans (by norm_num : ((417527/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_22_lo.1 logSum_63L_22_lo.2
    logSum_63L_22_hi.1 logSum_63L_22_hi.2
    (by norm_num) (by norm_num)
  have h23 := mass_below (fejer 64 ((23 : ℝ) - (3 / 10 : ℝ)))
    (991663/5000000000 : ℚ) (1983327/10000000000 : ℚ)
    (1832321/9765625 : ℚ) (1832317/9765625 : ℚ)
    (1038994859/5000000000 : ℚ) (2077989719/10000000000 : ℚ)
    (519496169/2500000000 : ℚ) (2077984677/10000000000 : ℚ) 12
    fejer_64_3_23.1
    fejer_64_3_23.2
    (lt_trans (by norm_num : ((1983327/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_23_lo.1 logSum_63L_23_lo.2
    logSum_63L_23_hi.1 logSum_63L_23_hi.2
    (by norm_num) (by norm_num)
  have h24 := mass_below (fejer 64 ((24 : ℝ) - (3 / 10 : ℝ)))
    (1895543/10000000000 : ℚ) (236943/1250000000 : ℚ)
    (2183453/9765625 : ℚ) (2183449/9765625 : ℚ)
    (1265344321/5000000000 : ℚ) (2530688643/10000000000 : ℚ)
    (1265341683/5000000000 : ℚ) (2530683367/10000000000 : ℚ) 12
    fejer_64_3_24.1
    fejer_64_3_24.2
    (lt_trans (by norm_num : ((236943/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_24_lo.1 logSum_63L_24_lo.2
    logSum_63L_24_hi.1 logSum_63L_24_hi.2
    (by norm_num) (by norm_num)
  have h25 := mass_below (fejer 64 ((25 : ℝ) - (3 / 10 : ℝ)))
    (1822037/10000000000 : ℚ) (911019/5000000000 : ℚ)
    (2477477/9765625 : ℚ) (2477473/9765625 : ℚ)
    (182886937/625000000 : ℚ) (2926190993/10000000000 : ℚ)
    (91443297/312500000 : ℚ) (585237101/2000000000 : ℚ) 12
    fejer_64_3_25.1
    fejer_64_3_25.2
    (lt_trans (by norm_num : ((911019/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_25_lo.1 logSum_63L_25_lo.2
    logSum_63L_25_hi.1 logSum_63L_25_hi.2
    (by norm_num) (by norm_num)
  have h26 := mass_below (fejer 64 ((26 : ℝ) - (3 / 10 : ℝ)))
    (880519/5000000000 : ℚ) (1761039/10000000000 : ℚ)
    (2721473/9765625 : ℚ) (2721469/9765625 : ℚ)
    (3266707973/10000000000 : ℚ) (1633353987/5000000000 : ℚ)
    (1633351147/5000000000 : ℚ) (653340459/2000000000 : ℚ) 12
    fejer_64_3_26.1
    fejer_64_3_26.2
    (lt_trans (by norm_num : ((1761039/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_26_lo.1 logSum_63L_26_lo.2
    logSum_63L_26_hi.1 logSum_63L_26_hi.2
    (by norm_num) (by norm_num)
  have h27 := mass_below (fejer 64 ((27 : ℝ) - (3 / 10 : ℝ)))
    (34223/200000000 : ℚ) (1711151/10000000000 : ℚ)
    (116841/390625 : ℚ) (2921021/9765625 : ℚ)
    (3554085461/10000000000 : ℚ) (1777042731/5000000000 : ℚ)
    (3554079617/10000000000 : ℚ) (1777039809/5000000000 : ℚ) 12
    fejer_64_3_27.1
    fejer_64_3_27.2
    (lt_trans (by norm_num : ((1711151/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_27_lo.1 logSum_63L_27_lo.2
    logSum_63L_27_hi.1 logSum_63L_27_hi.2
    (by norm_num) (by norm_num)
  have h28 := mass_below (fejer 64 ((28 : ℝ) - (3 / 10 : ℝ)))
    (835641/5000000000 : ℚ) (1671283/10000000000 : ℚ)
    (3080497/9765625 : ℚ) (3080493/9765625 : ℚ)
    (1894916043/5000000000 : ℚ) (3789832087/10000000000 : ℚ)
    (3789826103/10000000000 : ℚ) (473728263/1250000000 : ℚ) 12
    fejer_64_3_28.1
    fejer_64_3_28.2
    (lt_trans (by norm_num : ((1671283/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_28_lo.1 logSum_63L_28_lo.2
    logSum_63L_28_hi.1 logSum_63L_28_hi.2
    (by norm_num) (by norm_num)
  have h29 := mass_below (fejer 64 ((29 : ℝ) - (3 / 10 : ℝ)))
    (328119/2000000000 : ℚ) (410149/2500000000 : ℚ)
    (640649/1953125 : ℚ) (3203241/9765625 : ℚ)
    (3975152243/10000000000 : ℚ) (993788061/2500000000 : ℚ)
    (993786537/2500000000 : ℚ) (3975146149/10000000000 : ℚ) 12
    fejer_64_3_29.1
    fejer_64_3_29.2
    (lt_trans (by norm_num : ((410149/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_29_lo.1 logSum_63L_29_lo.2
    logSum_63L_29_hi.1 logSum_63L_29_hi.2
    (by norm_num) (by norm_num)
  have h30 := mass_below (fejer 64 ((30 : ℝ) - (3 / 10 : ℝ)))
    (1618463/10000000000 : ℚ) (50577/312500000 : ℚ)
    (3291773/9765625 : ℚ) (3291769/9765625 : ℚ)
    (2055486359/5000000000 : ℚ) (4110972719/10000000000 : ℚ)
    (4110966539/10000000000 : ℚ) (205548327/500000000 : ℚ) 12
    fejer_64_3_30.1
    fejer_64_3_30.2
    (lt_trans (by norm_num : ((50577/312500000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_30_lo.1 logSum_63L_30_lo.2
    logSum_63L_30_hi.1 logSum_63L_30_hi.2
    (by norm_num) (by norm_num)
  have h31 := mass_below (fejer 64 ((31 : ℝ) - (3 / 10 : ℝ)))
    (320889/2000000000 : ℚ) (802223/5000000000 : ℚ)
    (669569/1953125 : ℚ) (3347841/9765625 : ℚ)
    (1049490757/2500000000 : ℚ) (4197963029/10000000000 : ℚ)
    (839591359/2000000000 : ℚ) (1049489199/2500000000 : ℚ) 12
    fejer_64_3_31.1
    fejer_64_3_31.2
    (lt_trans (by norm_num : ((802223/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63L_31_lo.1 logSum_63L_31_lo.2
    logSum_63L_31_hi.1 logSum_63L_31_hi.2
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
  have hprinted_lo : (54746779/50000000 : ℝ) <
      -((3684464979/5000000000 : ℚ) : ℝ) *
            (-((0 : ℕ) : ℝ) - ((1526562931/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((67695593/500000000 : ℚ) : ℝ) *
            (-((2 : ℕ) : ℝ) - ((1226585311/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((114999521/5000000000 : ℚ) : ℝ) *
            (-((5 : ℕ) : ℝ) - ((1532646627/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5718899/625000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((267546131/500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2448853/500000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((1167395207/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3055899/1000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((1227520067/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((20952157/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((622921327/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1531727/1000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2430347969/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5866581/5000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((5095965553/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((9314117/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((473373601/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((7605789/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((499917797/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3177813/5000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((2147640807/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5414149/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((5898528543/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((937663/2000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((406481429/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4117759/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((106507689/625000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3661937/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1438645717/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3292809/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((3939803859/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((299049/1000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2451420661/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2740569/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((5775558227/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((506481/2000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((6565519417/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1179007/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((347544659/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((552829/2500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((494931959/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1043817/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1565428379/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((991663/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1038994859/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1895543/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1265344321/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1822037/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((182886937/625000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((880519/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3266707973/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((34223/200000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3554085461/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((835641/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1894916043/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((328119/2000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3975152243/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1618463/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2055486359/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((320889/2000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1049490757/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((1473785991/2000000000 : ℚ) : ℝ) *
            (-((0 : ℕ) : ℝ) - ((3053125867/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1353911861/10000000000 : ℚ) : ℝ) *
            (-((2 : ℕ) : ℝ) - ((1533231637/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((229999043/10000000000 : ℚ) : ℝ) *
            (-((5 : ℕ) : ℝ) - ((766323303/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((18300477/2000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((334432657/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((48977061/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((7471329/16000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((30558991/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((38359997/156250000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((10476079/5000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((6229212793/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((15317271/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2430347317/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((11733163/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2547982351/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4657059/5000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((29585783/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((760579/1000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((2499587671/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((6355627/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((2147640021/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((108283/200000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((5898526697/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1172079/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((406479297/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3217/7812500 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1704120597/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1830969/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((11239409/39062500 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((329281/1000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((3939800823/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2990491/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((4902837979/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((274057/1000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((5775554579/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1266203/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((6565515469/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((471603/2000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((347540419/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2211317/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((989859397/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((417527/2000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((156542359/1000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1983327/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2077984677/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((236943/1250000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2530683367/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((911019/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((585237101/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1761039/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((653340459/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1711151/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1777039809/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1671283/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((473728263/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((410149/2500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3975146149/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((50577/312500000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((205548327/500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((802223/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1049489199/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (54746781/50000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (54746779/50000000 : ℝ) < kernelEntropy63Low := by
    unfold kernelEntropy63Low
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy63Low < (54746781/50000000 : ℝ) := by
    unfold kernelEntropy63Low
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

end

end BotgeLean
