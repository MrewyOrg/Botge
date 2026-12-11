/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Entropy76Lo
public import BotgeLean.Entropy76B
public import BotgeLean.Entropy76C
public import BotgeLean.Kernel76D
public import BotgeLean.KernelW7_2

/-!
# Last slice of the `(9, 7, 6)` kernel

Residues `96` through `127` at shift `3/8` and `N = 128`, added to
the three earlier slices. The kernel entropy rounds to `1.9810`, so
the information rounds to `5.0190` and the ratio to `0.7170`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_76D_96_lo :
    (353173717/2000000000 : ℚ) < logSum 40 (1580801/9765625) ∧
      logSum 40 (1580801/9765625) < (882934293/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_96_hi :
    (1765858811/10000000000 : ℚ) < logSum 40 (1580793/9765625) ∧
      logSum 40 (1580793/9765625) < (441464703/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_97_lo :
    (79495549/625000000 : ℚ) < logSum 40 (1166369/9765625) ∧
      logSum 40 (1166369/9765625) < (254385757/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_97_hi :
    (1271919481/10000000000 : ℚ) < logSum 40 (1166361/9765625) ∧
      logSum 40 (1166361/9765625) < (635959741/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_98_lo :
    (376555973/5000000000 : ℚ) < logSum 40 (708449/9765625) ∧
      logSum 40 (708449/9765625) < (753111947/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_98_hi :
    (376551557/5000000000 : ℚ) < logSum 40 (708441/9765625) ∧
      logSum 40 (708441/9765625) < (150620623/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_99_lo :
    (208106569/10000000000 : ℚ) < logSum 40 (201129/9765625) ∧
      logSum 40 (201129/9765625) < (20810657/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_99_hi :
    (41619641/2000000000 : ℚ) < logSum 40 (201121/9765625) ∧
      logSum 40 (201121/9765625) < (104049103/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_100_lo :
    (6566905547/10000000000 : ℚ) < logSum 40 (4701517/9765625) ∧
      logSum 40 (4701517/9765625) < (1641726387/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_100_hi :
    (410431103/625000000 : ℚ) < logSum 40 (4701513/9765625) ∧
      logSum 40 (4701513/9765625) < (6566897649/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_101_lo :
    (149123499/250000000 : ℚ) < logSum 40 (4387313/9765625) ∧
      logSum 40 (4387313/9765625) < (5964939961/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_101_hi :
    (5964932523/10000000000 : ℚ) < logSum 40 (4387309/9765625) ∧
      logSum 40 (4387309/9765625) < (1491233131/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_102_lo :
    (33324159/62500000 : ℚ) < logSum 40 (4035817/9765625) ∧
      logSum 40 (4035817/9765625) < (5331865441/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_102_hi :
    (5331858459/10000000000 : ℚ) < logSum 40 (4035813/9765625) ∧
      logSum 40 (4035813/9765625) < (266592923/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_103_lo :
    (583205327/1250000000 : ℚ) < logSum 40 (3641081/9765625) ∧
      logSum 40 (3641081/9765625) < (4665642617/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_103_hi :
    (933127217/2000000000 : ℚ) < logSum 40 (3641077/9765625) ∧
      logSum 40 (3641077/9765625) < (2332818043/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_104_lo :
    (495498213/1250000000 : ℚ) < logSum 40 (3195913/9765625) ∧
      logSum 40 (3195913/9765625) < (792797141/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_104_hi :
    (123874363/312500000 : ℚ) < logSum 40 (3195909/9765625) ∧
      logSum 40 (3195909/9765625) < (3963979617/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_105_lo :
    (80607933/250000000 : ℚ) < logSum 40 (2691549/9765625) ∧
      logSum 40 (2691549/9765625) < (3224317321/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_105_hi :
    (1612155833/5000000000 : ℚ) < logSum 40 (538309/1953125) ∧
      logSum 40 (538309/1953125) < (3224311667/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_106_lo :
    (2443715677/10000000000 : ℚ) < logSum 40 (2117221/9765625) ∧
      logSum 40 (2117221/9765625) < (1221857839/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_106_hi :
    (2443710447/10000000000 : ℚ) < logSum 40 (2117217/9765625) ∧
      logSum 40 (2117217/9765625) < (152731903/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_107_lo :
    (1618856053/10000000000 : ℚ) < logSum 40 (291917/1953125) ∧
      logSum 40 (291917/1953125) < (809428027/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_107_hi :
    (809425619/5000000000 : ℚ) < logSum 40 (1459581/9765625) ∧
      logSum 40 (1459581/9765625) < (1618851239/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_108_lo :
    (93241133/1250000000 : ℚ) < logSum 40 (701941/9765625) ∧
      logSum 40 (701941/9765625) < (149185813/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_108_hi :
    (745924651/10000000000 : ℚ) < logSum 40 (701937/9765625) ∧
      logSum 40 (701937/9765625) < (186481163/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_109_lo :
    (6752012719/10000000000 : ℚ) < logSum 40 (958879/1953125) ∧
      logSum 40 (958879/1953125) < (84400159/125000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_109_hi :
    (844001087/1250000000 : ℚ) < logSum 40 (4794393/9765625) ∧
      logSum 40 (4794393/9765625) < (6752008697/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_110_lo :
    (5769072627/10000000000 : ℚ) < logSum 40 (4280931/9765625) ∧
      logSum 40 (4280931/9765625) < (1442268157/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_110_hi :
    (288453449/500000000 : ℚ) < logSum 40 (4280929/9765625) ∧
      logSum 40 (4280929/9765625) < (5769068981/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_111_lo :
    (1180655483/2500000000 : ℚ) < logSum 40 (3675879/9765625) ∧
      logSum 40 (3675879/9765625) < (4722621933/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_111_hi :
    (590327331/1250000000 : ℚ) < logSum 40 (3675877/9765625) ∧
      logSum 40 (3675877/9765625) < (4722618649/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_112_lo :
    (721129699/2000000000 : ℚ) < logSum 40 (2956227/9765625) ∧
      logSum 40 (2956227/9765625) < (225353031/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_112_hi :
    (1802822779/5000000000 : ℚ) < logSum 40 (118249/390625) ∧
      logSum 40 (118249/390625) < (3605645559/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_113_lo :
    (602449387/2500000000 : ℚ) < logSum 40 (418247/1953125) ∧
      logSum 40 (418247/1953125) < (2409797549/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_113_hi :
    (1204897471/5000000000 : ℚ) < logSum 40 (2091233/9765625) ∧
      logSum 40 (2091233/9765625) < (2409794943/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_114_lo :
    (1125028181/10000000000 : ℚ) < logSum 40 (1039113/9765625) ∧
      logSum 40 (1039113/9765625) < (562514091/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_114_hi :
    (1125025889/10000000000 : ℚ) < logSum 40 (1039111/9765625) ∧
      logSum 40 (1039111/9765625) < (112502589/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_115_lo :
    (6670590683/10000000000 : ℚ) < logSum 40 (4753753/9765625) ∧
      logSum 40 (4753753/9765625) < (1667647671/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_115_hi :
    (416911793/625000000 : ℚ) < logSum 40 (4753752/9765625) ∧
      logSum 40 (4753752/9765625) < (6670588689/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_116_lo :
    (5168464003/10000000000 : ℚ) < logSum 40 (3941422/9765625) ∧
      logSum 40 (3941422/9765625) < (1292116001/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_116_hi :
    (2584231143/5000000000 : ℚ) < logSum 40 (3941421/9765625) ∧
      logSum 40 (3941421/9765625) < (5168462287/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_117_lo :
    (28249753/80000000 : ℚ) < logSum 40 (2905356/9765625) ∧
      logSum 40 (2905356/9765625) < (1765609563/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_117_hi :
    (882804417/2500000000 : ℚ) < logSum 40 (581071/1953125) ∧
      logSum 40 (581071/1953125) < (3531217669/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_118_lo :
    (867362019/5000000000 : ℚ) < logSum 40 (311054/1953125) ∧
      logSum 40 (311054/1953125) < (1734724039/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_118_hi :
    (86736141/500000000 : ℚ) < logSum 40 (1555269/9765625) ∧
      logSum 40 (1555269/9765625) < (1734722821/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_119_lo :
    (20871751/31250000 : ℚ) < logSum 40 (4757946/9765625) ∧
      logSum 40 (4757946/9765625) < (6678960321/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_119_hi :
    (3339479661/5000000000 : ℚ) < logSum 40 (9515891/19531250) ∧
      logSum 40 (9515891/19531250) < (6678959323/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_120_lo :
    (1114701363/2500000000 : ℚ) < logSum 40 (7026167/19531250) ∧
      logSum 40 (7026167/19531250) < (4458805453/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_120_hi :
    (4458804653/10000000000 : ℚ) < logSum 40 (3513083/9765625) ∧
      logSum 40 (3513083/9765625) < (2229402327/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_121_lo :
    (1947407101/10000000000 : ℚ) < logSum 40 (3456093/19531250) ∧
      logSum 40 (3456093/19531250) < (973703551/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_121_hi :
    (1947406479/10000000000 : ℚ) < logSum 40 (1728046/9765625) ∧
      logSum 40 (1728046/9765625) < (24342581/125000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_122_lo :
    (5992305181/10000000000 : ℚ) < logSum 40 (17608043/39062500) ∧
      logSum 40 (17608043/39062500) < (2996152591/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_122_hi :
    (1198460943/2000000000 : ℚ) < logSum 40 (8804021/19531250) ∧
      logSum 40 (8804021/19531250) < (1498076179/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_123_lo :
    (520684303/2000000000 : ℚ) < logSum 40 (8953601/39062500) ∧
      logSum 40 (8953601/39062500) < (650855379/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_123_hi :
    (2603421183/10000000000 : ℚ) < logSum 40 (89536/390625) ∧
      logSum 40 (89536/390625) < (5084807/19531250 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_124_lo :
    (1359362207/2500000000 : ℚ) < logSum 40 (4095996/9765625) ∧
      logSum 40 (4095996/9765625) < (5437448829/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_124_hi :
    (169920269/312500000 : ℚ) < logSum 40 (32767967/78125000) ∧
      logSum 40 (32767967/78125000) < (5437448609/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_125_lo :
    (131398047/5000000000 : ℚ) < logSum 40 (253294/9765625) ∧
      logSum 40 (253294/9765625) < (52559219/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_125_hi :
    (262795963/10000000000 : ℚ) < logSum 40 (2026351/78125000) ∧
      logSum 40 (2026351/78125000) < (65698991/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_126_lo :
    (44464997/2500000000 : ℚ) < logSum 40 (1377247/78125000) ∧
      logSum 40 (1377247/78125000) < (177859989/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_126_hi :
    (177859923/10000000000 : ℚ) < logSum 40 (2754493/156250000) ∧
      logSum 40 (2754493/156250000) < (44464981/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_127_lo :
    (3117460501/10000000000 : ℚ) < logSum 40 (167395351/625000000) ∧
      logSum 40 (167395351/625000000) < (1558730251/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76D_127_hi :
    (608879/1953125 : ℚ) < logSum 40 (3347907/12500000) ∧
      logSum 40 (3347907/12500000) < (3117460481/10000000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `96` through `127` at shift `3/8`, width `128`. -/
noncomputable def kernelEntropy76D : ℝ :=
  -(fejer 128 ((96 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((96 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((97 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((97 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((98 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((98 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((99 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((99 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((100 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((100 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((101 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((101 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((102 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((102 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((103 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((103 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((104 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((104 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((105 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((105 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((106 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((106 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((107 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((107 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((108 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((108 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((109 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((109 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((110 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((110 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((111 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((111 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((112 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((112 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((113 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((113 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((114 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((114 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((115 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((115 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((116 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((116 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((117 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((117 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((118 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((118 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((119 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((119 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((120 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((120 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((121 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((121 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((122 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((122 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((123 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((123 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((124 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((124 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((125 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((125 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((126 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((126 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((127 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((127 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- Residues `96` through `127` of `(9, 7, 6)`. -/
theorem entropy_nine_seven_six_d :
    (27067217/50000000 : ℝ) < kernelEntropy76D ∧
      kernelEntropy76D < (27067219/50000000 : ℝ) := by
  have h96 := mass_below (fejer 128 ((96 : ℝ) - (3 / 8 : ℝ)))
    (1023103/10000000000 : ℚ) (7993/78125000 : ℚ)
    (1580801/9765625 : ℚ) (1580793/9765625 : ℚ)
    (353173717/2000000000 : ℚ) (882934293/5000000000 : ℚ)
    (1765858811/10000000000 : ℚ) (441464703/2500000000 : ℚ) 13
    fejer_128_6_96.1
    fejer_128_6_96.2
    (lt_trans (by norm_num : ((7993/78125000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_96_lo.1 logSum_76D_96_lo.2
    logSum_76D_96_hi.1 logSum_76D_96_hi.2
    (by norm_num) (by norm_num)
  have h97 := mass_below (fejer 128 ((97 : ℝ) - (3 / 8 : ℝ)))
    (1074907/10000000000 : ℚ) (268727/2500000000 : ℚ)
    (1166369/9765625 : ℚ) (1166361/9765625 : ℚ)
    (79495549/625000000 : ℚ) (254385757/2000000000 : ℚ)
    (1271919481/10000000000 : ℚ) (635959741/5000000000 : ℚ) 13
    fejer_128_6_97.1
    fejer_128_6_97.2
    (lt_trans (by norm_num : ((268727/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_97_lo.1 logSum_76D_97_lo.2
    logSum_76D_97_hi.1 logSum_76D_97_hi.2
    (by norm_num) (by norm_num)
  have h98 := mass_below (fejer 128 ((98 : ℝ) - (3 / 8 : ℝ)))
    (1132147/10000000000 : ℚ) (283037/2500000000 : ℚ)
    (708449/9765625 : ℚ) (708441/9765625 : ℚ)
    (376555973/5000000000 : ℚ) (753111947/10000000000 : ℚ)
    (376551557/5000000000 : ℚ) (150620623/2000000000 : ℚ) 13
    fejer_128_6_98.1
    fejer_128_6_98.2
    (lt_trans (by norm_num : ((283037/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_98_lo.1 logSum_76D_98_lo.2
    logSum_76D_98_hi.1 logSum_76D_98_hi.2
    (by norm_num) (by norm_num)
  have h99 := mass_below (fejer 128 ((99 : ℝ) - (3 / 8 : ℝ)))
    (597781/5000000000 : ℚ) (1195563/10000000000 : ℚ)
    (201129/9765625 : ℚ) (201121/9765625 : ℚ)
    (208106569/10000000000 : ℚ) (20810657/1000000000 : ℚ)
    (41619641/2000000000 : ℚ) (104049103/5000000000 : ℚ) 13
    fejer_128_6_99.1
    fejer_128_6_99.2
    (lt_trans (by norm_num : ((1195563/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_99_lo.1 logSum_76D_99_lo.2
    logSum_76D_99_hi.1 logSum_76D_99_hi.2
    (by norm_num) (by norm_num)
  have h100 := mass_below (fejer 128 ((100 : ℝ) - (3 / 8 : ℝ)))
    (1266027/10000000000 : ℚ) (316507/2500000000 : ℚ)
    (4701517/9765625 : ℚ) (4701513/9765625 : ℚ)
    (6566905547/10000000000 : ℚ) (1641726387/2500000000 : ℚ)
    (410431103/625000000 : ℚ) (6566897649/10000000000 : ℚ) 12
    fejer_128_6_100.1
    fejer_128_6_100.2
    (lt_trans (by norm_num : ((316507/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_100_lo.1 logSum_76D_100_lo.2
    logSum_76D_100_hi.1 logSum_76D_100_hi.2
    (by norm_num) (by norm_num)
  have h101 := mass_below (fejer 128 ((101 : ℝ) - (3 / 8 : ℝ)))
    (672289/5000000000 : ℚ) (1344579/10000000000 : ℚ)
    (4387313/9765625 : ℚ) (4387309/9765625 : ℚ)
    (149123499/250000000 : ℚ) (5964939961/10000000000 : ℚ)
    (5964932523/10000000000 : ℚ) (1491233131/2500000000 : ℚ) 12
    fejer_128_6_101.1
    fejer_128_6_101.2
    (lt_trans (by norm_num : ((1344579/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_101_lo.1 logSum_76D_101_lo.2
    logSum_76D_101_hi.1 logSum_76D_101_hi.2
    (by norm_num) (by norm_num)
  have h102 := mass_below (fejer 128 ((102 : ℝ) - (3 / 8 : ℝ)))
    (358113/2500000000 : ℚ) (1432453/10000000000 : ℚ)
    (4035817/9765625 : ℚ) (4035813/9765625 : ℚ)
    (33324159/62500000 : ℚ) (5331865441/10000000000 : ℚ)
    (5331858459/10000000000 : ℚ) (266592923/500000000 : ℚ) 12
    fejer_128_6_102.1
    fejer_128_6_102.2
    (lt_trans (by norm_num : ((1432453/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_102_lo.1 logSum_76D_102_lo.2
    logSum_76D_102_hi.1 logSum_76D_102_hi.2
    (by norm_num) (by norm_num)
  have h103 := mass_below (fejer 128 ((103 : ℝ) - (3 / 8 : ℝ)))
    (5981/39062500 : ℚ) (1531137/10000000000 : ℚ)
    (3641081/9765625 : ℚ) (3641077/9765625 : ℚ)
    (583205327/1250000000 : ℚ) (4665642617/10000000000 : ℚ)
    (933127217/2000000000 : ℚ) (2332818043/5000000000 : ℚ) 12
    fejer_128_6_103.1
    fejer_128_6_103.2
    (lt_trans (by norm_num : ((1531137/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_103_lo.1 logSum_76D_103_lo.2
    logSum_76D_103_hi.1 logSum_76D_103_hi.2
    (by norm_num) (by norm_num)
  have h104 := mass_below (fejer 128 ((104 : ℝ) - (3 / 8 : ℝ)))
    (410607/2500000000 : ℚ) (1642429/10000000000 : ℚ)
    (3195913/9765625 : ℚ) (3195909/9765625 : ℚ)
    (495498213/1250000000 : ℚ) (792797141/2000000000 : ℚ)
    (123874363/312500000 : ℚ) (3963979617/10000000000 : ℚ) 12
    fejer_128_6_104.1
    fejer_128_6_104.2
    (lt_trans (by norm_num : ((1642429/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_104_lo.1 logSum_76D_104_lo.2
    logSum_76D_104_hi.1 logSum_76D_104_hi.2
    (by norm_num) (by norm_num)
  have h105 := mass_below (fejer 128 ((105 : ℝ) - (3 / 8 : ℝ)))
    (1768519/10000000000 : ℚ) (44213/250000000 : ℚ)
    (2691549/9765625 : ℚ) (538309/1953125 : ℚ)
    (80607933/250000000 : ℚ) (3224317321/10000000000 : ℚ)
    (1612155833/5000000000 : ℚ) (3224311667/10000000000 : ℚ) 12
    fejer_128_6_105.1
    fejer_128_6_105.2
    (lt_trans (by norm_num : ((44213/250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_105_lo.1 logSum_76D_105_lo.2
    logSum_76D_105_hi.1 logSum_76D_105_hi.2
    (by norm_num) (by norm_num)
  have h106 := mass_below (fejer 128 ((106 : ℝ) - (3 / 8 : ℝ)))
    (1912101/10000000000 : ℚ) (956051/5000000000 : ℚ)
    (2117221/9765625 : ℚ) (2117217/9765625 : ℚ)
    (2443715677/10000000000 : ℚ) (1221857839/5000000000 : ℚ)
    (2443710447/10000000000 : ℚ) (152731903/625000000 : ℚ) 12
    fejer_128_6_106.1
    fejer_128_6_106.2
    (lt_trans (by norm_num : ((956051/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_106_lo.1 logSum_76D_106_lo.2
    logSum_76D_106_hi.1 logSum_76D_106_hi.2
    (by norm_num) (by norm_num)
  have h107 := mass_below (fejer 128 ((107 : ℝ) - (3 / 8 : ℝ)))
    (207651/1000000000 : ℚ) (2076511/10000000000 : ℚ)
    (291917/1953125 : ℚ) (1459581/9765625 : ℚ)
    (1618856053/10000000000 : ℚ) (809428027/5000000000 : ℚ)
    (809425619/5000000000 : ℚ) (1618851239/10000000000 : ℚ) 12
    fejer_128_6_107.1
    fejer_128_6_107.2
    (lt_trans (by norm_num : ((2076511/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_107_lo.1 logSum_76D_107_lo.2
    logSum_76D_107_hi.1 logSum_76D_107_hi.2
    (by norm_num) (by norm_num)
  have h108 := mass_below (fejer 128 ((108 : ℝ) - (3 / 8 : ℝ)))
    (2265921/10000000000 : ℚ) (1132961/5000000000 : ℚ)
    (701941/9765625 : ℚ) (701937/9765625 : ℚ)
    (93241133/1250000000 : ℚ) (149185813/2000000000 : ℚ)
    (745924651/10000000000 : ℚ) (186481163/2500000000 : ℚ) 12
    fejer_128_6_108.1
    fejer_128_6_108.2
    (lt_trans (by norm_num : ((1132961/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_108_lo.1 logSum_76D_108_lo.2
    logSum_76D_108_hi.1 logSum_76D_108_hi.2
    (by norm_num) (by norm_num)
  have h109 := mass_below (fejer 128 ((109 : ℝ) - (3 / 8 : ℝ)))
    (497123/2000000000 : ℚ) (155351/625000000 : ℚ)
    (958879/1953125 : ℚ) (4794393/9765625 : ℚ)
    (6752012719/10000000000 : ℚ) (84400159/125000000 : ℚ)
    (844001087/1250000000 : ℚ) (6752008697/10000000000 : ℚ) 11
    fejer_128_6_109.1
    fejer_128_6_109.2
    (lt_trans (by norm_num : ((155351/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_109_lo.1 logSum_76D_109_lo.2
    logSum_76D_109_hi.1 logSum_76D_109_hi.2
    (by norm_num) (by norm_num)
  have h110 := mass_below (fejer 128 ((110 : ℝ) - (3 / 8 : ℝ)))
    (2742347/10000000000 : ℚ) (685587/2500000000 : ℚ)
    (4280931/9765625 : ℚ) (4280929/9765625 : ℚ)
    (5769072627/10000000000 : ℚ) (1442268157/2500000000 : ℚ)
    (288453449/500000000 : ℚ) (5769068981/10000000000 : ℚ) 11
    fejer_128_6_110.1
    fejer_128_6_110.2
    (lt_trans (by norm_num : ((685587/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_110_lo.1 logSum_76D_110_lo.2
    logSum_76D_110_hi.1 logSum_76D_110_hi.2
    (by norm_num) (by norm_num)
  have h111 := mass_below (fejer 128 ((111 : ℝ) - (3 / 8 : ℝ)))
    (3044873/10000000000 : ℚ) (1522437/5000000000 : ℚ)
    (3675879/9765625 : ℚ) (3675877/9765625 : ℚ)
    (1180655483/2500000000 : ℚ) (4722621933/10000000000 : ℚ)
    (590327331/1250000000 : ℚ) (4722618649/10000000000 : ℚ) 11
    fejer_128_6_111.1
    fejer_128_6_111.2
    (lt_trans (by norm_num : ((1522437/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_111_lo.1 logSum_76D_111_lo.2
    logSum_76D_111_hi.1 logSum_76D_111_hi.2
    (by norm_num) (by norm_num)
  have h112 := mass_below (fejer 128 ((112 : ℝ) - (3 / 8 : ℝ)))
    (3404699/10000000000 : ℚ) (34047/100000000 : ℚ)
    (2956227/9765625 : ℚ) (118249/390625 : ℚ)
    (721129699/2000000000 : ℚ) (225353031/625000000 : ℚ)
    (1802822779/5000000000 : ℚ) (3605645559/10000000000 : ℚ) 11
    fejer_128_6_112.1
    fejer_128_6_112.2
    (lt_trans (by norm_num : ((34047/100000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_112_lo.1 logSum_76D_112_lo.2
    logSum_76D_112_hi.1 logSum_76D_112_hi.2
    (by norm_num) (by norm_num)
  have h113 := mass_below (fejer 128 ((113 : ℝ) - (3 / 8 : ℝ)))
    (767439/2000000000 : ℚ) (959299/2500000000 : ℚ)
    (418247/1953125 : ℚ) (2091233/9765625 : ℚ)
    (602449387/2500000000 : ℚ) (2409797549/10000000000 : ℚ)
    (1204897471/5000000000 : ℚ) (2409794943/10000000000 : ℚ) 11
    fejer_128_6_113.1
    fejer_128_6_113.2
    (lt_trans (by norm_num : ((959299/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_113_lo.1 logSum_76D_113_lo.2
    logSum_76D_113_hi.1 logSum_76D_113_hi.2
    (by norm_num) (by norm_num)
  have h114 := mass_below (fejer 128 ((114 : ℝ) - (3 / 8 : ℝ)))
    (545407/1250000000 : ℚ) (4363257/10000000000 : ℚ)
    (1039113/9765625 : ℚ) (1039111/9765625 : ℚ)
    (1125028181/10000000000 : ℚ) (562514091/5000000000 : ℚ)
    (1125025889/10000000000 : ℚ) (112502589/1000000000 : ℚ) 11
    fejer_128_6_114.1
    fejer_128_6_114.2
    (lt_trans (by norm_num : ((4363257/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_114_lo.1 logSum_76D_114_lo.2
    logSum_76D_114_hi.1 logSum_76D_114_hi.2
    (by norm_num) (by norm_num)
  have h115 := mass_below (fejer 128 ((115 : ℝ) - (3 / 8 : ℝ)))
    (156621/312500000 : ℚ) (5011873/10000000000 : ℚ)
    (4753753/9765625 : ℚ) (4753752/9765625 : ℚ)
    (6670590683/10000000000 : ℚ) (1667647671/2500000000 : ℚ)
    (416911793/625000000 : ℚ) (6670588689/10000000000 : ℚ) 10
    fejer_128_6_115.1
    fejer_128_6_115.2
    (lt_trans (by norm_num : ((5011873/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_115_lo.1 logSum_76D_115_lo.2
    logSum_76D_115_hi.1 logSum_76D_115_hi.2
    (by norm_num) (by norm_num)
  have h116 := mass_below (fejer 128 ((116 : ℝ) - (3 / 8 : ℝ)))
    (5824203/10000000000 : ℚ) (1456051/2500000000 : ℚ)
    (3941422/9765625 : ℚ) (3941421/9765625 : ℚ)
    (5168464003/10000000000 : ℚ) (1292116001/2500000000 : ℚ)
    (2584231143/5000000000 : ℚ) (5168462287/10000000000 : ℚ) 10
    fejer_128_6_116.1
    fejer_128_6_116.2
    (lt_trans (by norm_num : ((1456051/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_116_lo.1 logSum_76D_116_lo.2
    logSum_76D_116_hi.1 logSum_76D_116_hi.2
    (by norm_num) (by norm_num)
  have h117 := mass_below (fejer 128 ((117 : ℝ) - (3 / 8 : ℝ)))
    (6860269/10000000000 : ℚ) (686027/1000000000 : ℚ)
    (2905356/9765625 : ℚ) (581071/1953125 : ℚ)
    (28249753/80000000 : ℚ) (1765609563/5000000000 : ℚ)
    (882804417/2500000000 : ℚ) (3531217669/10000000000 : ℚ) 10
    fejer_128_6_117.1
    fejer_128_6_117.2
    (lt_trans (by norm_num : ((686027/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_117_lo.1 logSum_76D_117_lo.2
    logSum_76D_117_hi.1 logSum_76D_117_hi.2
    (by norm_num) (by norm_num)
  have h118 := mass_below (fejer 128 ((118 : ℝ) - (3 / 8 : ℝ)))
    (1642071/2000000000 : ℚ) (2052589/2500000000 : ℚ)
    (311054/1953125 : ℚ) (1555269/9765625 : ℚ)
    (867362019/5000000000 : ℚ) (1734724039/10000000000 : ℚ)
    (86736141/500000000 : ℚ) (1734722821/10000000000 : ℚ) 10
    fejer_128_6_118.1
    fejer_128_6_118.2
    (lt_trans (by norm_num : ((2052589/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_118_lo.1 logSum_76D_118_lo.2
    logSum_76D_118_hi.1 logSum_76D_118_hi.2
    (by norm_num) (by norm_num)
  have h119 := mass_below (fejer 128 ((119 : ℝ) - (3 / 8 : ℝ)))
    (5007679/5000000000 : ℚ) (10015359/10000000000 : ℚ)
    (4757946/9765625 : ℚ) (9515891/19531250 : ℚ)
    (20871751/31250000 : ℚ) (6678960321/10000000000 : ℚ)
    (3339479661/5000000000 : ℚ) (6678959323/10000000000 : ℚ) 9
    fejer_128_6_119.1
    fejer_128_6_119.2
    (lt_trans (by norm_num : ((10015359/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_119_lo.1 logSum_76D_119_lo.2
    logSum_76D_119_hi.1 logSum_76D_119_hi.2
    (by norm_num) (by norm_num)
  have h120 := mass_below (fejer 128 ((120 : ℝ) - (3 / 8 : ℝ)))
    (12505083/10000000000 : ℚ) (3126271/2500000000 : ℚ)
    (7026167/19531250 : ℚ) (3513083/9765625 : ℚ)
    (1114701363/2500000000 : ℚ) (4458805453/10000000000 : ℚ)
    (4458804653/10000000000 : ℚ) (2229402327/5000000000 : ℚ) 9
    fejer_128_6_120.1
    fejer_128_6_120.2
    (lt_trans (by norm_num : ((3126271/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_120_lo.1 logSum_76D_120_lo.2
    logSum_76D_120_hi.1 logSum_76D_120_hi.2
    (by norm_num) (by norm_num)
  have h121 := mass_below (fejer 128 ((121 : ℝ) - (3 / 8 : ℝ)))
    (16075157/10000000000 : ℚ) (8037579/5000000000 : ℚ)
    (3456093/19531250 : ℚ) (1728046/9765625 : ℚ)
    (1947407101/10000000000 : ℚ) (973703551/5000000000 : ℚ)
    (1947406479/10000000000 : ℚ) (24342581/125000000 : ℚ) 9
    fejer_128_6_121.1
    fejer_128_6_121.2
    (lt_trans (by norm_num : ((8037579/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_121_lo.1 logSum_76D_121_lo.2
    logSum_76D_121_hi.1 logSum_76D_121_hi.2
    (by norm_num) (by norm_num)
  have h122 := mass_below (fejer 128 ((122 : ℝ) - (3 / 8 : ℝ)))
    (21454457/10000000000 : ℚ) (10727229/5000000000 : ℚ)
    (17608043/39062500 : ℚ) (8804021/19531250 : ℚ)
    (5992305181/10000000000 : ℚ) (2996152591/5000000000 : ℚ)
    (1198460943/2000000000 : ℚ) (1498076179/2500000000 : ℚ) 8
    fejer_128_6_122.1
    fejer_128_6_122.2
    (lt_trans (by norm_num : ((10727229/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_122_lo.1 logSum_76D_122_lo.2
    logSum_76D_122_hi.1 logSum_76D_122_hi.2
    (by norm_num) (by norm_num)
  have h123 := mass_below (fejer 128 ((123 : ℝ) - (3 / 8 : ℝ)))
    (30108899/10000000000 : ℚ) (301089/100000000 : ℚ)
    (8953601/39062500 : ℚ) (89536/390625 : ℚ)
    (520684303/2000000000 : ℚ) (650855379/2500000000 : ℚ)
    (2603421183/10000000000 : ℚ) (5084807/19531250 : ℚ) 8
    fejer_128_6_123.1
    fejer_128_6_123.2
    (lt_trans (by norm_num : ((301089/100000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_123_lo.1 logSum_76D_123_lo.2
    logSum_76D_123_hi.1 logSum_76D_123_hi.2
    (by norm_num) (by norm_num)
  have h124 := mass_below (fejer 128 ((124 : ℝ) - (3 / 8 : ℝ)))
    (5669629/1250000000 : ℚ) (45357033/10000000000 : ℚ)
    (4095996/9765625 : ℚ) (32767967/78125000 : ℚ)
    (1359362207/2500000000 : ℚ) (5437448829/10000000000 : ℚ)
    (169920269/312500000 : ℚ) (5437448609/10000000000 : ℚ) 7
    fejer_128_6_124.1
    fejer_128_6_124.2
    (lt_trans (by norm_num : ((45357033/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_124_lo.1 logSum_76D_124_lo.2
    logSum_76D_124_hi.1 logSum_76D_124_hi.2
    (by norm_num) (by norm_num)
  have h125 := mass_below (fejer 128 ((125 : ℝ) - (3 / 8 : ℝ)))
    (9512331/1250000000 : ℚ) (76098649/10000000000 : ℚ)
    (253294/9765625 : ℚ) (2026351/78125000 : ℚ)
    (131398047/5000000000 : ℚ) (52559219/2000000000 : ℚ)
    (262795963/10000000000 : ℚ) (65698991/2500000000 : ℚ) 7
    (of_real_le fejer_128_6_125.1 (by norm_num))
    (of_real_ge fejer_128_6_125.2 (by norm_num))
    (lt_trans (by norm_num : ((76098649/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_125_lo.1 logSum_76D_125_lo.2
    logSum_76D_125_hi.1 logSum_76D_125_hi.2
    (by norm_num) (by norm_num)
  have h126 := mass_below (fejer 128 ((126 : ℝ) - (3 / 8 : ℝ)))
    (76747753/5000000000 : ℚ) (153495507/10000000000 : ℚ)
    (1377247/78125000 : ℚ) (2754493/156250000 : ℚ)
    (44464997/2500000000 : ℚ) (177859989/10000000000 : ℚ)
    (177859923/10000000000 : ℚ) (44464981/2500000000 : ℚ) 6
    (of_real_le fejer_128_6_126.1 (by norm_num))
    (of_real_ge fejer_128_6_126.2 (by norm_num))
    (lt_trans (by norm_num : ((153495507/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_126_lo.1 logSum_76D_126_lo.2
    logSum_76D_126_hi.1 logSum_76D_126_hi.2
    (by norm_num) (by norm_num)
  have h127 := mass_below (fejer 128 ((127 : ℝ) - (3 / 8 : ℝ)))
    (457604649/10000000000 : ℚ) (9152093/200000000 : ℚ)
    (167395351/625000000 : ℚ) (3347907/12500000 : ℚ)
    (3117460501/10000000000 : ℚ) (1558730251/5000000000 : ℚ)
    (608879/1953125 : ℚ) (3117460481/10000000000 : ℚ) 4
    (of_real_le fejer_128_6_127.1 (by norm_num))
    (of_real_ge fejer_128_6_127.2 (by norm_num))
    (lt_trans (by norm_num : ((9152093/200000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76D_127_lo.1 logSum_76D_127_lo.2
    logSum_76D_127_hi.1 logSum_76D_127_hi.2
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
  have hprinted_lo : (27067217/50000000 : ℝ) <
      -((1023103/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((353173717/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1074907/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((79495549/625000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1132147/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((376555973/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((597781/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((208106569/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1266027/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((6566905547/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((672289/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((149123499/250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((358113/2500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((33324159/62500000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5981/39062500 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((583205327/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((410607/2500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((495498213/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1768519/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((80607933/250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1912101/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2443715677/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((207651/1000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1618856053/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2265921/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((93241133/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((497123/2000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((6752012719/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2742347/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((5769072627/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3044873/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1180655483/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3404699/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((721129699/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((767439/2000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((602449387/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((545407/1250000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1125028181/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((156621/312500000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((6670590683/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5824203/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((5168464003/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((6860269/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((28249753/80000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1642071/2000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((867362019/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5007679/5000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((20871751/31250000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((12505083/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((1114701363/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((16075157/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((1947407101/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((21454457/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((5992305181/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((30108899/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((520684303/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5669629/1250000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((1359362207/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((9512331/1250000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((131398047/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((76747753/5000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((44464997/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((457604649/10000000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((3117460501/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((7993/78125000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((441464703/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((268727/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((635959741/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((283037/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((150620623/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1195563/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((104049103/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((316507/2500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((6566897649/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1344579/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1491233131/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1432453/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((266592923/500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1531137/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2332818043/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1642429/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3963979617/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((44213/250000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3224311667/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((956051/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((152731903/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2076511/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1618851239/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1132961/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((186481163/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((155351/625000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((6752008697/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((685587/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((5769068981/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1522437/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((4722618649/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((34047/100000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((3605645559/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((959299/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2409794943/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4363257/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((112502589/1000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5011873/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((6670588689/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1456051/2500000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((5168462287/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((686027/1000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((3531217669/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2052589/2500000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((1734722821/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((10015359/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((6678959323/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3126271/2500000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2229402327/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((8037579/5000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((24342581/125000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((10727229/5000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((1498076179/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((301089/100000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((5084807/19531250 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((45357033/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((5437448609/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((76098649/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((65698991/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((153495507/10000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((44464981/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((9152093/200000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((3117460481/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (27067219/50000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (27067217/50000000 : ℝ) < kernelEntropy76D := by
    unfold kernelEntropy76D
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy76D < (27067219/50000000 : ℝ) := by
    unfold kernelEntropy76D
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

/-- Entropy of all 128 residues at shift `3/8`. -/
noncomputable def kernelEntropy76 : ℝ :=
  kernelEntropy76Low + kernelEntropy76B + kernelEntropy76C + kernelEntropy76D

/-- Information `5.0190`, ratio `0.7170`, and entropy `1.9810` at `(9, 7, 6)`. -/
theorem profile_nine_seven_six :
    (198095 / 100000 : ℝ) < kernelEntropy76 ∧
      kernelEntropy76 < (198105 / 100000 : ℝ) ∧
      (501895 / 100000 : ℝ) < 7 - kernelEntropy76 ∧
      7 - kernelEntropy76 < (501905 / 100000 : ℝ) ∧
      (71695 / 100000 : ℝ) < (7 - kernelEntropy76) / 7 ∧
      (7 - kernelEntropy76) / 7 < (71705 / 100000 : ℝ) := by
  have hL := entropy_nine_seven_six_low
  have hB := entropy_nine_seven_six_b
  have hC := entropy_nine_seven_six_c
  have hD := entropy_nine_seven_six_d
  have hsum_lo := add_lt_add (add_lt_add (add_lt_add hL.1 hB.1) hC.1) hD.1
  have hsum_hi := add_lt_add (add_lt_add (add_lt_add hL.2 hB.2) hC.2) hD.2
  have hbin_lo : (198095 / 100000 : ℝ) <
      ((17260551/12500000 + 599431/20000000) + 1442799/50000000) + 27067217/50000000 := by
    norm_num
  have hbin_hi :
      ((34521103/25000000 + 74929/2500000) + 2885603/100000000) + 27067219/50000000 <
        (198105 / 100000 : ℝ) := by
    norm_num
  have hHlo : (198095 / 100000 : ℝ) < kernelEntropy76 := by
    unfold kernelEntropy76
    exact lt_trans hbin_lo hsum_lo
  have hHhi : kernelEntropy76 < (198105 / 100000 : ℝ) := by
    unfold kernelEntropy76
    exact lt_trans hsum_hi hbin_hi
  have hIlo : (501895 / 100000 : ℝ) < 7 - kernelEntropy76 := by
    have hsub : (7 : ℝ) - 198105 / 100000 = 501895 / 100000 := by
      norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHhi 7
  have hIhi : 7 - kernelEntropy76 < (501905 / 100000 : ℝ) := by
    have hsub : (7 : ℝ) - 198095 / 100000 = 501905 / 100000 := by
      norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHlo 7
  have hRlo : (71695 / 100000 : ℝ) < (7 - kernelEntropy76) / 7 := by
    have hpos : (0 : ℝ) < 7 := by norm_num
    have hdiv := div_lt_div_of_pos_right hIlo hpos
    have hscale : (501895 / 100000 : ℝ) / 7 = 501895 / 700000 := by
      norm_num
    rw [hscale] at hdiv
    have hcut : (71695 / 100000 : ℝ) < 501895 / 700000 := by norm_num
    exact lt_trans hcut hdiv
  have hRhi : (7 - kernelEntropy76) / 7 < (71705 / 100000 : ℝ) := by
    have hpos : (0 : ℝ) < 7 := by norm_num
    have hdiv := div_lt_div_of_pos_right hIhi hpos
    have hscale : (501905 / 100000 : ℝ) / 7 = 501905 / 700000 := by
      norm_num
    rw [hscale] at hdiv
    have hcut : 501905 / 700000 < (71705 / 100000 : ℝ) := by norm_num
    exact lt_trans hdiv hcut
  exact ⟨hHlo, hHhi, hIlo, hIhi, hRlo, hRhi⟩

end

end BotgeLean
