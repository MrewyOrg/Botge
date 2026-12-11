/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.Kernel76C

/-!
# Third slice of the `(9, 7, 6)` kernel

Entropy of residues `64` through `95` at shift `3/8` and `N = 128`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_76C_64_lo :
    (1582639683/10000000000 : ℚ) < logSum 40 (1429449/9765625) ∧
      logSum 40 (1429449/9765625) < (395659921/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_64_hi :
    (158262049/1000000000 : ℚ) < logSum 40 (1429433/9765625) ∧
      logSum 40 (1429433/9765625) < (1582620491/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_65_lo :
    (316224703/2000000000 : ℚ) < logSum 40 (285637/1953125) ∧
      logSum 40 (285637/1953125) < (395280879/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_65_hi :
    (63244173/400000000 : ℚ) < logSum 40 (1428169/9765625) ∧
      logSum 40 (1428169/9765625) < (790552163/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_66_lo :
    (1567564997/10000000000 : ℚ) < logSum 40 (1416873/9765625) ∧
      logSum 40 (1416873/9765625) < (783782499/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_66_hi :
    (1567545833/10000000000 : ℚ) < logSum 40 (1416857/9765625) ∧
      logSum 40 (1416857/9765625) < (783772917/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_67_lo :
    (770968273/5000000000 : ℚ) < logSum 40 (1395449/9765625) ∧
      logSum 40 (1395449/9765625) < (1541936547/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_67_hi :
    (154191743/1000000000 : ℚ) < logSum 40 (1395433/9765625) ∧
      logSum 40 (1395433/9765625) < (1541917431/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_68_lo :
    (300843291/2000000000 : ℚ) < logSum 40 (1363817/9765625) ∧
      logSum 40 (1363817/9765625) < (188027057/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_68_hi :
    (376049353/2500000000 : ℚ) < logSum 40 (1363801/9765625) ∧
      logSum 40 (1363801/9765625) < (1504197413/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_69_lo :
    (727175873/5000000000 : ℚ) < logSum 40 (1321817/9765625) ∧
      logSum 40 (1321817/9765625) < (1454351747/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_69_hi :
    (727166399/5000000000 : ℚ) < logSum 40 (1321801/9765625) ∧
      logSum 40 (1321801/9765625) < (1454332799/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_70_lo :
    (1392279051/10000000000 : ℚ) < logSum 40 (1269241/9765625) ∧
      logSum 40 (1269241/9765625) < (348069763/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_70_hi :
    (69613011/500000000 : ℚ) < logSum 40 (50769/390625) ∧
      logSum 40 (50769/390625) < (1392260221/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_71_lo :
    (1317908063/10000000000 : ℚ) < logSum 40 (1205817/9765625) ∧
      logSum 40 (1205817/9765625) < (41184627/312500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_71_hi :
    (1317889371/10000000000 : ℚ) < logSum 40 (1205801/9765625) ∧
      logSum 40 (1205801/9765625) < (329472343/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_72_lo :
    (1231180479/10000000000 : ℚ) < logSum 40 (1131257/9765625) ∧
      logSum 40 (1131257/9765625) < (3847439/31250000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_72_hi :
    (1231161949/10000000000 : ℚ) < logSum 40 (1131241/9765625) ∧
      logSum 40 (1131241/9765625) < (24623239/200000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_73_lo :
    (282990297/2500000000 : ℚ) < logSum 40 (1045161/9765625) ∧
      logSum 40 (1045161/9765625) < (1131961189/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_73_hi :
    (28298571/250000000 : ℚ) < logSum 40 (209029/1953125) ∧
      logSum 40 (209029/1953125) < (1131942841/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_74_lo :
    (51007709/500000000 : ℚ) < logSum 40 (947113/9765625) ∧
      logSum 40 (947113/9765625) < (1020154181/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_74_hi :
    (1020136037/10000000000 : ℚ) < logSum 40 (947097/9765625) ∧
      logSum 40 (947097/9765625) < (510068019/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_75_lo :
    (895578881/10000000000 : ℚ) < logSum 40 (836569/9765625) ∧
      logSum 40 (836569/9765625) < (447789441/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_75_hi :
    (447780481/5000000000 : ℚ) < logSum 40 (836553/9765625) ∧
      logSum 40 (836553/9765625) < (895560963/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_76_lo :
    (75810371/1000000000 : ℚ) < logSum 40 (712969/9765625) ∧
      logSum 40 (712969/9765625) < (758103711/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_76_hi :
    (189521509/2500000000 : ℚ) < logSum 40 (712953/9765625) ∧
      logSum 40 (712953/9765625) < (758086037/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_77_lo :
    (3797257/62500000 : ℚ) < logSum 40 (575657/9765625) ∧
      logSum 40 (575657/9765625) < (607561121/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_77_hi :
    (60754371/1000000000 : ℚ) < logSum 40 (575641/9765625) ∧
      logSum 40 (575641/9765625) < (607543711/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_78_lo :
    (88740939/2000000000 : ℚ) < logSum 40 (423833/9765625) ∧
      logSum 40 (423833/9765625) < (55463087/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_78_hi :
    (27730473/625000000 : ℚ) < logSum 40 (423817/9765625) ∧
      logSum 40 (423817/9765625) < (443687569/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_79_lo :
    (266357369/10000000000 : ℚ) < logSum 40 (256681/9765625) ∧
      logSum 40 (256681/9765625) < (26635737/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_79_hi :
    (266340543/10000000000 : ℚ) < logSum 40 (51333/1953125) ∧
      logSum 40 (51333/1953125) < (4161571/156250000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_80_lo :
    (75264931/10000000000 : ℚ) < logSum 40 (2929/390625) ∧
      logSum 40 (2929/390625) < (18816233/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_80_hi :
    (75248423/10000000000 : ℚ) < logSum 40 (73209/9765625) ∧
      logSum 40 (73209/9765625) < (9406053/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_81_lo :
    (3400816213/5000000000 : ℚ) < logSum 40 (4819001/9765625) ∧
      logSum 40 (4819001/9765625) < (6801632427/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_81_hi :
    (3400808127/5000000000 : ℚ) < logSum 40 (4818993/9765625) ∧
      logSum 40 (4818993/9765625) < (1360323251/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_82_lo :
    (1316443419/2000000000 : ℚ) < logSum 40 (941853/1953125) ∧
      logSum 40 (941853/1953125) < (822777137/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_82_hi :
    (6582201273/10000000000 : ℚ) < logSum 40 (4709257/9765625) ∧
      logSum 40 (4709257/9765625) < (3291100637/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_83_lo :
    (6348205533/10000000000 : ℚ) < logSum 40 (917909/1953125) ∧
      logSum 40 (917909/1953125) < (3174102767/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_83_hi :
    (6348190077/10000000000 : ℚ) < logSum 40 (4589537/9765625) ∧
      logSum 40 (4589537/9765625) < (3174095039/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_84_lo :
    (3049601263/5000000000 : ℚ) < logSum 40 (4459041/9765625) ∧
      logSum 40 (4459041/9765625) < (6099202527/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_84_hi :
    (121983749/200000000 : ℚ) < logSum 40 (4459033/9765625) ∧
      logSum 40 (4459033/9765625) < (6099187451/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_85_lo :
    (1458719619/2500000000 : ℚ) < logSum 40 (863381/1953125) ∧
      logSum 40 (863381/1953125) < (5834878477/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_85_hi :
    (2917431897/5000000000 : ℚ) < logSum 40 (4316897/9765625) ∧
      logSum 40 (4316897/9765625) < (1166972759/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_86_lo :
    (5554778777/10000000000 : ℚ) < logSum 40 (4162129/9765625) ∧
      logSum 40 (4162129/9765625) < (2777389389/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_86_hi :
    (11109529/20000000 : ℚ) < logSum 40 (4162121/9765625) ∧
      logSum 40 (4162121/9765625) < (5554764501/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_87_lo :
    (2629249627/5000000000 : ℚ) < logSum 40 (31949/78125) ∧
      logSum 40 (31949/78125) < (1051699851/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_87_hi :
    (2629242697/5000000000 : ℚ) < logSum 40 (3993617/9765625) ∧
      logSum 40 (3993617/9765625) < (1051697079/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_88_lo :
    (494551389/1000000000 : ℚ) < logSum 40 (3810113/9765625) ∧
      logSum 40 (3810113/9765625) < (4945513891/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_88_hi :
    (2472750229/5000000000 : ℚ) < logSum 40 (762021/1953125) ∧
      logSum 40 (762021/1953125) < (4945500459/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_89_lo :
    (2307661613/5000000000 : ℚ) < logSum 40 (722037/1953125) ∧
      logSum 40 (722037/1953125) < (4615323227/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_89_hi :
    (461531023/1000000000 : ℚ) < logSum 40 (3610177/9765625) ∧
      logSum 40 (3610177/9765625) < (4615310231/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_90_lo :
    (853463443/2000000000 : ℚ) < logSum 40 (3392201/9765625) ∧
      logSum 40 (3392201/9765625) < (133353663/312500000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_90_hi :
    (4267304663/10000000000 : ℚ) < logSum 40 (3392193/9765625) ∧
      logSum 40 (3392193/9765625) < (533413083/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_91_lo :
    (243806297/625000000 : ℚ) < logSum 40 (3154337/9765625) ∧
      logSum 40 (3154337/9765625) < (3900900753/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_91_hi :
    (3900888651/10000000000 : ℚ) < logSum 40 (3154329/9765625) ∧
      logSum 40 (3154329/9765625) < (975222163/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_92_lo :
    (3515356243/10000000000 : ℚ) < logSum 40 (578893/1953125) ∧
      logSum 40 (578893/1953125) < (878839061/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_92_hi :
    (17576723/50000000 : ℚ) < logSum 40 (2894457/9765625) ∧
      logSum 40 (2894457/9765625) < (3515344601/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_93_lo :
    (3109945417/10000000000 : ℚ) < logSum 40 (2610177/9765625) ∧
      logSum 40 (2610177/9765625) < (1554972709/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_93_hi :
    (3109934237/10000000000 : ℚ) < logSum 40 (2610169/9765625) ∧
      logSum 40 (2610169/9765625) < (1554967119/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_94_lo :
    (1341919127/5000000000 : ℚ) < logSum 40 (2298689/9765625) ∧
      logSum 40 (2298689/9765625) < (536767651/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_94_hi :
    (134191377/500000000 : ℚ) < logSum 40 (2298681/9765625) ∧
      logSum 40 (2298681/9765625) < (2683827541/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_95_lo :
    (22361419/100000000 : ℚ) < logSum 40 (1956801/9765625) ∧
      logSum 40 (1956801/9765625) < (2236141901/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_76C_95_hi :
    (447226331/2000000000 : ℚ) < logSum 40 (1956793/9765625) ∧
      logSum 40 (1956793/9765625) < (279516457/1250000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `64` through `95` at shift `3/8`, width `128`. -/
noncomputable def kernelEntropy76C : ℝ :=
  -(fejer 128 ((64 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((64 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((65 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((65 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((66 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((66 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((67 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((67 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((68 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((68 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((69 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((69 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((70 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((70 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((71 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((71 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((72 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((72 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((73 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((73 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((74 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((74 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((75 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((75 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((76 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((76 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((77 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((77 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((78 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((78 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((79 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((79 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((80 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((80 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((81 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((81 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((82 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((82 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((83 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((83 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((84 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((84 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((85 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((85 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((86 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((86 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((87 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((87 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((88 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((88 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((89 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((89 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((90 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((90 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((91 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((91 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((92 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((92 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((93 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((93 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((94 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((94 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((95 : ℝ) - (3 / 8 : ℝ)) *
              Real.log (fejer 128 ((95 : ℝ) - (3 / 8 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- Residues `64` through `95` of `(9, 7, 6)`. -/
theorem entropy_nine_seven_six_c :
    (1442799/50000000 : ℝ) < kernelEntropy76C ∧
      kernelEntropy76C < (2885603/100000000 : ℝ) := by
  have h64 := mass_below (fejer 128 ((64 : ℝ) - (3 / 8 : ℝ)))
    (521011/10000000000 : ℚ) (130253/2500000000 : ℚ)
    (1429449/9765625 : ℚ) (1429433/9765625 : ℚ)
    (1582639683/10000000000 : ℚ) (395659921/2500000000 : ℚ)
    (158262049/1000000000 : ℚ) (1582620491/10000000000 : ℚ) 14
    fejer_128_6_64.1
    fejer_128_6_64.2
    (lt_trans (by norm_num : ((130253/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_64_lo.1 logSum_76C_64_lo.2
    logSum_76C_64_hi.1 logSum_76C_64_hi.2
    (by norm_num) (by norm_num)
  have h65 := mass_below (fejer 128 ((65 : ℝ) - (3 / 8 : ℝ)))
    (52109/1000000000 : ℚ) (521091/10000000000 : ℚ)
    (285637/1953125 : ℚ) (1428169/9765625 : ℚ)
    (316224703/2000000000 : ℚ) (395280879/2500000000 : ℚ)
    (63244173/400000000 : ℚ) (790552163/5000000000 : ℚ) 14
    fejer_128_6_65.1
    fejer_128_6_65.2
    (lt_trans (by norm_num : ((521091/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_65_lo.1 logSum_76C_65_lo.2
    logSum_76C_65_hi.1 logSum_76C_65_hi.2
    (by norm_num) (by norm_num)
  have h66 := mass_below (fejer 128 ((66 : ℝ) - (3 / 8 : ℝ)))
    (521797/10000000000 : ℚ) (260899/5000000000 : ℚ)
    (1416873/9765625 : ℚ) (1416857/9765625 : ℚ)
    (1567564997/10000000000 : ℚ) (783782499/5000000000 : ℚ)
    (1567545833/10000000000 : ℚ) (783772917/5000000000 : ℚ) 14
    fejer_128_6_66.1
    fejer_128_6_66.2
    (lt_trans (by norm_num : ((260899/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_66_lo.1 logSum_76C_66_lo.2
    logSum_76C_66_hi.1 logSum_76C_66_hi.2
    (by norm_num) (by norm_num)
  have h67 := mass_below (fejer 128 ((67 : ℝ) - (3 / 8 : ℝ)))
    (4087/78125000 : ℚ) (523137/10000000000 : ℚ)
    (1395449/9765625 : ℚ) (1395433/9765625 : ℚ)
    (770968273/5000000000 : ℚ) (1541936547/10000000000 : ℚ)
    (154191743/1000000000 : ℚ) (1541917431/10000000000 : ℚ) 14
    fejer_128_6_67.1
    fejer_128_6_67.2
    (lt_trans (by norm_num : ((523137/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_67_lo.1 logSum_76C_67_lo.2
    logSum_76C_67_hi.1 logSum_76C_67_hi.2
    (by norm_num) (by norm_num)
  have h68 := mass_below (fejer 128 ((68 : ℝ) - (3 / 8 : ℝ)))
    (525113/10000000000 : ℚ) (262557/5000000000 : ℚ)
    (1363817/9765625 : ℚ) (1363801/9765625 : ℚ)
    (300843291/2000000000 : ℚ) (188027057/1250000000 : ℚ)
    (376049353/2500000000 : ℚ) (1504197413/10000000000 : ℚ) 14
    fejer_128_6_68.1
    fejer_128_6_68.2
    (lt_trans (by norm_num : ((262557/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_68_lo.1 logSum_76C_68_lo.2
    logSum_76C_68_hi.1 logSum_76C_68_hi.2
    (by norm_num) (by norm_num)
  have h69 := mass_below (fejer 128 ((69 : ℝ) - (3 / 8 : ℝ)))
    (263869/5000000000 : ℚ) (527739/10000000000 : ℚ)
    (1321817/9765625 : ℚ) (1321801/9765625 : ℚ)
    (727175873/5000000000 : ℚ) (1454351747/10000000000 : ℚ)
    (727166399/5000000000 : ℚ) (1454332799/10000000000 : ℚ) 14
    fejer_128_6_69.1
    fejer_128_6_69.2
    (lt_trans (by norm_num : ((527739/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_69_lo.1 logSum_76C_69_lo.2
    logSum_76C_69_hi.1 logSum_76C_69_hi.2
    (by norm_num) (by norm_num)
  have h70 := mass_below (fejer 128 ((70 : ℝ) - (3 / 8 : ℝ)))
    (33189/625000000 : ℚ) (21241/400000000 : ℚ)
    (1269241/9765625 : ℚ) (50769/390625 : ℚ)
    (1392279051/10000000000 : ℚ) (348069763/2500000000 : ℚ)
    (69613011/500000000 : ℚ) (1392260221/10000000000 : ℚ) 14
    fejer_128_6_70.1
    fejer_128_6_70.2
    (lt_trans (by norm_num : ((21241/400000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_70_lo.1 logSum_76C_70_lo.2
    logSum_76C_70_hi.1 logSum_76C_70_hi.2
    (by norm_num) (by norm_num)
  have h71 := mass_below (fejer 128 ((71 : ℝ) - (3 / 8 : ℝ)))
    (133747/2500000000 : ℚ) (534989/10000000000 : ℚ)
    (1205817/9765625 : ℚ) (1205801/9765625 : ℚ)
    (1317908063/10000000000 : ℚ) (41184627/312500000 : ℚ)
    (1317889371/10000000000 : ℚ) (329472343/2500000000 : ℚ) 14
    fejer_128_6_71.1
    fejer_128_6_71.2
    (lt_trans (by norm_num : ((534989/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_71_lo.1 logSum_76C_71_lo.2
    logSum_76C_71_hi.1 logSum_76C_71_hi.2
    (by norm_num) (by norm_num)
  have h72 := mass_below (fejer 128 ((72 : ℝ) - (3 / 8 : ℝ)))
    (527/9765625 : ℚ) (539649/10000000000 : ℚ)
    (1131257/9765625 : ℚ) (1131241/9765625 : ℚ)
    (1231180479/10000000000 : ℚ) (3847439/31250000 : ℚ)
    (1231161949/10000000000 : ℚ) (24623239/200000000 : ℚ) 14
    fejer_128_6_72.1
    fejer_128_6_72.2
    (lt_trans (by norm_num : ((539649/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_72_lo.1 logSum_76C_72_lo.2
    logSum_76C_72_hi.1 logSum_76C_72_hi.2
    (by norm_num) (by norm_num)
  have h73 := mass_below (fejer 128 ((73 : ℝ) - (3 / 8 : ℝ)))
    (545029/10000000000 : ℚ) (54503/1000000000 : ℚ)
    (1045161/9765625 : ℚ) (209029/1953125 : ℚ)
    (282990297/2500000000 : ℚ) (1131961189/10000000000 : ℚ)
    (28298571/250000000 : ℚ) (1131942841/10000000000 : ℚ) 14
    fejer_128_6_73.1
    fejer_128_6_73.2
    (lt_trans (by norm_num : ((54503/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_73_lo.1 logSum_76C_73_lo.2
    logSum_76C_73_hi.1 logSum_76C_73_hi.2
    (by norm_num) (by norm_num)
  have h74 := mass_below (fejer 128 ((74 : ℝ) - (3 / 8 : ℝ)))
    (551157/10000000000 : ℚ) (275579/5000000000 : ℚ)
    (947113/9765625 : ℚ) (947097/9765625 : ℚ)
    (51007709/500000000 : ℚ) (1020154181/10000000000 : ℚ)
    (1020136037/10000000000 : ℚ) (510068019/5000000000 : ℚ) 14
    fejer_128_6_74.1
    fejer_128_6_74.2
    (lt_trans (by norm_num : ((275579/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_74_lo.1 logSum_76C_74_lo.2
    logSum_76C_74_hi.1 logSum_76C_74_hi.2
    (by norm_num) (by norm_num)
  have h75 := mass_below (fejer 128 ((75 : ℝ) - (3 / 8 : ℝ)))
    (279033/5000000000 : ℚ) (558067/10000000000 : ℚ)
    (836569/9765625 : ℚ) (836553/9765625 : ℚ)
    (895578881/10000000000 : ℚ) (447789441/5000000000 : ℚ)
    (447780481/5000000000 : ℚ) (895560963/10000000000 : ℚ) 14
    fejer_128_6_75.1
    fejer_128_6_75.2
    (lt_trans (by norm_num : ((558067/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_75_lo.1 logSum_76C_75_lo.2
    logSum_76C_75_hi.1 logSum_76C_75_hi.2
    (by norm_num) (by norm_num)
  have h76 := mass_below (fejer 128 ((76 : ℝ) - (3 / 8 : ℝ)))
    (565791/10000000000 : ℚ) (17681/312500000 : ℚ)
    (712969/9765625 : ℚ) (712953/9765625 : ℚ)
    (75810371/1000000000 : ℚ) (758103711/10000000000 : ℚ)
    (189521509/2500000000 : ℚ) (758086037/10000000000 : ℚ) 14
    fejer_128_6_76.1
    fejer_128_6_76.2
    (lt_trans (by norm_num : ((17681/312500000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_76_lo.1 logSum_76C_76_lo.2
    logSum_76C_76_hi.1 logSum_76C_76_hi.2
    (by norm_num) (by norm_num)
  have h77 := mass_below (fejer 128 ((77 : ℝ) - (3 / 8 : ℝ)))
    (574373/10000000000 : ℚ) (287187/5000000000 : ℚ)
    (575657/9765625 : ℚ) (575641/9765625 : ℚ)
    (3797257/62500000 : ℚ) (607561121/10000000000 : ℚ)
    (60754371/1000000000 : ℚ) (607543711/10000000000 : ℚ) 14
    fejer_128_6_77.1
    fejer_128_6_77.2
    (lt_trans (by norm_num : ((287187/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_77_lo.1 logSum_76C_77_lo.2
    logSum_76C_77_hi.1 logSum_76C_77_hi.2
    (by norm_num) (by norm_num)
  have h78 := mass_below (fejer 128 ((78 : ℝ) - (3 / 8 : ℝ)))
    (291931/5000000000 : ℚ) (583863/10000000000 : ℚ)
    (423833/9765625 : ℚ) (423817/9765625 : ℚ)
    (88740939/2000000000 : ℚ) (55463087/1250000000 : ℚ)
    (27730473/625000000 : ℚ) (443687569/10000000000 : ℚ) 14
    fejer_128_6_78.1
    fejer_128_6_78.2
    (lt_trans (by norm_num : ((583863/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_78_lo.1 logSum_76C_78_lo.2
    logSum_76C_78_hi.1 logSum_76C_78_hi.2
    (by norm_num) (by norm_num)
  have h79 := mass_below (fejer 128 ((79 : ℝ) - (3 / 8 : ℝ)))
    (594309/10000000000 : ℚ) (59431/1000000000 : ℚ)
    (256681/9765625 : ℚ) (51333/1953125 : ℚ)
    (266357369/10000000000 : ℚ) (26635737/1000000000 : ℚ)
    (266340543/10000000000 : ℚ) (4161571/156250000 : ℚ) 14
    fejer_128_6_79.1
    fejer_128_6_79.2
    (lt_trans (by norm_num : ((59431/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_79_lo.1 logSum_76C_79_lo.2
    logSum_76C_79_hi.1 logSum_76C_79_hi.2
    (by norm_num) (by norm_num)
  have h80 := mass_below (fejer 128 ((80 : ℝ) - (3 / 8 : ℝ)))
    (24231/400000000 : ℚ) (37861/625000000 : ℚ)
    (2929/390625 : ℚ) (73209/9765625 : ℚ)
    (75264931/10000000000 : ℚ) (18816233/2500000000 : ℚ)
    (75248423/10000000000 : ℚ) (9406053/1250000000 : ℚ) 14
    fejer_128_6_80.1
    fejer_128_6_80.2
    (lt_trans (by norm_num : ((37861/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_80_lo.1 logSum_76C_80_lo.2
    logSum_76C_80_hi.1 logSum_76C_80_hi.2
    (by norm_num) (by norm_num)
  have h81 := mass_below (fejer 128 ((81 : ℝ) - (3 / 8 : ℝ)))
    (77291/1250000000 : ℚ) (618329/10000000000 : ℚ)
    (4819001/9765625 : ℚ) (4818993/9765625 : ℚ)
    (3400816213/5000000000 : ℚ) (6801632427/10000000000 : ℚ)
    (3400808127/5000000000 : ℚ) (1360323251/2000000000 : ℚ) 13
    fejer_128_6_81.1
    fejer_128_6_81.2
    (lt_trans (by norm_num : ((618329/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_81_lo.1 logSum_76C_81_lo.2
    logSum_76C_81_hi.1 logSum_76C_81_hi.2
    (by norm_num) (by norm_num)
  have h82 := mass_below (fejer 128 ((82 : ℝ) - (3 / 8 : ℝ)))
    (126409/2000000000 : ℚ) (316023/5000000000 : ℚ)
    (941853/1953125 : ℚ) (4709257/9765625 : ℚ)
    (1316443419/2000000000 : ℚ) (822777137/1250000000 : ℚ)
    (6582201273/10000000000 : ℚ) (3291100637/5000000000 : ℚ) 13
    fejer_128_6_82.1
    fejer_128_6_82.2
    (lt_trans (by norm_num : ((316023/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_82_lo.1 logSum_76C_82_lo.2
    logSum_76C_82_hi.1 logSum_76C_82_hi.2
    (by norm_num) (by norm_num)
  have h83 := mass_below (fejer 128 ((83 : ℝ) - (3 / 8 : ℝ)))
    (64701/1000000000 : ℚ) (647011/10000000000 : ℚ)
    (917909/1953125 : ℚ) (4589537/9765625 : ℚ)
    (6348205533/10000000000 : ℚ) (3174102767/5000000000 : ℚ)
    (6348190077/10000000000 : ℚ) (3174095039/5000000000 : ℚ) 13
    fejer_128_6_83.1
    fejer_128_6_83.2
    (lt_trans (by norm_num : ((647011/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_83_lo.1 logSum_76C_83_lo.2
    logSum_76C_83_hi.1 logSum_76C_83_hi.2
    (by norm_num) (by norm_num)
  have h84 := mass_below (fejer 128 ((84 : ℝ) - (3 / 8 : ℝ)))
    (663323/10000000000 : ℚ) (165831/2500000000 : ℚ)
    (4459041/9765625 : ℚ) (4459033/9765625 : ℚ)
    (3049601263/5000000000 : ℚ) (6099202527/10000000000 : ℚ)
    (121983749/200000000 : ℚ) (6099187451/10000000000 : ℚ) 13
    fejer_128_6_84.1
    fejer_128_6_84.2
    (lt_trans (by norm_num : ((165831/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_84_lo.1 logSum_76C_84_lo.2
    logSum_76C_84_hi.1 logSum_76C_84_hi.2
    (by norm_num) (by norm_num)
  have h85 := mass_below (fejer 128 ((85 : ℝ) - (3 / 8 : ℝ)))
    (68109/1000000000 : ℚ) (681091/10000000000 : ℚ)
    (863381/1953125 : ℚ) (4316897/9765625 : ℚ)
    (1458719619/2500000000 : ℚ) (5834878477/10000000000 : ℚ)
    (2917431897/5000000000 : ℚ) (1166972759/2000000000 : ℚ) 13
    fejer_128_6_85.1
    fejer_128_6_85.2
    (lt_trans (by norm_num : ((681091/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_85_lo.1 logSum_76C_85_lo.2
    logSum_76C_85_hi.1 logSum_76C_85_hi.2
    (by norm_num) (by norm_num)
  have h86 := mass_below (fejer 128 ((86 : ℝ) - (3 / 8 : ℝ)))
    (700437/10000000000 : ℚ) (350219/5000000000 : ℚ)
    (4162129/9765625 : ℚ) (4162121/9765625 : ℚ)
    (5554778777/10000000000 : ℚ) (2777389389/5000000000 : ℚ)
    (11109529/20000000 : ℚ) (5554764501/10000000000 : ℚ) 13
    fejer_128_6_86.1
    fejer_128_6_86.2
    (lt_trans (by norm_num : ((350219/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_86_lo.1 logSum_76C_86_lo.2
    logSum_76C_86_hi.1 logSum_76C_86_hi.2
    (by norm_num) (by norm_num)
  have h87 := mass_below (fejer 128 ((87 : ℝ) - (3 / 8 : ℝ)))
    (1443/20000000 : ℚ) (721501/10000000000 : ℚ)
    (31949/78125 : ℚ) (3993617/9765625 : ℚ)
    (2629249627/5000000000 : ℚ) (1051699851/2000000000 : ℚ)
    (2629242697/5000000000 : ℚ) (1051697079/2000000000 : ℚ) 13
    fejer_128_6_87.1
    fejer_128_6_87.2
    (lt_trans (by norm_num : ((721501/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_87_lo.1 logSum_76C_87_lo.2
    logSum_76C_87_hi.1 logSum_76C_87_hi.2
    (by norm_num) (by norm_num)
  have h88 := mass_below (fejer 128 ((88 : ℝ) - (3 / 8 : ℝ)))
    (744439/10000000000 : ℚ) (18611/250000000 : ℚ)
    (3810113/9765625 : ℚ) (762021/1953125 : ℚ)
    (494551389/1000000000 : ℚ) (4945513891/10000000000 : ℚ)
    (2472750229/5000000000 : ℚ) (4945500459/10000000000 : ℚ) 13
    fejer_128_6_88.1
    fejer_128_6_88.2
    (lt_trans (by norm_num : ((18611/250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_88_lo.1 logSum_76C_88_lo.2
    logSum_76C_88_hi.1 logSum_76C_88_hi.2
    (by norm_num) (by norm_num)
  have h89 := mass_below (fejer 128 ((89 : ℝ) - (3 / 8 : ℝ)))
    (76943/1000000000 : ℚ) (769431/10000000000 : ℚ)
    (722037/1953125 : ℚ) (3610177/9765625 : ℚ)
    (2307661613/5000000000 : ℚ) (4615323227/10000000000 : ℚ)
    (461531023/1000000000 : ℚ) (4615310231/10000000000 : ℚ) 13
    fejer_128_6_89.1
    fejer_128_6_89.2
    (lt_trans (by norm_num : ((769431/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_89_lo.1 logSum_76C_89_lo.2
    logSum_76C_89_hi.1 logSum_76C_89_hi.2
    (by norm_num) (by norm_num)
  have h90 := mass_below (fejer 128 ((90 : ℝ) - (3 / 8 : ℝ)))
    (398339/5000000000 : ℚ) (796679/10000000000 : ℚ)
    (3392201/9765625 : ℚ) (3392193/9765625 : ℚ)
    (853463443/2000000000 : ℚ) (133353663/312500000 : ℚ)
    (4267304663/10000000000 : ℚ) (533413083/1250000000 : ℚ) 13
    fejer_128_6_90.1
    fejer_128_6_90.2
    (lt_trans (by norm_num : ((796679/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_90_lo.1 logSum_76C_90_lo.2
    logSum_76C_90_hi.1 logSum_76C_90_hi.2
    (by norm_num) (by norm_num)
  have h91 := mass_below (fejer 128 ((91 : ℝ) - (3 / 8 : ℝ)))
    (826411/10000000000 : ℚ) (206603/2500000000 : ℚ)
    (3154337/9765625 : ℚ) (3154329/9765625 : ℚ)
    (243806297/625000000 : ℚ) (3900900753/10000000000 : ℚ)
    (3900888651/10000000000 : ℚ) (975222163/2500000000 : ℚ) 13
    fejer_128_6_91.1
    fejer_128_6_91.2
    (lt_trans (by norm_num : ((206603/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_91_lo.1 logSum_76C_91_lo.2
    logSum_76C_91_hi.1 logSum_76C_91_hi.2
    (by norm_num) (by norm_num)
  have h92 := mass_below (fejer 128 ((92 : ℝ) - (3 / 8 : ℝ)))
    (171779/2000000000 : ℚ) (53681/625000000 : ℚ)
    (578893/1953125 : ℚ) (2894457/9765625 : ℚ)
    (3515356243/10000000000 : ℚ) (878839061/2500000000 : ℚ)
    (17576723/50000000 : ℚ) (3515344601/10000000000 : ℚ) 13
    fejer_128_6_92.1
    fejer_128_6_92.2
    (lt_trans (by norm_num : ((53681/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_92_lo.1 logSum_76C_92_lo.2
    logSum_76C_92_hi.1 logSum_76C_92_hi.2
    (by norm_num) (by norm_num)
  have h93 := mass_below (fejer 128 ((93 : ℝ) - (3 / 8 : ℝ)))
    (894431/10000000000 : ℚ) (27951/312500000 : ℚ)
    (2610177/9765625 : ℚ) (2610169/9765625 : ℚ)
    (3109945417/10000000000 : ℚ) (1554972709/5000000000 : ℚ)
    (3109934237/10000000000 : ℚ) (1554967119/5000000000 : ℚ) 13
    fejer_128_6_93.1
    fejer_128_6_93.2
    (lt_trans (by norm_num : ((27951/312500000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_93_lo.1 logSum_76C_93_lo.2
    logSum_76C_93_hi.1 logSum_76C_93_hi.2
    (by norm_num) (by norm_num)
  have h94 := mass_below (fejer 128 ((94 : ℝ) - (3 / 8 : ℝ)))
    (933367/10000000000 : ℚ) (116671/1250000000 : ℚ)
    (2298689/9765625 : ℚ) (2298681/9765625 : ℚ)
    (1341919127/5000000000 : ℚ) (536767651/2000000000 : ℚ)
    (134191377/500000000 : ℚ) (2683827541/10000000000 : ℚ) 13
    fejer_128_6_94.1
    fejer_128_6_94.2
    (lt_trans (by norm_num : ((116671/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_94_lo.1 logSum_76C_94_lo.2
    logSum_76C_94_hi.1 logSum_76C_94_hi.2
    (by norm_num) (by norm_num)
  have h95 := mass_below (fejer 128 ((95 : ℝ) - (3 / 8 : ℝ)))
    (976103/10000000000 : ℚ) (122013/1250000000 : ℚ)
    (1956801/9765625 : ℚ) (1956793/9765625 : ℚ)
    (22361419/100000000 : ℚ) (2236141901/10000000000 : ℚ)
    (447226331/2000000000 : ℚ) (279516457/1250000000 : ℚ) 13
    fejer_128_6_95.1
    fejer_128_6_95.2
    (lt_trans (by norm_num : ((122013/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_76C_95_lo.1 logSum_76C_95_lo.2
    logSum_76C_95_hi.1 logSum_76C_95_hi.2
    (by norm_num) (by norm_num)
  have Hlo :=
    add_lt_add h64.1
      (add_lt_add h65.1
      (add_lt_add h66.1
      (add_lt_add h67.1
      (add_lt_add h68.1
      (add_lt_add h69.1
      (add_lt_add h70.1
      (add_lt_add h71.1
      (add_lt_add h72.1
      (add_lt_add h73.1
      (add_lt_add h74.1
      (add_lt_add h75.1
      (add_lt_add h76.1
      (add_lt_add h77.1
      (add_lt_add h78.1
      (add_lt_add h79.1
      (add_lt_add h80.1
      (add_lt_add h81.1
      (add_lt_add h82.1
      (add_lt_add h83.1
      (add_lt_add h84.1
      (add_lt_add h85.1
      (add_lt_add h86.1
      (add_lt_add h87.1
      (add_lt_add h88.1
      (add_lt_add h89.1
      (add_lt_add h90.1
      (add_lt_add h91.1
      (add_lt_add h92.1
      (add_lt_add h93.1
      (add_lt_add h94.1
        h95.1))))))))))))))))))))))))))))))
  have Hhi :=
    add_lt_add h64.2
      (add_lt_add h65.2
      (add_lt_add h66.2
      (add_lt_add h67.2
      (add_lt_add h68.2
      (add_lt_add h69.2
      (add_lt_add h70.2
      (add_lt_add h71.2
      (add_lt_add h72.2
      (add_lt_add h73.2
      (add_lt_add h74.2
      (add_lt_add h75.2
      (add_lt_add h76.2
      (add_lt_add h77.2
      (add_lt_add h78.2
      (add_lt_add h79.2
      (add_lt_add h80.2
      (add_lt_add h81.2
      (add_lt_add h82.2
      (add_lt_add h83.2
      (add_lt_add h84.2
      (add_lt_add h85.2
      (add_lt_add h86.2
      (add_lt_add h87.2
      (add_lt_add h88.2
      (add_lt_add h89.2
      (add_lt_add h90.2
      (add_lt_add h91.2
      (add_lt_add h92.2
      (add_lt_add h93.2
      (add_lt_add h94.2
        h95.2))))))))))))))))))))))))))))))
  have hprinted_lo : (1442799/50000000 : ℝ) <
      -((521011/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1582639683/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((52109/1000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((316224703/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((521797/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1567564997/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4087/78125000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((770968273/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((525113/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((300843291/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((263869/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((727175873/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((33189/625000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1392279051/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((133747/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1317908063/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((527/9765625 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1231180479/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((545029/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((282990297/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((551157/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((51007709/500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((279033/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((895578881/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((565791/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((75810371/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((574373/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3797257/62500000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((291931/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((88740939/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((594309/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((266357369/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((24231/400000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((75264931/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((77291/1250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3400816213/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((126409/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1316443419/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((64701/1000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6348205533/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((663323/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3049601263/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((68109/1000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1458719619/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((700437/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((5554778777/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1443/20000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2629249627/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((744439/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((494551389/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((76943/1000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2307661613/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((398339/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((853463443/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((826411/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((243806297/625000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((171779/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3515356243/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((894431/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3109945417/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((933367/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1341919127/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((976103/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((22361419/100000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((130253/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1582620491/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((521091/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((790552163/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((260899/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((783772917/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((523137/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1541917431/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((262557/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1504197413/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((527739/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1454332799/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((21241/400000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1392260221/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((534989/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((329472343/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((539649/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((24623239/200000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((54503/1000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1131942841/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((275579/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((510068019/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((558067/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((895560963/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((17681/312500000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((758086037/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((287187/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((607543711/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((583863/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((443687569/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((59431/1000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4161571/156250000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((37861/625000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((9406053/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((618329/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1360323251/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((316023/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3291100637/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((647011/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3174095039/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((165831/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6099187451/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((681091/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1166972759/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((350219/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((5554764501/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((721501/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1051697079/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((18611/250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((4945500459/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((769431/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((4615310231/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((796679/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((533413083/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((206603/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((975222163/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((53681/625000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3515344601/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((27951/312500000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1554967119/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((116671/1250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2683827541/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((122013/1250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((279516457/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (2885603/100000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (1442799/50000000 : ℝ) < kernelEntropy76C := by
    unfold kernelEntropy76C
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy76C < (2885603/100000000 : ℝ) := by
    unfold kernelEntropy76C
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

end

end BotgeLean
