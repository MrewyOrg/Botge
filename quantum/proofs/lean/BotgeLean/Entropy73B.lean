/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.Kernel73B

/-!
# Second slice of the `(9, 7, 3)` kernel

Entropy of residues `32` through `63` at shift `3/10` and `N = 128`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_73B_32_lo :
    (818072657/2000000000 : ℚ) < logSum 40 (3278417/9765625) ∧
      logSum 40 (3278417/9765625) < (2045181643/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_32_hi :
    (4090350953/10000000000 : ℚ) < logSum 40 (3278409/9765625) ∧
      logSum 40 (3278409/9765625) < (2045175477/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_33_lo :
    (143015213/312500000 : ℚ) < logSum 40 (3586233/9765625) ∧
      logSum 40 (3586233/9765625) < (4576486817/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_33_hi :
    (4576473869/10000000000 : ℚ) < logSum 40 (143449/390625) ∧
      logSum 40 (143449/390625) < (457647387/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_34_lo :
    (1259827827/2500000000 : ℚ) < logSum 40 (3865713/9765625) ∧
      logSum 40 (3865713/9765625) < (5039311309/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_34_hi :
    (1259824437/2500000000 : ℚ) < logSum 40 (773141/1953125) ∧
      logSum 40 (773141/1953125) < (5039297749/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_35_lo :
    (1095975669/2000000000 : ℚ) < logSum 40 (4120001/9765625) ∧
      logSum 40 (4120001/9765625) < (2739939173/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_35_hi :
    (219194567/400000000 : ℚ) < logSum 40 (4119993/9765625) ∧
      logSum 40 (4119993/9765625) < (342491511/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_36_lo :
    (5899173171/10000000000 : ℚ) < logSum 40 (174073/390625) ∧
      logSum 40 (174073/390625) < (1474793293/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_36_hi :
    (2949579197/5000000000 : ℚ) < logSum 40 (4351817/9765625) ∧
      logSum 40 (4351817/9765625) < (1179831679/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_37_lo :
    (3149019347/5000000000 : ℚ) < logSum 40 (4563513/9765625) ∧
      logSum 40 (4563513/9765625) < (1259607739/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_37_hi :
    (1259604663/2000000000 : ℚ) < logSum 40 (912701/1953125) ∧
      logSum 40 (912701/1953125) < (1574505829/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_38_lo :
    (6677281041/10000000000 : ℚ) < logSum 40 (951421/1953125) ∧
      logSum 40 (951421/1953125) < (3338640521/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_38_hi :
    (1669316267/2500000000 : ℚ) < logSum 40 (4757097/9765625) ∧
      logSum 40 (4757097/9765625) < (6677265069/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_39_lo :
    (106182223/10000000000 : ℚ) < logSum 40 (20629/1953125) ∧
      logSum 40 (20629/1953125) < (6636389/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_39_hi :
    (3317677/312500000 : ℚ) < logSum 40 (103129/9765625) ∧
      logSum 40 (103129/9765625) < (21233133/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_40_lo :
    (44831301/1000000000 : ℚ) < logSum 40 (428137/9765625) ∧
      logSum 40 (428137/9765625) < (448313011/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_40_hi :
    (3586367/80000000 : ℚ) < logSum 40 (428121/9765625) ∧
      logSum 40 (428121/9765625) < (112073969/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_41_lo :
    (77285501/1000000000 : ℚ) < logSum 40 (726313/9765625) ∧
      logSum 40 (726313/9765625) < (772855011/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_41_hi :
    (77283731/1000000000 : ℚ) < logSum 40 (726297/9765625) ∧
      logSum 40 (726297/9765625) < (772837311/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_42_lo :
    (216070843/2000000000 : ℚ) < logSum 40 (1000041/9765625) ∧
      logSum 40 (1000041/9765625) < (135044277/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_42_hi :
    (540167981/5000000000 : ℚ) < logSum 40 (40001/390625) ∧
      logSum 40 (40001/390625) < (1080335963/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_43_lo :
    (1371341481/10000000000 : ℚ) < logSum 40 (1251433/9765625) ∧
      logSum 40 (1251433/9765625) < (685670741/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_43_hi :
    (1371322689/10000000000 : ℚ) < logSum 40 (1251417/9765625) ∧
      logSum 40 (1251417/9765625) < (137132269/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_44_lo :
    (1646256779/10000000000 : ℚ) < logSum 40 (1482313/9765625) ∧
      logSum 40 (1482313/9765625) < (82312839/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_44_hi :
    (1646237463/10000000000 : ℚ) < logSum 40 (1482297/9765625) ∧
      logSum 40 (1482297/9765625) < (205779683/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_45_lo :
    (381112969/2000000000 : ℚ) < logSum 40 (338869/1953125) ∧
      logSum 40 (338869/1953125) < (952782423/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_45_hi :
    (1905545021/10000000000 : ℚ) < logSum 40 (1694329/9765625) ∧
      logSum 40 (1694329/9765625) < (952772511/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_46_lo :
    (107482559/500000000 : ℚ) < logSum 40 (1888969/9765625) ∧
      logSum 40 (1888969/9765625) < (2149651181/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_46_hi :
    (2149630867/10000000000 : ℚ) < logSum 40 (1888953/9765625) ∧
      logSum 40 (1888953/9765625) < (537407717/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_47_lo :
    (475778611/2000000000 : ℚ) < logSum 40 (2067481/9765625) ∧
      logSum 40 (2067481/9765625) < (9292551/39062500 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_47_hi :
    (2378872271/10000000000 : ℚ) < logSum 40 (413493/1953125) ∧
      logSum 40 (413493/1953125) < (148679517/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_48_lo :
    (518723519/2000000000 : ℚ) < logSum 40 (2231017/9765625) ∧
      logSum 40 (2231017/9765625) < (648404399/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_48_hi :
    (64839909/250000000 : ℚ) < logSum 40 (2231001/9765625) ∧
      logSum 40 (2231001/9765625) < (2593596361/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_49_lo :
    (139706117/500000000 : ℚ) < logSum 40 (476117/1953125) ∧
      logSum 40 (476117/1953125) < (2794122341/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_49_hi :
    (1397050337/5000000000 : ℚ) < logSum 40 (2380569/9765625) ∧
      logSum 40 (2380569/9765625) < (111764027/400000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_50_lo :
    (2980723599/10000000000 : ℚ) < logSum 40 (2517113/9765625) ∧
      logSum 40 (2517113/9765625) < (7451809/25000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_50_hi :
    (1490350763/5000000000 : ℚ) < logSum 40 (2517097/9765625) ∧
      logSum 40 (2517097/9765625) < (2980701527/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_51_lo :
    (25229241/80000000 : ℚ) < logSum 40 (528277/1953125) ∧
      logSum 40 (528277/1953125) < (1576827563/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_51_hi :
    (3153632667/10000000000 : ℚ) < logSum 40 (2641369/9765625) ∧
      logSum 40 (2641369/9765625) < (788408167/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_52_lo :
    (3313163377/10000000000 : ℚ) < logSum 40 (2754121/9765625) ∧
      logSum 40 (2754121/9765625) < (1656581689/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_52_hi :
    (3313140557/10000000000 : ℚ) < logSum 40 (550821/1953125) ∧
      logSum 40 (550821/1953125) < (1656570279/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_53_lo :
    (3459452393/10000000000 : ℚ) < logSum 40 (571189/1953125) ∧
      logSum 40 (571189/1953125) < (1729726197/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_53_hi :
    (3459429237/10000000000 : ℚ) < logSum 40 (2855929/9765625) ∧
      logSum 40 (2855929/9765625) < (1729714619/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_54_lo :
    (449089857/1250000000 : ℚ) < logSum 40 (2947417/9765625) ∧
      logSum 40 (2947417/9765625) < (3592718857/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_54_hi :
    (3592695389/10000000000 : ℚ) < logSum 40 (2947401/9765625) ∧
      logSum 40 (2947401/9765625) < (359269539/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_55_lo :
    (1856560161/5000000000 : ℚ) < logSum 40 (3029017/9765625) ∧
      logSum 40 (3029017/9765625) < (3713120323/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_55_hi :
    (3713096571/10000000000 : ℚ) < logSum 40 (3029001/9765625) ∧
      logSum 40 (3029001/9765625) < (928274143/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_56_lo :
    (477604797/1250000000 : ℚ) < logSum 40 (3101193/9765625) ∧
      logSum 40 (3101193/9765625) < (3820838377/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_56_hi :
    (119400449/312500000 : ℚ) < logSum 40 (3101177/9765625) ∧
      logSum 40 (3101177/9765625) < (3820814369/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_57_lo :
    (1957988627/5000000000 : ℚ) < logSum 40 (3164297/9765625) ∧
      logSum 40 (3164297/9765625) < (783195451/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_57_hi :
    (3915953017/10000000000 : ℚ) < logSum 40 (3164281/9765625) ∧
      logSum 40 (3164281/9765625) < (1957976509/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_58_lo :
    (1999338733/5000000000 : ℚ) < logSum 40 (643733/1953125) ∧
      logSum 40 (643733/1953125) < (3998677467/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_58_hi :
    (3998653027/10000000000 : ℚ) < logSum 40 (3218649/9765625) ∧
      logSum 40 (3218649/9765625) < (999663257/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_59_lo :
    (4069039411/10000000000 : ℚ) < logSum 40 (3264569/9765625) ∧
      logSum 40 (3264569/9765625) < (1017259853/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_59_hi :
    (4069014799/10000000000 : ℚ) < logSum 40 (3264553/9765625) ∧
      logSum 40 (3264553/9765625) < (10172537/25000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_60_lo :
    (825423667/2000000000 : ℚ) < logSum 40 (3302217/9765625) ∧
      logSum 40 (3302217/9765625) < (4030389/9765625 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_60_hi :
    (206354679/500000000 : ℚ) < logSum 40 (3302201/9765625) ∧
      logSum 40 (3302201/9765625) < (4127093581/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_61_lo :
    (4173044663/10000000000 : ℚ) < logSum 40 (3331833/9765625) ∧
      logSum 40 (3331833/9765625) < (521630583/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_61_hi :
    (2086509897/5000000000 : ℚ) < logSum 40 (3331817/9765625) ∧
      logSum 40 (3331817/9765625) < (834603959/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_62_lo :
    (2103411799/5000000000 : ℚ) < logSum 40 (3353529/9765625) ∧
      logSum 40 (3353529/9765625) < (4206823599/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_62_hi :
    (841359729/2000000000 : ℚ) < logSum 40 (3353513/9765625) ∧
      logSum 40 (3353513/9765625) < (2103399323/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_63_lo :
    (4228531159/10000000000 : ℚ) < logSum 40 (3367433/9765625) ∧
      logSum 40 (3367433/9765625) < (105713279/250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73B_63_hi :
    (528563269/1250000000 : ℚ) < logSum 40 (3367417/9765625) ∧
      logSum 40 (3367417/9765625) < (4228506153/10000000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `32` through `63` at shift `3/10`, width `128`. -/
noncomputable def kernelEntropy73B : ℝ :=
  -(fejer 128 ((32 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((32 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((33 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((33 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((34 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((34 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((35 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((35 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((36 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((36 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((37 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((37 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((38 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((38 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((39 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((39 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((40 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((40 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((41 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((41 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((42 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((42 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((43 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((43 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((44 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((44 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((45 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((45 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((46 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((46 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((47 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((47 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((48 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((48 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((49 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((49 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((50 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((50 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((51 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((51 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((52 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((52 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((53 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((53 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((54 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((54 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((55 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((55 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((56 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((56 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((57 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((57 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((58 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((58 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((59 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((59 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((60 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((60 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((61 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((61 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((62 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((62 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((63 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((63 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- Residues `32` through `63` of `(9, 7, 3)`. -/
theorem entropy_nine_seven_three_b :
    (471577/20000000 : ℝ) < kernelEntropy73B ∧
      kernelEntropy73B < (235789/10000000 : ℝ) := by
  have h32 := mass_below (fejer 128 ((32 : ℝ) - (3 / 10 : ℝ)))
    (810901/10000000000 : ℚ) (405451/5000000000 : ℚ)
    (3278417/9765625 : ℚ) (3278409/9765625 : ℚ)
    (818072657/2000000000 : ℚ) (2045181643/5000000000 : ℚ)
    (4090350953/10000000000 : ℚ) (2045175477/5000000000 : ℚ) 13
    fejer_128_3_32.1
    fejer_128_3_32.2
    (lt_trans (by norm_num : ((405451/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_32_lo.1 logSum_73B_32_lo.2
    logSum_73B_32_hi.1 logSum_73B_32_hi.2
    (by norm_num) (by norm_num)
  have h33 := mass_below (fejer 128 ((33 : ℝ) - (3 / 10 : ℝ)))
    (96553/1250000000 : ℚ) (30897/400000000 : ℚ)
    (3586233/9765625 : ℚ) (143449/390625 : ℚ)
    (143015213/312500000 : ℚ) (4576486817/10000000000 : ℚ)
    (4576473869/10000000000 : ℚ) (457647387/1000000000 : ℚ) 13
    fejer_128_3_33.1
    fejer_128_3_33.2
    (lt_trans (by norm_num : ((30897/400000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_33_lo.1 logSum_73B_33_lo.2
    logSum_73B_33_hi.1 logSum_73B_33_hi.2
    (by norm_num) (by norm_num)
  have h34 := mass_below (fejer 128 ((34 : ℝ) - (3 / 10 : ℝ)))
    (737489/10000000000 : ℚ) (73749/1000000000 : ℚ)
    (3865713/9765625 : ℚ) (773141/1953125 : ℚ)
    (1259827827/2500000000 : ℚ) (5039311309/10000000000 : ℚ)
    (1259824437/2500000000 : ℚ) (5039297749/10000000000 : ℚ) 13
    fejer_128_3_34.1
    fejer_128_3_34.2
    (lt_trans (by norm_num : ((73749/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_34_lo.1 logSum_73B_34_lo.2
    logSum_73B_34_hi.1 logSum_73B_34_hi.2
    (by norm_num) (by norm_num)
  have h35 := mass_below (fejer 128 ((35 : ℝ) - (3 / 10 : ℝ)))
    (705703/10000000000 : ℚ) (88213/1250000000 : ℚ)
    (4120001/9765625 : ℚ) (4119993/9765625 : ℚ)
    (1095975669/2000000000 : ℚ) (2739939173/5000000000 : ℚ)
    (219194567/400000000 : ℚ) (342491511/625000000 : ℚ) 13
    fejer_128_3_35.1
    fejer_128_3_35.2
    (lt_trans (by norm_num : ((88213/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_35_lo.1 logSum_73B_35_lo.2
    logSum_73B_35_hi.1 logSum_73B_35_hi.2
    (by norm_num) (by norm_num)
  have h36 := mass_below (fejer 128 ((36 : ℝ) - (3 / 10 : ℝ)))
    (27069/400000000 : ℚ) (338363/5000000000 : ℚ)
    (174073/390625 : ℚ) (4351817/9765625 : ℚ)
    (5899173171/10000000000 : ℚ) (1474793293/2500000000 : ℚ)
    (2949579197/5000000000 : ℚ) (1179831679/2000000000 : ℚ) 13
    fejer_128_3_36.1
    fejer_128_3_36.2
    (lt_trans (by norm_num : ((338363/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_36_lo.1 logSum_73B_36_lo.2
    logSum_73B_36_hi.1 logSum_73B_36_hi.2
    (by norm_num) (by norm_num)
  have h37 := mass_below (fejer 128 ((37 : ℝ) - (3 / 10 : ℝ)))
    (81283/1250000000 : ℚ) (130053/2000000000 : ℚ)
    (4563513/9765625 : ℚ) (912701/1953125 : ℚ)
    (3149019347/5000000000 : ℚ) (1259607739/2000000000 : ℚ)
    (1259604663/2000000000 : ℚ) (1574505829/2500000000 : ℚ) 13
    fejer_128_3_37.1
    fejer_128_3_37.2
    (lt_trans (by norm_num : ((130053/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_37_lo.1 logSum_73B_37_lo.2
    logSum_73B_37_hi.1 logSum_73B_37_hi.2
    (by norm_num) (by norm_num)
  have h38 := mass_below (fejer 128 ((38 : ℝ) - (3 / 10 : ℝ)))
    (125213/2000000000 : ℚ) (313033/5000000000 : ℚ)
    (951421/1953125 : ℚ) (4757097/9765625 : ℚ)
    (6677281041/10000000000 : ℚ) (3338640521/5000000000 : ℚ)
    (1669316267/2500000000 : ℚ) (6677265069/10000000000 : ℚ) 13
    fejer_128_3_38.1
    fejer_128_3_38.2
    (lt_trans (by norm_num : ((313033/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_38_lo.1 logSum_73B_38_lo.2
    logSum_73B_38_hi.1 logSum_73B_38_hi.2
    (by norm_num) (by norm_num)
  have h39 := mass_below (fejer 128 ((39 : ℝ) - (3 / 10 : ℝ)))
    (120781/2000000000 : ℚ) (301953/5000000000 : ℚ)
    (20629/1953125 : ℚ) (103129/9765625 : ℚ)
    (106182223/10000000000 : ℚ) (6636389/625000000 : ℚ)
    (3317677/312500000 : ℚ) (21233133/2000000000 : ℚ) 14
    fejer_128_3_39.1
    fejer_128_3_39.2
    (lt_trans (by norm_num : ((301953/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_39_lo.1 logSum_73B_39_lo.2
    logSum_73B_39_hi.1 logSum_73B_39_hi.2
    (by norm_num) (by norm_num)
  have h40 := mass_below (fejer 128 ((40 : ℝ) - (3 / 10 : ℝ)))
    (583593/10000000000 : ℚ) (291797/5000000000 : ℚ)
    (428137/9765625 : ℚ) (428121/9765625 : ℚ)
    (44831301/1000000000 : ℚ) (448313011/10000000000 : ℚ)
    (3586367/80000000 : ℚ) (112073969/2500000000 : ℚ) 14
    fejer_128_3_40.1
    fejer_128_3_40.2
    (lt_trans (by norm_num : ((291797/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_40_lo.1 logSum_73B_40_lo.2
    logSum_73B_40_hi.1 logSum_73B_40_hi.2
    (by norm_num) (by norm_num)
  have h41 := mass_below (fejer 128 ((41 : ℝ) - (3 / 10 : ℝ)))
    (564957/10000000000 : ℚ) (282479/5000000000 : ℚ)
    (726313/9765625 : ℚ) (726297/9765625 : ℚ)
    (77285501/1000000000 : ℚ) (772855011/10000000000 : ℚ)
    (77283731/1000000000 : ℚ) (772837311/10000000000 : ℚ) 14
    fejer_128_3_41.1
    fejer_128_3_41.2
    (lt_trans (by norm_num : ((282479/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_41_lo.1 logSum_73B_41_lo.2
    logSum_73B_41_hi.1 logSum_73B_41_hi.2
    (by norm_num) (by norm_num)
  have h42 := mass_below (fejer 128 ((42 : ℝ) - (3 / 10 : ℝ)))
    (547849/10000000000 : ℚ) (10957/200000000 : ℚ)
    (1000041/9765625 : ℚ) (40001/390625 : ℚ)
    (216070843/2000000000 : ℚ) (135044277/1250000000 : ℚ)
    (540167981/5000000000 : ℚ) (1080335963/10000000000 : ℚ) 14
    fejer_128_3_42.1
    fejer_128_3_42.2
    (lt_trans (by norm_num : ((10957/200000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_42_lo.1 logSum_73B_42_lo.2
    logSum_73B_42_hi.1 logSum_73B_42_hi.2
    (by norm_num) (by norm_num)
  have h43 := mass_below (fejer 128 ((43 : ℝ) - (3 / 10 : ℝ)))
    (532137/10000000000 : ℚ) (266069/5000000000 : ℚ)
    (1251433/9765625 : ℚ) (1251417/9765625 : ℚ)
    (1371341481/10000000000 : ℚ) (685670741/5000000000 : ℚ)
    (1371322689/10000000000 : ℚ) (137132269/1000000000 : ℚ) 14
    fejer_128_3_43.1
    fejer_128_3_43.2
    (lt_trans (by norm_num : ((266069/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_43_lo.1 logSum_73B_43_lo.2
    logSum_73B_43_hi.1 logSum_73B_43_hi.2
    (by norm_num) (by norm_num)
  have h44 := mass_below (fejer 128 ((44 : ℝ) - (3 / 10 : ℝ)))
    (517707/10000000000 : ℚ) (129427/2500000000 : ℚ)
    (1482313/9765625 : ℚ) (1482297/9765625 : ℚ)
    (1646256779/10000000000 : ℚ) (82312839/500000000 : ℚ)
    (1646237463/10000000000 : ℚ) (205779683/1250000000 : ℚ) 14
    fejer_128_3_44.1
    fejer_128_3_44.2
    (lt_trans (by norm_num : ((129427/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_44_lo.1 logSum_73B_44_lo.2
    logSum_73B_44_hi.1 logSum_73B_44_hi.2
    (by norm_num) (by norm_num)
  have h45 := mass_below (fejer 128 ((45 : ℝ) - (3 / 10 : ℝ)))
    (100891/2000000000 : ℚ) (63057/1250000000 : ℚ)
    (338869/1953125 : ℚ) (1694329/9765625 : ℚ)
    (381112969/2000000000 : ℚ) (952782423/5000000000 : ℚ)
    (1905545021/10000000000 : ℚ) (952772511/5000000000 : ℚ) 14
    fejer_128_3_45.1
    fejer_128_3_45.2
    (lt_trans (by norm_num : ((63057/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_45_lo.1 logSum_73B_45_lo.2
    logSum_73B_45_hi.1 logSum_73B_45_hi.2
    (by norm_num) (by norm_num)
  have h46 := mass_below (fejer 128 ((46 : ℝ) - (3 / 10 : ℝ)))
    (492291/10000000000 : ℚ) (123073/2500000000 : ℚ)
    (1888969/9765625 : ℚ) (1888953/9765625 : ℚ)
    (107482559/500000000 : ℚ) (2149651181/10000000000 : ℚ)
    (2149630867/10000000000 : ℚ) (537407717/2500000000 : ℚ) 14
    fejer_128_3_46.1
    fejer_128_3_46.2
    (lt_trans (by norm_num : ((123073/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_46_lo.1 logSum_73B_46_lo.2
    logSum_73B_46_hi.1 logSum_73B_46_hi.2
    (by norm_num) (by norm_num)
  have h47 := mass_below (fejer 128 ((47 : ℝ) - (3 / 10 : ℝ)))
    (240567/5000000000 : ℚ) (96227/2000000000 : ℚ)
    (2067481/9765625 : ℚ) (413493/1953125 : ℚ)
    (475778611/2000000000 : ℚ) (9292551/39062500 : ℚ)
    (2378872271/10000000000 : ℚ) (148679517/625000000 : ℚ) 14
    fejer_128_3_47.1
    fejer_128_3_47.2
    (lt_trans (by norm_num : ((96227/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_47_lo.1 logSum_73B_47_lo.2
    logSum_73B_47_hi.1 logSum_73B_47_hi.2
    (by norm_num) (by norm_num)
  have h48 := mass_below (fejer 128 ((48 : ℝ) - (3 / 10 : ℝ)))
    (470913/10000000000 : ℚ) (235457/5000000000 : ℚ)
    (2231017/9765625 : ℚ) (2231001/9765625 : ℚ)
    (518723519/2000000000 : ℚ) (648404399/2500000000 : ℚ)
    (64839909/250000000 : ℚ) (2593596361/10000000000 : ℚ) 14
    fejer_128_3_48.1
    fejer_128_3_48.2
    (lt_trans (by norm_num : ((235457/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_48_lo.1 logSum_73B_48_lo.2
    logSum_73B_48_hi.1 logSum_73B_48_hi.2
    (by norm_num) (by norm_num)
  have h49 := mass_below (fejer 128 ((49 : ℝ) - (3 / 10 : ℝ)))
    (92313/2000000000 : ℚ) (230783/5000000000 : ℚ)
    (476117/1953125 : ℚ) (2380569/9765625 : ℚ)
    (139706117/500000000 : ℚ) (2794122341/10000000000 : ℚ)
    (1397050337/5000000000 : ℚ) (111764027/400000000 : ℚ) 14
    fejer_128_3_49.1
    fejer_128_3_49.2
    (lt_trans (by norm_num : ((230783/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_49_lo.1 logSum_73B_49_lo.2
    logSum_73B_49_hi.1 logSum_73B_49_hi.2
    (by norm_num) (by norm_num)
  have h50 := mass_below (fejer 128 ((50 : ℝ) - (3 / 10 : ℝ)))
    (56629/1250000000 : ℚ) (453033/10000000000 : ℚ)
    (2517113/9765625 : ℚ) (2517097/9765625 : ℚ)
    (2980723599/10000000000 : ℚ) (7451809/25000000 : ℚ)
    (1490350763/5000000000 : ℚ) (2980701527/10000000000 : ℚ) 14
    fejer_128_3_50.1
    fejer_128_3_50.2
    (lt_trans (by norm_num : ((453033/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_50_lo.1 logSum_73B_50_lo.2
    logSum_73B_50_hi.1 logSum_73B_50_hi.2
    (by norm_num) (by norm_num)
  have h51 := mass_below (fejer 128 ((51 : ℝ) - (3 / 10 : ℝ)))
    (89053/2000000000 : ℚ) (222633/5000000000 : ℚ)
    (528277/1953125 : ℚ) (2641369/9765625 : ℚ)
    (25229241/80000000 : ℚ) (1576827563/5000000000 : ℚ)
    (3153632667/10000000000 : ℚ) (788408167/2500000000 : ℚ) 14
    fejer_128_3_51.1
    fejer_128_3_51.2
    (lt_trans (by norm_num : ((222633/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_51_lo.1 logSum_73B_51_lo.2
    logSum_73B_51_hi.1 logSum_73B_51_hi.2
    (by norm_num) (by norm_num)
  have h52 := mass_below (fejer 128 ((52 : ℝ) - (3 / 10 : ℝ)))
    (438219/10000000000 : ℚ) (21911/500000000 : ℚ)
    (2754121/9765625 : ℚ) (550821/1953125 : ℚ)
    (3313163377/10000000000 : ℚ) (1656581689/5000000000 : ℚ)
    (3313140557/10000000000 : ℚ) (1656570279/5000000000 : ℚ) 14
    fejer_128_3_52.1
    fejer_128_3_52.2
    (lt_trans (by norm_num : ((21911/500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_52_lo.1 logSum_73B_52_lo.2
    logSum_73B_52_hi.1 logSum_73B_52_hi.2
    (by norm_num) (by norm_num)
  have h53 := mass_below (fejer 128 ((53 : ℝ) - (3 / 10 : ℝ)))
    (86371/2000000000 : ℚ) (26991/625000000 : ℚ)
    (571189/1953125 : ℚ) (2855929/9765625 : ℚ)
    (3459452393/10000000000 : ℚ) (1729726197/5000000000 : ℚ)
    (3459429237/10000000000 : ℚ) (1729714619/5000000000 : ℚ) 14
    fejer_128_3_53.1
    fejer_128_3_53.2
    (lt_trans (by norm_num : ((26991/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_53_lo.1 logSum_73B_53_lo.2
    logSum_73B_53_hi.1 logSum_73B_53_hi.2
    (by norm_num) (by norm_num)
  have h54 := mass_below (fejer 128 ((54 : ℝ) - (3 / 10 : ℝ)))
    (213069/5000000000 : ℚ) (426139/10000000000 : ℚ)
    (2947417/9765625 : ℚ) (2947401/9765625 : ℚ)
    (449089857/1250000000 : ℚ) (3592718857/10000000000 : ℚ)
    (3592695389/10000000000 : ℚ) (359269539/1000000000 : ℚ) 14
    fejer_128_3_54.1
    fejer_128_3_54.2
    (lt_trans (by norm_num : ((426139/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_54_lo.1 logSum_73B_54_lo.2
    logSum_73B_54_hi.1 logSum_73B_54_hi.2
    (by norm_num) (by norm_num)
  have h55 := mass_below (fejer 128 ((55 : ℝ) - (3 / 10 : ℝ)))
    (210519/5000000000 : ℚ) (421039/10000000000 : ℚ)
    (3029017/9765625 : ℚ) (3029001/9765625 : ℚ)
    (1856560161/5000000000 : ℚ) (3713120323/10000000000 : ℚ)
    (3713096571/10000000000 : ℚ) (928274143/2500000000 : ℚ) 14
    fejer_128_3_55.1
    fejer_128_3_55.2
    (lt_trans (by norm_num : ((421039/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_55_lo.1 logSum_73B_55_lo.2
    logSum_73B_55_hi.1 logSum_73B_55_hi.2
    (by norm_num) (by norm_num)
  have h56 := mass_below (fejer 128 ((56 : ℝ) - (3 / 10 : ℝ)))
    (416527/10000000000 : ℚ) (26033/625000000 : ℚ)
    (3101193/9765625 : ℚ) (3101177/9765625 : ℚ)
    (477604797/1250000000 : ℚ) (3820838377/10000000000 : ℚ)
    (119400449/312500000 : ℚ) (3820814369/10000000000 : ℚ) 14
    fejer_128_3_56.1
    fejer_128_3_56.2
    (lt_trans (by norm_num : ((26033/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_56_lo.1 logSum_73B_56_lo.2
    logSum_73B_56_hi.1 logSum_73B_56_hi.2
    (by norm_num) (by norm_num)
  have h57 := mass_below (fejer 128 ((57 : ℝ) - (3 / 10 : ℝ)))
    (412583/10000000000 : ℚ) (51573/1250000000 : ℚ)
    (3164297/9765625 : ℚ) (3164281/9765625 : ℚ)
    (1957988627/5000000000 : ℚ) (783195451/2000000000 : ℚ)
    (3915953017/10000000000 : ℚ) (1957976509/5000000000 : ℚ) 14
    fejer_128_3_57.1
    fejer_128_3_57.2
    (lt_trans (by norm_num : ((51573/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_57_lo.1 logSum_73B_57_lo.2
    logSum_73B_57_hi.1 logSum_73B_57_hi.2
    (by norm_num) (by norm_num)
  have h58 := mass_below (fejer 128 ((58 : ℝ) - (3 / 10 : ℝ)))
    (81837/2000000000 : ℚ) (204593/5000000000 : ℚ)
    (643733/1953125 : ℚ) (3218649/9765625 : ℚ)
    (1999338733/5000000000 : ℚ) (3998677467/10000000000 : ℚ)
    (3998653027/10000000000 : ℚ) (999663257/2500000000 : ℚ) 14
    fejer_128_3_58.1
    fejer_128_3_58.2
    (lt_trans (by norm_num : ((204593/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_58_lo.1 logSum_73B_58_lo.2
    logSum_73B_58_hi.1 logSum_73B_58_hi.2
    (by norm_num) (by norm_num)
  have h59 := mass_below (fejer 128 ((59 : ℝ) - (3 / 10 : ℝ)))
    (101579/2500000000 : ℚ) (406317/10000000000 : ℚ)
    (3264569/9765625 : ℚ) (3264553/9765625 : ℚ)
    (4069039411/10000000000 : ℚ) (1017259853/2500000000 : ℚ)
    (4069014799/10000000000 : ℚ) (10172537/25000000 : ℚ) 14
    fejer_128_3_59.1
    fejer_128_3_59.2
    (lt_trans (by norm_num : ((406317/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_59_lo.1 logSum_73B_59_lo.2
    logSum_73B_59_hi.1 logSum_73B_59_hi.2
    (by norm_num) (by norm_num)
  have h60 := mass_below (fejer 128 ((60 : ℝ) - (3 / 10 : ℝ)))
    (403963/10000000000 : ℚ) (100991/2500000000 : ℚ)
    (3302217/9765625 : ℚ) (3302201/9765625 : ℚ)
    (825423667/2000000000 : ℚ) (4030389/9765625 : ℚ)
    (206354679/500000000 : ℚ) (4127093581/10000000000 : ℚ) 14
    fejer_128_3_60.1
    fejer_128_3_60.2
    (lt_trans (by norm_num : ((100991/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_60_lo.1 logSum_73B_60_lo.2
    logSum_73B_60_hi.1 logSum_73B_60_hi.2
    (by norm_num) (by norm_num)
  have h61 := mass_below (fejer 128 ((61 : ℝ) - (3 / 10 : ℝ)))
    (6283/156250000 : ℚ) (402113/10000000000 : ℚ)
    (3331833/9765625 : ℚ) (3331817/9765625 : ℚ)
    (4173044663/10000000000 : ℚ) (521630583/1250000000 : ℚ)
    (2086509897/5000000000 : ℚ) (834603959/2000000000 : ℚ) 14
    fejer_128_3_61.1
    fejer_128_3_61.2
    (lt_trans (by norm_num : ((402113/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_61_lo.1 logSum_73B_61_lo.2
    logSum_73B_61_hi.1 logSum_73B_61_hi.2
    (by norm_num) (by norm_num)
  have h62 := mass_below (fejer 128 ((62 : ℝ) - (3 / 10 : ℝ)))
    (100189/2500000000 : ℚ) (400757/10000000000 : ℚ)
    (3353529/9765625 : ℚ) (3353513/9765625 : ℚ)
    (2103411799/5000000000 : ℚ) (4206823599/10000000000 : ℚ)
    (841359729/2000000000 : ℚ) (2103399323/5000000000 : ℚ) 14
    fejer_128_3_62.1
    fejer_128_3_62.2
    (lt_trans (by norm_num : ((400757/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_62_lo.1 logSum_73B_62_lo.2
    logSum_73B_62_hi.1 logSum_73B_62_hi.2
    (by norm_num) (by norm_num)
  have h63 := mass_below (fejer 128 ((63 : ℝ) - (3 / 10 : ℝ)))
    (399887/10000000000 : ℚ) (24993/625000000 : ℚ)
    (3367433/9765625 : ℚ) (3367417/9765625 : ℚ)
    (4228531159/10000000000 : ℚ) (105713279/250000000 : ℚ)
    (528563269/1250000000 : ℚ) (4228506153/10000000000 : ℚ) 14
    fejer_128_3_63.1
    fejer_128_3_63.2
    (lt_trans (by norm_num : ((24993/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73B_63_lo.1 logSum_73B_63_lo.2
    logSum_73B_63_hi.1 logSum_73B_63_hi.2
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
  have hprinted_lo : (471577/20000000 : ℝ) <
      -((810901/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((818072657/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((96553/1250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((143015213/312500000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((737489/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1259827827/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((705703/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1095975669/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((27069/400000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((5899173171/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((81283/1250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((3149019347/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((125213/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6677281041/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((120781/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((106182223/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((583593/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((44831301/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((564957/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((77285501/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((547849/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((216070843/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((532137/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1371341481/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((517707/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1646256779/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((100891/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((381112969/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((492291/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((107482559/500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((240567/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((475778611/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((470913/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((518723519/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((92313/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((139706117/500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((56629/1250000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2980723599/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((89053/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((25229241/80000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((438219/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3313163377/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((86371/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3459452393/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((213069/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((449089857/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((210519/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1856560161/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((416527/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((477604797/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((412583/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1957988627/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((81837/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1999338733/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((101579/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4069039411/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((403963/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((825423667/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((6283/156250000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4173044663/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((100189/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2103411799/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((399887/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4228531159/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((405451/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2045175477/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((30897/400000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((457647387/1000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((73749/1000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((5039297749/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((88213/1250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((342491511/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((338363/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1179831679/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((130053/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1574505829/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((313033/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6677265069/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((301953/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((21233133/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((291797/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((112073969/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((282479/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((772837311/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((10957/200000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1080335963/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((266069/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((137132269/1000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((129427/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((205779683/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((63057/1250000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((952772511/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((123073/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((537407717/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((96227/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((148679517/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((235457/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2593596361/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((230783/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((111764027/400000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((453033/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2980701527/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((222633/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((788408167/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((21911/500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1656570279/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((26991/625000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1729714619/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((426139/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((359269539/1000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((421039/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((928274143/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((26033/625000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3820814369/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((51573/1250000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1957976509/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((204593/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((999663257/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((406317/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((10172537/25000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((100991/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4127093581/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((402113/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((834603959/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((400757/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2103399323/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((24993/625000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4228506153/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (235789/10000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (471577/20000000 : ℝ) < kernelEntropy73B := by
    unfold kernelEntropy73B
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy73B < (235789/10000000 : ℝ) := by
    unfold kernelEntropy73B
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

end

end BotgeLean
