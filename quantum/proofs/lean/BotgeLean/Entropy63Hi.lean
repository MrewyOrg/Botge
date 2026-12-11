/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Entropy63Lo
public import BotgeLean.Kernel63Hi
public import BotgeLean.KernelW6_1

/-!
# High half of the `(10, 6, 3)` kernel

Residues `32` through `63` of the width-6 kernel at shift `3/10`,
added to residues `0` through `31`. The kernel entropy rounds to
`1.5744`, so the information rounds to `4.4256` and the ratio to `0.7376`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_63H_32_lo :
    (26478393/62500000 : ℚ) < logSum 40 (3372557/9765625) ∧
      logSum 40 (3372557/9765625) < (4236542881/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_32_hi :
    (4236536623/10000000000 : ℚ) < logSum 40 (3372553/9765625) ∧
      logSum 40 (3372553/9765625) < (264783539/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_33_lo :
    (4226899581/10000000000 : ℚ) < logSum 40 (3366389/9765625) ∧
      logSum 40 (3366389/9765625) < (2113449791/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_33_hi :
    (422689333/1000000000 : ℚ) < logSum 40 (673277/1953125) ∧
      logSum 40 (673277/1953125) < (4226893331/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_34_lo :
    (4168991887/10000000000 : ℚ) < logSum 40 (133169/390625) ∧
      logSum 40 (133169/390625) < (260561993/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_34_hi :
    (4168985673/10000000000 : ℚ) < logSum 40 (3329221/9765625) ∧
      logSum 40 (3329221/9765625) < (2084492837/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_35_lo :
    (2031268983/5000000000 : ℚ) < logSum 40 (3260341/9765625) ∧
      logSum 40 (3260341/9765625) < (4062537967/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_35_hi :
    (4062531817/10000000000 : ℚ) < logSum 40 (3260337/9765625) ∧
      logSum 40 (3260337/9765625) < (2031265909/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_36_lo :
    (1953503663/5000000000 : ℚ) < logSum 40 (3158373/9765625) ∧
      logSum 40 (3158373/9765625) < (3907007327/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_36_hi :
    (488375159/1250000000 : ℚ) < logSum 40 (3158369/9765625) ∧
      logSum 40 (3158369/9765625) < (3907001273/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_37_lo :
    (1850821693/5000000000 : ℚ) < logSum 40 (3021281/9765625) ∧
      logSum 40 (3021281/9765625) < (3701643387/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_37_hi :
    (740327491/2000000000 : ℚ) < logSum 40 (3021277/9765625) ∧
      logSum 40 (3021277/9765625) < (231352341/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_38_lo :
    (1722703309/5000000000 : ℚ) < logSum 40 (2846233/9765625) ∧
      logSum 40 (2846233/9765625) < (3445406619/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_38_hi :
    (3445400837/10000000000 : ℚ) < logSum 40 (2846229/9765625) ∧
      logSum 40 (2846229/9765625) < (1722700419/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_39_lo :
    (3136971129/10000000000 : ℚ) < logSum 40 (2629489/9765625) ∧
      logSum 40 (2629489/9765625) < (313697113/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_39_hi :
    (784241381/2500000000 : ℚ) < logSum 40 (525897/1953125) ∧
      logSum 40 (525897/1953125) < (125478621/400000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_40_lo :
    (2774701911/10000000000 : ℚ) < logSum 40 (2366229/9765625) ∧
      logSum 40 (2366229/9765625) < (346837739/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_40_hi :
    (554939301/2000000000 : ℚ) < logSum 40 (94649/390625) ∧
      logSum 40 (94649/390625) < (1387348253/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_41_lo :
    (1178305611/5000000000 : ℚ) < logSum 40 (2050309/9765625) ∧
      logSum 40 (2050309/9765625) < (2356611223/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_41_hi :
    (2356606037/10000000000 : ℚ) < logSum 40 (410061/1953125) ∧
      logSum 40 (410061/1953125) < (1178303019/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_42_lo :
    (470078011/2500000000 : ℚ) < logSum 40 (1673937/9765625) ∧
      logSum 40 (1673937/9765625) < (376062409/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_42_hi :
    (18803071/100000000 : ℚ) < logSum 40 (1673933/9765625) ∧
      logSum 40 (1673933/9765625) < (1880307101/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_43_lo :
    (1342958667/10000000000 : ℚ) < logSum 40 (1227233/9765625) ∧
      logSum 40 (1227233/9765625) < (335739667/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_43_hi :
    (671476991/5000000000 : ℚ) < logSum 40 (1227229/9765625) ∧
      logSum 40 (1227229/9765625) < (1342953983/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_44_lo :
    (741177159/10000000000 : ℚ) < logSum 40 (697633/9765625) ∧
      logSum 40 (697633/9765625) < (18529429/250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_44_hi :
    (185293187/2500000000 : ℚ) < logSum 40 (697629/9765625) ∧
      logSum 40 (697629/9765625) < (741172749/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_45_lo :
    (70961453/10000000000 : ℚ) < logSum 40 (69053/9765625) ∧
      logSum 40 (69053/9765625) < (35480727/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_45_hi :
    (4434833/625000000 : ℚ) < logSum 40 (69049/9765625) ∧
      logSum 40 (69049/9765625) < (70957329/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_46_lo :
    (6259034577/10000000000 : ℚ) < logSum 40 (4543183/9765625) ∧
      logSum 40 (4543183/9765625) < (3129517289/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_46_hi :
    (1564757687/2500000000 : ℚ) < logSum 40 (4543181/9765625) ∧
      logSum 40 (4543181/9765625) < (6259030749/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_47_lo :
    (2718397243/5000000000 : ℚ) < logSum 40 (6553/15625) ∧
      logSum 40 (6553/15625) < (5436794487/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_47_hi :
    (5436790959/10000000000 : ℚ) < logSum 40 (4095623/9765625) ∧
      logSum 40 (4095623/9765625) < (67959887/125000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_48_lo :
    (4528938391/10000000000 : ℚ) < logSum 40 (3556781/9765625) ∧
      logSum 40 (3556781/9765625) < (566117299/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_48_hi :
    (452893517/1000000000 : ℚ) < logSum 40 (3556779/9765625) ∧
      logSum 40 (3556779/9765625) < (4528935171/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_49_lo :
    (3527311879/10000000000 : ℚ) < logSum 40 (116107/390625) ∧
      logSum 40 (116107/390625) < (88182797/250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_49_hi :
    (705461793/2000000000 : ℚ) < logSum 40 (2902673/9765625) ∧
      logSum 40 (2902673/9765625) < (1763654483/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_50_lo :
    (2422009229/10000000000 : ℚ) < logSum 40 (2100601/9765625) ∧
      logSum 40 (2100601/9765625) < (242200923/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_50_hi :
    (121100331/500000000 : ℚ) < logSum 40 (2100599/9765625) ∧
      logSum 40 (2100599/9765625) < (2422006621/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_51_lo :
    (120088257/1000000000 : ℚ) < logSum 40 (1105057/9765625) ∧
      logSum 40 (1105057/9765625) < (1200882571/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_51_hi :
    (1200880261/10000000000 : ℚ) < logSum 40 (221011/1953125) ∧
      logSum 40 (221011/1953125) < (600440131/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_52_lo :
    (1356061861/2000000000 : ℚ) < logSum 40 (4808442/9765625) ∧
      logSum 40 (4808442/9765625) < (3390154653/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_52_hi :
    (847538411/1250000000 : ℚ) < logSum 40 (4808441/9765625) ∧
      logSum 40 (4808441/9765625) < (6780307289/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_53_lo :
    (2639159823/5000000000 : ℚ) < logSum 40 (4005054/9765625) ∧
      logSum 40 (4005054/9765625) < (5278319647/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_53_hi :
    (527831791/1000000000 : ℚ) < logSum 40 (4005053/9765625) ∧
      logSum 40 (4005053/9765625) < (5278317911/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_54_lo :
    (90049481/250000000 : ℚ) < logSum 40 (2953728/9765625) ∧
      logSum 40 (2953728/9765625) < (3601979241/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_54_hi :
    (900494443/2500000000 : ℚ) < logSum 40 (2953727/9765625) ∧
      logSum 40 (2953727/9765625) < (3601977773/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_55_lo :
    (1719305417/10000000000 : ℚ) < logSum 40 (1542601/9765625) ∧
      logSum 40 (1542601/9765625) < (859652709/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_55_hi :
    (1719304201/10000000000 : ℚ) < logSum 40 (61704/390625) ∧
      logSum 40 (61704/390625) < (859652101/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_56_lo :
    (6518757469/10000000000 : ℚ) < logSum 40 (9354151/19531250) ∧
      logSum 40 (9354151/19531250) < (651875747/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_56_hi :
    (3259378243/5000000000 : ℚ) < logSum 40 (187083/390625) ∧
      logSum 40 (187083/390625) < (6518756487/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_57_lo :
    (2038839331/5000000000 : ℚ) < logSum 40 (3270183/9765625) ∧
      logSum 40 (3270183/9765625) < (4077678663/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_57_hi :
    (1019419473/2500000000 : ℚ) < logSum 40 (1308073/3906250) ∧
      logSum 40 (1308073/3906250) < (4077677893/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_58_lo :
    (620621511/5000000000 : ℚ) < logSum 40 (1139941/9765625) ∧
      logSum 40 (1139941/9765625) < (1241243023/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_58_hi :
    (620621221/5000000000 : ℚ) < logSum 40 (2279881/19531250) ∧
      logSum 40 (2279881/19531250) < (1241242443/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_59_lo :
    (4809539539/10000000000 : ℚ) < logSum 40 (14914321/39062500) ∧
      logSum 40 (14914321/39062500) < (240476977/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_59_hi :
    (38476313/80000000 : ℚ) < logSum 40 (745716/1953125) ∧
      logSum 40 (745716/1953125) < (2404769563/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_60_lo :
    (141019961/2000000000 : ℚ) < logSum 40 (664859/9765625) ∧
      logSum 40 (664859/9765625) < (352549903/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_60_hi :
    (705099531/10000000000 : ℚ) < logSum 40 (531887/7812500) ∧
      logSum 40 (531887/7812500) < (176274883/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_61_lo :
    (240390761/1000000000 : ℚ) < logSum 40 (4173427/19531250) ∧
      logSum 40 (4173427/19531250) < (2403907611/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_61_hi :
    (2403907447/10000000000 : ℚ) < logSum 40 (16693707/78125000) ∧
      logSum 40 (16693707/78125000) < (300488431/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_62_lo :
    (2160149641/10000000000 : ℚ) < logSum 40 (30355743/156250000) ∧
      logSum 40 (30355743/156250000) < (1080074821/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_62_hi :
    (1080074781/5000000000 : ℚ) < logSum 40 (15177871/78125000) ∧
      logSum 40 (15177871/78125000) < (2160149563/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_63_lo :
    (232056357/500000000 : ℚ) < logSum 40 (23206707/62500000) ∧
      logSum 40 (23206707/62500000) < (4641127141/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_63H_63_hi :
    (2320563557/5000000000 : ℚ) < logSum 40 (232067069/625000000) ∧
      logSum 40 (232067069/625000000) < (928225423/2000000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `32` through `63` at shift `3/10`. -/
noncomputable def kernelEntropy63High : ℝ :=
  -(fejer 64 ((32 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((32 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((33 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((33 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((34 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((34 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((35 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((35 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((36 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((36 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((37 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((37 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((38 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((38 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((39 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((39 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((40 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((40 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((41 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((41 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((42 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((42 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((43 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((43 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((44 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((44 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((45 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((45 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((46 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((46 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((47 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((47 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((48 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((48 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((49 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((49 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((50 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((50 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((51 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((51 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((52 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((52 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((53 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((53 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((54 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((54 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((55 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((55 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((56 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((56 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((57 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((57 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((58 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((58 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((59 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((59 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((60 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((60 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((61 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((61 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((62 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((62 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 64 ((63 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 64 ((63 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- High-half entropy at `(10, 6, 3)`, residues `32` through `63`. -/
theorem entropy_ten_six_three_high :
    (23975147/50000000 : ℝ) < kernelEntropy63High ∧
      kernelEntropy63High < (23975149/50000000 : ℝ) := by
  have h32 := mass_below (fejer 64 ((32 : ℝ) - (3 / 10 : ℝ)))
    (1598267/10000000000 : ℚ) (399567/2500000000 : ℚ)
    (3372557/9765625 : ℚ) (3372553/9765625 : ℚ)
    (26478393/62500000 : ℚ) (4236542881/10000000000 : ℚ)
    (4236536623/10000000000 : ℚ) (264783539/625000000 : ℚ) 12
    fejer_64_3_32.1
    fejer_64_3_32.2
    (lt_trans (by norm_num : ((399567/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_32_lo.1 logSum_63H_32_lo.2
    logSum_63H_32_hi.1 logSum_63H_32_hi.2
    (by norm_num) (by norm_num)
  have h33 := mass_below (fejer 64 ((33 : ℝ) - (3 / 10 : ℝ)))
    (1599809/10000000000 : ℚ) (159981/1000000000 : ℚ)
    (3366389/9765625 : ℚ) (673277/1953125 : ℚ)
    (4226899581/10000000000 : ℚ) (2113449791/5000000000 : ℚ)
    (422689333/1000000000 : ℚ) (4226893331/10000000000 : ℚ) 12
    fejer_64_3_33.1
    fejer_64_3_33.2
    (lt_trans (by norm_num : ((159981/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_33_lo.1 logSum_63H_33_lo.2
    logSum_63H_33_hi.1 logSum_63H_33_hi.2
    (by norm_num) (by norm_num)
  have h34 := mass_below (fejer 64 ((34 : ℝ) - (3 / 10 : ℝ)))
    (16091/100000000 : ℚ) (1609101/10000000000 : ℚ)
    (133169/390625 : ℚ) (3329221/9765625 : ℚ)
    (4168991887/10000000000 : ℚ) (260561993/625000000 : ℚ)
    (4168985673/10000000000 : ℚ) (2084492837/5000000000 : ℚ) 12
    fejer_64_3_34.1
    fejer_64_3_34.2
    (lt_trans (by norm_num : ((1609101/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_34_lo.1 logSum_63H_34_lo.2
    logSum_63H_34_hi.1 logSum_63H_34_hi.2
    (by norm_num) (by norm_num)
  have h35 := mass_below (fejer 64 ((35 : ℝ) - (3 / 10 : ℝ)))
    (1626321/10000000000 : ℚ) (813161/5000000000 : ℚ)
    (3260341/9765625 : ℚ) (3260337/9765625 : ℚ)
    (2031268983/5000000000 : ℚ) (4062537967/10000000000 : ℚ)
    (4062531817/10000000000 : ℚ) (2031265909/5000000000 : ℚ) 12
    fejer_64_3_35.1
    fejer_64_3_35.2
    (lt_trans (by norm_num : ((813161/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_35_lo.1 logSum_63H_35_lo.2
    logSum_63H_35_hi.1 logSum_63H_35_hi.2
    (by norm_num) (by norm_num)
  have h36 := mass_below (fejer 64 ((36 : ℝ) - (3 / 10 : ℝ)))
    (1651813/10000000000 : ℚ) (825907/5000000000 : ℚ)
    (3158373/9765625 : ℚ) (3158369/9765625 : ℚ)
    (1953503663/5000000000 : ℚ) (3907007327/10000000000 : ℚ)
    (488375159/1250000000 : ℚ) (3907001273/10000000000 : ℚ) 12
    fejer_64_3_36.1
    fejer_64_3_36.2
    (lt_trans (by norm_num : ((825907/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_36_lo.1 logSum_63H_36_lo.2
    logSum_63H_36_hi.1 logSum_63H_36_hi.2
    (by norm_num) (by norm_num)
  have h37 := mass_below (fejer 64 ((37 : ℝ) - (3 / 10 : ℝ)))
    (843043/5000000000 : ℚ) (1686087/10000000000 : ℚ)
    (3021281/9765625 : ℚ) (3021277/9765625 : ℚ)
    (1850821693/5000000000 : ℚ) (3701643387/10000000000 : ℚ)
    (740327491/2000000000 : ℚ) (231352341/625000000 : ℚ) 12
    fejer_64_3_37.1
    fejer_64_3_37.2
    (lt_trans (by norm_num : ((1686087/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_37_lo.1 logSum_63H_37_lo.2
    logSum_63H_37_hi.1 logSum_63H_37_hi.2
    (by norm_num) (by norm_num)
  have h38 := mass_below (fejer 64 ((38 : ℝ) - (3 / 10 : ℝ)))
    (216231/1250000000 : ℚ) (1729849/10000000000 : ℚ)
    (2846233/9765625 : ℚ) (2846229/9765625 : ℚ)
    (1722703309/5000000000 : ℚ) (3445406619/10000000000 : ℚ)
    (3445400837/10000000000 : ℚ) (1722700419/5000000000 : ℚ) 12
    fejer_64_3_38.1
    fejer_64_3_38.2
    (lt_trans (by norm_num : ((1729849/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_38_lo.1 logSum_63H_38_lo.2
    logSum_63H_38_hi.1 logSum_63H_38_hi.2
    (by norm_num) (by norm_num)
  have h39 := mass_below (fejer 64 ((39 : ℝ) - (3 / 10 : ℝ)))
    (892017/5000000000 : ℚ) (356807/2000000000 : ℚ)
    (2629489/9765625 : ℚ) (525897/1953125 : ℚ)
    (3136971129/10000000000 : ℚ) (313697113/1000000000 : ℚ)
    (784241381/2500000000 : ℚ) (125478621/400000000 : ℚ) 12
    fejer_64_3_39.1
    fejer_64_3_39.2
    (lt_trans (by norm_num : ((356807/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_39_lo.1 logSum_63H_39_lo.2
    logSum_63H_39_hi.1 logSum_63H_39_hi.2
    (by norm_num) (by norm_num)
  have h40 := mass_below (fejer 64 ((40 : ℝ) - (3 / 10 : ℝ)))
    (1849849/10000000000 : ℚ) (36997/200000000 : ℚ)
    (2366229/9765625 : ℚ) (94649/390625 : ℚ)
    (2774701911/10000000000 : ℚ) (346837739/1250000000 : ℚ)
    (554939301/2000000000 : ℚ) (1387348253/5000000000 : ℚ) 12
    fejer_64_3_40.1
    fejer_64_3_40.2
    (lt_trans (by norm_num : ((36997/200000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_40_lo.1 logSum_63H_40_lo.2
    logSum_63H_40_hi.1 logSum_63H_40_hi.2
    (by norm_num) (by norm_num)
  have h41 := mass_below (fejer 64 ((41 : ℝ) - (3 / 10 : ℝ)))
    (1928829/10000000000 : ℚ) (192883/1000000000 : ℚ)
    (2050309/9765625 : ℚ) (410061/1953125 : ℚ)
    (1178305611/5000000000 : ℚ) (2356611223/10000000000 : ℚ)
    (2356606037/10000000000 : ℚ) (1178303019/5000000000 : ℚ) 12
    fejer_64_3_41.1
    fejer_64_3_41.2
    (lt_trans (by norm_num : ((192883/1000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_41_lo.1 logSum_63H_41_lo.2
    logSum_63H_41_hi.1 logSum_63H_41_hi.2
    (by norm_num) (by norm_num)
  have h42 := mass_below (fejer 64 ((42 : ℝ) - (3 / 10 : ℝ)))
    (1011461/5000000000 : ℚ) (2022923/10000000000 : ℚ)
    (1673937/9765625 : ℚ) (1673933/9765625 : ℚ)
    (470078011/2500000000 : ℚ) (376062409/2000000000 : ℚ)
    (18803071/100000000 : ℚ) (1880307101/10000000000 : ℚ) 12
    fejer_64_3_42.1
    fejer_64_3_42.2
    (lt_trans (by norm_num : ((2022923/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_42_lo.1 logSum_63H_42_lo.2
    logSum_63H_42_hi.1 logSum_63H_42_hi.2
    (by norm_num) (by norm_num)
  have h43 := mass_below (fejer 64 ((43 : ℝ) - (3 / 10 : ℝ)))
    (1067299/5000000000 : ℚ) (2134599/10000000000 : ℚ)
    (1227233/9765625 : ℚ) (1227229/9765625 : ℚ)
    (1342958667/10000000000 : ℚ) (335739667/2500000000 : ℚ)
    (671476991/5000000000 : ℚ) (1342953983/10000000000 : ℚ) 12
    fejer_64_3_43.1
    fejer_64_3_43.2
    (lt_trans (by norm_num : ((2134599/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_43_lo.1 logSum_63H_43_lo.2
    logSum_63H_43_hi.1 logSum_63H_43_hi.2
    (by norm_num) (by norm_num)
  have h44 := mass_below (fejer 64 ((44 : ℝ) - (3 / 10 : ℝ)))
    (1133499/5000000000 : ℚ) (2266999/10000000000 : ℚ)
    (697633/9765625 : ℚ) (697629/9765625 : ℚ)
    (741177159/10000000000 : ℚ) (18529429/250000000 : ℚ)
    (185293187/2500000000 : ℚ) (741172749/10000000000 : ℚ) 12
    fejer_64_3_44.1
    fejer_64_3_44.2
    (lt_trans (by norm_num : ((2266999/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_44_lo.1 logSum_63H_44_lo.2
    logSum_63H_44_hi.1 logSum_63H_44_hi.2
    (by norm_num) (by norm_num)
  have h45 := mass_below (fejer 64 ((45 : ℝ) - (3 / 10 : ℝ)))
    (2424143/10000000000 : ℚ) (151509/625000000 : ℚ)
    (69053/9765625 : ℚ) (69049/9765625 : ℚ)
    (70961453/10000000000 : ℚ) (35480727/5000000000 : ℚ)
    (4434833/625000000 : ℚ) (70957329/10000000000 : ℚ) 12
    fejer_64_3_45.1
    fejer_64_3_45.2
    (lt_trans (by norm_num : ((151509/625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_45_lo.1 logSum_63H_45_lo.2
    logSum_63H_45_hi.1 logSum_63H_45_hi.2
    (by norm_num) (by norm_num)
  have h46 := mass_below (fejer 64 ((46 : ℝ) - (3 / 10 : ℝ)))
    (2611221/10000000000 : ℚ) (1305611/5000000000 : ℚ)
    (4543183/9765625 : ℚ) (4543181/9765625 : ℚ)
    (6259034577/10000000000 : ℚ) (3129517289/5000000000 : ℚ)
    (1564757687/2500000000 : ℚ) (6259030749/10000000000 : ℚ) 11
    fejer_64_3_46.1
    fejer_64_3_46.2
    (lt_trans (by norm_num : ((1305611/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_46_lo.1 logSum_63H_46_lo.2
    logSum_63H_46_hi.1 logSum_63H_46_hi.2
    (by norm_num) (by norm_num)
  have h47 := mass_below (fejer 64 ((47 : ℝ) - (3 / 10 : ℝ)))
    (567/2000000 : ℚ) (2835001/10000000000 : ℚ)
    (6553/15625 : ℚ) (4095623/9765625 : ℚ)
    (2718397243/5000000000 : ℚ) (5436794487/10000000000 : ℚ)
    (5436790959/10000000000 : ℚ) (67959887/125000000 : ℚ) 11
    fejer_64_3_47.1
    fejer_64_3_47.2
    (lt_trans (by norm_num : ((2835001/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_47_lo.1 logSum_63H_47_lo.2
    logSum_63H_47_hi.1 logSum_63H_47_hi.2
    (by norm_num) (by norm_num)
  have h48 := mass_below (fejer 64 ((48 : ℝ) - (3 / 10 : ℝ)))
    (1552211/5000000000 : ℚ) (3104423/10000000000 : ℚ)
    (3556781/9765625 : ℚ) (3556779/9765625 : ℚ)
    (4528938391/10000000000 : ℚ) (566117299/1250000000 : ℚ)
    (452893517/1000000000 : ℚ) (4528935171/10000000000 : ℚ) 11
    fejer_64_3_48.1
    fejer_64_3_48.2
    (lt_trans (by norm_num : ((3104423/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_48_lo.1 logSum_63H_48_lo.2
    logSum_63H_48_hi.1 logSum_63H_48_hi.2
    (by norm_num) (by norm_num)
  have h49 := mass_below (fejer 64 ((49 : ℝ) - (3 / 10 : ℝ)))
    (137259/400000000 : ℚ) (857869/2500000000 : ℚ)
    (116107/390625 : ℚ) (2902673/9765625 : ℚ)
    (3527311879/10000000000 : ℚ) (88182797/250000000 : ℚ)
    (705461793/2000000000 : ℚ) (1763654483/5000000000 : ℚ) 11
    fejer_64_3_49.1
    fejer_64_3_49.2
    (lt_trans (by norm_num : ((857869/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_49_lo.1 logSum_63H_49_lo.2
    logSum_63H_49_hi.1 logSum_63H_49_hi.2
    (by norm_num) (by norm_num)
  have h50 := mass_below (fejer 64 ((50 : ℝ) - (3 / 10 : ℝ)))
    (59883/156250000 : ℚ) (3832513/10000000000 : ℚ)
    (2100601/9765625 : ℚ) (2100599/9765625 : ℚ)
    (2422009229/10000000000 : ℚ) (242200923/1000000000 : ℚ)
    (121100331/500000000 : ℚ) (2422006621/10000000000 : ℚ) 11
    fejer_64_3_50.1
    fejer_64_3_50.2
    (lt_trans (by norm_num : ((3832513/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_50_lo.1 logSum_63H_50_lo.2
    logSum_63H_50_hi.1 logSum_63H_50_hi.2
    (by norm_num) (by norm_num)
  have h51 := mass_below (fejer 64 ((51 : ℝ) - (3 / 10 : ℝ)))
    (1082571/2500000000 : ℚ) (866057/2000000000 : ℚ)
    (1105057/9765625 : ℚ) (221011/1953125 : ℚ)
    (120088257/1000000000 : ℚ) (1200882571/10000000000 : ℚ)
    (1200880261/10000000000 : ℚ) (600440131/5000000000 : ℚ) 11
    fejer_64_3_51.1
    fejer_64_3_51.2
    (lt_trans (by norm_num : ((866057/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_51_lo.1 logSum_63H_51_lo.2
    logSum_63H_51_hi.1 logSum_63H_51_hi.2
    (by norm_num) (by norm_num)
  have h52 := mass_below (fejer 64 ((52 : ℝ) - (3 / 10 : ℝ)))
    (4957183/10000000000 : ℚ) (4841/9765625 : ℚ)
    (4808442/9765625 : ℚ) (4808441/9765625 : ℚ)
    (1356061861/2000000000 : ℚ) (3390154653/5000000000 : ℚ)
    (847538411/1250000000 : ℚ) (6780307289/10000000000 : ℚ) 10
    fejer_64_3_52.1
    fejer_64_3_52.2
    (lt_trans (by norm_num : ((4841/9765625 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_52_lo.1 logSum_63H_52_lo.2
    logSum_63H_52_hi.1 logSum_63H_52_hi.2
    (by norm_num) (by norm_num)
  have h53 := mass_below (fejer 64 ((53 : ℝ) - (3 / 10 : ℝ)))
    (5760571/10000000000 : ℚ) (1440143/2500000000 : ℚ)
    (4005054/9765625 : ℚ) (4005053/9765625 : ℚ)
    (2639159823/5000000000 : ℚ) (5278319647/10000000000 : ℚ)
    (527831791/1000000000 : ℚ) (5278317911/10000000000 : ℚ) 10
    fejer_64_3_53.1
    fejer_64_3_53.2
    (lt_trans (by norm_num : ((1440143/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_53_lo.1 logSum_63H_53_lo.2
    logSum_63H_53_hi.1 logSum_63H_53_hi.2
    (by norm_num) (by norm_num)
  have h54 := mass_below (fejer 64 ((54 : ℝ) - (3 / 10 : ℝ)))
    (6811897/10000000000 : ℚ) (3405949/5000000000 : ℚ)
    (2953728/9765625 : ℚ) (2953727/9765625 : ℚ)
    (90049481/250000000 : ℚ) (3601979241/10000000000 : ℚ)
    (900494443/2500000000 : ℚ) (3601977773/10000000000 : ℚ) 10
    fejer_64_3_54.1
    fejer_64_3_54.2
    (lt_trans (by norm_num : ((3405949/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_54_lo.1 logSum_63H_54_lo.2
    logSum_63H_54_hi.1 logSum_63H_54_hi.2
    (by norm_num) (by norm_num)
  have h55 := mass_below (fejer 64 ((55 : ℝ) - (3 / 10 : ℝ)))
    (513939/625000000 : ℚ) (328921/400000000 : ℚ)
    (1542601/9765625 : ℚ) (61704/390625 : ℚ)
    (1719305417/10000000000 : ℚ) (859652709/5000000000 : ℚ)
    (1719304201/10000000000 : ℚ) (859652101/5000000000 : ℚ) 10
    fejer_64_3_55.1
    fejer_64_3_55.2
    (lt_trans (by norm_num : ((328921/400000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_55_lo.1 logSum_63H_55_lo.2
    logSum_63H_55_hi.1 logSum_63H_55_hi.2
    (by norm_num) (by norm_num)
  have h56 := mass_below (fejer 64 ((56 : ℝ) - (3 / 10 : ℝ)))
    (10177099/10000000000 : ℚ) (101771/100000000 : ℚ)
    (9354151/19531250 : ℚ) (187083/390625 : ℚ)
    (6518757469/10000000000 : ℚ) (651875747/1000000000 : ℚ)
    (3259378243/5000000000 : ℚ) (6518756487/10000000000 : ℚ) 9
    fejer_64_3_56.1
    fejer_64_3_56.2
    (lt_trans (by norm_num : ((101771/100000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_56_lo.1 logSum_63H_56_lo.2
    logSum_63H_56_hi.1 logSum_63H_56_hi.2
    (by norm_num) (by norm_num)
  have h57 := mass_below (fejer 64 ((57 : ℝ) - (3 / 10 : ℝ)))
    (3247721/2500000000 : ℚ) (2598177/2000000000 : ℚ)
    (3270183/9765625 : ℚ) (1308073/3906250 : ℚ)
    (2038839331/5000000000 : ℚ) (4077678663/10000000000 : ℚ)
    (1019419473/2500000000 : ℚ) (4077677893/10000000000 : ℚ) 9
    fejer_64_3_57.1
    fejer_64_3_57.2
    (lt_trans (by norm_num : ((2598177/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_57_lo.1 logSum_63H_57_lo.2
    logSum_63H_57_hi.1 logSum_63H_57_hi.2
    (by norm_num) (by norm_num)
  have h58 := mass_below (fejer 64 ((58 : ℝ) - (3 / 10 : ℝ)))
    (2156421/1250000000 : ℚ) (17251369/10000000000 : ℚ)
    (1139941/9765625 : ℚ) (2279881/19531250 : ℚ)
    (620621511/5000000000 : ℚ) (1241243023/10000000000 : ℚ)
    (620621221/5000000000 : ℚ) (1241242443/10000000000 : ℚ) 9
    fejer_64_3_58.1
    fejer_64_3_58.2
    (lt_trans (by norm_num : ((17251369/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_58_lo.1 logSum_63H_58_lo.2
    logSum_63H_58_hi.1 logSum_63H_58_hi.2
    (by norm_num) (by norm_num)
  have h59 := mass_below (fejer 64 ((59 : ℝ) - (3 / 10 : ℝ)))
    (24148179/10000000000 : ℚ) (1207409/500000000 : ℚ)
    (14914321/39062500 : ℚ) (745716/1953125 : ℚ)
    (4809539539/10000000000 : ℚ) (240476977/500000000 : ℚ)
    (38476313/80000000 : ℚ) (2404769563/5000000000 : ℚ) 8
    fejer_64_3_59.1
    fejer_64_3_59.2
    (lt_trans (by norm_num : ((1207409/500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_59_lo.1 logSum_63H_59_lo.2
    logSum_63H_59_hi.1 logSum_63H_59_hi.2
    (by norm_num) (by norm_num)
  have h60 := mass_below (fejer 64 ((60 : ℝ) - (3 / 10 : ℝ)))
    (4550383/1250000000 : ℚ) (7280613/2000000000 : ℚ)
    (664859/9765625 : ℚ) (531887/7812500 : ℚ)
    (141019961/2000000000 : ℚ) (352549903/5000000000 : ℚ)
    (705099531/10000000000 : ℚ) (176274883/2500000000 : ℚ) 8
    fejer_64_3_60.1
    fejer_64_3_60.2
    (lt_trans (by norm_num : ((7280613/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_60_lo.1 logSum_63H_60_lo.2
    logSum_63H_60_hi.1 logSum_63H_60_hi.2
    (by norm_num) (by norm_num)
  have h61 := mass_below (fejer 64 ((61 : ℝ) - (3 / 10 : ℝ)))
    (15357823/2500000000 : ℚ) (61431293/10000000000 : ℚ)
    (4173427/19531250 : ℚ) (16693707/78125000 : ℚ)
    (240390761/1000000000 : ℚ) (2403907611/10000000000 : ℚ)
    (2403907447/10000000000 : ℚ) (300488431/1250000000 : ℚ) 7
    (of_real_le fejer_64_3_61.1 (by norm_num))
    (of_real_ge fejer_64_3_61.2 (by norm_num))
    (lt_trans (by norm_num : ((61431293/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_61_lo.1 logSum_63H_61_lo.2
    logSum_63H_61_hi.1 logSum_63H_61_hi.2
    (by norm_num) (by norm_num)
  have h62 := mass_below (fejer 64 ((62 : ℝ) - (3 / 10 : ℝ)))
    (125894257/10000000000 : ℚ) (62947129/5000000000 : ℚ)
    (30355743/156250000 : ℚ) (15177871/78125000 : ℚ)
    (2160149641/10000000000 : ℚ) (1080074821/5000000000 : ℚ)
    (1080074781/5000000000 : ℚ) (2160149563/10000000000 : ℚ) 6
    (of_real_le fejer_64_3_62.1 (by norm_num))
    (of_real_ge fejer_64_3_62.2 (by norm_num))
    (lt_trans (by norm_num : ((62947129/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_62_lo.1 logSum_63H_62_lo.2
    logSum_63H_62_hi.1 logSum_63H_62_hi.2
    (by norm_num) (by norm_num)
  have h63 := mass_below (fejer 64 ((63 : ℝ) - (3 / 10 : ℝ)))
    (39293293/1000000000 : ℚ) (392932931/10000000000 : ℚ)
    (23206707/62500000 : ℚ) (232067069/625000000 : ℚ)
    (232056357/500000000 : ℚ) (4641127141/10000000000 : ℚ)
    (2320563557/5000000000 : ℚ) (928225423/2000000000 : ℚ) 4
    (of_real_le fejer_64_3_63.1 (by norm_num))
    (of_real_ge fejer_64_3_63.2 (by norm_num))
    (lt_trans (by norm_num : ((392932931/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_63H_63_lo.1 logSum_63H_63_lo.2
    logSum_63H_63_hi.1 logSum_63H_63_hi.2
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
  have hprinted_lo : (23975147/50000000 : ℝ) <
      -((1598267/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((26478393/62500000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1599809/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((4226899581/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((16091/100000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((4168991887/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1626321/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2031268983/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1651813/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1953503663/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((843043/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1850821693/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((216231/1250000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1722703309/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((892017/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3136971129/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1849849/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2774701911/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1928829/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1178305611/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1011461/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((470078011/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1067299/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1342958667/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1133499/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((741177159/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2424143/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((70961453/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2611221/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((6259034577/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((567/2000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2718397243/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1552211/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((4528938391/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((137259/400000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((3527311879/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((59883/156250000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2422009229/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1082571/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((120088257/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4957183/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((1356061861/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5760571/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((2639159823/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((6811897/10000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((90049481/250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((513939/625000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((1719305417/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((10177099/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((6518757469/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3247721/2500000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((2038839331/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2156421/1250000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((620621511/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((24148179/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((4809539539/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4550383/1250000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((141019961/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((15357823/2500000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((240390761/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((125894257/10000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((2160149641/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((39293293/1000000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((232056357/500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((399567/2500000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((264783539/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((159981/1000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((4226893331/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1609101/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2084492837/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((813161/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((2031265909/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((825907/5000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((3907001273/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1686087/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((231352341/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1729849/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1722700419/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((356807/2000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((125478621/400000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((36997/200000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1387348253/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((192883/1000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1178303019/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2022923/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1880307101/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2134599/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((1342953983/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2266999/10000000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((741172749/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((151509/625000000 : ℚ) : ℝ) *
            (-((12 : ℕ) : ℝ) - ((70957329/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1305611/5000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((6259030749/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2835001/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((67959887/125000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3104423/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((4528935171/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((857869/2500000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((1763654483/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3832513/10000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((2422006621/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((866057/2000000000 : ℚ) : ℝ) *
            (-((11 : ℕ) : ℝ) - ((600440131/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((4841/9765625 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((6780307289/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1440143/2500000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((5278317911/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3405949/5000000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((3601977773/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((328921/400000000 : ℚ) : ℝ) *
            (-((10 : ℕ) : ℝ) - ((859652101/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((101771/100000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((6518756487/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((2598177/2000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((4077677893/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((17251369/10000000000 : ℚ) : ℝ) *
            (-((9 : ℕ) : ℝ) - ((1241242443/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1207409/500000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((2404769563/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((7280613/2000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((176274883/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((61431293/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((300488431/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((62947129/5000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((2160149563/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((392932931/10000000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((928225423/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (23975149/50000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (23975147/50000000 : ℝ) < kernelEntropy63High := by
    unfold kernelEntropy63High
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy63High < (23975149/50000000 : ℝ) := by
    unfold kernelEntropy63High
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

/-- Entropy of all 64 residues at shift `3/10`. -/
noncomputable def kernelEntropy63 : ℝ :=
  kernelEntropy63Low + kernelEntropy63High

/-- Information `4.4256`, ratio `0.7376`, and entropy `1.5744` at `(10, 6, 3)`. -/
theorem profile_ten_six_three :
    (157435 / 100000 : ℝ) < kernelEntropy63 ∧
      kernelEntropy63 < (157445 / 100000 : ℝ) ∧
      (442555 / 100000 : ℝ) < 6 - kernelEntropy63 ∧
      6 - kernelEntropy63 < (442565 / 100000 : ℝ) ∧
      (73755 / 100000 : ℝ) < (6 - kernelEntropy63) / 6 ∧
      (6 - kernelEntropy63) / 6 < (73765 / 100000 : ℝ) := by
  have hL := entropy_ten_six_three_low
  have hH := entropy_ten_six_three_high
  have hsum_lo := add_lt_add hL.1 hH.1
  have hsum_hi := add_lt_add hL.2 hH.2
  have hbin_lo : (157435 / 100000 : ℝ) < 54746779/50000000 + 23975147/50000000 := by
    norm_num
  have hbin_hi : 54746781/50000000 + 23975149/50000000 < (157445 / 100000 : ℝ) := by
    norm_num
  have hHlo : (157435 / 100000 : ℝ) < kernelEntropy63 := by
    unfold kernelEntropy63
    exact lt_trans hbin_lo hsum_lo
  have hHhi : kernelEntropy63 < (157445 / 100000 : ℝ) := by
    unfold kernelEntropy63
    exact lt_trans hsum_hi hbin_hi
  have hIlo : (442555 / 100000 : ℝ) < 6 - kernelEntropy63 := by
    have hsub : (6 : ℝ) - 157445 / 100000 = 442555 / 100000 := by
      norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHhi 6
  have hIhi : 6 - kernelEntropy63 < (442565 / 100000 : ℝ) := by
    have hsub : (6 : ℝ) - 157435 / 100000 = 442565 / 100000 := by
      norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHlo 6
  have hRlo : (73755 / 100000 : ℝ) < (6 - kernelEntropy63) / 6 := by
    have hpos : (0 : ℝ) < 6 := by norm_num
    have hdiv := div_lt_div_of_pos_right hIlo hpos
    have hscale : (442555 / 100000 : ℝ) / 6 = 442555 / 600000 := by
      norm_num
    rw [hscale] at hdiv
    have hcut : (73755 / 100000 : ℝ) < 442555 / 600000 := by norm_num
    exact lt_trans hcut hdiv
  have hRhi : (6 - kernelEntropy63) / 6 < (73765 / 100000 : ℝ) := by
    have hpos : (0 : ℝ) < 6 := by norm_num
    have hdiv := div_lt_div_of_pos_right hIhi hpos
    have hscale : (442565 / 100000 : ℝ) / 6 = 442565 / 600000 := by
      norm_num
    rw [hscale] at hdiv
    have hcut : 442565 / 600000 < (73765 / 100000 : ℝ) := by norm_num
    exact lt_trans hdiv hcut
  exact ⟨hHlo, hHhi, hIlo, hIhi, hRlo, hRhi⟩

end

end BotgeLean
