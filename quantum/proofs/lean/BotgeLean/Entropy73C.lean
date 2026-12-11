/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.Kernel73C

/-!
# Third slice of the `(9, 7, 3)` kernel

Entropy of residues `64` through `95` at shift `3/10` and `N = 128`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_73C_64_lo :
    (4238188547/10000000000 : ℚ) < logSum 40 (3373609/9765625) ∧
      logSum 40 (3373609/9765625) < (1059547137/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_64_hi :
    (1059540879/2500000000 : ℚ) < logSum 40 (3373593/9765625) ∧
      logSum 40 (3373593/9765625) < (4238163517/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_65_lo :
    (4235760813/10000000000 : ℚ) < logSum 40 (3372057/9765625) ∧
      logSum 40 (3372057/9765625) < (2117880407/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_65_hi :
    (1058933947/2500000000 : ℚ) < logSum 40 (3372041/9765625) ∧
      logSum 40 (3372041/9765625) < (4235735789/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_66_lo :
    (4221306727/10000000000 : ℚ) < logSum 40 (3362809/9765625) ∧
      logSum 40 (3362809/9765625) < (527663341/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_66_hi :
    (2110640869/5000000000 : ℚ) < logSum 40 (3362793/9765625) ∧
      logSum 40 (3362793/9765625) < (4221281739/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_67_lo :
    (4194778633/10000000000 : ℚ) < logSum 40 (3345801/9765625) ∧
      logSum 40 (3345801/9765625) < (2097389317/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_67_hi :
    (4194753711/10000000000 : ℚ) < logSum 40 (669157/1953125) ∧
      logSum 40 (669157/1953125) < (262172107/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_68_lo :
    (2078074117/5000000000 : ℚ) < logSum 40 (3320953/9765625) ∧
      logSum 40 (3320953/9765625) < (831229647/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_68_hi :
    (4156123407/10000000000 : ℚ) < logSum 40 (3320937/9765625) ∧
      logSum 40 (3320937/9765625) < (259757713/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_69_lo :
    (2052678927/5000000000 : ℚ) < logSum 40 (3288137/9765625) ∧
      logSum 40 (3288137/9765625) < (821071571/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_69_hi :
    (2052666577/5000000000 : ℚ) < logSum 40 (3288121/9765625) ∧
      logSum 40 (3288121/9765625) < (821066631/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_70_lo :
    (4042371647/10000000000 : ℚ) < logSum 40 (3247209/9765625) ∧
      logSum 40 (3247209/9765625) < (63162057/156250000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_70_hi :
    (4042347101/10000000000 : ℚ) < logSum 40 (3247193/9765625) ∧
      logSum 40 (3247193/9765625) < (2021173551/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_71_lo :
    (991769791/2500000000 : ℚ) < logSum 40 (639589/1953125) ∧
      logSum 40 (639589/1953125) < (793415833/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_71_hi :
    (3967054803/10000000000 : ℚ) < logSum 40 (3197929/9765625) ∧
      logSum 40 (3197929/9765625) < (991763701/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_72_lo :
    (3879421219/10000000000 : ℚ) < logSum 40 (3140121/9765625) ∧
      logSum 40 (3140121/9765625) < (193971061/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_72_hi :
    (387939707/1000000000 : ℚ) < logSum 40 (628021/1953125) ∧
      logSum 40 (628021/1953125) < (3879397071/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_73_lo :
    (1889635463/5000000000 : ℚ) < logSum 40 (3073433/9765625) ∧
      logSum 40 (3073433/9765625) < (3779270927/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_73_hi :
    (1889623509/5000000000 : ℚ) < logSum 40 (3073417/9765625) ∧
      logSum 40 (3073417/9765625) < (3779247019/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_74_lo :
    (3666487597/10000000000 : ℚ) < logSum 40 (2997529/9765625) ∧
      logSum 40 (2997529/9765625) < (1833243799/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_74_hi :
    (3666463957/10000000000 : ℚ) < logSum 40 (2997513/9765625) ∧
      logSum 40 (2997513/9765625) < (1833231979/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_75_lo :
    (442621049/1250000000 : ℚ) < logSum 40 (2912041/9765625) ∧
      logSum 40 (2912041/9765625) < (3540968393/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_75_hi :
    (3540945047/10000000000 : ℚ) < logSum 40 (116481/390625) ∧
      logSum 40 (116481/390625) < (442618131/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_76_lo :
    (340251231/1000000000 : ℚ) < logSum 40 (2816489/9765625) ∧
      logSum 40 (2816489/9765625) < (3402512311/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_76_hi :
    (1701244643/5000000000 : ℚ) < logSum 40 (2816473/9765625) ∧
      logSum 40 (2816473/9765625) < (3402489287/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_77_lo :
    (3250968293/10000000000 : ℚ) < logSum 40 (2710377/9765625) ∧
      logSum 40 (2710377/9765625) < (1625484147/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_77_hi :
    (650189123/2000000000 : ℚ) < logSum 40 (2710361/9765625) ∧
      logSum 40 (2710361/9765625) < (203184101/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_78_lo :
    (771531561/2500000000 : ℚ) < logSum 40 (2593113/9765625) ∧
      logSum 40 (2593113/9765625) < (617225249/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_78_hi :
    (3086103937/10000000000 : ℚ) < logSum 40 (2593097/9765625) ∧
      logSum 40 (2593097/9765625) < (1543051969/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_79_lo :
    (2907750641/10000000000 : ℚ) < logSum 40 (98561/390625) ∧
      logSum 40 (98561/390625) < (1453875321/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_79_hi :
    (363466091/1250000000 : ℚ) < logSum 40 (2464009/9765625) ∧
      logSum 40 (2464009/9765625) < (2907728729/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_80_lo :
    (339451567/1250000000 : ℚ) < logSum 40 (2322377/9765625) ∧
      logSum 40 (2322377/9765625) < (2715612537/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_80_hi :
    (4243111/15625000 : ℚ) < logSum 40 (2322361/9765625) ∧
      logSum 40 (2322361/9765625) < (2715591041/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_81_lo :
    (1254717509/5000000000 : ℚ) < logSum 40 (2167321/9765625) ∧
      logSum 40 (2167321/9765625) < (2509435019/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_81_hi :
    (2509413961/10000000000 : ℚ) < logSum 40 (433461/1953125) ∧
      logSum 40 (433461/1953125) < (1254706981/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_82_lo :
    (228894971/1000000000 : ℚ) < logSum 40 (1997929/9765625) ∧
      logSum 40 (1997929/9765625) < (2288949711/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_82_hi :
    (286116139/1250000000 : ℚ) < logSum 40 (1997913/9765625) ∧
      logSum 40 (1997913/9765625) < (2288929113/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_83_lo :
    (2053807127/10000000000 : ℚ) < logSum 40 (1813113/9765625) ∧
      logSum 40 (1813113/9765625) < (256725891/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_83_hi :
    (16045211/78125000 : ℚ) < logSum 40 (1813097/9765625) ∧
      logSum 40 (1813097/9765625) < (2053787009/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_84_lo :
    (1803678109/10000000000 : ℚ) < logSum 40 (1611689/9765625) ∧
      logSum 40 (1611689/9765625) < (180367811/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_84_hi :
    (901829243/5000000000 : ℚ) < logSum 40 (1611673/9765625) ∧
      logSum 40 (1611673/9765625) < (1803658487/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_85_lo :
    (384547653/2500000000 : ℚ) < logSum 40 (1392313/9765625) ∧
      logSum 40 (1392313/9765625) < (1538190613/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_85_hi :
    (1538171503/10000000000 : ℚ) < logSum 40 (1392297/9765625) ∧
      logSum 40 (1392297/9765625) < (96135719/625000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_86_lo :
    (628448463/5000000000 : ℚ) < logSum 40 (1153433/9765625) ∧
      logSum 40 (1153433/9765625) < (1256896927/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_86_hi :
    (314219587/2500000000 : ℚ) < logSum 40 (1153417/9765625) ∧
      logSum 40 (1153417/9765625) < (1256878349/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_87_lo :
    (191875317/2000000000 : ℚ) < logSum 40 (893353/9765625) ∧
      logSum 40 (893353/9765625) < (479688293/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_87_hi :
    (959358551/10000000000 : ℚ) < logSum 40 (893337/9765625) ∧
      logSum 40 (893337/9765625) < (119919819/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_88_lo :
    (645115903/10000000000 : ℚ) < logSum 40 (122021/1953125) ∧
      logSum 40 (122021/1953125) < (629996/9765625 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_88_hi :
    (645098427/10000000000 : ℚ) < logSum 40 (610089/9765625) ∧
      logSum 40 (610089/9765625) < (161274607/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_89_lo :
    (156808027/5000000000 : ℚ) < logSum 40 (301513/9765625) ∧
      logSum 40 (301513/9765625) < (62723211/2000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_89_hi :
    (78399787/2500000000 : ℚ) < logSum 40 (301497/9765625) ∧
      logSum 40 (301497/9765625) < (313599149/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_90_lo :
    (6895729549/10000000000 : ℚ) < logSum 40 (4865329/9765625) ∧
      logSum 40 (4865329/9765625) < (137914591/200000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_90_hi :
    (6895713223/10000000000 : ℚ) < logSum 40 (4865321/9765625) ∧
      logSum 40 (4865321/9765625) < (861964153/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_91_lo :
    (6527890959/10000000000 : ℚ) < logSum 40 (4681721/9765625) ∧
      logSum 40 (4681721/9765625) < (81598637/125000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_91_hi :
    (815984403/1250000000 : ℚ) < logSum 40 (4681713/9765625) ∧
      logSum 40 (4681713/9765625) < (261115009/400000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_92_lo :
    (6140882881/10000000000 : ℚ) < logSum 40 (4481113/9765625) ∧
      logSum 40 (4481113/9765625) < (3070441441/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_92_hi :
    (3070433871/5000000000 : ℚ) < logSum 40 (896221/1953125) ∧
      logSum 40 (896221/1953125) < (6140867743/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_93_lo :
    (716743649/1250000000 : ℚ) < logSum 40 (4261633/9765625) ∧
      logSum 40 (4261633/9765625) < (5733949193/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_93_hi :
    (5733934657/10000000000 : ℚ) < logSum 40 (34093/78125) ∧
      logSum 40 (34093/78125) < (2866967329/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_94_lo :
    (5306263873/10000000000 : ℚ) < logSum 40 (4021129/9765625) ∧
      logSum 40 (4021129/9765625) < (2653131937/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_94_hi :
    (5306249947/10000000000 : ℚ) < logSum 40 (4021121/9765625) ∧
      logSum 40 (4021121/9765625) < (1326562487/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_95_lo :
    (2428457179/5000000000 : ℚ) < logSum 40 (3757113/9765625) ∧
      logSum 40 (3757113/9765625) < (4856914359/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_73C_95_hi :
    (4856901043/10000000000 : ℚ) < logSum 40 (751421/1953125) ∧
      logSum 40 (751421/1953125) < (1214225261/2500000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of residues `64` through `95` at shift `3/10`, width `128`. -/
noncomputable def kernelEntropy73C : ℝ :=
  -(fejer 128 ((64 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((64 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((65 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((65 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((66 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((66 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((67 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((67 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((68 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((68 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((69 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((69 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((70 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((70 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((71 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((71 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((72 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((72 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((73 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((73 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((74 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((74 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((75 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((75 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((76 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((76 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((77 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((77 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((78 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((78 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((79 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((79 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((80 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((80 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((81 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((81 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((82 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((82 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((83 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((83 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((84 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((84 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((85 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((85 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((86 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((86 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((87 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((87 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((88 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((88 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((89 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((89 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((90 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((90 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((91 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((91 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((92 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((92 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((93 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((93 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((94 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((94 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 128 ((95 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 128 ((95 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2)))))))))))))))))))))))))))))))

/-- Residues `64` through `95` of `(9, 7, 3)`. -/
theorem entropy_nine_seven_three_c :
    (569309/25000000 : ℝ) < kernelEntropy73C ∧
      kernelEntropy73C < (2277241/100000000 : ℝ) := by
  have h64 := mass_below (fejer 128 ((64 : ℝ) - (3 / 10 : ℝ)))
    (399501/10000000000 : ℚ) (199751/5000000000 : ℚ)
    (3373609/9765625 : ℚ) (3373593/9765625 : ℚ)
    (4238188547/10000000000 : ℚ) (1059547137/2500000000 : ℚ)
    (1059540879/2500000000 : ℚ) (4238163517/10000000000 : ℚ) 14
    fejer_128_3_64.1
    fejer_128_3_64.2
    (lt_trans (by norm_num : ((199751/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_64_lo.1 logSum_73C_64_lo.2
    logSum_73C_64_hi.1 logSum_73C_64_hi.2
    (by norm_num) (by norm_num)
  have h65 := mass_below (fejer 128 ((65 : ℝ) - (3 / 10 : ℝ)))
    (199799/5000000000 : ℚ) (399599/10000000000 : ℚ)
    (3372057/9765625 : ℚ) (3372041/9765625 : ℚ)
    (4235760813/10000000000 : ℚ) (2117880407/5000000000 : ℚ)
    (1058933947/2500000000 : ℚ) (4235735789/10000000000 : ℚ) 14
    fejer_128_3_65.1
    fejer_128_3_65.2
    (lt_trans (by norm_num : ((399599/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_65_lo.1 logSum_73C_65_lo.2
    logSum_73C_65_hi.1 logSum_73C_65_hi.2
    (by norm_num) (by norm_num)
  have h66 := mass_below (fejer 128 ((66 : ℝ) - (3 / 10 : ℝ)))
    (25011/625000000 : ℚ) (400177/10000000000 : ℚ)
    (3362809/9765625 : ℚ) (3362793/9765625 : ℚ)
    (4221306727/10000000000 : ℚ) (527663341/1250000000 : ℚ)
    (2110640869/5000000000 : ℚ) (4221281739/10000000000 : ℚ) 14
    fejer_128_3_66.1
    fejer_128_3_66.2
    (lt_trans (by norm_num : ((400177/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_66_lo.1 logSum_73C_66_lo.2
    logSum_73C_66_hi.1 logSum_73C_66_hi.2
    (by norm_num) (by norm_num)
  have h67 := mass_below (fejer 128 ((67 : ℝ) - (3 / 10 : ℝ)))
    (401239/10000000000 : ℚ) (10031/250000000 : ℚ)
    (3345801/9765625 : ℚ) (669157/1953125 : ℚ)
    (4194778633/10000000000 : ℚ) (2097389317/5000000000 : ℚ)
    (4194753711/10000000000 : ℚ) (262172107/625000000 : ℚ) 14
    fejer_128_3_67.1
    fejer_128_3_67.2
    (lt_trans (by norm_num : ((10031/250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_67_lo.1 logSum_73C_67_lo.2
    logSum_73C_67_hi.1 logSum_73C_67_hi.2
    (by norm_num) (by norm_num)
  have h68 := mass_below (fejer 128 ((68 : ℝ) - (3 / 10 : ℝ)))
    (50349/1250000000 : ℚ) (402793/10000000000 : ℚ)
    (3320953/9765625 : ℚ) (3320937/9765625 : ℚ)
    (2078074117/5000000000 : ℚ) (831229647/2000000000 : ℚ)
    (4156123407/10000000000 : ℚ) (259757713/625000000 : ℚ) 14
    fejer_128_3_68.1
    fejer_128_3_68.2
    (lt_trans (by norm_num : ((402793/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_68_lo.1 logSum_73C_68_lo.2
    logSum_73C_68_hi.1 logSum_73C_68_hi.2
    (by norm_num) (by norm_num)
  have h69 := mass_below (fejer 128 ((69 : ℝ) - (3 / 10 : ℝ)))
    (404843/10000000000 : ℚ) (101211/2500000000 : ℚ)
    (3288137/9765625 : ℚ) (3288121/9765625 : ℚ)
    (2052678927/5000000000 : ℚ) (821071571/2000000000 : ℚ)
    (2052666577/5000000000 : ℚ) (821066631/2000000000 : ℚ) 14
    fejer_128_3_69.1
    fejer_128_3_69.2
    (lt_trans (by norm_num : ((101211/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_69_lo.1 logSum_73C_69_lo.2
    logSum_73C_69_hi.1 logSum_73C_69_hi.2
    (by norm_num) (by norm_num)
  have h70 := mass_below (fejer 128 ((70 : ℝ) - (3 / 10 : ℝ)))
    (407401/10000000000 : ℚ) (203701/5000000000 : ℚ)
    (3247209/9765625 : ℚ) (3247193/9765625 : ℚ)
    (4042371647/10000000000 : ℚ) (63162057/156250000 : ℚ)
    (4042347101/10000000000 : ℚ) (2021173551/5000000000 : ℚ) 14
    fejer_128_3_70.1
    fejer_128_3_70.2
    (lt_trans (by norm_num : ((203701/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_70_lo.1 logSum_73C_70_lo.2
    logSum_73C_70_hi.1 logSum_73C_70_hi.2
    (by norm_num) (by norm_num)
  have h71 := mass_below (fejer 128 ((71 : ℝ) - (3 / 10 : ℝ)))
    (5131/125000000 : ℚ) (410481/10000000000 : ℚ)
    (639589/1953125 : ℚ) (3197929/9765625 : ℚ)
    (991769791/2500000000 : ℚ) (793415833/2000000000 : ℚ)
    (3967054803/10000000000 : ℚ) (991763701/2500000000 : ℚ) 14
    fejer_128_3_71.1
    fejer_128_3_71.2
    (lt_trans (by norm_num : ((410481/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_71_lo.1 logSum_73C_71_lo.2
    logSum_73C_71_hi.1 logSum_73C_71_hi.2
    (by norm_num) (by norm_num)
  have h72 := mass_below (fejer 128 ((72 : ℝ) - (3 / 10 : ℝ)))
    (207047/5000000000 : ℚ) (82819/2000000000 : ℚ)
    (3140121/9765625 : ℚ) (628021/1953125 : ℚ)
    (3879421219/10000000000 : ℚ) (193971061/500000000 : ℚ)
    (387939707/1000000000 : ℚ) (3879397071/10000000000 : ℚ) 14
    fejer_128_3_72.1
    fejer_128_3_72.2
    (lt_trans (by norm_num : ((82819/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_72_lo.1 logSum_73C_72_lo.2
    logSum_73C_72_hi.1 logSum_73C_72_hi.2
    (by norm_num) (by norm_num)
  have h73 := mass_below (fejer 128 ((73 : ℝ) - (3 / 10 : ℝ)))
    (209131/5000000000 : ℚ) (418263/10000000000 : ℚ)
    (3073433/9765625 : ℚ) (3073417/9765625 : ℚ)
    (1889635463/5000000000 : ℚ) (3779270927/10000000000 : ℚ)
    (1889623509/5000000000 : ℚ) (3779247019/10000000000 : ℚ) 14
    fejer_128_3_73.1
    fejer_128_3_73.2
    (lt_trans (by norm_num : ((418263/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_73_lo.1 logSum_73C_73_lo.2
    logSum_73C_73_hi.1 logSum_73C_73_hi.2
    (by norm_num) (by norm_num)
  have h74 := mass_below (fejer 128 ((74 : ℝ) - (3 / 10 : ℝ)))
    (211503/5000000000 : ℚ) (423007/10000000000 : ℚ)
    (2997529/9765625 : ℚ) (2997513/9765625 : ℚ)
    (3666487597/10000000000 : ℚ) (1833243799/5000000000 : ℚ)
    (3666463957/10000000000 : ℚ) (1833231979/5000000000 : ℚ) 14
    fejer_128_3_74.1
    fejer_128_3_74.2
    (lt_trans (by norm_num : ((423007/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_74_lo.1 logSum_73C_74_lo.2
    logSum_73C_74_hi.1 logSum_73C_74_hi.2
    (by norm_num) (by norm_num)
  have h75 := mass_below (fejer 128 ((75 : ℝ) - (3 / 10 : ℝ)))
    (428349/10000000000 : ℚ) (8567/200000000 : ℚ)
    (2912041/9765625 : ℚ) (116481/390625 : ℚ)
    (442621049/1250000000 : ℚ) (3540968393/10000000000 : ℚ)
    (3540945047/10000000000 : ℚ) (442618131/1250000000 : ℚ) 14
    fejer_128_3_75.1
    fejer_128_3_75.2
    (lt_trans (by norm_num : ((8567/200000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_75_lo.1 logSum_73C_75_lo.2
    logSum_73C_75_hi.1 logSum_73C_75_hi.2
    (by norm_num) (by norm_num)
  have h76 := mass_below (fejer 128 ((76 : ℝ) - (3 / 10 : ℝ)))
    (434321/10000000000 : ℚ) (217161/5000000000 : ℚ)
    (2816489/9765625 : ℚ) (2816473/9765625 : ℚ)
    (340251231/1000000000 : ℚ) (3402512311/10000000000 : ℚ)
    (1701244643/5000000000 : ℚ) (3402489287/10000000000 : ℚ) 14
    fejer_128_3_76.1
    fejer_128_3_76.2
    (lt_trans (by norm_num : ((217161/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_76_lo.1 logSum_73C_76_lo.2
    logSum_73C_76_hi.1 logSum_73C_76_hi.2
    (by norm_num) (by norm_num)
  have h77 := mass_below (fejer 128 ((77 : ℝ) - (3 / 10 : ℝ)))
    (440953/10000000000 : ℚ) (220477/5000000000 : ℚ)
    (2710377/9765625 : ℚ) (2710361/9765625 : ℚ)
    (3250968293/10000000000 : ℚ) (1625484147/5000000000 : ℚ)
    (650189123/2000000000 : ℚ) (203184101/625000000 : ℚ) 14
    fejer_128_3_77.1
    fejer_128_3_77.2
    (lt_trans (by norm_num : ((220477/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_77_lo.1 logSum_73C_77_lo.2
    logSum_73C_77_hi.1 logSum_73C_77_hi.2
    (by norm_num) (by norm_num)
  have h78 := mass_below (fejer 128 ((78 : ℝ) - (3 / 10 : ℝ)))
    (224141/5000000000 : ℚ) (448283/10000000000 : ℚ)
    (2593113/9765625 : ℚ) (2593097/9765625 : ℚ)
    (771531561/2500000000 : ℚ) (617225249/2000000000 : ℚ)
    (3086103937/10000000000 : ℚ) (1543051969/5000000000 : ℚ) 14
    fejer_128_3_78.1
    fejer_128_3_78.2
    (lt_trans (by norm_num : ((448283/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_78_lo.1 logSum_73C_78_lo.2
    logSum_73C_78_hi.1 logSum_73C_78_hi.2
    (by norm_num) (by norm_num)
  have h79 := mass_below (fejer 128 ((79 : ℝ) - (3 / 10 : ℝ)))
    (9127/200000000 : ℚ) (456351/10000000000 : ℚ)
    (98561/390625 : ℚ) (2464009/9765625 : ℚ)
    (2907750641/10000000000 : ℚ) (1453875321/5000000000 : ℚ)
    (363466091/1250000000 : ℚ) (2907728729/10000000000 : ℚ) 14
    fejer_128_3_79.1
    fejer_128_3_79.2
    (lt_trans (by norm_num : ((456351/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_79_lo.1 logSum_73C_79_lo.2
    logSum_73C_79_hi.1 logSum_73C_79_hi.2
    (by norm_num) (by norm_num)
  have h80 := mass_below (fejer 128 ((80 : ℝ) - (3 / 10 : ℝ)))
    (465203/10000000000 : ℚ) (116301/2500000000 : ℚ)
    (2322377/9765625 : ℚ) (2322361/9765625 : ℚ)
    (339451567/1250000000 : ℚ) (2715612537/10000000000 : ℚ)
    (4243111/15625000 : ℚ) (2715591041/10000000000 : ℚ) 14
    fejer_128_3_80.1
    fejer_128_3_80.2
    (lt_trans (by norm_num : ((116301/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_80_lo.1 logSum_73C_80_lo.2
    logSum_73C_80_hi.1 logSum_73C_80_hi.2
    (by norm_num) (by norm_num)
  have h81 := mass_below (fejer 128 ((81 : ℝ) - (3 / 10 : ℝ)))
    (237447/5000000000 : ℚ) (94979/2000000000 : ℚ)
    (2167321/9765625 : ℚ) (433461/1953125 : ℚ)
    (1254717509/5000000000 : ℚ) (2509435019/10000000000 : ℚ)
    (2509413961/10000000000 : ℚ) (1254706981/5000000000 : ℚ) 14
    fejer_128_3_81.1
    fejer_128_3_81.2
    (lt_trans (by norm_num : ((94979/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_81_lo.1 logSum_73C_81_lo.2
    logSum_73C_81_hi.1 logSum_73C_81_hi.2
    (by norm_num) (by norm_num)
  have h82 := mass_below (fejer 128 ((82 : ℝ) - (3 / 10 : ℝ)))
    (485481/10000000000 : ℚ) (242741/5000000000 : ℚ)
    (1997929/9765625 : ℚ) (1997913/9765625 : ℚ)
    (228894971/1000000000 : ℚ) (2288949711/10000000000 : ℚ)
    (286116139/1250000000 : ℚ) (2288929113/10000000000 : ℚ) 14
    fejer_128_3_82.1
    fejer_128_3_82.2
    (lt_trans (by norm_num : ((242741/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_82_lo.1 logSum_73C_82_lo.2
    logSum_73C_82_hi.1 logSum_73C_82_hi.2
    (by norm_num) (by norm_num)
  have h83 := mass_below (fejer 128 ((83 : ℝ) - (3 / 10 : ℝ)))
    (62129/1250000000 : ℚ) (497033/10000000000 : ℚ)
    (1813113/9765625 : ℚ) (1813097/9765625 : ℚ)
    (2053807127/10000000000 : ℚ) (256725891/1250000000 : ℚ)
    (16045211/78125000 : ℚ) (2053787009/10000000000 : ℚ) 14
    fejer_128_3_83.1
    fejer_128_3_83.2
    (lt_trans (by norm_num : ((497033/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_83_lo.1 logSum_73C_83_lo.2
    logSum_73C_83_hi.1 logSum_73C_83_hi.2
    (by norm_num) (by norm_num)
  have h84 := mass_below (fejer 128 ((84 : ℝ) - (3 / 10 : ℝ)))
    (509621/10000000000 : ℚ) (254811/5000000000 : ℚ)
    (1611689/9765625 : ℚ) (1611673/9765625 : ℚ)
    (1803678109/10000000000 : ℚ) (180367811/1000000000 : ℚ)
    (901829243/5000000000 : ℚ) (1803658487/10000000000 : ℚ) 14
    fejer_128_3_84.1
    fejer_128_3_84.2
    (lt_trans (by norm_num : ((254811/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_84_lo.1 logSum_73C_84_lo.2
    logSum_73C_84_hi.1 logSum_73C_84_hi.2
    (by norm_num) (by norm_num)
  have h85 := mass_below (fejer 128 ((85 : ℝ) - (3 / 10 : ℝ)))
    (130833/2500000000 : ℚ) (523333/10000000000 : ℚ)
    (1392313/9765625 : ℚ) (1392297/9765625 : ℚ)
    (384547653/2500000000 : ℚ) (1538190613/10000000000 : ℚ)
    (1538171503/10000000000 : ℚ) (96135719/625000000 : ℚ) 14
    fejer_128_3_85.1
    fejer_128_3_85.2
    (lt_trans (by norm_num : ((523333/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_85_lo.1 logSum_73C_85_lo.2
    logSum_73C_85_hi.1 logSum_73C_85_hi.2
    (by norm_num) (by norm_num)
  have h86 := mass_below (fejer 128 ((86 : ℝ) - (3 / 10 : ℝ)))
    (269131/5000000000 : ℚ) (538263/10000000000 : ℚ)
    (1153433/9765625 : ℚ) (1153417/9765625 : ℚ)
    (628448463/5000000000 : ℚ) (1256896927/10000000000 : ℚ)
    (314219587/2500000000 : ℚ) (1256878349/10000000000 : ℚ) 14
    fejer_128_3_86.1
    fejer_128_3_86.2
    (lt_trans (by norm_num : ((538263/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_86_lo.1 logSum_73C_86_lo.2
    logSum_73C_86_hi.1 logSum_73C_86_hi.2
    (by norm_num) (by norm_num)
  have h87 := mass_below (fejer 128 ((87 : ℝ) - (3 / 10 : ℝ)))
    (554517/10000000000 : ℚ) (277259/5000000000 : ℚ)
    (893353/9765625 : ℚ) (893337/9765625 : ℚ)
    (191875317/2000000000 : ℚ) (479688293/5000000000 : ℚ)
    (959358551/10000000000 : ℚ) (119919819/1250000000 : ℚ) 14
    fejer_128_3_87.1
    fejer_128_3_87.2
    (lt_trans (by norm_num : ((277259/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_87_lo.1 logSum_73C_87_lo.2
    logSum_73C_87_hi.1 logSum_73C_87_hi.2
    (by norm_num) (by norm_num)
  have h88 := mass_below (fejer 128 ((88 : ℝ) - (3 / 10 : ℝ)))
    (28611/500000000 : ℚ) (572221/10000000000 : ℚ)
    (122021/1953125 : ℚ) (610089/9765625 : ℚ)
    (645115903/10000000000 : ℚ) (629996/9765625 : ℚ)
    (645098427/10000000000 : ℚ) (161274607/2500000000 : ℚ) 14
    fejer_128_3_88.1
    fejer_128_3_88.2
    (lt_trans (by norm_num : ((572221/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_88_lo.1 logSum_73C_88_lo.2
    logSum_73C_88_hi.1 logSum_73C_88_hi.2
    (by norm_num) (by norm_num)
  have h89 := mass_below (fejer 128 ((89 : ℝ) - (3 / 10 : ℝ)))
    (591507/10000000000 : ℚ) (147877/2500000000 : ℚ)
    (301513/9765625 : ℚ) (301497/9765625 : ℚ)
    (156808027/5000000000 : ℚ) (62723211/2000000000 : ℚ)
    (78399787/2500000000 : ℚ) (313599149/10000000000 : ℚ) 14
    fejer_128_3_89.1
    fejer_128_3_89.2
    (lt_trans (by norm_num : ((147877/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_89_lo.1 logSum_73C_89_lo.2
    logSum_73C_89_hi.1 logSum_73C_89_hi.2
    (by norm_num) (by norm_num)
  have h90 := mass_below (fejer 128 ((90 : ℝ) - (3 / 10 : ℝ)))
    (612537/10000000000 : ℚ) (306269/5000000000 : ℚ)
    (4865329/9765625 : ℚ) (4865321/9765625 : ℚ)
    (6895729549/10000000000 : ℚ) (137914591/200000000 : ℚ)
    (6895713223/10000000000 : ℚ) (861964153/1250000000 : ℚ) 13
    fejer_128_3_90.1
    fejer_128_3_90.2
    (lt_trans (by norm_num : ((306269/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_90_lo.1 logSum_73C_90_lo.2
    logSum_73C_90_hi.1 logSum_73C_90_hi.2
    (by norm_num) (by norm_num)
  have h91 := mass_below (fejer 128 ((91 : ℝ) - (3 / 10 : ℝ)))
    (19859/312500000 : ℚ) (635489/10000000000 : ℚ)
    (4681721/9765625 : ℚ) (4681713/9765625 : ℚ)
    (6527890959/10000000000 : ℚ) (81598637/125000000 : ℚ)
    (815984403/1250000000 : ℚ) (261115009/400000000 : ℚ) 13
    fejer_128_3_91.1
    fejer_128_3_91.2
    (lt_trans (by norm_num : ((635489/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_91_lo.1 logSum_73C_91_lo.2
    logSum_73C_91_hi.1 logSum_73C_91_hi.2
    (by norm_num) (by norm_num)
  have h92 := mass_below (fejer 128 ((92 : ℝ) - (3 / 10 : ℝ)))
    (165141/2500000000 : ℚ) (132113/2000000000 : ℚ)
    (4481113/9765625 : ℚ) (896221/1953125 : ℚ)
    (6140882881/10000000000 : ℚ) (3070441441/5000000000 : ℚ)
    (3070433871/5000000000 : ℚ) (6140867743/10000000000 : ℚ) 13
    fejer_128_3_92.1
    fejer_128_3_92.2
    (lt_trans (by norm_num : ((132113/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_92_lo.1 logSum_73C_92_lo.2
    logSum_73C_92_hi.1 logSum_73C_92_hi.2
    (by norm_num) (by norm_num)
  have h93 := mass_below (fejer 128 ((93 : ℝ) - (3 / 10 : ℝ)))
    (687999/10000000000 : ℚ) (43/625000 : ℚ)
    (4261633/9765625 : ℚ) (34093/78125 : ℚ)
    (716743649/1250000000 : ℚ) (5733949193/10000000000 : ℚ)
    (5733934657/10000000000 : ℚ) (2866967329/5000000000 : ℚ) 13
    fejer_128_3_93.1
    fejer_128_3_93.2
    (lt_trans (by norm_num : ((43/625000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_93_lo.1 logSum_73C_93_lo.2
    logSum_73C_93_hi.1 logSum_73C_93_hi.2
    (by norm_num) (by norm_num)
  have h94 := mass_below (fejer 128 ((94 : ℝ) - (3 / 10 : ℝ)))
    (359031/5000000000 : ℚ) (718063/10000000000 : ℚ)
    (4021129/9765625 : ℚ) (4021121/9765625 : ℚ)
    (5306263873/10000000000 : ℚ) (2653131937/5000000000 : ℚ)
    (5306249947/10000000000 : ℚ) (1326562487/2500000000 : ℚ) 13
    fejer_128_3_94.1
    fejer_128_3_94.2
    (lt_trans (by norm_num : ((718063/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_94_lo.1 logSum_73C_94_lo.2
    logSum_73C_94_hi.1 logSum_73C_94_hi.2
    (by norm_num) (by norm_num)
  have h95 := mass_below (fejer 128 ((95 : ℝ) - (3 / 10 : ℝ)))
    (93883/1250000000 : ℚ) (150213/2000000000 : ℚ)
    (3757113/9765625 : ℚ) (751421/1953125 : ℚ)
    (2428457179/5000000000 : ℚ) (4856914359/10000000000 : ℚ)
    (4856901043/10000000000 : ℚ) (1214225261/2500000000 : ℚ) 13
    fejer_128_3_95.1
    fejer_128_3_95.2
    (lt_trans (by norm_num : ((150213/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_73C_95_lo.1 logSum_73C_95_lo.2
    logSum_73C_95_hi.1 logSum_73C_95_hi.2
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
  have hprinted_lo : (569309/25000000 : ℝ) <
      -((399501/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4238188547/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((199799/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4235760813/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((25011/625000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4221306727/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((401239/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4194778633/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((50349/1250000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2078074117/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((404843/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2052678927/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((407401/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4042371647/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5131/125000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((991769791/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((207047/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3879421219/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((209131/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1889635463/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((211503/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3666487597/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((428349/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((442621049/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((434321/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((340251231/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((440953/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3250968293/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((224141/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((771531561/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((9127/200000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2907750641/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((465203/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((339451567/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((237447/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1254717509/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((485481/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((228894971/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((62129/1250000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2053807127/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((509621/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1803678109/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((130833/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((384547653/2500000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((269131/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((628448463/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((554517/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((191875317/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((28611/500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((645115903/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((591507/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((156808027/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((612537/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6895729549/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((19859/312500000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6527890959/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((165141/2500000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6140882881/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((687999/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((716743649/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((359031/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((5306263873/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((93883/1250000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2428457179/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((199751/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4238163517/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((399599/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4235735789/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((400177/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((4221281739/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((10031/250000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((262172107/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((402793/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((259757713/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((101211/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((821066631/2000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((203701/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2021173551/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((410481/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((991763701/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((82819/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3879397071/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((418263/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3779247019/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((423007/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1833231979/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((8567/200000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((442618131/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((217161/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((3402489287/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((220477/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((203184101/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((448283/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1543051969/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((456351/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2907728729/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((116301/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2715591041/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((94979/2000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1254706981/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((242741/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2288929113/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((497033/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((2053787009/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((254811/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1803658487/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((523333/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((96135719/625000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((538263/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((1256878349/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((277259/5000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((119919819/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((572221/10000000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((161274607/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((147877/2500000000 : ℚ) : ℝ) *
            (-((14 : ℕ) : ℝ) - ((313599149/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((306269/5000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((861964153/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((635489/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((261115009/400000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((132113/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((6140867743/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((43/625000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((2866967329/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((718063/10000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1326562487/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((150213/2000000000 : ℚ) : ℝ) *
            (-((13 : ℕ) : ℝ) - ((1214225261/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))))))))))))))))))) <
        (2277241/100000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (569309/25000000 : ℝ) < kernelEntropy73C := by
    unfold kernelEntropy73C
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy73C < (2277241/100000000 : ℝ) := by
    unfold kernelEntropy73C
    exact lt_trans Hhi hprinted_hi
  exact ⟨hHlo, hHhi⟩

end

end BotgeLean
