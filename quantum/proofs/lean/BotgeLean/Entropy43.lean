/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.KernelW4_2

/-!
# Profile at `(5, 4, 3)`

Narrow width 4 at shift `3/10`. The kernel entropy rounds to `1.4870`,
so the information rounds to `2.5130` and the ratio to `0.6282`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_43_0_lo :
    (152114073/500000000 : ℚ) < logSum 40 (163942159/625000000) ∧
      logSum 40 (163942159/625000000) < (3042281461/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_0_hi :
    (3042281459/10000000000 : ℚ) < logSum 40 (2623074543/10000000000) ∧
      logSum 40 (2623074543/10000000000) < (152114073/500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_1_lo :
    (6073852507/10000000000 : ℚ) < logSum 40 (284516591/625000000) ∧
      logSum 40 (284516591/625000000) < (1518463127/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_1_hi :
    (2429541/4000000 : ℚ) < logSum 40 (1138066363/2500000000) ∧
      logSum 40 (1138066363/2500000000) < (6073852501/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_2_lo :
    (1357863199/5000000000 : ℚ) < logSum 40 (9289847/39062500) ∧
      logSum 40 (9289847/39062500) < (2715726399/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_2_hi :
    (678931589/2500000000 : ℚ) < logSum 40 (2972751/12500000) ∧
      logSum 40 (2972751/12500000) < (2715726357/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_3_lo :
    (4463731463/10000000000 : ℚ) < logSum 40 (14064651/39062500) ∧
      logSum 40 (14064651/39062500) < (557966433/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_3_hi :
    (4463731363/10000000000 : ℚ) < logSum 40 (56258603/156250000) ∧
      logSum 40 (56258603/156250000) < (1115932841/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_4_lo :
    (1494159279/5000000000 : ℚ) < logSum 40 (20180929/78125000) ∧
      logSum 40 (20180929/78125000) < (2988318559/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_4_hi :
    (597663677/2000000000 : ℚ) < logSum 40 (2522616/9765625) ∧
      logSum 40 (2522616/9765625) < (1494159193/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_5_lo :
    (1328042373/2000000000 : ℚ) < logSum 40 (7581607/15625000) ∧
      logSum 40 (7581607/15625000) < (3320105933/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_5_hi :
    (207506613/312500000 : ℚ) < logSum 40 (18954017/39062500) ∧
      logSum 40 (18954017/39062500) < (6640211617/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_6_lo :
    (1062951249/5000000000 : ℚ) < logSum 40 (7480963/39062500) ∧
      logSum 40 (7480963/39062500) < (2125902499/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_6_hi :
    (2125902181/10000000000 : ℚ) < logSum 40 (3740481/19531250) ∧
      logSum 40 (3740481/19531250) < (1062951091/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_7_lo :
    (447494827/1250000000 : ℚ) < logSum 40 (2350969/7812500) ∧
      logSum 40 (2350969/7812500) < (3579958617/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_7_hi :
    (14319833/40000000 : ℚ) < logSum 40 (2938711/9765625) ∧
      logSum 40 (2938711/9765625) < (3579958251/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_8_lo :
    (4203989513/10000000000 : ℚ) < logSum 40 (6703423/19531250) ∧
      logSum 40 (6703423/19531250) < (2101994757/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_8_hi :
    (4203989123/10000000000 : ℚ) < logSum 40 (2681369/7812500) ∧
      logSum 40 (2681369/7812500) < (1050997281/2500000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_9_lo :
    (809839851/2000000000 : ℚ) < logSum 40 (3251658/9765625) ∧
      logSum 40 (3251658/9765625) < (506149907/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_9_hi :
    (4049198871/10000000000 : ℚ) < logSum 40 (13006631/39062500) ∧
      logSum 40 (13006631/39062500) < (506149859/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_10_lo :
    (3103195149/10000000000 : ℚ) < logSum 40 (10421381/39062500) ∧
      logSum 40 (10421381/39062500) < (62063903/200000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_10_hi :
    (7757987/25000000 : ℚ) < logSum 40 (521069/1953125) ∧
      logSum 40 (521069/1953125) < (3103194801/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_11_lo :
    (1285738929/10000000000 : ℚ) < logSum 40 (2356473/19531250) ∧
      logSum 40 (2356473/19531250) < (128573893/1000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_11_hi :
    (1285738637/10000000000 : ℚ) < logSum 40 (942589/7812500) ∧
      logSum 40 (942589/7812500) < (642869319/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_12_lo :
    (5349982361/10000000000 : ℚ) < logSum 40 (16184753/39062500) ∧
      logSum 40 (16184753/39062500) < (2674991181/5000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_12_hi :
    (2674991071/5000000000 : ℚ) < logSum 40 (6473901/15625000) ∧
      logSum 40 (6473901/15625000) < (5349982143/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_13_lo :
    (107184799/1000000000 : ℚ) < logSum 40 (7940653/78125000) ∧
      logSum 40 (7940653/78125000) < (1071847991/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_13_hi :
    (133980981/1250000000 : ℚ) < logSum 40 (1985163/19531250) ∧
      logSum 40 (1985163/19531250) < (1071847849/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_14_lo :
    (759076873/5000000000 : ℚ) < logSum 40 (22008299/156250000) ∧
      logSum 40 (22008299/156250000) < (1518153747/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_14_hi :
    (1518153671/10000000000 : ℚ) < logSum 40 (11004149/78125000) ∧
      logSum 40 (11004149/78125000) < (189769209/1250000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_15_lo :
    (88740931/200000000 : ℚ) < logSum 40 (111982843/312500000) ∧
      logSum 40 (111982843/312500000) < (4437046551/10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_43_15_hi :
    (177481861/400000000 : ℚ) < logSum 40 (44793137/125000000) ∧
      logSum 40 (44793137/125000000) < (2218523263/5000000000 : ℚ) := by
  norm_num [logSum]

/-- Entropy of the sixteen Fejér weights at shift `3/10`. -/
noncomputable def kernelEntropy43 : ℝ :=
  -(fejer 16 ((0 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((0 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((1 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((1 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((2 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((2 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((3 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((3 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((4 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((4 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((5 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((5 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((6 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((6 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((7 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((7 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((9 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((9 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((10 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((10 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((11 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((11 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((12 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((12 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((13 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((13 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((14 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((14 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2 +
        (-(fejer 16 ((15 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 16 ((15 : ℝ) - (3 / 10 : ℝ)))) /
            Real.log 2)))))))))))))))

/-- Information `2.5130`, ratio `0.6282`, and entropy `1.4870` at `(5, 4, 3)`. -/
theorem profile_five_four_three :
    (148700 / 100000 : ℝ) < kernelEntropy43 ∧
      kernelEntropy43 < (148705 / 100000 : ℝ) ∧
      (251295 / 100000 : ℝ) < 4 - kernelEntropy43 ∧
      4 - kernelEntropy43 < (251300 / 100000 : ℝ) ∧
      (62815 / 100000 : ℝ) < (4 - kernelEntropy43) / 4 ∧
      (4 - kernelEntropy43) / 4 < (62825 / 100000 : ℝ) := by
  have h0 := mass_above (fejer 16 ((0 : ℝ) - (3 / 10 : ℝ)))
    (461057841/625000000 : ℚ) (7376925457/10000000000 : ℚ)
    (163942159/625000000 : ℚ) (2623074543/10000000000 : ℚ)
    (152114073/500000000 : ℚ) (3042281461/10000000000 : ℚ)
    (3042281459/10000000000 : ℚ) (152114073/500000000 : ℚ) 0
    (of_real_le fejer_16_3_0.1 (by norm_num))
    (of_real_ge fejer_16_3_0.2 (by norm_num))
    (by
      have hhalf : Real.exp (-1) < (1 / 2 : ℝ) := by
        rw [Real.exp_neg]
        have hmul : (Real.exp 1)⁻¹ * 2 < 1 := by
          rw [inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
          exact Real.exp_one_gt_two
        have hinv : (Real.exp 1)⁻¹ < 1 * (2 : ℝ)⁻¹ :=
          (lt_mul_inv_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
        simpa using hinv
      have hlo : (1 / 2 : ℝ) < (461057841/625000000 : ℚ) := by norm_num
      exact lt_trans hhalf hlo)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_0_lo.1 logSum_43_0_lo.2
    logSum_43_0_hi.1 logSum_43_0_hi.2
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := mass_below (fejer 16 ((1 : ℝ) - (3 / 10 : ℝ)))
    (340483409/2500000000 : ℚ) (1361933637/10000000000 : ℚ)
    (284516591/625000000 : ℚ) (1138066363/2500000000 : ℚ)
    (6073852507/10000000000 : ℚ) (1518463127/2500000000 : ℚ)
    (2429541/4000000 : ℚ) (6073852501/10000000000 : ℚ) 2
    (of_real_le fejer_16_3_1.1 (by norm_num))
    (of_real_ge fejer_16_3_1.2 (by norm_num))
    (lt_trans (by norm_num : ((1361933637/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_1_lo.1 logSum_43_1_lo.2
    logSum_43_1_hi.1 logSum_43_1_hi.2
    (by norm_num) (by norm_num)
  have h2 := mass_below (fejer 16 ((2 : ℝ) - (3 / 10 : ℝ)))
    (29772653/1250000000 : ℚ) (9527249/400000000 : ℚ)
    (9289847/39062500 : ℚ) (2972751/12500000 : ℚ)
    (1357863199/5000000000 : ℚ) (2715726399/10000000000 : ℚ)
    (678931589/2500000000 : ℚ) (2715726357/10000000000 : ℚ) 5
    (of_real_le fejer_16_3_2.1 (by norm_num))
    (of_real_ge fejer_16_3_2.2 (by norm_num))
    (lt_trans (by norm_num : ((9527249/400000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_2_lo.1 logSum_43_2_lo.2
    logSum_43_2_hi.1 logSum_43_2_hi.2
    (by norm_num) (by norm_num)
  have h3 := mass_below (fejer 16 ((3 : ℝ) - (3 / 10 : ℝ)))
    (24997849/2500000000 : ℚ) (99991397/10000000000 : ℚ)
    (14064651/39062500 : ℚ) (56258603/156250000 : ℚ)
    (4463731463/10000000000 : ℚ) (557966433/1250000000 : ℚ)
    (4463731363/10000000000 : ℚ) (1115932841/2500000000 : ℚ) 6
    (of_real_le fejer_16_3_3.1 (by norm_num))
    (of_real_ge fejer_16_3_3.2 (by norm_num))
    (lt_trans (by norm_num : ((99991397/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_3_lo.1 logSum_43_3_lo.2
    logSum_43_3_hi.1 logSum_43_3_hi.2
    (by norm_num) (by norm_num)
  have h4 := mass_below (fejer 16 ((4 : ℝ) - (3 / 10 : ℝ)))
    (57944071/10000000000 : ℚ) (7243009/1250000000 : ℚ)
    (20180929/78125000 : ℚ) (2522616/9765625 : ℚ)
    (1494159279/5000000000 : ℚ) (2988318559/10000000000 : ℚ)
    (597663677/2000000000 : ℚ) (1494159193/5000000000 : ℚ) 7
    (of_real_le fejer_16_3_4.1 (by norm_num))
    (of_real_ge fejer_16_3_4.2 (by norm_num))
    (lt_trans (by norm_num : ((7243009/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_4_lo.1 logSum_43_4_lo.2
    logSum_43_4_hi.1 logSum_43_4_hi.2
    (by norm_num) (by norm_num)
  have h5 := mass_below (fejer 16 ((5 : ℝ) - (3 / 10 : ℝ)))
    (8043393/2000000000 : ℚ) (20108483/5000000000 : ℚ)
    (7581607/15625000 : ℚ) (18954017/39062500 : ℚ)
    (1328042373/2000000000 : ℚ) (3320105933/5000000000 : ℚ)
    (207506613/312500000 : ℚ) (6640211617/10000000000 : ℚ) 7
    (of_real_le fejer_16_3_5.1 (by norm_num))
    (of_real_ge fejer_16_3_5.2 (by norm_num))
    (lt_trans (by norm_num : ((20108483/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_5_lo.1 logSum_43_5_lo.2
    logSum_43_5_hi.1 logSum_43_5_hi.2
    (by norm_num) (by norm_num)
  have h6 := mass_below (fejer 16 ((6 : ℝ) - (3 / 10 : ℝ)))
    (31581537/10000000000 : ℚ) (15790769/5000000000 : ℚ)
    (7480963/39062500 : ℚ) (3740481/19531250 : ℚ)
    (1062951249/5000000000 : ℚ) (2125902499/10000000000 : ℚ)
    (2125902181/10000000000 : ℚ) (1062951091/5000000000 : ℚ) 8
    (of_real_le fejer_16_3_6.1 (by norm_num))
    (of_real_ge fejer_16_3_6.2 (by norm_num))
    (lt_trans (by norm_num : ((15790769/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_6_lo.1 logSum_43_6_lo.2
    logSum_43_6_hi.1 logSum_43_6_hi.2
    (by norm_num) (by norm_num)
  have h7 := mass_below (fejer 16 ((7 : ℝ) - (3 / 10 : ℝ)))
    (5461531/2000000000 : ℚ) (3413457/1250000000 : ℚ)
    (2350969/7812500 : ℚ) (2938711/9765625 : ℚ)
    (447494827/1250000000 : ℚ) (3579958617/10000000000 : ℚ)
    (14319833/40000000 : ℚ) (3579958251/10000000000 : ℚ) 8
    (of_real_le fejer_16_3_7.1 (by norm_num))
    (of_real_ge fejer_16_3_7.2 (by norm_num))
    (lt_trans (by norm_num : ((3413457/1250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_7_lo.1 logSum_43_7_lo.2
    logSum_43_7_hi.1 logSum_43_7_hi.2
    (by norm_num) (by norm_num)
  have h8 := mass_below (fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)))
    (12827827/5000000000 : ℚ) (5131131/2000000000 : ℚ)
    (6703423/19531250 : ℚ) (2681369/7812500 : ℚ)
    (4203989513/10000000000 : ℚ) (2101994757/5000000000 : ℚ)
    (4203989123/10000000000 : ℚ) (1050997281/2500000000 : ℚ) 8
    (of_real_le fejer_16_3_8.1 (by norm_num))
    (of_real_ge fejer_16_3_8.2 (by norm_num))
    (lt_trans (by norm_num : ((5131131/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_8_lo.1 logSum_43_8_lo.2
    logSum_43_8_hi.1 logSum_43_8_hi.2
    (by norm_num) (by norm_num)
  have h9 := mass_below (fejer 16 ((9 : ℝ) - (3 / 10 : ℝ)))
    (6513967/2500000000 : ℚ) (26055869/10000000000 : ℚ)
    (3251658/9765625 : ℚ) (13006631/39062500 : ℚ)
    (809839851/2000000000 : ℚ) (506149907/1250000000 : ℚ)
    (4049198871/10000000000 : ℚ) (506149859/1250000000 : ℚ) 8
    (of_real_le fejer_16_3_9.1 (by norm_num))
    (of_real_ge fejer_16_3_9.2 (by norm_num))
    (lt_trans (by norm_num : ((26055869/10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_9_lo.1 logSum_43_9_lo.2
    logSum_43_9_hi.1 logSum_43_9_hi.2
    (by norm_num) (by norm_num)
  have h10 := mass_below (fejer 16 ((10 : ℝ) - (3 / 10 : ℝ)))
    (28641119/10000000000 : ℚ) (179007/62500000 : ℚ)
    (10421381/39062500 : ℚ) (521069/1953125 : ℚ)
    (3103195149/10000000000 : ℚ) (62063903/200000000 : ℚ)
    (7757987/25000000 : ℚ) (3103194801/10000000000 : ℚ) 8
    (of_real_le fejer_16_3_10.1 (by norm_num))
    (of_real_ge fejer_16_3_10.2 (by norm_num))
    (lt_trans (by norm_num : ((179007/62500000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_10_lo.1 logSum_43_10_lo.2
    logSum_43_10_hi.1 logSum_43_10_hi.2
    (by norm_num) (by norm_num)
  have h11 := mass_below (fejer 16 ((11 : ℝ) - (3 / 10 : ℝ)))
    (17174777/5000000000 : ℚ) (6869911/2000000000 : ℚ)
    (2356473/19531250 : ℚ) (942589/7812500 : ℚ)
    (1285738929/10000000000 : ℚ) (128573893/1000000000 : ℚ)
    (1285738637/10000000000 : ℚ) (642869319/5000000000 : ℚ) 8
    (of_real_le fejer_16_3_11.1 (by norm_num))
    (of_real_ge fejer_16_3_11.2 (by norm_num))
    (lt_trans (by norm_num : ((6869911/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_11_lo.1 logSum_43_11_lo.2
    logSum_43_11_hi.1 logSum_43_11_hi.2
    (by norm_num) (by norm_num)
  have h12 := mass_below (fejer 16 ((12 : ℝ) - (3 / 10 : ℝ)))
    (22877747/5000000000 : ℚ) (9151099/2000000000 : ℚ)
    (16184753/39062500 : ℚ) (6473901/15625000 : ℚ)
    (5349982361/10000000000 : ℚ) (2674991181/5000000000 : ℚ)
    (2674991071/5000000000 : ℚ) (5349982143/10000000000 : ℚ) 7
    (of_real_le fejer_16_3_12.1 (by norm_num))
    (of_real_ge fejer_16_3_12.2 (by norm_num))
    (lt_trans (by norm_num : ((9151099/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_12_lo.1 logSum_43_12_lo.2
    logSum_43_12_hi.1 logSum_43_12_hi.2
    (by norm_num) (by norm_num)
  have h13 := mass_below (fejer 16 ((13 : ℝ) - (3 / 10 : ℝ)))
    (70184347/10000000000 : ℚ) (17546087/2500000000 : ℚ)
    (7940653/78125000 : ℚ) (1985163/19531250 : ℚ)
    (107184799/1000000000 : ℚ) (1071847991/10000000000 : ℚ)
    (133980981/1250000000 : ℚ) (1071847849/10000000000 : ℚ) 7
    (of_real_le fejer_16_3_13.1 (by norm_num))
    (of_real_ge fejer_16_3_13.2 (by norm_num))
    (lt_trans (by norm_num : ((17546087/2500000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_13_lo.1 logSum_43_13_lo.2
    logSum_43_13_hi.1 logSum_43_13_hi.2
    (by norm_num) (by norm_num)
  have h14 := mass_below (fejer 16 ((14 : ℝ) - (3 / 10 : ℝ)))
    (134241701/10000000000 : ℚ) (67120851/5000000000 : ℚ)
    (22008299/156250000 : ℚ) (11004149/78125000 : ℚ)
    (759076873/5000000000 : ℚ) (1518153747/10000000000 : ℚ)
    (1518153671/10000000000 : ℚ) (189769209/1250000000 : ℚ) 6
    (of_real_le fejer_16_3_14.1 (by norm_num))
    (of_real_ge fejer_16_3_14.2 (by norm_num))
    (lt_trans (by norm_num : ((67120851/5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_14_lo.1 logSum_43_14_lo.2
    logSum_43_14_hi.1 logSum_43_14_hi.2
    (by norm_num) (by norm_num)
  have h15 := mass_below (fejer 16 ((15 : ℝ) - (3 / 10 : ℝ)))
    (200517157/5000000000 : ℚ) (80206863/2000000000 : ℚ)
    (111982843/312500000 : ℚ) (44793137/125000000 : ℚ)
    (88740931/200000000 : ℚ) (4437046551/10000000000 : ℚ)
    (177481861/400000000 : ℚ) (2218523263/5000000000 : ℚ) 4
    (of_real_le fejer_16_3_15.1 (by norm_num))
    (of_real_ge fejer_16_3_15.2 (by norm_num))
    (lt_trans (by norm_num : ((80206863/2000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_43_15_lo.1 logSum_43_15_lo.2
    logSum_43_15_hi.1 logSum_43_15_hi.2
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
        h15.1))))))))))))))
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
        h15.2))))))))))))))
  have hprinted_lo : (148700 / 100000 : ℝ) <
      -((7376925457/10000000000 : ℚ) : ℝ) *
            (-((0 : ℕ) : ℝ) - ((3042281459/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((340483409/2500000000 : ℚ) : ℝ) *
            (-((2 : ℕ) : ℝ) - ((6073852507/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((29772653/1250000000 : ℚ) : ℝ) *
            (-((5 : ℕ) : ℝ) - ((1357863199/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((24997849/2500000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((4463731463/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((57944071/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((1494159279/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((8043393/2000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((1328042373/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((31581537/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((1062951249/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5461531/2000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((447494827/1250000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((12827827/5000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((4203989513/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((6513967/2500000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((809839851/2000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((28641119/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((3103195149/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((17174777/5000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((1285738929/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((22877747/5000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((5349982361/10000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((70184347/10000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((107184799/1000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((134241701/10000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((759076873/5000000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((200517157/5000000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((88740931/200000000 : ℚ) : ℝ) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))) := by
    norm_num [logTwoLo, logTwoHi]
  have hprinted_hi :
      -((461057841/625000000 : ℚ) : ℝ) *
            (-((0 : ℕ) : ℝ) - ((3042281461/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((1361933637/10000000000 : ℚ) : ℝ) *
            (-((2 : ℕ) : ℝ) - ((6073852501/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((9527249/400000000 : ℚ) : ℝ) *
            (-((5 : ℕ) : ℝ) - ((2715726357/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((99991397/10000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((1115932841/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((7243009/1250000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((1494159193/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((20108483/5000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((6640211617/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((15790769/5000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((1062951091/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((3413457/1250000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((3579958251/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((5131131/2000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((1050997281/2500000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((26055869/10000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((506149859/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((179007/62500000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((3103194801/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((6869911/2000000000 : ℚ) : ℝ) *
            (-((8 : ℕ) : ℝ) - ((642869319/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((9151099/2000000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((5349982143/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((17546087/2500000000 : ℚ) : ℝ) *
            (-((7 : ℕ) : ℝ) - ((1071847849/10000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((67120851/5000000000 : ℚ) : ℝ) *
            (-((6 : ℕ) : ℝ) - ((189769209/1250000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-((80206863/2000000000 : ℚ) : ℝ) *
            (-((4 : ℕ) : ℝ) - ((2218523263/5000000000 : ℚ) : ℝ) / logTwoLo -
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))))))))))))))) <
        (148705 / 100000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hHlo : (148700 / 100000 : ℝ) < kernelEntropy43 := by
    unfold kernelEntropy43
    exact lt_trans hprinted_lo Hlo
  have hHhi : kernelEntropy43 < (148705 / 100000 : ℝ) := by
    unfold kernelEntropy43
    exact lt_trans Hhi hprinted_hi
  have hIlo : (251295 / 100000 : ℝ) < 4 - kernelEntropy43 := by
    have hsub : (4 : ℝ) - 148705 / 100000 = 251295 / 100000 := by
      norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHhi 4
  have hIhi : 4 - kernelEntropy43 < (251300 / 100000 : ℝ) := by
    have hsub : (4 : ℝ) - 148700 / 100000 = 251300 / 100000 := by
      norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHlo 4
  have hRlo : (62815 / 100000 : ℝ) < (4 - kernelEntropy43) / 4 := by
    have hpos : (0 : ℝ) < 4 := by norm_num
    have hdiv := div_lt_div_of_pos_right hIlo hpos
    have hscale : (251295 / 100000 : ℝ) / 4 =
        6282375 / 10000000 := by norm_num
    rw [hscale] at hdiv
    have hbin : (62815 / 100000 : ℝ) < 6282375 / 10000000 := by
      norm_num
    exact lt_trans hbin hdiv
  have hRhi : (4 - kernelEntropy43) / 4 < (62825 / 100000 : ℝ) := by
    have hpos : (0 : ℝ) < 4 := by norm_num
    have hdiv := div_lt_div_of_pos_right hIhi hpos
    have hscale : (251300 / 100000 : ℝ) / 4 = 62825 / 100000 := by
      norm_num
    rwa [hscale] at hdiv
  exact ⟨hHlo, hHhi, hIlo, hIhi, hRlo, hRhi⟩

end

end BotgeLean
